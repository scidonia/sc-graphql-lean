/-
  The public request and result values of the service, the opaque subscription handle, and the
  request handler seam.

  An operation is the pure GraphQL-over-HTTP request: the executable document together with its
  optional `operationName`, `variables`, and `extensions`. The response mapping that carries it is
  `GraphQL.Protocol.Http.postRequest`, and this package adds no request field of its own.

  A service request carries two paths: the HTTP operation path (`Request.exchange`) and the WebSocket
  subscription path (`Request.subscribe`). Subscription selections submitted through the HTTP path
  keep their typed refusal; the subscribe path carries an operation id and a GraphQL operation to a
  service handle.

  A result is either the protocol mapping's classification of the response — a GraphQL envelope
  with its status and media type, an HTTP or intermediary failure, or a malformed body — the typed
  refusal of a request that selects a subscription, which this HTTP exchange does not carry, the
  typed `Http.Session.Failure TransportLeanin.Client.Error` of the v0.33 client exchange, the live
  subscription handle published by a subscribe request, or the typed `SubscriptionError` of the
  local WebSocket session. Keeping these apart means a caller cannot mistake a failed exchange for
  an HTTP failure the peer sent, and each failure keeps its carrier's own constructors instead of
  being flattened to text.

  The HTTP exchange path builds one `Http.Client.DestinationConfig` from the endpoint and the
  caller's transport policy, runs one `TransportLeanin.Client.Standalone` per exchange, and races
  its `Standalone.run` against the service entry's stop token; a stop closes the standalone with
  `drainDeadlineMs := 0` so the HTTP/1.1 pool force-cancels the active lease stop and the parked
  exchange releases promptly. The standalone's bounded `run` assembles the response body
  (`DestinationConfig.maxBodyBytes`), which `GraphQL.Protocol.Http.classifyResponse` classifies.

  The subscription path is a local `graphql-transport-ws` session over `WebSocketLeanin.Client`
  and the pure `GraphQL.Protocol.Ws` connection state, exposing the same operations the removed
  WebSocket adapter dependency did through the opaque `Subscription` handle.

  `Subscription` is the opaque service handle a subscribe request publishes: it wraps the live
  `WebSocketLeanin.Client`, the pure `Protocol.Ws.Connection` and `SubscriptionHandle`, the service
  executor, and exposes only `next`, `cancel`, and `close`. Its operations run their carrier work on
  the service owner lane through the private `onServiceOwner` helper (a spawn on the caller's
  executor's owner lane plus an await of its task handle). That helper is the recorded boundary for
  sc-http-lean v0.33.0, which lacks v0.34.0 #257 async shared-Executor embedding: its owner-bound
  client operations observe `Task.Async.currentOwnerLane?`, while the service handler runner and
  `Subscription` methods are driven from a carrier context that may be ownerless. The helper uses
  only public runtime APIs, with no blocking bridge and no `Runtime.runOn`.

  The request handler composes both paths: the HTTP exchange path keeps the selected-subscription
  refusal before any transport work, maps the operation with `GraphQL.Protocol.Http.postRequest`,
  runs the raced standalone exchange, and classifies the response; the subscribe path connects the
  local WebSocket session, initiates, acknowledges, subscribes, and publishes the handle. The
  handler is `requestHandler`, the one public seam `Service.new` composes; it is not a handle
  constructor. Service cancellation and drain end at `Res` publication; a published handle is
  caller-driven and caller-closed.
-/
import GraphQL.Protocol.Http
import GraphQL.Protocol.Ws
import GraphQL.Language.Ast
import Http.Client
import Http.Policy.Redirect
import Http.Policy.Retry
import Http.Session
import Http.Wire
import TransportLeanin
import TransportLeanin.Client
import TransportLeanin.Config
import TransportLeanin.Error
import WebSocketLeanin
import LeanIn.Async
import LeanIn.Async.Service
import LeanIn.Runtime.Basic
import LeanIn.Runtime.Clock
import LeanIn.Sched.Executor
import LeanIn.Task.Error
import ClientServiceLeanin.Config

namespace ClientServiceLeanin

open GraphQL.Protocol.Ws

/-- One operation the service exchanges: a GraphQL-over-HTTP request over the configured endpoint.
The service publishes the response it receives; it does not decode the document or bind variables
itself, because the pure mapping already carries them. -/
abbrev Operation := GraphQL.Protocol.Http.Request

/-- A subscription request submitted through the service's subscribe path: the operation id the
protocol messages carry and the GraphQL operation to subscribe. -/
structure SubscribeRequest where
  /-- The operation id shared by the subscribe message and its results. -/
  id : String
  /-- The GraphQL operation: its document, selection, variables, and extensions. -/
  operation : Operation
deriving BEq

/-- One request the service accepts: an HTTP exchange or a WebSocket subscription. -/
inductive Request where
  /-- The HTTP exchange path: one GraphQL-over-HTTP operation. -/
  | exchange (operation : Operation)
  /-- The subscribe path: one WebSocket subscription reaching a service handle. -/
  | subscribe (request : SubscribeRequest)
deriving BEq

/-- An HTTP operation is accepted on the exchange path unchanged. -/
instance : Coe Operation Request := ⟨Request.exchange⟩

/-- Why one local subscription session operation did not complete. Each effectful boundary keeps
the `WebSocketLeanin.Error` cause intact so a caller can still distinguish a handshake or protocol
refusal, a bound refusal, a stop, and an expired read; the pure protocol refusals keep the core's
`DecodeError` and `Refusal`. A binary frame is its own class because `graphql-transport-ws`
carries only text messages. -/
inductive SubscriptionError where
  /-- The connection could not be established, keeping the WebSocket layer's typed cause. -/
  | connect (cause : WebSocketLeanin.Error)
  /-- A protocol message could not be written to the carrier. -/
  | send (cause : WebSocketLeanin.Error)
  /-- A carrier read failed. -/
  | receive (cause : WebSocketLeanin.Error)
  /-- The WebSocket close handshake failed. -/
  | close (cause : WebSocketLeanin.Error)
  /-- The peer sent text that is not a `graphql-transport-ws` message. -/
  | decode (error : GraphQL.Protocol.Ws.DecodeError)
  /-- The message was well formed, but the pure connection state machine refused it. -/
  | refused (reason : GraphQL.Protocol.Ws.Refusal)
  /-- The peer sent a binary frame. The protocol carries its messages as text only. -/
  | binary
deriving Repr, BEq

/-- The failure as one line, keeping the underlying typed cause visible. -/
def SubscriptionError.toString : SubscriptionError → String
  | .connect cause => "connect: " ++ WebSocketLeanin.Error.toString cause
  | .send cause => "send: " ++ WebSocketLeanin.Error.toString cause
  | .receive cause => "receive: " ++ WebSocketLeanin.Error.toString cause
  | .close cause => "close: " ++ WebSocketLeanin.Error.toString cause
  | .decode error => s!"decode: {repr error}"
  | .refused reason => s!"refused: {repr reason}"
  | .binary => "the peer sent a binary frame, but graphql-transport-ws carries text messages"

instance : ToString SubscriptionError := ⟨SubscriptionError.toString⟩

/-- A computation whose failure is one package `SubscriptionError`. -/
abbrev EA := LeanIn.Task.EAsync SubscriptionError

/-- Lift one plain `IO` action into the subscription error channel. -/
private def liftIO {α : Type} (act : IO α) : EA α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

/-- Run one `WebSocketLeanin` operation and map its typed failure onto the subscription error class
naming the boundary. -/
private def liftClient {α : Type} (wrap : WebSocketLeanin.Error → SubscriptionError)
    (action : WebSocketLeanin.EA α) : EA α := do
  match ← LeanIn.Task.EAsync.ofAsync action with
  | .ok value => pure value
  | .error cause => throw (wrap cause)

/-- **The v0.34.0 #257 owner-lane helper boundary.** Spawn `op` on the caller-supplied executor's
owner lane (`Runtime.Spawn.spawn e .normal`, a public root task on worker 0 carrying the runtime's
owner-lane context and owner-stop capability) and await the resulting task handle. This is the one
private bridge the package uses so sc-http-lean v0.33.0's owner-bound client operations observe an
owner lane while the service runner and `Subscription` callers drive their bodies from a carrier
context that may be ownerless; it is not a general embedding API, uses no blocking bridge and no
`Runtime.runOn`, and can be replaced by sc-http-lean v0.34.0 #257 async shared-Executor embedding
when that lands. -/
private def onServiceOwner {cap : Nat} {α : Type}
    (e : LeanIn.Runtime.Executor cap) (op : LeanIn.Task.Async α) :
    LeanIn.Task.Async α := do
  let handle ← LeanIn.Task.Async.ofIO (LeanIn.Runtime.Spawn.spawn e .normal op)
  LeanIn.Task.Async.await handle

/-- The same helper typed on the package's subscription error channel. -/
private def onServiceOwnerE {cap : Nat} {α : Type}
    (e : LeanIn.Runtime.Executor cap) (op : EA α) : EA α :=
  onServiceOwner e op

/-- The handle's private state: the live WebSocket client, the pure protocol connection state, the
core operation handle, and the service executor the carrier operations run on. -/
private structure SubscriptionState where
  client : WebSocketLeanin.Client
  connection : Connection
  handle : SubscriptionHandle
  executor : Sigma (fun cap : Nat => LeanIn.Runtime.Executor cap)

/-- The handle's private implementation: one mutable cell holding the current state. -/
private structure SubscriptionImpl where
  state : IO.Ref SubscriptionState

/-- The private specification of the handle type and the conversions between it and its
implementation. The public `Subscription` is the specification's type, so a caller sees no
constructor, projection, or eliminator over the implementation. -/
private structure SubscriptionSpec where
  ty : Type
  ofImpl : SubscriptionImpl → ty
  toImpl : ty → SubscriptionImpl

private def subscriptionSpecImpl : SubscriptionSpec where
  ty := SubscriptionImpl
  ofImpl := id
  toImpl := id

private opaque subscriptionSpec : SubscriptionSpec := subscriptionSpecImpl

/-- **A live subscription service handle.** Published by a subscribe request; opaque, so the session
and core operation handle behind it are reachable only through `Subscription.next`,
`Subscription.cancel`, and `Subscription.close`. The consumer drives and closes it; the library owns
no loop. The handle's operations are a single-sequential-consumer contract: each operation reads the
state cell, awaits the carrier operation on the service owner lane, and writes the resulting session
and core handle back; concurrent operations on one handle are not supported, so the consumer drives
`next`, `cancel`, and `close` sequentially. -/
def Subscription : Type := subscriptionSpec.ty

/-- What one accepted request produced: the classified response, the refusal of a subscription,
the exchange's typed failure, a published subscription handle, or the subscribe path's typed
failure. -/
inductive Result where
  /-- The response the peer sent, judged jointly by its media type and status. -/
  | classified (classification : GraphQL.Protocol.Http.ResponseClassification)
  /-- The request selects a subscription, which this HTTP exchange does not carry; no exchange was
  attempted and no carrier was contacted. -/
  | unsupportedSubscription
  /-- The exchange did not carry a response; the v0.33 client failure's typed cause is retained. -/
  | transportError (error : _root_.Http.Session.Failure TransportLeanin.Client.Error)
  /-- The subscribe path established a live subscription; the consumer drives and closes it. -/
  | subscription (handle : Subscription)
  /-- The subscribe path did not establish a subscription; the local WebSocket session's cause is
  retained unchanged. -/
  | subscriptionError (error : SubscriptionError)

/-! ## The subscription service handle -/

/-- One step of a published subscription handle: one protocol message applied through the core
`SubscriptionHandle.next`, or the carrier close/end the session reported. -/
inductive SubscriptionStep where
  /-- One decoded protocol message was applied to the subscription handle. -/
  | message (outcome : SubscriptionOutcome)
  /-- The peer sent a WebSocket Close frame carrying `code` and `reason`. -/
  | closed (code : Option Nat) (reason : String)
  /-- The carrier ended or the session was already closed. -/
  | ended
deriving BEq

/-! ## Local WebSocket session over `WebSocketLeanin` and `GraphQL.Protocol.Ws` -/

/-- The WebSocket client configuration at session open: the caller's WebSocket bounds and
subprotocol (defaulting to `graphql-transport-ws`) with the carrier composed from `config.transport`
so the two cannot disagree. -/
private def websocketConfig (config : Config) : WebSocketLeanin.Config :=
  { config.websocket with transport := config.transport }

/-- What one receive observed from the local session. -/
private inductive WsInbound where
  | message (message : Message)
  | closed (code : Option Nat) (reason : String)
  | ended

/-- Connect the local `graphql-transport-ws` session's WebSocket client and start its pure protocol
connection in the `.starting` phase. -/
private def wsConnect (config : Config) (url : String) (controls : TransportLeanin.Controls) :
    EA (WebSocketLeanin.Client × Connection) := do
  let client ← liftClient SubscriptionError.connect
    (WebSocketLeanin.connect (websocketConfig config) url controls)
  pure (client, Connection.start .client)

/-- Render and send one protocol message. The pure transition is applied before the bytes reach
the carrier, and a message the connection state machine refuses is not written. -/
private def wsSend (client : WebSocketLeanin.Client) (connection : Connection)
    (message : Message) : EA Connection :=
  match Connection.send connection message with
  | .refused _ reason => throw (.refused reason)
  | .accepted nextConnection _effects => do
      let _ ← liftClient SubscriptionError.send
        (WebSocketLeanin.sendText client (Message.render message))
      pure nextConnection

/-- Send a sequence of protocol replies, stopping at the first failure. The core produces at most
one reply for the messages this protocol exchanges. -/
private def wsWriteAll (client : WebSocketLeanin.Client) : List Message → EA Unit
  | [] => pure ()
  | message :: rest => do
      let _ ← liftClient SubscriptionError.send
        (WebSocketLeanin.sendText client (Message.render message))
      wsWriteAll client rest

/-- Receive one carrier message and advance the pure connection. A text message is decoded through
the protocol codec and applied; the core transition's replies are written before returning. A
message the connection refuses is an error and no reply is written. -/
private def wsReceive (client : WebSocketLeanin.Client) (connection : Connection) :
    EA (Connection × WsInbound) := do
  match ← liftClient SubscriptionError.receive (WebSocketLeanin.receive? client) with
  | none => pure (Connection.close connection, .ended)
  | some (.binary _) => throw .binary
  | some (.close code reason) =>
      pure (Connection.close connection, .closed code reason)
  | some (.text text) =>
      match Message.parse text with
      | .error error => throw (.decode error)
      | .ok message =>
          match Connection.receive connection message with
          | .refused _ reason => throw (.refused reason)
          | .accepted nextConnection effects => do
              wsWriteAll client effects.toList
              pure (nextConnection, .message message)

/-- Send `connection_init` and move the connection into the acknowledging phase. -/
private def wsInitiate (client : WebSocketLeanin.Client) (connection : Connection) :
    EA Connection :=
  wsSend client connection (.connectionInit none)

/-- Send the request for operation `id` and create the core operation handle. -/
private def wsSubscribe (client : WebSocketLeanin.Client) (connection : Connection)
    (id : String) (payload : SubscribePayload) : EA (Connection × SubscriptionHandle) := do
  let connection ← wsSend client connection (.subscribe id payload)
  pure (connection, SubscriptionHandle.start id)

/-- Apply the core's completion for the operation `handle` names. -/
private def wsCancel (client : WebSocketLeanin.Client) (connection : Connection)
    (handle : SubscriptionHandle) : EA (Connection × SubscriptionHandle) :=
  match handle.state with
  | .active => do
      let connection ← wsSend client connection (.complete handle.id)
      pure (connection, handle.close)
  | .completed => pure (connection, handle)
  | .closed => pure (connection, handle)

/-- Close the WebSocket session with the caller's close code and reason and mark the connection
closed once the handshake completes; a close failure keeps its typed cause. -/
private def wsClose (client : WebSocketLeanin.Client) (connection : Connection)
    (code : Option Nat) (reason : String) : EA Connection := do
  let _ ← liftClient SubscriptionError.close (WebSocketLeanin.close client code reason)
  pure (Connection.close connection)

namespace Subscription

private def ofImpl (impl : SubscriptionImpl) : Subscription := subscriptionSpec.ofImpl impl

private def toImpl (subscription : Subscription) : SubscriptionImpl :=
  subscriptionSpec.toImpl subscription

/-- Build one handle over a live session, its core operation handle, and the service executor.
Private, so this module is its only caller. -/
private def make {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (client : WebSocketLeanin.Client) (connection : Connection)
    (handle : SubscriptionHandle) : IO Subscription := do
  let state ← IO.mkRef
    (⟨client, connection, handle, ⟨cap, e⟩⟩ : SubscriptionState)
  pure (ofImpl ⟨state⟩)

/-- **Receive one protocol step** for the live operation. One carrier receive is awaited per
invocation on the service owner lane; the decoded message is applied to the core
`SubscriptionHandle.next`, and the resulting core outcome is reported. A close or end from the
carrier is reported and closes the handle's protocol state. The session's typed failure is thrown
unchanged. -/
def next (subscription : Subscription) : EA SubscriptionStep := do
  let impl := toImpl subscription
  let snapshot ← liftIO impl.state.get
  match snapshot.executor with
  | ⟨_, e⟩ =>
      onServiceOwnerE e (do
        let (connection, inbound) ← wsReceive snapshot.client snapshot.connection
        match inbound with
        | .message message =>
            let outcome := SubscriptionHandle.next snapshot.handle message
            let handle := SubscriptionOutcome.handle outcome
            liftIO (impl.state.set { snapshot with connection := connection, handle := handle })
            pure (.message outcome)
        | .closed code reason =>
            let handle := SubscriptionHandle.close snapshot.handle
            liftIO (impl.state.set { snapshot with connection := connection, handle := handle })
            pure (.closed code reason)
        | .ended =>
            let handle := SubscriptionHandle.close snapshot.handle
            liftIO (impl.state.set { snapshot with connection := connection, handle := handle })
            pure .ended)

/-- **Cancel the subscription locally.** Sends the protocol `complete` for an active operation; it
does not resolve the service entry's stop handle, so a later `Subscription.close` remains a clean
close handshake. The session's typed failure is thrown unchanged. -/
def cancel (subscription : Subscription) : EA Unit := do
  let impl := toImpl subscription
  let snapshot ← liftIO impl.state.get
  match snapshot.executor with
  | ⟨_, e⟩ =>
      onServiceOwnerE e (do
        let (connection, handle) ← wsCancel snapshot.client snapshot.connection snapshot.handle
        liftIO (impl.state.set { snapshot with connection := connection, handle := handle })
        pure ())

/-- **Close the live session.** Sends the caller's close code and reason through the WebSocket
client's close handshake, then closes the protocol connection state and core operation handle. The
session's typed failure is thrown unchanged. -/
def close (subscription : Subscription) (code : Option Nat := some 1000) (reason : String := "") :
    EA Unit := do
  let impl := toImpl subscription
  let snapshot ← liftIO impl.state.get
  match snapshot.executor with
  | ⟨_, e⟩ =>
      onServiceOwnerE e (do
        let connection ← wsClose snapshot.client snapshot.connection code reason
        let handle := SubscriptionHandle.close snapshot.handle
        liftIO (impl.state.set { snapshot with connection := connection, handle := handle })
        pure ())

end Subscription

/-! ## HTTP exchange path -/

/-- Assemble the retained response classification from the bounded `Standalone.run` response. -/
private def selectedOperation (request : Operation) :
    Option GraphQL.Language.OperationDefinition :=
  let operations := request.document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none
  match request.operationName with
  | some name =>
    match operations.filter (fun operation => operation.name == some name) with
    | [operation] => some operation
    | _ => none
  | none =>
    match operations with
    | [operation] => some operation
    | _ => none

/-- The typed destination refusal for an endpoint whose URL has no canonical `http`/`https`
origin: a non-http(s) scheme is the adapter's `unsupportedScheme`, and an `http`/`https` URL with
an empty or invalid authority is `unresolvedDestination`. -/
private def destinationFailure (endpoint : _root_.Http.Url) :
    _root_.Http.Session.Failure TransportLeanin.Client.Error :=
  match endpoint.scheme.toLower with
  | "http" | "https" => .transport (.unresolvedDestination endpoint)
  | _ => .transport (.transport (.unsupportedScheme endpoint.scheme))

/-- Build the canonical `Http.Client.DestinationConfig` for the configured endpoint: protocol
from `config.protocol`, TLS trust/identity/server-name from `config.transport`, single-attempt
retry, no redirect following, and the configured body bound. -/
private def destinationConfig (config : Config) :
    Except (_root_.Http.Session.Failure TransportLeanin.Client.Error)
      _root_.Http.Client.DestinationConfig :=
  match _root_.Http.Client.DestinationConfig.ofUrl? config.endpoint with
  | none => .error (destinationFailure config.endpoint)
  | some base =>
      let tls : _root_.Http.Client.TlsConfig :=
        { verification := { caFile := config.transport.caFile }
          clientIdentity :=
            match config.transport.tlsClientCertFile, config.transport.tlsClientKeyFile with
            | some certFile, some keyFile => some { certFile := certFile, keyFile := keyFile }
            | _, _ => none
          serverName := config.transport.tlsServerName }
      .ok { base with
        protocol := config.protocol
        tls := tls
        retry := { maxAttempts := 1 }
        redirectLimits := { maxRedirects := 0 }
        maxBodyBytes := config.maxBodyBytes }

/-- Race one exchange computation against the entry's stop token using only public LeanIn
v0.34.1 APIs. The work and stop waiter are spawned as homogeneous `Option` handles so
`Task.select` can observe either; the loser's handle is cancelled. `none` means the stop won. -/
private def raceStop {cap : Nat} {α : Type}
    (e : LeanIn.Runtime.Executor cap) (stop : LeanIn.Task.Task Unit)
    (work : LeanIn.Task.Async α) : LeanIn.Task.Async (Option α) := do
  let workHandle ← LeanIn.Task.Async.spawn (do
    let value ← work
    pure (some value))
  let stopHandle ← LeanIn.Task.Async.spawn (do
    let _ ← LeanIn.Task.Async.await stop
    pure (none : Option α))
  let (index, outcome) ← LeanIn.Task.select workHandle [stopHandle]
  if index == 0 then
    let _ ← LeanIn.Task.Async.ofIO
      (LeanIn.Task.Task.cancel stopHandle (LeanIn.Runtime.sharedPush e) none)
    pure outcome
  else
    let _ ← LeanIn.Task.Async.ofIO
      (LeanIn.Task.Task.cancel workHandle (LeanIn.Runtime.sharedPush e) none)
    pure none

/-- Carry one operation over HTTP on the service owner lane: map it with
`GraphQL.Protocol.Http.postRequest`, build the canonical destination and per-exchange standalone
configuration, run one `Standalone` raced against the entry stop token, close it (a secondary
cleanup failure never replaces the exchange outcome), and classify the bounded response. A stop
win closes the standalone with `drainDeadlineMs := 0` and publishes the typed cancelled failure. -/
private def carryExchange {cap : Nat} (e : LeanIn.Runtime.Executor cap) (config : Config)
    (stop : LeanIn.Task.Task Unit) (operation : Operation) :
    LeanIn.Task.Async Result := do
  let request := GraphQL.Protocol.Http.postRequest config.endpoint operation
  match destinationConfig config with
  | .error failure => pure (.transportError failure)
  | .ok destination =>
      let standaloneConfig : TransportLeanin.Client.Standalone.Config :=
        { destination := destination
          limits := config.transport.limits
          recvChunkSize := config.transport.recvChunkSize
          connectTimeout := config.transport.connectTimeout
          resolver := config.transport.resolver
          maxConnections := 1
          pendingLimit := 1
          drainDeadlineMs := 0 }
      let controls ← LeanIn.Task.Async.ofIO do
        let base ← TransportLeanin.Controls.withoutStop config.hooks config.clock
        pure { base with readDeadline := config.readDeadline }
      match ← TransportLeanin.Client.Standalone.new e standaloneConfig (pure controls) with
      | .error error => pure (.transportError (.transport error))
      | .ok standalone =>
          let raced ← raceStop e stop
            (TransportLeanin.Client.Standalone.run standalone request)
          let _ ← TransportLeanin.Client.Standalone.close standalone
          match raced with
          | some (.ok response) =>
              pure (.classified (GraphQL.Protocol.Http.classifyResponse response))
          | some (.error failure) =>
              pure (.transportError failure)
          | none =>
              pure (.transportError
                (.transport (.transport (.protocolFailed .cancelled))))

/-! ## Subscribe handler -/

/-- The WebSocket URL for the service endpoint: `http` maps to `ws` and `https` to `wss`, keeping
the endpoint's host, port, path, and query. Another scheme is passed through for the carrier's own
typed refusal. -/
private def websocketUrl (endpoint : _root_.Http.Url) : String :=
  let scheme :=
    match endpoint.scheme.toLower with
    | "http" => "ws"
    | "https" => "wss"
    | other => other
  _root_.Http.Url.render { endpoint with scheme := scheme }

/-- Run one subscription request's transport work on the service owner lane: connect the local
WebSocket session with the entry's stop token in its carrier controls, initiate the protocol
connection, receive the peer's acknowledgement, subscribe the operation under its id, and publish
the opaque handle. -/
private def runSubscribe {cap : Nat} (e : LeanIn.Runtime.Executor cap) (config : Config)
    (stop : LeanIn.Task.Task Unit) (request : SubscribeRequest) :
    LeanIn.Task.Async Result := do
  let controls ← LeanIn.Task.Async.ofIO do
    let base ← TransportLeanin.Controls.withoutStop config.hooks config.clock
    pure { base with stop := stop, readDeadline := config.readDeadline }
  let payload : SubscribePayload :=
    { query := GraphQL.Language.printDocument request.operation.document
      operationName := request.operation.operationName
      variables := request.operation.variables
      extensions := request.operation.extensions }
  let url := websocketUrl config.endpoint
  let body : EA Result := do
    let (client, connection) ← wsConnect config url controls
    let connection ← wsInitiate client connection
    let (connection, _inbound) ← wsReceive client connection
    let (connection, handle) ← wsSubscribe client connection request.id payload
    let subscription ← liftIO (Subscription.make e client connection handle)
    pure (.subscription subscription)
  match ← onServiceOwner e body with
  | .ok result => pure result
  | .error error => pure (.subscriptionError error)

/-! ## The request handler seam -/

/-- **The service request handler** for both paths: an HTTP exchange operation runs one exchange and
classifies the response; a selected HTTP subscription keeps its typed refusal; a subscribe request
connects the local session and publishes its opaque handle. `Service.new` composes this one
handler, so one dispatcher, stop-handle wiring, drain count, and cancellation lifecycle cover both
unit kinds. The whole entry body is spawned on the caller's executor owner lane through
`onServiceOwner` (the v0.34.0 #257 helper boundary), and its result is awaited through the entry's
`Local` capability so the continuation returns to the entry's carrier. -/
def requestHandler {cap : Nat} (e : LeanIn.Runtime.Executor cap) (config : Config) :
    LeanIn.Async.Service.LocalHandler Request Result :=
  LeanIn.Async.Service.Handler.machineLocal fun owner push accepted completion =>
    let body : LeanIn.Task.Async Result := do
      match accepted.payload.payload with
      | .exchange operation =>
          match selectedOperation operation with
          | some selected =>
              match selected.operationType with
              | .subscription => pure .unsupportedSubscription
              | _ => carryExchange e config accepted.payload.stop operation
          | none => carryExchange e config accepted.payload.stop operation
      | .subscribe request =>
          runSubscribe e config accepted.payload.stop request
    LeanIn.Async.awaitOp push
      (LeanIn.Async.Service.Local.onOwner owner (onServiceOwner e body))
      (fun result => completion.done result)

end ClientServiceLeanin
