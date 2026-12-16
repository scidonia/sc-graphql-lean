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
  typed failure of the carrier exchange, the live subscription handle published by a subscribe
  request, or the typed failure of the WebSocket adapter. Keeping these apart means a caller cannot
  mistake a failed exchange for an HTTP failure the peer sent, and each carrier failure keeps its
  adapter's own constructors instead of being flattened to text.

  `Subscription` is the opaque service handle a subscribe request publishes: it wraps the live
  `TransportWsLeanin.Session` and the core `SubscriptionHandle`, exposes only `next`, `cancel`, and
  `close`, and owns no loop, thread, timer, or queue. Its private specification lives here because
  this module both mints the handle and builds the published `Result`.

  The request handler composes both paths: the HTTP exchange path maps the operation with
  `GraphQL.Protocol.Http.postRequest`, runs one closing-mode exchange on the package's ordinary
  carrier, pulls the body, and classifies the response; the subscribe path connects a session on
  the same ordinary carrier, initiates, acknowledges, subscribes, and publishes the handle. The
  handler is `requestHandler`, the one public seam `Service.new` composes; it is not a handle
  constructor. Service cancellation and drain end at `Res` publication; a published handle is
  caller-driven and caller-closed.
-/
import GraphQL.Protocol.Http
import GraphQL.Language.Ast
import TransportLeanin
import TransportLeanin.Error
import TransportWsLeanin
import TransportWsLeanin.Error
import LeanIn.Async
import LeanIn.Async.Service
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

/-- The handle's private state: the live session and the core operation handle. -/
private structure SubscriptionState where
  session : TransportWsLeanin.Session
  handle : SubscriptionHandle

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
state cell, awaits the adapter operation, and writes the resulting session and core handle back;
concurrent operations on one handle are not supported, so the consumer drives `next`, `cancel`, and
`close` sequentially. -/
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
  /-- The exchange did not carry a response; the carrier adapter's own cause is retained. -/
  | transportError (error : TransportLeanin.Error)
  /-- The subscribe path established a live subscription; the consumer drives and closes it. -/
  | subscription (handle : Subscription)
  /-- The subscribe path did not establish a subscription; the WebSocket adapter's cause is
  retained unchanged. -/
  | subscriptionError (error : TransportWsLeanin.Error)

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

namespace Subscription

private def ofImpl (impl : SubscriptionImpl) : Subscription := subscriptionSpec.ofImpl impl

private def toImpl (subscription : Subscription) : SubscriptionImpl :=
  subscriptionSpec.toImpl subscription

/-- Lift one plain `IO` action into the adapter's error channel. -/
private def liftIO {α : Type} (act : IO α) : TransportWsLeanin.EA α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

/-- Build one handle over a live session and its core operation handle. Private, so this module is
its only caller. -/
private def make (session : TransportWsLeanin.Session) (handle : SubscriptionHandle) :
    IO Subscription := do
  let state ← IO.mkRef (⟨session, handle⟩ : SubscriptionState)
  pure (ofImpl ⟨state⟩)

/-- **Receive one protocol step** for the live operation. One `Session.receive` call is awaited per
invocation; the decoded message is applied to the core `SubscriptionHandle.next`, and the resulting
core outcome is reported. A close or end from the carrier is reported and closes the handle's
protocol state. The carrier adapter's typed failure is thrown unchanged. -/
def next (subscription : Subscription) : TransportWsLeanin.EA SubscriptionStep := do
  let impl := toImpl subscription
  let snapshot ← liftIO impl.state.get
  let (session, inbound) ← TransportWsLeanin.Session.receive snapshot.session
  match inbound with
  | .message message =>
      let outcome := SubscriptionHandle.next snapshot.handle message
      let handle := SubscriptionOutcome.handle outcome
      liftIO (impl.state.set { snapshot with session := session, handle := handle })
      pure (.message outcome)
  | .closed code reason =>
      let handle := SubscriptionHandle.close snapshot.handle
      liftIO (impl.state.set { snapshot with session := session, handle := handle })
      pure (.closed code reason)
  | .ended =>
      let handle := SubscriptionHandle.close snapshot.handle
      liftIO (impl.state.set { snapshot with session := session, handle := handle })
      pure .ended

/-- **Cancel the subscription locally.** Sends the protocol `complete` through `Session.cancel` for
an active operation; it does not resolve the service entry's stop handle, so a later
`Subscription.close` remains a clean close handshake. The carrier adapter's typed failure is thrown
unchanged. -/
def cancel (subscription : Subscription) : TransportWsLeanin.EA Unit := do
  let impl := toImpl subscription
  let snapshot ← liftIO impl.state.get
  let (session, handle) ← TransportWsLeanin.Session.cancel snapshot.session snapshot.handle
  liftIO (impl.state.set { snapshot with session := session, handle := handle })

/-- **Close the live session.** Sends the caller's close code and reason through `Session.close`,
which returns once the peer's answering close frame completes the handshake. The carrier adapter's
typed failure is thrown unchanged. -/
def close (subscription : Subscription) (code : Option Nat := some 1000) (reason : String := "") :
    TransportWsLeanin.EA Unit := do
  let impl := toImpl subscription
  let snapshot ← liftIO impl.state.get
  let session ← TransportWsLeanin.Session.close snapshot.session code reason
  let handle := SubscriptionHandle.close snapshot.handle
  liftIO (impl.state.set { snapshot with session := session, handle := handle })

end Subscription

/-! ## HTTP exchange handler -/

/-- Assemble the retained body pieces into one contiguous array: allocate the exact final size
once, then copy each piece into its slot. `ByteArray.copySlice` writes into a linear destination,
so each piece is copied once and the accumulated prefix is never recopied. -/
private def assembleBody (chunks : Array ByteArray) (total : Nat) : ByteArray :=
  let destination := ByteArray.mk (Array.replicate total (0 : UInt8))
  let (body, _) :=
    chunks.foldl
      (fun (body, offset) chunk =>
        (ByteArray.copySlice chunk 0 body offset chunk.size, offset + chunk.size))
      (destination, 0)
  body

/-- Pull the response body to completion: retain every `.data` piece in arrival order, keep a
trailer section out of the body, and assemble the contiguous body once at completion. A typed read
failure ends the pull and is retained instead of a partial body. Each pull is one awaited stream
operation wrapped with `Local.onOwner`, so its continuation returns to the entry's carrier. -/
private partial def readBody (owner : LeanIn.Async.Service.Local)
    (push : LeanIn.Task.Item → BaseIO Unit)
    (stream : TransportLeanin.Stream) (chunks : Array ByteArray) (total : Nat)
    (finish : Except TransportLeanin.Error ByteArray → IO Unit) : IO Unit :=
  LeanIn.Async.awaitOp push
      (LeanIn.Async.Service.Local.onOwner owner (TransportLeanin.Stream.read? stream)) fun piece =>
    match piece with
    | .ok (some (.data bytes)) =>
        readBody owner push stream (chunks.push bytes) (total + bytes.size) finish
    | .ok (some (.trailers _)) => readBody owner push stream chunks total finish
    | .ok none => finish (.ok (assembleBody chunks total))
    | .error error => finish (.error error)

/-- The operation a request selects: the unique operation its `operationName` names, or the
document's sole operation when it names none. A fragment definition never selects an operation, and
an ambiguous or unmatched selection is `none`. This is the request mapping's own selection rule,
which the mapping keeps private; using the same rule here keeps the gate and the request the
mapping builds in agreement. -/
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

/-- Carry one operation over HTTP: map it, open one closing-mode exchange on the ordinary carrier,
read the response, and classify it. The exchange and every body pull are awaited through the
entry's `Local` capability, so their continuations return to the carrier that fired the entry. The
completion is the shell's, so the result reaches publication through `Service.new`'s publish
computation and a carrier failure arrives there as the typed `transportError`. -/
private def carryExchange (config : Config) (owner : LeanIn.Async.Service.Local)
    (push : LeanIn.Task.Item → BaseIO Unit) (operation : Operation)
    (stop : LeanIn.Task.Task Unit) (completion : LeanIn.Async.Completion Result) : IO Unit := do
  let controls : TransportLeanin.Controls :=
    { hooks := config.hooks
      clock := config.clock
      stop := stop
      readDeadline := config.readDeadline }
  let transport : TransportLeanin.Config := { config.transport with clientKind := .ordinary }
  let request := GraphQL.Protocol.Http.postRequest config.endpoint operation
  LeanIn.Async.awaitOp push
      (LeanIn.Async.Service.Local.onOwner owner
        (TransportLeanin.openStream transport request controls)) fun opened =>
    match opened with
    | .error error => completion.done (.transportError error)
    | .ok stream =>
        readBody owner push stream #[] 0 fun body =>
          match body with
          | .error error => completion.done (.transportError error)
          | .ok bytes =>
              let response : _root_.Http.Response :=
                { version := stream.response.version
                  status := stream.response.status
                  headers := stream.response.headers
                  body := bytes }
              completion.done (.classified (GraphQL.Protocol.Http.classifyResponse response))

/-! ## Subscribe handler -/

/-- The WebSocket URL for the service endpoint: `http` maps to `ws` and `https` to `wss`, keeping
the endpoint's host, port, path, and query. Another scheme is passed through for the adapter's own
typed refusal. -/
private def websocketUrl (endpoint : _root_.Http.Url) : String :=
  let scheme :=
    match endpoint.scheme.toLower with
    | "http" => "ws"
    | "https" => "wss"
    | other => other
  _root_.Http.Url.render { endpoint with scheme := scheme }

/-- The session configuration: the WebSocket message bounds from `config.websocket`, carrying the
package's ordinary carrier configuration from `config.transport`. -/
private def sessionConfig (config : Config) : TransportWsLeanin.Config :=
  { config.websocket with transport := { config.transport with clientKind := .ordinary } }

/-- Run one subscription request's transport work: connect a session on the package's ordinary
carrier, initiate the protocol connection, receive the peer's acknowledgement, subscribe the
operation under its id, and publish the opaque handle. Every transport step is one await through
`LeanIn.Async.awaitOp` with `Local.onOwner`. A typed adapter failure is published as
`Result.subscriptionError` unchanged. -/
private def runSubscribe (config : Config) (owner : LeanIn.Async.Service.Local)
    (push : LeanIn.Task.Item → BaseIO Unit) (stop : LeanIn.Task.Task Unit)
    (request : SubscribeRequest) (completion : LeanIn.Async.Completion Result) : IO Unit := do
  let controls : TransportLeanin.Controls :=
    { hooks := config.hooks
      clock := config.clock
      stop := stop
      readDeadline := config.readDeadline }
  let payload : SubscribePayload :=
    { query := GraphQL.Language.printDocument request.operation.document
      operationName := request.operation.operationName
      variables := request.operation.variables
      extensions := request.operation.extensions }
  let transport := sessionConfig config
  let url := websocketUrl config.endpoint
  LeanIn.Async.awaitOp push
      (LeanIn.Async.Service.Local.onOwner owner
        (TransportWsLeanin.Session.connect transport url controls)) fun connected =>
    match connected with
    | .error error => completion.done (.subscriptionError error)
    | .ok session =>
        LeanIn.Async.awaitOp push
            (LeanIn.Async.Service.Local.onOwner owner
              (TransportWsLeanin.Session.initiate session)) fun initiated =>
          match initiated with
          | .error error => completion.done (.subscriptionError error)
          | .ok initiatedSession =>
              LeanIn.Async.awaitOp push
                  (LeanIn.Async.Service.Local.onOwner owner
                    (TransportWsLeanin.Session.receive initiatedSession)) fun acked =>
                match acked with
                | .error error => completion.done (.subscriptionError error)
                | .ok (readySession, _inbound) =>
                    LeanIn.Async.awaitOp push
                        (LeanIn.Async.Service.Local.onOwner owner
                          (TransportWsLeanin.Session.subscribe readySession request.id payload)) fun
                        subscribed =>
                      match subscribed with
                      | .error error => completion.done (.subscriptionError error)
                      | .ok (liveSession, handle) => do
                          let subscription ← Subscription.make liveSession handle
                          completion.done (.subscription subscription)

/-! ## The request handler seam -/

/-- **The service request handler** for both paths: an HTTP exchange operation runs one exchange and
classifies the response; a selected HTTP subscription keeps its typed refusal; a subscribe request
connects a session and publishes its opaque handle. `Service.new` composes this one handler, so one
dispatcher, stop-handle wiring, drain count, and cancellation lifecycle cover both unit kinds. -/
def requestHandler (config : Config) :
    LeanIn.Async.Service.LocalHandler Request Result :=
  LeanIn.Async.Service.Handler.machineLocal fun owner push accepted completion =>
    match accepted.payload.payload with
    | .exchange operation =>
        let stop := accepted.payload.stop
        match selectedOperation operation with
        | some selected =>
            match selected.operationType with
            | .subscription => completion.done .unsupportedSubscription
            | _ => carryExchange config owner push operation stop completion
        | none => carryExchange config owner push operation stop completion
    | .subscribe request =>
        runSubscribe config owner push accepted.payload.stop request completion

end ClientServiceLeanin
