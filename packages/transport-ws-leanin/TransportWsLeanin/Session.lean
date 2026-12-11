/-
  One `graphql-transport-ws` session over the `websocket-leanin` client.

  A session is an opaque value holding the carrier client and the pure protocol connection
  state. The carrier client is private to this module: every read and write that reaches it goes
  through an operation here, so the subprotocol is fixed at connect and the core transition is
  applied before a message is written and after one is read. `Session.connection` is the only
  observation of the state a caller gets; it is read-only, and the state advances only through
  the operations, each of which returns the session the caller continues from.

  There is no loop here. The caller drives each operation on its own carrier loop, and decides
  when to receive the next message; one receive reads one message from the carrier, decodes text
  through the protocol codec, applies the pure transition, and returns what the carrier
  delivered.
-/
import GraphQL.Protocol.Ws
import TransportLeanin
import TransportWsLeanin.Config
import TransportWsLeanin.Error
import WebSocketLeanin

namespace TransportWsLeanin

open GraphQL.Protocol.Ws

/-- What one receive observed. -/
inductive Inbound where
  /-- One application message, decoded through the protocol codec. -/
  | message (message : Message)
  /-- The peer sent a Close frame carrying `code` and `reason`. The carrier client answers that
  frame with one empty Close frame and releases the connection, and the session returned with this
  result is in the `.closed` phase. -/
  | closed (code : Option Nat) (reason : String)
  /-- The client reported no message because the carrier ended or the client was already closed. -/
  | ended
deriving Repr, BEq

/-- The session's private implementation: the carrier client and the protocol state. -/
private structure Impl where
  client : WebSocketLeanin.Client
  connection : Connection

/-- The private specification of the session type and the conversions between it and its
implementation. The public `Session` is the specification's type, so a caller sees no
constructor, projection, or eliminator over the implementation. -/
private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

/-- A live `graphql-transport-ws` session over one carrier connection.

  The value is opaque: it carries the WebSocket client, and a caller can neither build one nor
  reach the client behind it. Its protocol connection state is read through
  `Session.connection`; every effect it can perform is one of the operations below, and each
  returns the session the caller continues from. -/
def Session : Type := spec.ty

namespace Session

/-- Run one WebSocket client operation, mapping its typed failure into this adapter's channel. -/
private def liftClient {α : Type} (wrap : WebSocketLeanin.Error → Error)
    (action : WebSocketLeanin.EA α) : EA α :=
  ⟨fun k context =>
    action.step (fun result context' =>
      k (match result with
        | .ok value => .ok value
        | .error cause => .error (wrap cause)) context') context⟩

private def ofImpl (impl : Impl) : Session := spec.ofImpl impl

private def impl (session : Session) : Impl := spec.toImpl session

private def withConnection (session : Session) (connection : Connection) : Session :=
  ofImpl { impl session with connection }

/-- The pure protocol connection state, for inspection only. It is `Connection.start .client` at
connect, advances through the operations, and is the caller's evidence of the handshake phase. -/
def connection (session : Session) : Connection :=
  (impl session).connection

/-- A session for a freshly connected carrier. Nothing has been exchanged yet. -/
private def start (client : WebSocketLeanin.Client) : Session :=
  ofImpl ⟨client, Connection.start .client⟩

/-- Connect to `url` with the `graphql-transport-ws` subprotocol and return a session that has
exchanged nothing yet.

  The caller's controls are the carrier's: they bound the connect and every read the session
  later makes, and their stop token ends a parked read. A connect failure keeps the client's
  typed cause, so a missing or mismatched subprotocol echo remains a protocol refusal. -/
def connect (config : Config) (url : String) (controls : TransportLeanin.Controls) : EA Session := do
  let client ← liftClient Error.connect
    (WebSocketLeanin.connect (config.websocket) url controls)
  pure (start client)

/-- Render and send one protocol message. The pure transition is applied before the bytes reach
the carrier, and a message the connection state machine refuses is not written. -/
def send (session : Session) (message : Message) : EA Session :=
  match Connection.send session.connection message with
  | .refused _ reason => throw (.refused reason)
  -- A client send never carries a protocol reply: the core produces its effects only when a
  -- peer message is applied, and `receive` writes them.
  | .accepted connection _effects => do
    let _ ← liftClient Error.send
      (WebSocketLeanin.sendText (impl session).client (Message.render message))
    pure (withConnection session connection)

/-- Send `connection_init` and move the connection into the acknowledging phase. The optional
payload is rendered as the message's `payload` member; `none` sends no payload member. -/
def initiate (session : Session) (payload : Option Lean.Json := none) : EA Session :=
  send session (.connectionInit payload)

/-- Send the request for operation `id`. -/
def subscribe (session : Session) (id : String) (payload : SubscribePayload) :
    EA (Session × SubscriptionHandle) := do
  let session ← send session (.subscribe id payload)
  pure (session, SubscriptionHandle.start id)

/-- Send a sequence of protocol replies, stopping at the first failure. The core produces at most
one reply for the messages this protocol exchanges. -/
private def writeAll (session : Session) : List Message → EA Unit
  | [] => pure ()
  | message :: rest => do
    let _ ← liftClient Error.send
      (WebSocketLeanin.sendText (impl session).client (Message.render message))
    writeAll session rest

/-- Receive one carrier message and advance the connection.

  A text message is decoded through the protocol codec and applied to the connection state; the
  core transition's replies are written before the call returns. A message the connection
  refuses is an error and no reply is written.

  The call waits until the carrier delivers something, bounded by the controls `connect` was
  given. Text that is not a protocol message and a binary frame are reported without releasing
  the carrier. A peer's Close frame is returned as `Inbound.closed` with the peer's code and
  reason and a session in the `.closed` phase. When the client reports no message because the
  carrier ended or was already closed, the result is `Inbound.ended` with a returned session whose
  connection phase is `.closed`; on clean EOF with no partial frame/fragment, the client releases
  the carrier before returning no message. -/
def receive (session : Session) : EA (Session × Inbound) := do
  match ← liftClient Error.receive (WebSocketLeanin.receive? (impl session).client) with
  | none =>
    let session := withConnection session (Connection.close session.connection)
    pure (session, .ended)
  | some (.binary _) => throw .binary
  | some (.close code reason) =>
    let session := withConnection session (Connection.close session.connection)
    pure (session, .closed code reason)
  | some (.text text) =>
    match Message.parse text with
    | .error error => throw (.decode error)
    | .ok message =>
      match Connection.receive session.connection message with
      | .refused _ reason => throw (.refused reason)
      | .accepted connection effects => do
        let session := withConnection session connection
        writeAll session effects.toList
        pure (session, .message message)

/-- Apply the core's completion for the operation `handle` names. -/
def cancel (session : Session) (handle : SubscriptionHandle) :
    EA (Session × SubscriptionHandle) :=
  match handle.state with
  | .active => do
    let session ← send session (.complete handle.id)
    pure (session, handle.close)
  | .completed => pure (session, handle)
  | .closed => pure (session, handle)

/-- Close the session: send the caller's close code and reason, wait for the peer's answering
close frame under the controls `connect` was given, and release the carrier. The operation returns
only once that handshake completes, so the returned session's connection is in the `.closed`
phase; a close failure keeps its typed cause. An omitted code is 1000, and an omitted reason is
empty. -/
def close (session : Session) (code : Option Nat := some 1000) (reason : String := "") :
    EA Session := do
  -- The pure close transition is applied only once the carrier's close handshake has completed,
  -- so a failed handshake leaves the session's phase unchanged.
  let _ ← liftClient Error.close (WebSocketLeanin.close (impl session).client code reason)
  pure (withConnection session (Connection.close session.connection))

end Session

end TransportWsLeanin
