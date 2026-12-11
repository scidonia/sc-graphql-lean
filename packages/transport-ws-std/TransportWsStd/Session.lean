/-
  One `graphql-transport-ws` session over the `websocket-std` client.

  A session is the transport client plus the pure protocol connection state. The transport client
  is private: every read and write that reaches the carrier goes through this module, so the
  subprotocol is fixed at connect and the core transition is applied before a message is written
  and after one is read. The connection state is public for inspection and is advanced only by
  the operations here, each of which returns the session the caller continues from.

  There is no loop here. The caller decides when to receive the next message; one call reads one
  text message, decodes it, applies the pure transition, sends the replies the protocol requires,
  and returns. A peer's protocol `ping` is answered with its matching `pong` before the receive
  returns. A close frame and a clean end of the carrier are reported as their own observations and
  leave the connection state closed.
-/
import GraphQL.Protocol.Ws
import TransportWsStd.Config
import TransportWsStd.Error
import WebSocketStd

namespace TransportWsStd

open GraphQL.Protocol.Ws

/-- What one receive observed. -/
inductive Inbound where
  /-- One application message, decoded through the protocol codec. -/
  | message (message : Message)
  /-- The peer closed the WebSocket connection, with the close frame's code and reason when it
  sent them. The transport has echoed the close and released the carrier. -/
  | closed (code : Option Nat) (reason : String)
  /-- The carrier ended without a close frame. -/
  | ended
deriving Repr, BEq

/-- One connection: the private transport client and the public protocol state it advances. -/
structure Session where
  private mk ::
  /-- The carrier client. Reachable only through this module's operations. -/
  private client : WebSocketStd.Client
  /-- The pure protocol connection state. It is `Connection.start .client` at connect and is
  replaced by the state each operation returns. -/
  connection : Connection

namespace Session

/-- A session for a freshly connected carrier. Nothing has been exchanged yet. -/
private def start (client : WebSocketStd.Client) : Session :=
  { client := client, connection := Connection.start .client }

/-- Connect to `url` with the `graphql-transport-ws` subprotocol and return a session that has
exchanged nothing yet. The connect failure keeps its phase and its typed cause. -/
def connect (config : Config) (url : String) : IO (Except Error Session) := do
  match ← WebSocketStd.connect (config.websocket) url with
  | .error failure => pure (.error (.connect failure))
  | .ok client => pure (.ok (start client))

/-- Render and send one protocol message. -/
private def write (session : Session) (message : Message) : IO (Except Error Unit) := do
  match ← WebSocketStd.sendText session.client (Message.render message) with
  | .error cause => pure (.error (.send cause))
  | .ok () => pure (.ok ())

/-- Send a sequence of protocol replies, stopping at the first failure. The core produces at most
one reply for the messages this protocol exchanges. -/
private def writeAll (session : Session) : List Message → IO (Except Error Unit)
  | [] => pure (.ok ())
  | message :: rest => do
    match ← write session message with
    | .error error => pure (.error error)
    | .ok () => writeAll session rest

/-- Apply the pure transition for a message this side sends and write the rendered message. A
`complete` for an operation that has already finished is refused, not written, and leaves the
session unchanged. -/
def send (session : Session) (message : Message) : IO (Except Error Session) :=
  match Connection.send session.connection message with
  | .refused _ reason => pure (.error (.refused reason))
  -- A client send never carries a protocol reply: the only effects the core produces on
  -- receipt are the pong answering a ping, and those are written by `receive`.
  | .accepted connection _effects => do
    match ← write session message with
    | .error error => pure (.error error)
    | .ok () => pure (.ok { session with connection := connection })

/-- Send `connection_init` and move the connection into the acknowledging phase. The optional
payload is rendered as the message's `payload` member; `none` sends no payload member. -/
def initiate (session : Session) (payload : Option Lean.Json := none) :
    IO (Except Error Session) :=
  send session (.connectionInit payload)

/-- Send `subscribe` for operation `id` and return the active handle that carries it. The id may
be reused once the operation it named has finished. -/
def subscribe (session : Session) (id : String) (payload : SubscribePayload) :
    IO (Except Error (Session × SubscriptionHandle)) :=
  match Connection.send session.connection (.subscribe id payload) with
  | .refused _ reason => pure (.error (.refused reason))
  | .accepted connection _effects => do
    match ← write session (.subscribe id payload) with
    | .error error => pure (.error error)
    | .ok () =>
      pure (.ok ({ session with connection := connection }, SubscriptionHandle.start id))

/-- Receive one carrier message and advance the connection.

A text message is decoded through the protocol codec and applied to the connection state; the
core transition's replies are written before the call returns, so a protocol `ping` has already
been answered when its message is reported. A message the connection refuses is an error and no
reply is written. The peer's close frame and a clean carrier end are reported as their own
observations and leave a closed connection.

The call waits until the carrier delivers something, bounded only by the configured read
deadline and cancellation handle. It cannot be interrupted by `cancel` or `close`, which the
caller drives between receives. Text that is not a protocol message, a binary frame, and a
message the connection refuses are reported without releasing the carrier; the caller decides
whether to close. -/
def receive (session : Session) : IO (Except Error (Session × Inbound)) := do
  match ← WebSocketStd.receive? session.client with
  | .error cause => pure (.error (.receive cause))
  | .ok none =>
    pure (.ok ({ session with connection := Connection.close session.connection }, .ended))
  | .ok (some (.binary _)) => pure (.error .binary)
  | .ok (some (.close code reason)) =>
    let connection := Connection.close session.connection
    pure (.ok ({ session with connection := connection }, .closed code reason))
  | .ok (some (.text text)) =>
    match Message.parse text with
    | .error error => pure (.error (.decode error))
    | .ok message =>
      match Connection.receive session.connection message with
      | .refused _ reason => pure (.error (.refused reason))
      | .accepted connection effects =>
        let session := { session with connection := connection }
        match ← writeAll session effects.toList with
        | .error error => pure (.error error)
        | .ok () => pure (.ok (session, .message message))

/-- Complete one operation by sending the protocol's `complete` for its id, leaving the
connection open for other operations, and return the handle closed through the core's
`SubscriptionHandle.close` semantics.

An active handle is sent once and ends closed. A handle that already completed through the
peer's `complete` or `error` keeps that completion and sends nothing, and a handle the local side
already closed sends nothing, so cancellation is idempotent. This is not a connection close: the
transport stays open, and no receive is interrupted. -/
def cancel (session : Session) (handle : SubscriptionHandle) :
    IO (Except Error (Session × SubscriptionHandle)) :=
  match handle.state with
  | .active => do
    match ← send session (.complete handle.id) with
    | .error error => pure (.error error)
    | .ok session => pure (.ok (session, handle.close))
  | .completed => pure (.ok (session, handle))
  | .closed => pure (.ok (session, handle))

/-- Close the WebSocket connection with the transport's close handshake, using the configured
close budget. This ends the connection and is distinct from completing one operation. It is only
driven while no receive or send is in flight: the std client refuses a close that overlaps one
with its typed `busy` failure, which is reported unchanged as `.close`.

On success the returned session carries the connection closed through `Connection.close`; on a
close failure the session is not returned and the typed cause is reported. -/
def close (session : Session) (code : Option Nat := some 1000) (reason : String := "") :
    IO (Except Error Session) := do
  match ← WebSocketStd.close session.client code reason with
  | .error cause => pure (.error (.close cause))
  | .ok () =>
    pure (.ok { session with connection := Connection.close session.connection })

end Session

end TransportWsStd
