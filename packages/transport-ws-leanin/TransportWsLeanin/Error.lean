/-
  Why one adapter operation did not complete.

  Each effectful boundary keeps its typed cause: the connect, send, receive, and close failures
  keep the WebSocket client's own error, so a caller can still distinguish a handshake or protocol
  refusal, a bound refusal, a stop, and an expired read. The two protocol refusals keep the
  core's types, so a consumer can tell a bad JSON message from a message the connection state
  machine will not accept. A binary frame is its own class because `graphql-transport-ws`
  carries only text messages.

  The operations are `LeanIn.Task.EAsync` computations over this error type, so a failure is
  thrown in that channel rather than wrapped in a second `Except`.
-/
import GraphQL.Protocol.Ws
import LeanIn.Task.Error
import WebSocketLeanin

namespace TransportWsLeanin

/-- Why one adapter operation did not complete. -/
inductive Error where
  /-- The connection could not be established; the transport keeps its own typed cause, so a
  missing or mismatched subprotocol echo is still a protocol refusal. -/
  | connect (cause : WebSocketLeanin.Error)
  /-- A protocol message could not be written to the carrier. -/
  | send (cause : WebSocketLeanin.Error)
  /-- A carrier read failed. A protocol-level receive refusal is `.refused` or `.decode`; this is
  the transport's own failure, including a stopped or deadline-expired read. -/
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
def Error.toString : Error → String
  | .connect cause => "connect: " ++ cause.toString
  | .send cause => "send: " ++ cause.toString
  | .receive cause => "receive: " ++ cause.toString
  | .close cause => "close: " ++ cause.toString
  | .decode error => s!"decode: {repr error}"
  | .refused reason => s!"refused: {repr reason}"
  | .binary => "the peer sent a binary frame, but graphql-transport-ws carries text messages"

instance : ToString Error := ⟨Error.toString⟩

/-- A computation whose failure is one `Error`, on the carrier's own runtime. -/
abbrev EA := LeanIn.Task.EAsync Error

end TransportWsLeanin
