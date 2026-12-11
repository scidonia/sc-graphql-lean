/-
  Why one adapter operation did not complete.

  Each effectful boundary keeps its typed cause: the connect failure keeps its phase, and a send,
  receive, or close failure keeps the WebSocket client's own error. The two protocol refusals keep
  the core's types, so a consumer can tell a bad JSON message from a message the connection state
  machine will not accept. A binary frame is its own class because `graphql-transport-ws` carries
  only text messages.
-/
import GraphQL.Protocol.Ws
import WebSocketStd

namespace TransportWsStd

/-- Why one adapter operation did not complete. -/
inductive Error where
  /-- The connection could not be established; `failure` names the phase and keeps the cause. -/
  | connect (failure : WebSocketStd.ConnectFailure)
  /-- A protocol message could not be written to the carrier. -/
  | send (cause : WebSocketStd.Error)
  /-- A carrier read failed. A protocol-level receive refusal is `.refused`; this is the
  transport's own failure. -/
  | receive (cause : WebSocketStd.Error)
  /-- The WebSocket close handshake failed. -/
  | close (cause : WebSocketStd.Error)
  /-- The peer sent text that is not a `graphql-transport-ws` message. -/
  | decode (error : GraphQL.Protocol.Ws.DecodeError)
  /-- The message was well formed, but the pure connection state machine refused it. -/
  | refused (reason : GraphQL.Protocol.Ws.Refusal)
  /-- The peer sent a binary frame. The protocol carries its messages as text only. -/
  | binary
deriving Repr, BEq

/-- The failure as one line, keeping the underlying typed cause visible. -/
def Error.toString : Error → String
  | .connect failure => "connect: " ++ failure.toString
  | .send cause => "send: " ++ cause.toString
  | .receive cause => "receive: " ++ cause.toString
  | .close cause => "close: " ++ cause.toString
  | .decode error => s!"decode: {repr error}"
  | .refused reason => s!"refused: {repr reason}"
  | .binary => "the peer sent a binary frame, but graphql-transport-ws carries text messages"

instance : ToString Error := ⟨Error.toString⟩

end TransportWsStd
