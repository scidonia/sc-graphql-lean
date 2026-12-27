/-
  What one `graphql-transport-ws` connection is told about its carrier and its bounds.

  The carrier configuration holds the `websocket-leanin` transport, message byte, and message
  fragment fields and leaves the client's remaining close and outbound settings at their
  defaults; the subprotocol choice is not exposed. This adapter always offers
  `graphql-transport-ws` and the peer must echo it exactly, so a session cannot be opened under
  another subprotocol. The message byte and fragment bounds are the client's, unchanged.

  There is no relative read deadline or close-handshake budget in this record. The read bounds
  are the `TransportLeanin.Controls` a caller passes to `connect`: the stop token and read
  deadline are captured for every read the session makes, so a read is bounded and a parked
  receive is stopped by the caller's own controls rather than by a value baked into the
  configuration; the WebSocket client's close-handshake budget is not exposed and keeps its
  default unbounded wait.
-/
import TransportLeanin
import WebSocketLeanin

namespace TransportWsLeanin

/-- The subprotocol this adapter offers on every connection. The transport's upgrade validation
requires the peer to echo this exact value. -/
def subprotocol : String := "graphql-transport-ws"

/-- The bounds and carrier configuration of one connection. -/
structure Config where
  /-- The HTTP carrier's engine limits, TLS trust anchor, ALPN offer, connect timeout, and TLS
  read geometry. -/
  transport : TransportLeanin.Config := {}
  /-- The largest reassembled data message this connection accepts. -/
  maxMessageBytes : Nat := 1048576
  /-- The most data fragments one fragmented message may carry. -/
  maxMessageFragments : Nat := 65536

namespace Config

/-- The WebSocket client configuration for this connection: the adapter's bounds and carrier,
with the `graphql-transport-ws` subprotocol forced on. -/
def websocket (config : Config) : WebSocketLeanin.Config :=
  { transport := config.transport
    maxMessageBytes := config.maxMessageBytes
    maxMessageFragments := config.maxMessageFragments
    subprotocol := some subprotocol }

end Config

end TransportWsLeanin
