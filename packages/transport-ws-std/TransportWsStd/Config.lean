/-
  What one `graphql-transport-ws` connection is told about its carrier and its bounds.

  The carrier configuration is the `websocket-std` one minus the subprotocol choice: this adapter
  always offers `graphql-transport-ws` and the peer must echo it exactly, so a session cannot be
  opened under another subprotocol. The message bounds, the per-read deadline, and the close
  handshake budget are the client's, unchanged.
-/
import Std.Time
import TransportStd
import WebSocketStd

namespace TransportWsStd

/-- The subprotocol this adapter offers on every connection. The transport's upgrade validation
requires the peer to echo this exact value. -/
def subprotocol : String := "graphql-transport-ws"

/-- The bounds and carrier controls of one connection. The transport fields keep their
`transport-std` meaning: the exchange deadline bounds the connect and the upgrade, the optional
cancellation handle stops a parked read, and `readDeadline` bounds each read after the upgrade.
-/
structure Config where
  /-- The HTTP carrier's bounds, deadline, cancellation handle, and TLS trust. -/
  transport : TransportStd.Config := {}
  /-- The largest reassembled data message this connection accepts. -/
  maxMessageBytes : Nat := 1048576
  /-- The most data fragments one fragmented message may carry. -/
  maxMessageFragments : Nat := 65536
  /-- The relative bound on one read after the upgrade, or none for an unbounded wait. This is the
  only bound a parked receive has: the transport offers no per-call stop token, and a GraphQL
  `complete` cannot interrupt a receive that is already in flight. -/
  readDeadline : Option Std.Time.Millisecond.Offset := none
  /-- The total budget for the WebSocket close handshake, measured once when a close starts. -/
  closeTimeout : Option Std.Time.Millisecond.Offset := some 5000

namespace Config

/-- The WebSocket client configuration for this connection: the adapter's bounds and carrier, with
the `graphql-transport-ws` subprotocol forced on. -/
def websocket (config : Config) : WebSocketStd.Config :=
  { transport := config.transport
    maxMessageBytes := config.maxMessageBytes
    maxMessageFragments := config.maxMessageFragments
    subprotocol := some subprotocol
    readDeadline := config.readDeadline
    closeTimeout := config.closeTimeout }

end Config

end TransportWsStd
