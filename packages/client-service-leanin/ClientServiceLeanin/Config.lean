/-
  What one service's requests are told about the endpoint, the carriers, and the runtime seams.

  The endpoint is the caller's: this configuration neither chooses it nor rewrites it, and the pure
  `GraphQL.Protocol.Http.postRequest` mapping writes it into the HTTP request unchanged. A
  subscription's WebSocket URL is derived from it: the scheme `http` maps to `ws` and `https` to
  `wss`, keeping the endpoint's host, port, path, and query; another scheme is passed through for
  the carrier's typed refusal.

  The carrier is sc-http-lean v0.33.0's client facade: one HTTP destination is built from the
  endpoint as an `Http.Client.DestinationConfig` with the caller's protocol preference, the
  transport limits/TLS/read geometry/resolver inputs, and the response-body bound, and each
  exchange runs over one `TransportLeanin.Client.Standalone`. The subscription session composes
  the same `transport` into `WebSocketLeanin.Config.transport` at session open so the two cannot
  disagree, and runs the local `GraphQL.Protocol.Ws` connection over `WebSocketLeanin`.
  `protocol` defaults to explicit `.http1` because the package's exchange contract is HTTP/1.1
  and cleartext `.negotiate` would select h2c prior knowledge against an HTTP/1.1 peer; a caller
  may override it.

  `hooks` and `clock` are the runtime seams every carrier read is attributed to and measured on;
  `Clock.live hooks` is the production pairing, and a harness clock may be supplied instead so a
  check reads no wall time. `readDeadline` bounds each carrier read and `maxBodyBytes` bounds one
  whole HTTP response body. No Executor is stored in the configuration: `Service.new` receives the
  caller's executor, which is the owner-lane seam the package spawns entry and handle carrier work
  through.
-/
import Std.Time
import Http.Protocol
import Http.Value
import Http.Wire
import LeanIn.Runtime.Leaf
import LeanIn.Runtime.Clock
import TransportLeanin.Config
import WebSocketLeanin.Config

namespace ClientServiceLeanin

/-- The endpoint, carriers, response bound, and runtime seams of one service. -/
structure Config where
  /-- The GraphQL endpoint every HTTP operation is posted to, unchanged; a subscription session
  derives its WebSocket URL from it (`http` to `ws`, `https` to `wss`, the rest of the URL kept). -/
  endpoint : Http.Url
  /-- The destination protocol preference. The default is explicit `.http1` to match the package's
  HTTP/1.1 exchange contract and the loopback HTTP/1.1 peer; a caller may override it. -/
  protocol : Http.Protocol.Preference := .http1
  /-- The carrier limits, read geometry, TLS inputs, resolver, and client kind used for both the
  `Http.Client` destination/standalone mapping and the WebSocket client's carrier; the single
  carrier source for both paths. -/
  transport : TransportLeanin.Config := {}
  /-- The WebSocket message and fragment bounds, subprotocol, and carrier configuration. The default
  offers the `graphql-transport-ws` subprotocol the protocol requires; a caller may override it. At
  session open the carrier is composed from `transport` (`{ config.websocket with transport :=
  config.transport }`), so `transport` stays the single carrier source and the two cannot disagree. -/
  websocket : WebSocketLeanin.Config := { subprotocol := some "graphql-transport-ws" }
  /-- The runtime leaf registry every carrier read is attributed to. -/
  hooks : LeanIn.Runtime.Hooks
  /-- The clock every read bound and deadline is measured on. -/
  clock : LeanIn.Runtime.Clock
  /-- The relative bound on each response or session read, or `none` for an unbounded wait. -/
  readDeadline : Option Std.Time.Millisecond.Offset := none
  /-- The whole-response body bound in octets, forwarded to `DestinationConfig.maxBodyBytes`. -/
  maxBodyBytes : Nat := Http.Wire.defaultMaxBodyBytes

namespace Config

/-- The production configuration for `endpoint`: a fresh leaf registry and the live clock over it,
with the carrier defaults, the `.http1` protocol default, and the default body bound. -/
def live (endpoint : Http.Url) (transport : TransportLeanin.Config := {})
    (readDeadline : Option Std.Time.Millisecond.Offset := none) : IO Config := do
  let hooks ← LeanIn.Runtime.Hooks.new
  return { endpoint := endpoint
           transport := transport
           websocket := { subprotocol := some "graphql-transport-ws" }
           hooks := hooks
           clock := LeanIn.Runtime.Clock.live hooks
           readDeadline := readDeadline }

end Config

end ClientServiceLeanin
