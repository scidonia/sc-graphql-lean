/-
  What one service's requests are told about the endpoint, the carriers, and the runtime seams.

  The endpoint is the caller's: this configuration neither chooses it nor rewrites it, and the pure
  `GraphQL.Protocol.Http.postRequest` mapping writes it into the HTTP request unchanged. A
  subscription's WebSocket URL is derived from it: the scheme `http` maps to `ws` and `https` to
  `wss`, keeping the endpoint's host, port, path, and query; another scheme is passed through for
  the adapter's typed refusal. The transport configuration is the `transport-leanin` one, so the
  carrier limits, the read geometry, and the TLS trust inputs keep their adapter meaning; the
  WebSocket message bounds are the `transport-ws-leanin` ones.

  The package's carrier decision is `clientKind := .ordinary`: a handler body runs from an awaited
  service-entry step that carries no owner-affine carrier, so the exchange's and the session's TCP
  client must not be bound to an owner lane. The package forces that kind on both carriers and
  deliberately overrides a caller-set `.pinned`, because the handler body is the package's carrier
  seam and cannot run a pinned exchange or session. The ordinary client performs the same operations
  with the same typed outcomes, and `Local.onOwner` returns the handler's continuation to the
  entry's carrier.

  `hooks` and `clock` are the runtime seams every carrier read is attributed to and measured on;
  `Clock.live hooks` is the production pairing, and a harness clock may be supplied instead so a
  check reads no wall time.
-/
import Std.Time
import Http.Value
import LeanIn.Runtime.Leaf
import LeanIn.Runtime.Clock
import TransportLeanin.Config
import TransportWsLeanin.Config

namespace ClientServiceLeanin

/-- The endpoint, carriers, and runtime seams of one service. -/
structure Config where
  /-- The GraphQL endpoint every HTTP operation is posted to, unchanged; a subscription session
  derives its WebSocket URL from it (`http` to `ws`, `https` to `wss`, the rest of the URL kept). -/
  endpoint : Http.Url
  /-- The carrier limits, read geometry, TLS inputs, and client kind of every exchange and session.
  This package opens both on `clientKind := .ordinary`, forcing it over a caller-set kind; the
  default records that decision. -/
  transport : TransportLeanin.Config := { clientKind := .ordinary }
  /-- The WebSocket session bounds. Its carrier fields are taken from `transport` with
  `clientKind := .ordinary`, so `transport` stays the single carrier source and the two cannot
  disagree. -/
  websocket : TransportWsLeanin.Config := {}
  /-- The runtime leaf registry every carrier read is attributed to. -/
  hooks : LeanIn.Runtime.Hooks
  /-- The clock every read bound and deadline is measured on. -/
  clock : LeanIn.Runtime.Clock
  /-- The relative bound on each response or session read, or `none` for an unbounded wait. -/
  readDeadline : Option Std.Time.Millisecond.Offset := none

namespace Config

/-- The production configuration for `endpoint`: a fresh leaf registry and the live clock over it,
with the carrier defaults and the package's ordinary-carrier decision. -/
def live (endpoint : Http.Url) (transport : TransportLeanin.Config := { clientKind := .ordinary })
    (readDeadline : Option Std.Time.Millisecond.Offset := none) : IO Config := do
  let hooks ← LeanIn.Runtime.Hooks.new
  return { endpoint := endpoint
           transport := { transport with clientKind := .ordinary }
           websocket := { transport := { transport with clientKind := .ordinary } }
           hooks := hooks
           clock := LeanIn.Runtime.Clock.live hooks
           readDeadline := readDeadline }

end Config

end ClientServiceLeanin
