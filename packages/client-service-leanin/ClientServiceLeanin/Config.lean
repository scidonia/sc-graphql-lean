/-
  What one service exchange is told about its endpoint, its carrier, and its runtime seams.

  The endpoint is the caller's: this configuration neither chooses it nor rewrites it, and the pure
  `GraphQL.Protocol.Http.postRequest` mapping writes it into the request unchanged. The transport
  configuration is the `transport-leanin` one, so the carrier limits, the read geometry, and the
  TLS trust inputs keep their adapter meaning.

  The package's carrier decision is `clientKind := .ordinary`: a handler body runs from an
  awaited service-entry step that carries no owner-affine carrier, so the exchange's TCP client
  must not be bound to an owner lane. The ordinary client performs the same exchange with the
  same typed outcomes, and `Local.onOwner` returns the handler's continuation to the entry's
  carrier.

  `hooks` and `clock` are the runtime seams every carrier read is attributed to and measured on;
  `Clock.live hooks` is the production pairing, and a harness clock may be supplied instead so a
  check reads no wall time.
-/
import Std.Time
import Http.Value
import LeanIn.Runtime.Leaf
import LeanIn.Runtime.Clock
import TransportLeanin.Config

namespace ClientServiceLeanin

/-- The endpoint, carrier, and runtime seams of one service. -/
structure Config where
  /-- The GraphQL endpoint every operation is posted to, unchanged. -/
  endpoint : Http.Url
  /-- The carrier limits, read geometry, TLS inputs, and client kind of every exchange. This
  package opens its exchanges with `clientKind := .ordinary`; the default records that decision. -/
  transport : TransportLeanin.Config := { clientKind := .ordinary }
  /-- The runtime leaf registry every carrier read is attributed to. -/
  hooks : LeanIn.Runtime.Hooks
  /-- The clock every read bound and deadline is measured on. -/
  clock : LeanIn.Runtime.Clock
  /-- The relative bound on each response read, or `none` for an unbounded wait. -/
  readDeadline : Option Std.Time.Millisecond.Offset := none

namespace Config

/-- The production configuration for `endpoint`: a fresh leaf registry and the live clock over it,
with the carrier defaults and the package's ordinary-carrier decision. -/
def live (endpoint : Http.Url) (transport : TransportLeanin.Config := { clientKind := .ordinary })
    (readDeadline : Option Std.Time.Millisecond.Offset := none) : IO Config := do
  let hooks ← LeanIn.Runtime.Hooks.new
  return { endpoint := endpoint
           transport := { transport with clientKind := .ordinary }
           hooks := hooks
           clock := LeanIn.Runtime.Clock.live hooks
           readDeadline := readDeadline }

end Config

end ClientServiceLeanin
