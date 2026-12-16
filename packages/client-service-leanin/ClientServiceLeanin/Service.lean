/-
# One request per service entry

The service accepts a `Request` — an HTTP exchange operation or a subscribe request — runs one
handler for it, and publishes the `Result` that handler produced. The shell is
`LeanIn.Async.Service`: `accept` mints the accepted request and its stop handle and starts the
dispatcher, `Entry.cancel` retires an entry that is still running, and `drain` stops acceptance and
waits for every accepted handler and its publication. This package adds no dispatcher, queue, or
loop of its own.

The shell is LeanIn's local service route: the service is a `LocalService`, and every entry's
handler runs with the `Local` capability minted from the carrier that fires it. The handler is
`requestHandler` in `Result.lean`; it composes both paths:

* The HTTP exchange path maps the operation with `GraphQL.Protocol.Http.postRequest` — the
  endpoint, the POST method, the JSON content type, the `Accept` preference, and the JSON body all
  come from that pure mapping — runs one closing-mode exchange with `TransportLeanin.openStream` on
  the package's ordinary carrier (`clientKind := .ordinary`), pulls the body pieces in engine
  order, and hands the assembled `Http.Response` to `GraphQL.Protocol.Http.classifyResponse`. The
  classification is the published result; a carrier failure is published as the typed
  `transportError` instead, and nothing is invented for a response that never arrived. A request
  that selects a subscription is refused before any transport work as
  `Result.unsupportedSubscription`; no carrier is connected or contacted for it.
* The subscribe path connects a `TransportWsLeanin.Session` on the same ordinary carrier, initiates
  the protocol connection, receives the peer's acknowledgement, subscribes the operation under the
  request's id, and publishes the opaque `Subscription` handle wrapping the live session and the
  core operation handle. A typed WebSocket adapter failure is published as
  `Result.subscriptionError` unchanged.

Every transport operation is awaited through `LeanIn.Async.awaitOp`, and the awaited computation is
wrapped with `Local.onOwner`, so the handler's continuation is delivered to the entry's carrier when
the operation completes. The handler blocks no carrier while it waits. There is no receive thread,
timer, or queue here — the runtime delivers each completion.

## The entry's stop handle

The handler builds its `TransportLeanin.Controls` from the entry's stop handle
(`accepted.payload.stop`) for both paths, so `Entry.cancel` resolves the same token a parked carrier
read is watching and the exchange or handshake returns promptly. The shell settles the unit as part
of the same cancellation, so `drain` no longer waits for it; a handler result that arrives after
cancellation is dropped by the shell. The stop handle is advisory above the carrier: a read already
parked is what the token interrupts, and the result of that interruption is the carrier's own
cancellation failure.

## The lifecycle boundary

`drain` waits for accepted handler work through publication of the handler's `Res`. It does not
own, wait for, or close anything a handler publishes. An HTTP handler publishes a completed exchange
classification, so nothing outlives publication. A subscribe handler publishes a live subscription
handle: the handle is caller-owned. Service cancellation and drain end at `Res` publication; the
published handle is driven and closed by its consumer through `Subscription.next`,
`Subscription.cancel`, and `Subscription.close`. `Subscription.cancel` sends the protocol `complete`
for the operation and does not resolve the entry stop token, so a later `Subscription.close` remains
a clean close handshake. That boundary is deliberate and is not widened here.

## Driving the service and carrier affinity

The service is a `LocalService`: LeanIn mints each entry's `Local` capability from the carrier that
fires the entry, and the handler wraps every transport operation with `Local.onOwner`. The awaited
operation's continuation is then delivered to that carrier, so the handler's steps continue where
its carrier loop lives instead of on whichever carrier completed the operation. Placement is
best-effort — the capability follows the carrier that actually fired the entry, and it selects no
worker — but the handler's own continuations keep the carrier they were minted for.

The caller drives the service on the executor and carrier loop it owns: `LeanIn.Runtime.runOn`
against that loop, established through `LeanIn.Runtime.withCarrierLoop`, or `LeanIn.Runtime.run`.
Pass the executor's shared push (`LeanIn.Runtime.sharedPush`) as `new`'s `push`. The dispatcher
starts and settles entries through that push, while `Local.onOwner` carries the handler's own
continuations back to the entry's carrier. The service creates no loop, thread, or worker of its
own, and it selects no worker: the capability follows whichever carrier fires the entry.
-/
import LeanIn.Async
import LeanIn.Async.Service
import ClientServiceLeanin.Config
import ClientServiceLeanin.Result

namespace ClientServiceLeanin

namespace Service

/-- The service's private implementation: LeanIn's local service over this package's request,
result, and publication-error types. -/
private structure ServiceImpl (ε : Type) where
  service : LeanIn.Async.Service.LocalService Request Result ε

/-- The private specification of the service type and the conversions between it and its
implementation. The public `Service` is the specification's type, so a caller sees no
constructor, projection, or eliminator over the implementation. -/
private structure Spec (ε : Type) where
  ty : Type
  ofImpl : ServiceImpl ε → ty
  toImpl : ty → ServiceImpl ε

private def specImpl (ε : Type) : Spec ε where
  ty := ServiceImpl ε
  ofImpl := id
  toImpl := id

private opaque spec (ε : Type) : Spec ε := specImpl ε

end Service

/-- **A GraphQL local service.** Created by `Service.new`; accepting through it is the only way a
request enters the dispatcher, and the lifecycle operations are its whole public interface. Every
entry runs through LeanIn's `LocalHandler` route, so its handler receives the `Local` capability
minted from the carrier that fires the entry. The type is the private spec's, so a `cases` or
recursor over one reaches neither the accept channel nor the accepted entries. -/
def Service (ε : Type) : Type := (Service.spec ε).ty

namespace Service

/-- Wrap an implementation `new` built; private, so this file is its only caller. -/
private def ofImpl {ε : Type} (impl : ServiceImpl ε) : Service ε :=
  (Service.spec ε).ofImpl impl

/-- The implementation a lifecycle operation runs on; private, for this file's operations. -/
private def toImpl {ε : Type} (service : Service ε) : ServiceImpl ε :=
  (Service.spec ε).toImpl service

/-- **Build a local service** for `config`. `publish` receives each result the shell publishes and
is counted with the handler that produced it, so `drain` waits through publication; a cancelled
entry's late result is dropped by the shell, and `onFault` receives handler and publication
failures; `push` is the executor's shared push the dispatcher starts and settles through, while the
handler's transport continuations are routed to its entry's carrier; `capacity` is the dispatch
queue's bound. `accept` starts the dispatcher, so a caller does not start it separately. -/
def new {ε : Type} (config : Config) (publish : Result → LeanIn.Task.EAsync ε Unit)
    (onFault : LeanIn.Async.Service.Fault ε → IO Unit)
    (push : LeanIn.Task.Item → BaseIO Unit) (capacity : Nat) : IO (Service ε) := do
  let service ←
    LeanIn.Async.Service.newLocal (requestHandler config) publish onFault push capacity
  return ofImpl { service := service }

/-- **Accept one request.** The dispatch unit is counted before the handoff, so a queued request is
outstanding work. An HTTP operation may be passed directly (it coerces to the exchange path).
`accepted` carries the `Entry` whose stop handle the handler runs under; `full` and `closed` are
refusals, and neither leaves a counted unit behind. -/
def accept {ε : Type} (service : Service ε) (request : Request) :
    LeanIn.Task.Async LeanIn.Async.Service.AcceptResult :=
  LeanIn.Async.Service.LocalService.accept (toImpl service).service request

/-- **Cancel an accepted entry.** Succeeds only while its handler is still running: the unit is
settled immediately and the entry's stop handle is resolved, so a parked carrier read returns and
`drain` stops waiting for it. `false` means the answer is already being published or the entry has
finished; bytes already sent stand. -/
def cancel {ε : Type} (service : Service ε) (entry : LeanIn.Async.Service.Entry) : IO Bool :=
  LeanIn.Async.Service.LocalService.cancel (toImpl service).service entry

/-- **Drain the service.** Stop accepting, let the dispatcher process what was already queued, and
wait until every accepted handler and every result publication has finished. A cancelled entry is
already settled, so drain does not wait for it. A published subscription handle is not waited for or
closed. -/
def drain {ε : Type} (service : Service ε) : LeanIn.Task.Async Unit :=
  LeanIn.Async.Service.LocalService.drain (toImpl service).service

/-- The outstanding accepted units, for a diagnostic or a drain decision. Never parks. -/
def outstanding {ε : Type} (service : Service ε) : IO Nat :=
  LeanIn.Async.Service.LocalService.outstanding (toImpl service).service

end Service

end ClientServiceLeanin
