/-
# One operation per service entry, over the HTTP carrier

The service accepts an `Operation`, runs one handler for it, and publishes the `Result` that
handler produced. The shell is `LeanIn.Async.Service`: `accept` mints the accepted request and its
stop handle and starts the dispatcher, `Entry.cancel` retires an entry that is still running, and
`drain` stops acceptance and waits for every accepted handler and its publication. This package
adds no dispatcher, queue, or loop of its own.

The shell is LeanIn's local service route: the service is a `LocalService`, and every entry's
handler runs with the `Local` capability minted from the carrier that fires it.

The handler maps the operation with `GraphQL.Protocol.Http.postRequest` — the endpoint, the POST
method, the JSON content type, the `Accept` preference, and the JSON body all come from that pure
mapping — runs one closing-mode exchange with `TransportLeanin.openStream` on the package's
ordinary carrier (`clientKind := .ordinary`), pulls the body pieces in engine order, and hands the
assembled `Http.Response` to `GraphQL.Protocol.Http.classifyResponse`. The classification is the
published result; a carrier failure is published as the typed `transportError` instead, and
nothing is invented for a response that never arrived.

A request that selects a subscription is refused before any transport work. Selection is the
operation the request's `operationName` names, or a document's sole operation when it names none;
a fragment definition never selects one, and an ambiguous or unmatched selection is left to the
peer, exactly as the pure request mapping leaves it. The refusal is published as
`Result.unsupportedSubscription`, and no carrier is connected or contacted for it. A query or
mutation proceeds to the exchange.

Every exchange operation is awaited through `LeanIn.Async.awaitOp`, and the awaited computation is
wrapped with `Local.onOwner`, so the handler's continuation is delivered to the entry's carrier
when the operation completes. The handler blocks no carrier while it waits. There is no receive
thread, timer, or queue here — the pull continuation below asks the stream for one piece at a
time, and the runtime delivers each completion.

## The entry's stop handle and the exchange

The handler builds its `TransportLeanin.Controls` from the entry's stop handle
(`accepted.payload.stop`), so `Entry.cancel` resolves the same token a parked carrier read is
watching and the exchange returns promptly. The shell settles the unit as part of the same
cancellation, so `drain` no longer waits for it; a handler result that arrives after cancellation
is dropped by the shell. The stop handle is advisory above the carrier: a read already parked is
what the token interrupts, and the result of that interruption is the exchange's own
`.protocolFailed .cancelled` failure.

## The lifecycle boundary

`drain` waits for accepted handler work through publication of the handler's `Res`. It does not
own, wait for, or close anything a handler publishes. For this package's HTTP handler the
published value is a completed exchange classification, so nothing outlives publication. A future
handler that publishes a live transport handle — a subscription session, for instance — publishes
a caller-owned value: service cancellation and drain end at `Res` publication, and the live handle
is driven and closed by its consumer. That boundary is deliberate and is not widened here.

## Driving the service and carrier affinity

The service is a `LocalService`: LeanIn mints each entry's `Local` capability from the carrier that
fires the entry, and the handler wraps every transport operation with `Local.onOwner`. The awaited
operation's continuation is then delivered to that carrier, so the exchange's steps continue where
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
import GraphQL.Protocol.Http
import GraphQL.Language.Ast
import TransportLeanin
import LeanIn.Async
import LeanIn.Async.Service
import ClientServiceLeanin.Config
import ClientServiceLeanin.Result

namespace ClientServiceLeanin

/-- Assemble the retained body pieces into one contiguous array: allocate the exact final size
once, then copy each piece into its slot. `ByteArray.copySlice` writes into a linear destination,
so each piece is copied once and the accumulated prefix is never recopied. -/
private def assembleBody (chunks : Array ByteArray) (total : Nat) : ByteArray :=
  let destination := ByteArray.mk (Array.replicate total (0 : UInt8))
  let (body, _) :=
    chunks.foldl
      (fun (body, offset) chunk =>
        (ByteArray.copySlice chunk 0 body offset chunk.size, offset + chunk.size))
      (destination, 0)
  body

/-- Pull the response body to completion: retain every `.data` piece in arrival order, keep a
trailer section out of the body, and assemble the contiguous body once at completion. A typed read
failure ends the pull and is retained instead of a partial body. Each pull is one awaited stream
operation wrapped with `Local.onOwner`, so its continuation returns to the entry's carrier. -/
private partial def readBody (owner : LeanIn.Async.Service.Local)
    (push : LeanIn.Task.Item → BaseIO Unit)
    (stream : TransportLeanin.Stream) (chunks : Array ByteArray) (total : Nat)
    (finish : Except TransportLeanin.Error ByteArray → IO Unit) : IO Unit :=
  LeanIn.Async.awaitOp push
      (LeanIn.Async.Service.Local.onOwner owner (TransportLeanin.Stream.read? stream)) fun piece =>
    match piece with
    | .ok (some (.data bytes)) =>
        readBody owner push stream (chunks.push bytes) (total + bytes.size) finish
    | .ok (some (.trailers _)) => readBody owner push stream chunks total finish
    | .ok none => finish (.ok (assembleBody chunks total))
    | .error error => finish (.error error)

/-- The operation a request selects: the unique operation its `operationName` names, or the
document's sole operation when it names none. A fragment definition never selects an operation, and
an ambiguous or unmatched selection is `none`. This is the request mapping's own selection rule,
which the mapping keeps private; using the same rule here keeps the gate and the request the
mapping builds in agreement. -/
private def selectedOperation (request : Operation) :
    Option GraphQL.Language.OperationDefinition :=
  let operations := request.document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none
  match request.operationName with
  | some name =>
    match operations.filter (fun operation => operation.name == some name) with
    | [operation] => some operation
    | _ => none
  | none =>
    match operations with
    | [operation] => some operation
    | _ => none

/-- Carry one operation over HTTP: map it, open one closing-mode exchange on the ordinary carrier,
read the response, and classify it. The exchange and every body pull are awaited through the
entry's `Local` capability, so their continuations return to the carrier that fired the entry. The
completion is the shell's, so the result reaches publication through `Service.new`'s publish
computation and a carrier failure arrives there as the typed `transportError`. -/
private def carryExchange (config : Config) (owner : LeanIn.Async.Service.Local)
    (push : LeanIn.Task.Item → BaseIO Unit)
    (accepted : LeanIn.Async.Service.Accepted (LeanIn.Async.Service.Request Operation))
    (completion : LeanIn.Async.Completion Result) : IO Unit := do
  let controls : TransportLeanin.Controls :=
    { hooks := config.hooks
      clock := config.clock
      stop := accepted.payload.stop
      readDeadline := config.readDeadline }
  let transport : TransportLeanin.Config := { config.transport with clientKind := .ordinary }
  let request := GraphQL.Protocol.Http.postRequest config.endpoint accepted.payload.payload
  LeanIn.Async.awaitOp push
      (LeanIn.Async.Service.Local.onOwner owner
        (TransportLeanin.openStream transport request controls)) fun opened =>
    match opened with
    | .error error => completion.done (.transportError error)
    | .ok stream =>
        readBody owner push stream #[] 0 fun body =>
          match body with
          | .error error => completion.done (.transportError error)
          | .ok bytes =>
              let response : _root_.Http.Response :=
                { version := stream.response.version
                  status := stream.response.status
                  headers := stream.response.headers
                  body := bytes }
              completion.done (.classified (GraphQL.Protocol.Http.classifyResponse response))

/-- Run one accepted operation: refuse a selected subscription before any transport work, since
this HTTP exchange does not carry subscriptions, and carry everything else over the exchange. An
ambiguous or unmatched selection is left to the peer, as the request mapping leaves it. -/
private def runExchange (config : Config) (owner : LeanIn.Async.Service.Local)
    (push : LeanIn.Task.Item → BaseIO Unit)
    (accepted : LeanIn.Async.Service.Accepted (LeanIn.Async.Service.Request Operation))
    (completion : LeanIn.Async.Completion Result) : IO Unit :=
  match selectedOperation accepted.payload.payload with
  | some operation =>
      match operation.operationType with
      | .subscription => completion.done .unsupportedSubscription
      | _ => carryExchange config owner push accepted completion
  | none => carryExchange config owner push accepted completion

/-- The service's handler: one entry per accepted operation, run as a `LocalHandler` so LeanIn
mints the entry's `Local` capability from the carrier that fires it. -/
private def handler (config : Config) :
    LeanIn.Async.Service.LocalHandler Operation Result :=
  LeanIn.Async.Service.Handler.machineLocal fun owner push accepted completion =>
    runExchange config owner push accepted completion

namespace Service

/-- The service's private implementation: LeanIn's local service over this package's request,
result, and publication-error types. -/
private structure ServiceImpl (ε : Type) where
  service : LeanIn.Async.Service.LocalService Operation Result ε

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

/-- **Build a local service** for `config`. `publish` receives every handler result and is counted
with the handler that produced it, so `drain` waits through publication; `onFault` receives handler
and publication failures; `push` is the executor's shared push the dispatcher starts and settles
through, while the handler's exchange continuations are routed to its entry's carrier; `capacity`
is the dispatch queue's bound. `accept` starts the dispatcher, so a caller does not start it
separately. -/
def new {ε : Type} (config : Config) (publish : Result → LeanIn.Task.EAsync ε Unit)
    (onFault : LeanIn.Async.Service.Fault ε → IO Unit)
    (push : LeanIn.Task.Item → BaseIO Unit) (capacity : Nat) : IO (Service ε) := do
  let service ←
    LeanIn.Async.Service.newLocal (handler config) publish onFault push capacity
  return ofImpl { service := service }

/-- **Accept one operation.** The dispatch unit is counted before the handoff, so a queued
operation is outstanding work. `accepted` carries the `Entry` whose stop handle the handler runs
under; `full` and `closed` are refusals, and neither leaves a counted unit behind. -/
def accept {ε : Type} (service : Service ε) (request : Operation) :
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
already settled, so drain does not wait for it. -/
def drain {ε : Type} (service : Service ε) : LeanIn.Task.Async Unit :=
  LeanIn.Async.Service.LocalService.drain (toImpl service).service

/-- The outstanding accepted units, for a diagnostic or a drain decision. Never parks. -/
def outstanding {ε : Type} (service : Service ε) : IO Nat :=
  LeanIn.Async.Service.LocalService.outstanding (toImpl service).service

end Service

end ClientServiceLeanin
