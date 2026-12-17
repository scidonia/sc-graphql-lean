import Lean.Data.Json
import GraphQL.Protocol.Ws

/-!
# `GraphQL.Protocol.Ws.Pull`

The pure queue and pull model behind a `graphql-transport-ws` subscription handle.

A transport's receive loop owns one connection and hands each decoded protocol message to
`Pump.deliver`; the model routes a result or terminal message to the subscription that owns its
operation id and keeps delivered results in a bounded per-subscription queue. `Pump.pull` takes
one queued result at a time and never receives from a carrier, blocks, or reads a clock. The same
state holds the active subscription register — each id with the payload it was registered with —
so a caller that opens a fresh connection can resubscribe the active operations with their
original payloads.

## Queue and termination policy

Each subscription fixes its queue capacity at registration, defaulting to `defaultCapacity` (64).
A delivery for an active subscription whose queue already holds `capacity` messages is dropped:
the subscription terminates as `overflowed`, leaves the active register, and the caller observes
the typed `PullOutcome.overflow` through `pull` after the results already queued have drained in
FIFO order. No message is dropped without that observable outcome, there is no blocking and no
eviction of earlier results. A peer `complete` records the subscription as completed and a peer
`error` records it as failed with the errors it carried; both leave already-queued results to
drain first, then report the terminal outcome. A local cancel clears the queue, marks the
subscription cancelled, and removes it from the active register. Further deliveries for a
subscription that already ended are refused with a typed reason rather than enqueued or dropped
silently.

## Connection close and reconnect

`Pump.observeConnectionClosed` records that the connection ended. Active subscriptions stay in
the active register because a caller-driven reconnect resubscribes them, but their pulls report
the connection-failure outcome once the results already queued have drained. `Pump.activeRegister`
returns the active `(id, payload)` registrations in registration order for that resubscribe.
Resubscribing after a reconnect is a fresh subscription: the protocol has no resume token, and
this model keeps no cross-connection queue history; the caller uses the active register on a
fresh pump for the new connection.

The model performs no IO: it imports only the protocol message types and Lean's JSON value, owns
no socket, invokes no receive, and makes no progress unless a caller applies a step.
-/

namespace GraphQL.Protocol.Ws.Pull

open Lean (Json)
open GraphQL.Protocol.Ws

/-- The queue capacity a subscription receives when its registration names none: 64. -/
def defaultCapacity : Nat := 64

/-- The lifecycle of one queued subscription. An active subscription accepts results; every
other state is terminal, and the results already queued before the terminal transition drain
before `Pump.pull` reports the terminal outcome. -/
inductive Lifecycle where
  /-- The subscription is live, may enqueue results, and stays in the active register. -/
  | active
  /-- The peer ended the subscription through `complete`. -/
  | completed
  /-- The peer ended the subscription through `error`, carrying the reported errors. -/
  | failed (errors : Array Json)
  /-- The local side cancelled the subscription; its queue was cleared. -/
  | cancelled
  /-- A delivery exceeded the queue capacity and was dropped. -/
  | overflowed
deriving BEq

/-- One registered subscription: its operation id, the subscribe payload recorded verbatim for a
later reconnect, its fixed bounded queue, and its lifecycle state. -/
structure Subscription where
  /-- The operation id shared by the subscription's messages. -/
  id : String
  /-- The subscribing payload recorded verbatim at registration. -/
  payload : SubscribePayload
  /-- The fixed maximum number of results the queue retains. -/
  capacity : Nat := defaultCapacity
  /-- The queued results in FIFO order. -/
  queue : List Json := []
  /-- The subscription's lifecycle state. -/
  state : Lifecycle := .active
deriving BEq

/-- The pump and queue state for one connection: every subscription the model has recorded, in
registration order, and whether the pump has observed the connection end. It is plain data; the
caller applies each transition and owns the carrier that produces messages. -/
structure Pump where
  /-- The recorded subscriptions in registration order. -/
  subscriptions : Array Subscription := #[]
  /-- Whether the connection's end has been observed. -/
  connectionClosed : Bool := false
deriving BEq

/-- The active-register entry a caller uses to resubscribe on a fresh connection: the operation
id and the payload it was registered with. -/
structure Registration where
  /-- The registered operation id. -/
  id : String
  /-- The payload recorded at registration. -/
  payload : SubscribePayload
deriving Repr, BEq

/-- Why `Pump.deliver` did not apply a message to a subscription. The pump is unchanged in every
case, and no refusal drops a message silently. -/
inductive DeliverRefusal where
  /-- No subscription was ever registered under the id. -/
  | unknownOperation (id : String)
  /-- The subscription under the id already reached a terminal state. -/
  | inactiveOperation (id : String)
  /-- The pump has already observed the connection end. -/
  | connectionClosed
  /-- The message is not a per-subscription result or terminal message. -/
  | unexpectedMessage (messageType : String)
deriving Repr, BEq, DecidableEq

/-- What applying one inbound message through `Pump.deliver` did. Every constructor carries the
resulting pump so a caller continues from it. -/
inductive DeliverOutcome where
  /-- One result was appended to the subscription's queue. -/
  | enqueued (pump : Pump) (id : String)
  /-- A peer `complete` marked the subscription completed. -/
  | completed (pump : Pump) (id : String)
  /-- A peer `error` marked the subscription failed with its errors. -/
  | failed (pump : Pump) (id : String) (errors : Array Json)
  /-- The queue was full; the delivered message was dropped and the subscription overflowed. -/
  | overflow (pump : Pump) (id : String)
  /-- The message did not apply, and the pump is unchanged. -/
  | refused (pump : Pump) (reason : DeliverRefusal)
deriving BEq

namespace DeliverOutcome

/-- The pump a delivery produced, whether it enqueued, terminated, overflowed, or refused. -/
def pump : DeliverOutcome → Pump
  | .enqueued pump _ => pump
  | .completed pump _ => pump
  | .failed pump _ _ => pump
  | .overflow pump _ => pump
  | .refused pump _ => pump

/-- The refusal a delivery produced, when it refused the message. -/
def refusal? : DeliverOutcome → Option DeliverRefusal
  | .enqueued _ _ => none
  | .completed _ _ => none
  | .failed _ _ _ => none
  | .overflow _ _ => none
  | .refused _ reason => some reason

end DeliverOutcome

/-- What one `Pump.pull` returned. A pull never blocks and never receives: it removes at most one
queued result, then reports the queue idle or the subscription's terminal outcome. The terminal
outcomes repeat on later pulls once the queue is empty. -/
inductive PullOutcome where
  /-- One queued result was removed and delivered, in FIFO order. -/
  | delivered (pump : Pump) (payload : Json)
  /-- The subscription is active, its queue is empty, and the connection has not been observed
  closed. -/
  | idle (pump : Pump)
  /-- The subscription overflowed after its queued results drained. -/
  | overflow (pump : Pump)
  /-- The subscription was cancelled locally after its queue was cleared. -/
  | cancelled (pump : Pump)
  /-- The peer completed the subscription after its queued results drained. -/
  | completed (pump : Pump)
  /-- The peer failed the subscription with the reported errors after its queued results
  drained. -/
  | failed (pump : Pump) (errors : Array Json)
  /-- The connection's end was observed; the active subscription's queued results drained and no
  further result can arrive on that connection. -/
  | connectionFailed (pump : Pump)
  /-- No subscription is recorded under the requested id. -/
  | unregistered (pump : Pump) (id : String)
deriving BEq

namespace PullOutcome

/-- The pump a pull produced, whether it delivered, reported idle, or reached a terminal or
unregistered outcome. -/
def pump : PullOutcome → Pump
  | .delivered pump _ => pump
  | .idle pump => pump
  | .overflow pump => pump
  | .cancelled pump => pump
  | .completed pump => pump
  | .failed pump _ => pump
  | .connectionFailed pump => pump
  | .unregistered pump _ => pump

end PullOutcome

namespace Pump

/-- The subscription recorded under `id`, if any. -/
private def subscription? (pump : Pump) (id : String) : Option Subscription :=
  pump.subscriptions.findSome? fun subscription =>
    if subscription.id == id then some subscription else none

/-- Whether any subscription, active or ended, is recorded under `id`. -/
private def hasSubscription (pump : Pump) (id : String) : Bool :=
  (subscription? pump id).isSome

/-- Replace the subscription recorded under `id` by applying `step` to its record. -/
private def updateSubscription (pump : Pump) (id : String)
    (step : Subscription → Subscription) : Pump :=
  { pump with
    subscriptions :=
      pump.subscriptions.map fun subscription =>
        if subscription.id == id then step subscription else subscription }

/-- Register the subscription under `id` with `payload` and a queue bound `capacity`, defaulting to
`defaultCapacity` (64).

The payload is recorded verbatim for `activeRegister`. Capacity is fixed for the subscription at
this registration. Registering an id already present replaces that record with a fresh active
subscription, empty queue, and the supplied capacity, placed at the end of the registration
order; the previous record's queued results are cleared by that explicit registration. -/
def register (pump : Pump) (id : String) (payload : SubscribePayload)
    (capacity : Nat := defaultCapacity) : Pump :=
  let remaining :=
    pump.subscriptions.filter fun subscription => subscription.id != id
  { pump with
    subscriptions :=
      remaining.push { id := id, payload := payload, capacity := capacity } }

/-- The active register: the id and subscribe payload of every active subscription, in
registration order. A caller uses these pairs to resubscribe on a fresh connection; ended
subscriptions (overflowed, cancelled, completed, or failed) are omitted because they are not
resubscribed. -/
def activeRegister (pump : Pump) : Array Registration :=
  pump.subscriptions.filterMap fun subscription =>
    match subscription.state with
    | .active => some { id := subscription.id, payload := subscription.payload }
    | _ => none

/-- Why an operation for `id` cannot be delivered when no active subscription owns it. -/
private def refusalFor (pump : Pump) (id : String) : DeliverRefusal :=
  if hasSubscription pump id then
    .inactiveOperation id
  else
    .unknownOperation id

/-- Deliver a per-operation message to its active subscription.

A `next` for an active subscription whose queue is below its capacity appends the result to the
queue. When the queue already holds `capacity` results, the message does not fit: it is dropped,
the subscription terminates as `overflowed`, and the outcome is `overflow`; the results already
queued are retained in FIFO order. A `complete` marks the subscription completed and an `error`
marks it failed with the errors it carried; both keep the queue for `pull` to drain first.

A message naming an id with no subscription is refused as `unknownOperation`, a message for a
subscription that already ended is refused as `inactiveOperation`, a message after the connection
end was observed is refused as `connectionClosed`, and a message that is not a per-operation
result or terminal message is refused as `unexpectedMessage`. Every refusal leaves the pump
unchanged. -/
def deliver (pump : Pump) (message : Message) : DeliverOutcome :=
  let deliverTo (id : String) (step : Subscription → DeliverOutcome) : DeliverOutcome :=
    if pump.connectionClosed then
      .refused pump .connectionClosed
    else
      match subscription? pump id with
      | none => .refused pump (refusalFor pump id)
      | some subscription =>
        match subscription.state with
        | .active => step subscription
        | _ => .refused pump (.inactiveOperation id)
  match message with
  | .next id payload =>
    deliverTo id fun subscription =>
      if subscription.queue.length >= subscription.capacity then
        .overflow
          (updateSubscription pump id fun current => { current with state := .overflowed })
          id
      else
        .enqueued
          (updateSubscription pump id fun current =>
            { current with queue := current.queue ++ [payload] })
          id
  | .error id errors =>
    deliverTo id fun _ =>
      .failed
        (updateSubscription pump id fun current =>
          { current with state := .failed errors })
        id errors
  | .complete id =>
    deliverTo id fun _ =>
      .completed
        (updateSubscription pump id fun current => { current with state := .completed })
        id
  | _ => .refused pump (.unexpectedMessage (Message.type message))

/-- Cancel the subscription under `id` locally.

An active subscription is marked cancelled, its queued results are cleared, and it leaves the
active register, so a later `pull` reports `cancelled`. Cancelling an id with no subscription or
one already in a terminal state leaves the pump unchanged, preserving how an already-ended
subscription ended. -/
def cancel (pump : Pump) (id : String) : Pump :=
  match subscription? pump id with
  | none => pump
  | some subscription =>
    match subscription.state with
    | .active =>
      updateSubscription pump id fun current =>
        { current with queue := [], state := .cancelled }
    | _ => pump

/-- Record that the connection's end was observed.

Active subscriptions stay active and in the active register, because a caller-driven reconnect
may resubscribe them and the register is what supplies those ids and payloads. Their queued
results remain for `pull` to drain; once the queue is empty, pulling such an active subscription
reports `connectionFailed` instead of `idle`. Terminal subscriptions keep their terminal
outcome. Observing the close again leaves the pump unchanged. -/
def observeConnectionClosed (pump : Pump) : Pump :=
  { pump with connectionClosed := true }

/-- Pull one result or a status outcome for `id`.

Queued results drain first in FIFO order, one per pull. Once the queue is empty, a terminal
subscription reports its terminal outcome (`overflow`, `cancelled`, `completed`, or `failed`), an
active subscription whose connection end was observed reports `connectionFailed`, an active
subscription on a live connection reports `idle`, and an id with no recorded subscription reports
`unregistered`. A pull never blocks, never receives from a carrier, and changes nothing except
removing the delivered result from the queue. -/
def pull (pump : Pump) (id : String) : PullOutcome :=
  match subscription? pump id with
  | none => .unregistered pump id
  | some subscription =>
    match subscription.queue with
    | payload :: rest =>
      .delivered
        (updateSubscription pump id fun current => { current with queue := rest })
        payload
    | [] =>
      match subscription.state with
      | .active =>
        if pump.connectionClosed then .connectionFailed pump else .idle pump
      | .completed => .completed pump
      | .failed errors => .failed pump errors
      | .cancelled => .cancelled pump
      | .overflowed => .overflow pump

end Pump

end GraphQL.Protocol.Ws.Pull
