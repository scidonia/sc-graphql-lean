/-
  A queue-backed subscription pull handle over one `graphql-transport-ws` session.

  This is the caller-loop layer above `TransportWsStd.Session`. A `PullHandle` owns one session
  and the pure `GraphQL.Protocol.Ws.Pull.Pump` state that routes each decoded protocol message to
  the subscription that owns its operation id and keeps its results in a bounded queue. The
  handle is opaque: callers reach it only through the operations here, and each operation returns
  the handle the caller continues from. There is no thread, timer, or background loop.

  ## Queue policy

  Each subscription fixes its queue capacity when it joins the handle, defaulting to `Pull.defaultCapacity` (64)
  and configurable through `subscribe`. A `next` for an active subscription whose queue already
  holds its capacity is dropped, the subscription terminates as overflowed, leaves the active
  register, and the caller observes the typed `PullOutcome.overflow` through `pull` after the
  results already queued have drained in FIFO order. No message is dropped without that observable
  outcome, there is no blocking, and no earlier result is evicted. A peer `complete` or `error`
  ends the subscription after its queued results drain, and a local `cancel` clears its queue and
  marks it cancelled. The queue is implemented by the pure model in
  `GraphQL.Protocol.Ws.Pull`; this module wires that model to the session's receive.

  ## Pump semantics

  `pump` is the connection's single receive owner. Each call performs exactly one
  `Session.receive`, whose wait is bounded by the session's configured read deadline and
  cancellation handle. A received protocol message is applied through `Pull.Pump.deliver` and
  reported as its `DeliverOutcome`; the peer's close frame and a clean carrier end are applied
  through `Pull.Pump.observeConnectionClosed` and reported as their own observations. Decode,
  refused, and transport errors surface unchanged. The caller's loop calls `pump` sequentially;
  `pull` is pure and never receives from the carrier.

  ## Pull semantics

  `pull` returns immediately with one typed outcome: a queued result (`delivered`, in FIFO
  order), `idle` for an active subscription on a live connection with an empty queue, or the
  subscription's terminal outcome once its queue has drained.

  ## Cancellation

  `cancel` sends the protocol's `complete` for an operation whose pump lifecycle is active and
  then records the local cancellation in the pump. An unregistered or already-terminal id is a
  documented no-op returning the handle unchanged, so the terminal outcome stays observable
  through `pull`. A peer completion already applied by the pump is terminal in the pump and never
  triggers a duplicate `complete`.

  ## Reconnect and fresh subscriptions

  `reconnect` is caller-triggered. It first closes the previous carrier with close code 1000 when
  it is still open; a close failure there is non-fatal because the old carrier may already be
  dead, which is what reconnect is for. It then opens a fresh session and performs the handshake,
  and resubscribes every entry of the old pump's `Pull.Pump.activeRegister` (each active
  operation's id and original subscribe payload) as a fresh subscription on the new connection,
  registering each into a new pump. The first subscribe failure is returned as its typed error.

  Resubscriptions are fresh subscriptions: the protocol has no resume token, and queued results
  do not cross the reconnect boundary. The new pump starts with only the active registrations, so
  results enqueued on the old connection are discarded. Overflowed, cancelled, completed, and
  failed subscriptions are not in the active register and are not resubscribed. Each fresh
  registration takes the default queue capacity.
-/
import GraphQL.Protocol.Ws
import GraphQL.Protocol.Ws.Pull
import TransportWsStd.Config
import TransportWsStd.Error
import TransportWsStd.Session

namespace TransportWsStd

open GraphQL.Protocol.Ws
open GraphQL.Protocol.Ws.Pull

/-- What one `PullHandle.pump` observed from its single receive. -/
inductive PumpStep where
  /-- One application message was applied to the pump and produced this delivery outcome. -/
  | message (outcome : DeliverOutcome)
  /-- The peer closed the WebSocket connection, with the close frame's code and reason when it
  sent them. The pump recorded the connection end. -/
  | closed (code : Option Nat) (reason : String)
  /-- The carrier ended without a close frame. The pump recorded the connection end. -/
  | ended
deriving BEq

/-- The handle's private implementation: the session it receives through and the pump state. -/
private structure Impl where
  session : Session
  state : Pump

/-- The private specification of the handle type and the conversions between it and its
implementation. The public `PullHandle` is the specification's type, so a caller sees no
constructor, projection, or eliminator over the implementation. -/
private structure Spec where
  ty : Type
  ofImpl : Impl → ty
  toImpl : ty → Impl

private def specImpl : Spec where
  ty := Impl
  ofImpl := id
  toImpl := id

private opaque spec : Spec := specImpl

/-- A live queue-backed subscription pull handle over one `graphql-transport-ws` session.

  The value is opaque: it carries the session and the pump state, and a caller can neither build
  one nor reach the session behind it. Every effect it can perform is one of the operations below,
  each returning the handle the caller continues from, and `connection` is the only read-only
  observation of the connection state. -/
def PullHandle : Type := spec.ty

namespace PullHandle

/-- The private implementation of a handle. -/
private def impl (handle : PullHandle) : Impl := spec.toImpl handle

/-- Build a handle from its implementation. -/
private def ofImpl (impl : Impl) : PullHandle := spec.ofImpl impl

/-- Receive until the peer's `connection_ack`, answering protocol pings through
`Session.receive` as they arrive. A closed or ended carrier and a message that is not the
acknowledgement are typed errors; a refusal from the session is reported unchanged. -/
private partial def awaitAck (session : Session) : IO (Except Error Session) := do
  match ← Session.receive session with
  | .error error => pure (.error error)
  | .ok (_, .closed _ _) => pure (.error (.refused .connectionClosed))
  | .ok (_, .ended) => pure (.error (.refused .connectionClosed))
  | .ok (session, .message message) =>
    match message with
    | .connectionAck _ => pure (.ok session)
    | .ping _ => awaitAck session
    | .pong _ => awaitAck session
    | other => pure (.error (.refused (.unexpectedMessage (Message.type other))))

/-- Connect to `url`, initiate the protocol, and wait for `connection_ack`. -/
private def openSession (config : Config) (url : String) : IO (Except Error Session) := do
  match ← Session.connect config url with
  | .error error => pure (.error error)
  | .ok session =>
    match ← Session.initiate session with
    | .error error => pure (.error error)
    | .ok session => awaitAck session

/-- Connect, send `connection_init`, and receive until `connection_ack`. The pump starts empty.
A connect, send, decode, refusal, or receive failure is returned as its typed error; a closed or
ended carrier while waiting for the acknowledgement is reported as the refusal
`connectionClosed`. -/
def «open» (config : Config) (url : String) : IO (Except Error PullHandle) := do
  match ← openSession config url with
  | .error error => pure (.error error)
  | .ok session => pure (.ok (ofImpl { session := session, state := {} }))

/-- Subscribe operation `id` with `payload` and register it in the pump with a queue capacity,
defaulting to `Pull.defaultCapacity` (64). A subscribe the session refuses is the typed error and
nothing is written. -/
def subscribe (handle : PullHandle) (id : String) (payload : SubscribePayload)
    (capacity : Nat := defaultCapacity) : IO (Except Error PullHandle) := do
  let current := impl handle
  match ← Session.subscribe current.session id payload with
  | .error error => pure (.error error)
  | .ok (session, _handle) =>
    pure (.ok (ofImpl
      { session := session
        state := Pump.register current.state id payload capacity }))

/-- Perform exactly one `Session.receive` and apply it to the pump.

A protocol message is applied through `Pull.Pump.deliver` and reported as its `DeliverOutcome`.
The peer's close frame and a clean end of the carrier are applied through
`Pull.Pump.observeConnectionClosed` and reported as their observations; the returned handle's
connection is closed by the session. A decode, refused, binary, or transport error surfaces
unchanged. This is the connection's single receive owner: the caller's loop calls `pump`
sequentially, and `pull` never receives. -/
def pump (handle : PullHandle) : IO (Except Error (PullHandle × PumpStep)) := do
  let current := impl handle
  match ← Session.receive current.session with
  | .error error => pure (.error error)
  | .ok (session, .message message) =>
    let outcome := Pump.deliver current.state message
    pure (.ok
      (ofImpl
        { session := session
          state := DeliverOutcome.pump outcome }, .message outcome))
  | .ok (session, .closed code reason) =>
    pure (.ok
      (ofImpl
        { session := session
          state := Pump.observeConnectionClosed current.state }, .closed code reason))
  | .ok (session, .ended) =>
    pure (.ok
      (ofImpl
        { session := session
          state := Pump.observeConnectionClosed current.state }, .ended))

/-- Pull one queued result or status outcome for `id`. This is pure: it performs no receive and
changes nothing except removing one queued result from the pump's queue. -/
def pull (handle : PullHandle) (id : String) : PullHandle × PullOutcome :=
  let current := impl handle
  let outcome := Pump.pull current.state id
  (ofImpl { current with state := PullOutcome.pump outcome }, outcome)

/-- Whether the pump's lifecycle for `id` is active. -/
private def isActive (pump : Pump) (id : String) : Bool :=
  (Pump.activeRegister pump).any fun registration => registration.id == id

/-- Cancel the subscription under `id` locally.

When the pump lifecycle for `id` is active, the protocol's `complete` is sent through
`Session.cancel` and the pump marks the subscription cancelled and clears its queue. An
unregistered or already-terminal id is a no-op that returns the handle unchanged, so a peer
completion already processed by the pump never triggers a duplicate `complete` and the terminal
outcome stays observable through `pull`. -/
def cancel (handle : PullHandle) (id : String) : IO (Except Error PullHandle) := do
  let current := impl handle
  if isActive current.state id then
    match ← Session.cancel current.session (SubscriptionHandle.start id) with
    | .error error => pure (.error error)
    | .ok (session, _) =>
      pure (.ok
        (ofImpl
          { current with
            session := session
            state := Pump.cancel current.state id }))
  else
    pure (.ok handle)

/-- Resubscribe each registration on `session`, registering it into `pump`. The first subscribe
failure is returned as its typed error. -/
private def resubscribe (session : Session) (pump : Pump)
    (registrations : Array Registration) : IO (Except Error (Session × Pump)) := do
  let mut session := session
  let mut pump := pump
  for registration in registrations do
    match ← Session.subscribe session registration.id registration.payload with
    | .error error => return .error error
    | .ok (updated, _handle) =>
      session := updated
      pump := Pump.register pump registration.id registration.payload
  pure (.ok (session, pump))

/-- Caller-triggered reconnect.

The previous carrier is closed with close code 1000 when it is still open; a close failure there
is non-fatal because the old carrier may already be dead, which is what reconnect is for. A fresh
session is opened and acknowledged, then every entry of the old pump's active register is
resubscribed on the new connection and registered into a new pump. The first subscribe failure is
returned as its typed error.

Every resubscription is a fresh subscription: the protocol has no resume token, queued results do
not cross the reconnect boundary, and the new pump starts with only the active registrations.
Each fresh registration takes the default queue capacity. -/
def reconnect (handle : PullHandle) (config : Config) (url : String) :
    IO (Except Error PullHandle) := do
  let current := impl handle
  match (Session.connection current.session).phase with
  | .closed => pure ()
  | _ =>
    match ← Session.close current.session (some 1000) "" with
    | .ok _ => pure ()
    | .error _ => pure ()
  let registrations := Pump.activeRegister current.state
  match ← openSession config url with
  | .error error => pure (.error error)
  | .ok session =>
    match ← resubscribe session {} registrations with
    | .error error => pure (.error error)
    | .ok (session, pump) => pure (.ok (ofImpl { session := session, state := pump }))

/-- Close the connection with the transport's close handshake and record the connection end in
the pump. The session's close budget and typed failure semantics apply unchanged. -/
def close (handle : PullHandle) (code : Option Nat := some 1000) (reason : String := "") :
    IO (Except Error PullHandle) := do
  let current := impl handle
  match ← Session.close current.session code reason with
  | .error error => pure (.error error)
  | .ok session =>
    pure (.ok
      (ofImpl
        { current with
          session := session
          state := Pump.observeConnectionClosed current.state }))

/-- The read-only protocol connection state of this handle, for observation. -/
def connection (handle : PullHandle) : Connection :=
  Session.connection (impl handle).session

end PullHandle

end TransportWsStd
