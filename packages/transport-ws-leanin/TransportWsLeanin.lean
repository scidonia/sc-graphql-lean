/-
# `TransportWsLeanin`

The `graphql-transport-ws` driver over the `websocket-leanin` client.

The protocol logic lives in `GraphQL.Protocol.Ws`: the message codec and the connection and
subscription transitions. The transport lives in `websocket-leanin`: the HTTP upgrade over
LeanIn's carrier with an exact subprotocol echo, and the RFC 6455 frame layer. This package is
the layer between them, and it stays thin enough to see through.

`TransportWsLeanin.Session.connect` runs one connection attempt on the caller's carrier with the
`graphql-transport-ws` subprotocol and returns a `Session`. The session is opaque: a caller reads
the pure protocol connection state through `Session.connection` and starts each further step
through an operation, so the carrier client behind it is never forged or inspected. The caller
sends `connection_init` with `Session.initiate`, subscribes a document under an operation id
with `Session.subscribe`, which returns the session together with the operation's pure
`SubscriptionHandle`, and receives one message at a time with `Session.receive`, which decodes
the peer's text through the core codec and applies the core transition before reporting what the
carrier delivered. The handle delivers a `next` result addressed to its id and reports the
completed state when the peer's `complete` for that id is applied. The protocol's liveness probes
run in both directions: a peer's `ping` is answered with a `pong` carrying the same payload and
is reported by `Session.receive`, and a caller's `ping` is written with `Session.send`, whose
answering `pong` is reported the same way. `Session.cancel` completes one operation by sending the
protocol's `complete` for the handle's id and closes only that operation's handle through the
core's `SubscriptionHandle.close` semantics, leaving the connection open and the returned session
ready for another subscription. `Session.close` sends the caller's close code and reason and
returns once the peer's answering close frame completes the WebSocket close handshake.

The adapter owns no loop, timer, or receive thread. Every operation is a
`LeanIn.Task.EAsync` computation, which the caller runs with `LeanIn.Runtime.runOn` against its
own carrier loop; the carrier controls `connect` is given govern the reads the session later
makes. A failure keeps its type: the
transport's own class below `.connect`, `.send`, or `.receive`, and the core's `DecodeError` and
`Refusal` unchanged.

`TransportWsLeanin.PullHandle` builds the queue-backed pull handle over a session: one pump call
owns the connection's single receive, each subscription's results wait in a bounded queue, and a
caller-triggered reconnect opens a fresh connection and resubscribes the active operations as
fresh subscriptions. Its module documentation states the queue, pump, cancellation, and reconnect
policy.
-/
import TransportWsLeanin.Config
import TransportWsLeanin.Error
import TransportWsLeanin.Session
import TransportWsLeanin.PullHandle
