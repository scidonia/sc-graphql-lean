/-
# `TransportWsStd`

The `graphql-transport-ws` driver over the `websocket-std` client.

The protocol logic lives in `GraphQL.Protocol.Ws`: the message codec and the connection and
subscription transitions. The transport lives in `websocket-std`: the HTTP upgrade with an exact
subprotocol echo, the RFC 6455 frames, control-ping answering, and the bounded close handshake.
This package is the layer between them, and it stays thin enough to see through.

`TransportWsStd.connect` opens one connection with the `graphql-transport-ws` subprotocol and
returns a `Session`. A session is a transport client plus the pure protocol connection state;
every operation returns an updated session, so the caller threads the state it is given and
decides when the next step happens. The caller sends `connection_init` with `Session.initiate`,
subscribes a document with `Session.subscribe`, and receives one message at a time with
`Session.receive`, which decodes the peer's text through the core codec, applies the core
transition, and sends any reply the protocol requires — the `pong` answering a protocol `ping`
is sent before the receive returns. `Session.receive` reports a text message, the peer's close
frame, or a clean end of the carrier separately.

`Session.cancel` completes one operation by sending the protocol's `complete` for the handle's
id and closes the handle through the core's `SubscriptionHandle.close` semantics; it leaves the
connection open, so another operation can start on the same socket. That is not a whole
connection close: `Session.close` ends the WebSocket connection with the transport's close
handshake. Liveness probes are ordinary protocol messages: `Session.send` writes a JSON `ping`
or `pong` with its payload, and a received `ping` is answered with its matching payload before
the receive returns, all above the RFC 6455 control frames the carrier handles itself. This
adapter does not own a loop, a timer, or a receive thread, and it does not
interrupt a receive that is already parked. The std client has no per-call stop token, so a
receive is bounded by the configured read deadline and cancelled by the configured transport
handle; cancel and close are driven between receives.

A `subscribe` may reuse the id of an operation that has already finished. A `complete` for an
operation that has already finished is refused, not written, and leaves the session unchanged.

`TransportWsStd.PullHandle` builds the queue-backed pull handle over a session: one pump call
owns the connection's single receive, each subscription's results wait in a bounded queue, and a
caller-triggered reconnect opens a fresh connection and resubscribes the active operations as
fresh subscriptions. Its module documentation states the queue, pump, cancellation, and reconnect
policy.
-/
import TransportWsStd.Config
import TransportWsStd.Error
import TransportWsStd.Session
import TransportWsStd.PullHandle
