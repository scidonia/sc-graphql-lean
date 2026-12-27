/-
# `ClientServiceLeanin`

A GraphQL client that runs as a LeanIn service.

A `Request` carries two paths. An `Operation` on the HTTP exchange path is a pure GraphQL-over-HTTP
request: the service accepts it, runs one handler, and publishes a `Result` through LeanIn's
`Async.Service`. The handler maps the operation with `GraphQL.Protocol.Http.postRequest`, builds a
canonical `Http.Client.DestinationConfig` from the endpoint and the configured transport policy,
runs one `TransportLeanin.Client.Standalone` per exchange over the caller's executor owner lane,
races it against the entry stop token, closes it, and classifies the bounded `Http.Response` with
`GraphQL.Protocol.Http.classifyResponse`. The published value is the classification, or the
carrier's typed `Http.Session.Failure TransportLeanin.Client.Error` when no response was carried.
A request that selects a subscription on the HTTP path is refused before any exchange with
`Result.unsupportedSubscription`, because subscriptions are not carried by this HTTP exchange.

A `Request.subscribe` is the WebSocket subscription path: the handler connects a local
`graphql-transport-ws` session over `WebSocketLeanin.Client` and the pure
`GraphQL.Protocol.Ws.Connection`, initiates the protocol connection, receives the acknowledgement,
subscribes under the request's operation id, and publishes the opaque `Subscription` handle
wrapping the live client, protocol state, and core operation handle. The consumer drives
`Subscription.next` one message per awaited step, cancels with `Subscription.cancel` (protocol
`complete`), and closes with `Subscription.close`; a subscription setup failure is published as
`Result.subscriptionError` with the package's typed `SubscriptionError` cause retained (including
`WebSocketLeanin.Error` transport/protocol/bound/cleanup classes and the GraphQL
`DecodeError`/`Refusal`). The package owns no scheduler, loop, thread, timer, or queue.

Cancellation and drain are the service's own: an accepted entry carries the stop handle the exchange
or session watches, `Service.cancel` resolves it, and `Service.drain` waits for accepted handlers
and their publications. On a stopped HTTP exchange the per-exchange standalone is closed with
`drainDeadlineMs := 0`, so the HTTP/1.1 pool force-cancels the active lease stop and the parked
exchange releases promptly; on a stopped subscribe entry the WebSocket carrier's captured connect
controls stop token ends the parked read. Service cancellation and drain end at `Res` publication;
a published live subscription handle is caller-driven and caller-closed.

## Owner-lane helper boundary

sc-http-lean v0.33.0's `TransportLeanin.Client`/`Standalone` and default pinned
`WebSocketLeanin` carrier operations are owner-lane operations that observe
`Task.Async.currentOwnerLane?`. The service handler runner is a LeanIn `LocalHandler` body awaited
through `LeanIn.Async.awaitOp`, whose context is ownerless, and a `Subscription` consumer drives
its handle from its own lane. Because sc-http-lean v0.34.0 #257 async shared-Executor embedding is
not available at v0.33.0, the package records one private helper boundary in `Result.lean`:
`onServiceOwner` spawns the entry or handle carrier computation on the caller's executor's owner
lane via `LeanIn.Runtime.Spawn.spawn e .normal` and awaits its task handle. It uses only public
runtime APIs, with no blocking bridge and no `Runtime.runOn`, and is not a general embedding API.
-/
import ClientServiceLeanin.Config
import ClientServiceLeanin.Result
import ClientServiceLeanin.Service
