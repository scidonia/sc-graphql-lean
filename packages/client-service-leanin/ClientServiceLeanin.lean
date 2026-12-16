/-
# `ClientServiceLeanin`

A GraphQL client that runs as a LeanIn service.

A `Request` carries two paths. An `Operation` on the HTTP exchange path is a pure GraphQL-over-HTTP
request: the service accepts it, runs one handler, and publishes a `Result` through LeanIn's
`Async.Service`: the handler maps the operation with `GraphQL.Protocol.Http.postRequest`, carries
one closing-mode exchange over the `transport-leanin` HTTP carrier on the package's ordinary
`clientKind := .ordinary`, pulls the response body to completion, and classifies the assembled
`Http.Response` with `GraphQL.Protocol.Http.classifyResponse`. The published value is the
classification, or the carrier's typed failure when no response was carried. A request that selects
a subscription on the HTTP path is refused before any exchange with
`Result.unsupportedSubscription`, because subscriptions are not carried by this HTTP exchange.

A `Request.subscribe` is the WebSocket subscription path: the handler connects a
`TransportWsLeanin.Session` on the same ordinary carrier, initiates the protocol connection,
receives the acknowledgement, subscribes under the request's operation id, and publishes the opaque
`Subscription` handle wrapping the live session and the core operation handle. The consumer drives
`Subscription.next` one message per awaited step, cancels with `Subscription.cancel` (protocol
`complete`), and closes with `Subscription.close`; a subscription setup failure is published as
`Result.subscriptionError` with the WebSocket adapter's typed cause retained. The package owns no
scheduler, loop, thread, timer, or queue.

Cancellation and drain are the service's own: an accepted entry carries the stop handle the exchange
or session watches, `Service.cancel` resolves it, and `Service.drain` waits for accepted handlers
and their publications. Service cancellation and drain end at `Res` publication; a published live
subscription handle is caller-driven and caller-closed.
-/
import ClientServiceLeanin.Config
import ClientServiceLeanin.Result
import ClientServiceLeanin.Service
