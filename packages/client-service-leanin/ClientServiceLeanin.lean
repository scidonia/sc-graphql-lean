/-
# `ClientServiceLeanin`

A GraphQL query and mutation client that runs as a LeanIn service.

An `Operation` is a pure GraphQL-over-HTTP request. The service accepts one as a service request,
runs one handler for it, and publishes a `Result` through LeanIn's `Async.Service`: the handler
maps the operation with `GraphQL.Protocol.Http.postRequest`, carries one closing-mode exchange
over the `transport-leanin` HTTP carrier, pulls the response body to completion, and classifies
the assembled `Http.Response` with `GraphQL.Protocol.Http.classifyResponse`. The published value
is the classification, or the carrier's typed failure when no response was carried.

Cancellation and drain are the service's own: an accepted entry carries the stop handle the
exchange watches, `Service.cancel` resolves it, and `Service.drain` waits for accepted handlers
and their publications. The service owns no scheduler, loop, thread, timer, or queue; the caller
drives it on the executor and carrier loop it owns.

A request that selects a subscription is refused before any exchange with
`Result.unsupportedSubscription`, because subscriptions are not carried by this HTTP exchange.
-/
import ClientServiceLeanin.Config
import ClientServiceLeanin.Result
import ClientServiceLeanin.Service
