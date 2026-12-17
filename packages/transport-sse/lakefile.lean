import Lake
open System Lake DSL

/-!
The `transport-sse` package: the GraphQL SSE and incremental-delivery adapter over the
`Http.Sse` event-stream parser and the pooled stream route.

The package carries no protocol logic of its own. `GraphQL.Protocol.Sse` owns the
`text/event-stream` framing, the typed `next`/`complete`/`error` events, the subscription stream
state, and the POST mapping; `GraphQL.Incremental` owns the initial and subsequent payload
decoding and the `@defer`/`@stream` merge; and `Http.Sse` owns the event-stream parser and the
pooled stream route. This library maps a GraphQL request onto the SSE POST, pulls one event at a
time, and offers the two result modes the two protocols want: a typed subscription event stream,
and an incremental merge state that advances as payloads arrive.

The caller supplies the pool, so the library adopts no carrier and no retry policy. Every
open is a fresh exchange; a caller that resumes supplies the last event ID it read, and a caller
that retries decides when to do so from the reconnection state the handle exposes. The package
opens no thread, timer, or loop: the caller decides when to pull the next event and when to
close.
-/

package «transport-sse» where
  version := v!"0.3.0"
  description := "The GraphQL SSE and incremental-delivery adapter over the Http.Sse " ++
    "event-stream parser and pooled stream route."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure SSE and incremental cores this adapter applies. -/
require graphql from "../.."

/-- The HTTP package whose pooled stream route and event-stream parser carry the exchange, pinned
to the release the root package uses. -/
require http from git "https://github.com/scidonia/sc-http-lean.git"@"v0.21.0"

/-- The adapter library. The root module is `TransportSse`, and the submodule glob adds every
module under `TransportSse/`. -/
@[default_target]
lean_lib TransportSse where
  globs := #[.one `TransportSse, .submodules `TransportSse]
