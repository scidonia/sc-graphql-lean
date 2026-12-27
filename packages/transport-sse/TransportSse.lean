/-
# `TransportSse`

The GraphQL SSE and incremental-delivery adapter over the `Http.Sse` event-stream parser and the
LeanIn HTTP client stream seam.

`GraphQL.Protocol.Sse` owns the SSE-specific POST mapping, the `text/event-stream` framing, and
the typed `next`/`complete`/`error` subscription events with their stream state.
`GraphQL.Incremental` owns the initial and subsequent payload decoding and the `@defer`/`@stream`
merge. `Http.Sse` owns the byte-level event-stream parser, and `TransportLeanin.Client` owns the
carrier through `Client.openStream` and its `StreamHandle`. This package is the layer between
them, and it stays thin enough to see through.

`TransportSse.openSubscription` maps a GraphQL request to the SSE POST, opens one streaming
exchange through the caller's client, validates the response head, and returns a handle whose
`next?` yields typed `SubscriptionEvent`s. `TransportSse.openIncremental` opens the same kind of
exchange and returns a handle whose `next?` yields the accumulated
`GraphQL.Incremental.MergeState` after each payload, so the merge applies in delivery order.

Both handles are operation-only records carrying the response head, the pull, the committed
reconnection state, and an explicit close. The parser is fed one line at a time, so the state a
caller reads is the state at the event it last received. Every open is a fresh exchange:
`lastEventId` resumes it, and the caller reads the reconnection state to decide whether and when
to retry. All operations are `LeanIn.Task.Async` and run on the client's owner lane; the package
opens no thread, timer, or loop, and it never sleeps or reconnects on its own. The caller owns the
handle and closes it to abandon an incomplete exchange; a close failure is reported as a typed
error rather than success.
-/
import TransportSse.Error
import TransportSse.Session
