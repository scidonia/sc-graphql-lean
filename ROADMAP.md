# A GraphQL client for Lean — feasibility, layering, and where the loops live

Status: implementation continuing. The language, schema, validation, response, pagination,
HTTP mapping, code generation, and the pure SSE, incremental, and WebSocket protocol cores are
landed, together with the `graphql-transport-ws` adapters over the direct `WebSocketStd.Client`
and `WebSocketLeanin.Client` APIs under the `Http.Client` policy (`TransportStd.Client` and
`TransportLeanin.Client`/`Standalone`), the SSE/incremental adapter over
`TransportLeanin.Client.openStream` `.streaming` and `Http.Sse.Parser`, and the LeanIn
service-model client (`packages/client-service-leanin`) over
`TransportLeanin.Client`/`Standalone`/`OriginPool` and `WebSocketLeanin`.
The verified core has six
landed proofs and more in progress. This note records what the library has to
contain, what it can borrow, what it must not own, and the order in which the risky parts
should be proved.

Revisions this note was measured against:

- `sc-http-lean` `v0.33.0` (`55ecb905da71ba356c24df17735f8a45f51f22c6`), Lean `v4.35.0`. The
  checkout has newer work on `dag/*` and `wi/*` branches, so the release tag is the boundary
  used here.
- `transport-leanin` pins LeanIn `v0.34.1` (`8fd028ee28d00368e40c2fcfad1c31258f4ef099`) and
  `sc_tls` `v0.9.0` (`d6496a88f9a08288b9fb418a40144095175deb86`).
- GraphQL specification, September 2026 edition; GraphQL over HTTP, September 2026 edition
  (the first edition of that specification).

## 1. Verdict

Writing the library is very doable. The GraphQL *language* is small and fully specified; the
parser, printer, document model, HTTP mapping, and response envelope are ordinary work. The
centre of gravity is elsewhere: a schema model, a validator, and schema-driven typed response
decoding (code generation). That is a compiler-ish project, not a theory project.

Nothing in the library needs an executor loop at its core. Exactly two things are intrinsically
loopy — subscriptions and incremental delivery — and many services expose neither. The rest of
the loop-shaped work (retry, pagination, rate-limit pacing) belongs to the caller or to a thin
client layer, with the library supplying decisions and a seam, never a scheduler.

The existing `sc-http-lean` shape is the right template: a pure core that describes an exchange,
and transports that perform it. This library should add a second seam above it — one GraphQL
operation in, one GraphQL result out — and leave the HTTP semantics to `sc-http-lean`.

## 2. What a client actually needs

### 2.1 The language is the small part

A client builds and prints executable documents; it does not execute them. The surface is:

- lexer: punctuators, names, int/float literals, strings (including block strings and every
  escape), comments, and line/column positions;
- document model: operations (query, mutation, subscription), variable definitions, selection
  sets, fields with aliases and arguments, fragment spreads, inline fragments, directives,
  values, and type references;
- printer: canonical, stable output (stable text is what a persisted-document hash or a
  cache key needs);
- parser for source text: required for authored operations, SDL, and tooling.

The SDL grammar is larger than the executable grammar because it carries type-system
definitions, extensions, descriptions, and directive definitions. Services such as GitHub
publish their public schema as SDL, so an SDL parser is the natural schema input: a checked-in
snapshot makes code generation reproducible without a token and without a live introspection
call.

Two parser details that bite:

- GraphQL strings are Unicode scalar values. `\uXXXX` surrogate pairs must be combined, lone
  surrogates rejected, and line/column counts must be over code points, not UTF-8 bytes.
  `sc-http-lean` already records the "`String.length` is never a byte count" lesson; the same
  discipline applies here.
- Block strings have their own dedent and escape rules. A printer that re-emits a parsed block
  string must round-trip or normalise deliberately, not accidentally.

### 2.2 The schema is the large part

A useful client is schema-aware. That means:

- a type-system model: scalars, objects, interfaces, unions, enums, input objects, field
  arguments, default values, deprecation, directives, and schema extensions;
- well-formedness checks;
- validation of an operation against the schema: field existence, argument validity, variable
  usage and compatibility, fragment applicability and cycles, selection shape, directive
  placement, and field merging;
- a mapping from schema types to Lean types, and from an operation's selection shape to a
  response decoder.

The September 2026 edition changes that matter here are modest: directives on directive
definitions, empty selection sets, `@oneOf` input-object validation, and clarified fragment
semantics. None of them changes the client architecture. Incremental delivery (`@defer` /
`@stream`) is still an RFC draft, not part of the released edition, so the client can model it
as an optional extension rather than a baseline.

### 2.3 What we do not need

- A GraphQL server, resolver model, or spec executor. A client never executes a document.
- A schema-indexed type-level query language. Encoding a large service schema at the type level
  would make inference and mutation-input ergonomics worse than generated code, for no runtime
  gain.
- Transport-level JSON-array batching. It is not part of the September 2026 GraphQL-over-HTTP
  edition (the specification's own editor notes list variable batching as future work), and
  many services document neither array batching nor multi-operation requests. Aliases in one
  document are the supported way to batch fields.
- Automatic Persisted Queries (APQ). It is an Apollo convention, not a GraphQL-over-HTTP
  feature, and many services do not document support. Persisted documents are a hoped-for
  future edition of the HTTP specification, not something to build against.

## 3. Provenance and scope

Every line of this package is written from the two specifications named above and is
Apache-2.0. No third-party GraphQL implementation's code is vendored, copied, or adapted.

The cost is that every layer below is new work. The benefit is that the licence of each file
is unambiguous and there is no upstream API to track or re-sync.

Scope is client-side: build, print, validate, send, and decode GraphQL documents. A server,
resolver model, or spec executor is out of scope, and so is any transport-level batching the
HTTP specification does not define.

## 4. Proposed layering

```mermaid
flowchart TB
  subgraph pure["Pure core — no IO, no runtime"]
    L[Language: lexer, AST, printer]
    S[Schema: SDL, type system, well-formedness]
    V[Validation: operation against schema]
    R[Response: envelope, errors, paths, scalars]
    I[Incremental: pure merge of defer/stream payloads]
    P[Protocol: GraphQL-over-HTTP request/response mapping]
  end
  subgraph gen["Code generation — a Lake executable"]
    G[Schema + operations -> Lean types and decoders]
  end
  subgraph edge["Transport seams — caller supplies the effects"]
    T1["send : Operation -> IO (Except Error Result)"]
    T2["stream : Operation -> StreamHandle"]
  end
  subgraph adapters["Adapters — outside the core"]
    A1[sc-http-lean Http.Client policy / transport client]
    A2[WebSocket: graphql-transport-ws]
    A3[LeanIn carrier, when a loop is caller-owned]
  end
  L --> V
  S --> V
  V --> G
  P --> T1
  R --> T1
  I --> T2
  T1 --> A1
  T2 --> A2
  A1 --> A3
  A2 --> A3
```

The split is the same one `sc-http-lean` uses: the library defines values and decisions; the
adapter owns sockets, clocks, executors, and failure classes.

### 4.1 Pure core

- `GraphQL.Language`: AST, lexer, parser, printer, normalisation.
- `GraphQL.Schema`: SDL parser and printer, type-system model, `__typename` and introspection
  meta-types, well-formedness.
- `GraphQL.Validation`: the spec rules a client can check. Start with the rules that catch
  authoring mistakes; a full conformance validator can follow.
- `GraphQL.Response` (name it for the response, not for a server executor): the
  `{ data, errors, extensions }` envelope, error paths (`string | int` segments), locations,
  custom scalar decoding, and the distinction between a *request error* (no data) and a *field
  error* (partial data with a propagated null).
- `GraphQL.Protocol.Http`: request JSON, `Accept` and `Content-Type` selection, status
  classification, and the legacy-`application/json` fallback.
- `GraphQL.Protocol.Sse`: the SSE subscription event payloads (`next`/`complete`/`error`), the
  `text/event-stream` framing, and the SSE-specific POST mapping.
- `GraphQL.Protocol.Ws`: the `graphql-transport-ws` message codec, the connection/operation
  state machine, the subscription handle, and the pure queue and pull model behind it
  (`GraphQL.Protocol.Ws.Pull`: a bounded queue per subscription, a typed overflow outcome, and
  the active register a reconnect resubscribes from); no transport and no loop.
- `GraphQL.Protocol.Multipart`: the pull-style `multipart/mixed` incremental response reader
  (boundary extraction, part framing, typed diagnostics, `readResponse`, and the `merge`
  convenience over `GraphQL.Incremental`) and the multipart incremental POST mapping and
  response classification.
- `GraphQL.Protocol.Operation`: the parameterized operation bundle (`Operation (Vars)`: a
  document or canonical text, an optional operation name, a typed variables encoder) and the
  helpers that compose it with `GraphQL.Protocol.Http`'s `Request` and `postRequest`.
- `GraphQL.Incremental`: the pure merge for `@defer` / `@stream` payloads, independent of any
  particular transport.

The response decoder must preserve partial data. A client that turns any `errors` array into a
thrown failure loses the value GraphQL deliberately returns. The result type must also keep the
three states of `data` apart — absent (a request error), explicit `null` (execution produced a
null root), and a value — because `Option α` collapses the first two. Model it as
`data : Data α` with `absent | null | value α`, alongside `errors` and `extensions`, and leave
the "when are errors fatal" policy to the caller.

### 4.2 Schema and validation

The schema is loaded from a pinned SDL snapshot or converted from an introspection result
(`GraphQL.Schema.Introspection.fromIntrospection`). Validation is a pure function
`Schema -> Document -> Array Error`. Two consumers: the code generator (fails the build on an
invalid operation) and the runtime entry point for dynamically composed documents.

### 4.3 Typed operations and code generation

Two viable designs:

1. **Generate from the operation text** (recommended). Author the operation as GraphQL text;
   a Lake executable parses it, validates it against the pinned schema, resolves the response
   shape including aliases, fragments, and `@skip`/`@include`, and emits a Lean type plus a
   decoder per operation. This is the "typed document node" approach.
2. **Generate from schema types alone.** Cheaper, but it cannot model runtime-conditional
   fields. A field under `@skip(if: $x)` is absent from the response, so a decoder built only
   from the schema type is wrong. It also cannot see aliases.

The generator must therefore see the *document*, not just the schema. That is the single most
important design decision in this layer.

Output shape per operation:

```lean
structure GetRepository where
  repository : Option Repository

structure Repository where
  id : String
  name : String
  issues : IssueConnection
```

with a generated `decodeGetRepository : Json -> Except DecodeError GetRepository`. Aliases are
the field name; nullability comes from the schema plus the operation's own directive structure;
interfaces and unions decode by `__typename`; custom scalars go through a caller-supplied
decoder table.

Generated code is checked in, alongside the schema snapshot, so the build does not require
network access and a schema change is a reviewable diff. That mirrors the way `sc-http-lean`
treats pinned fixtures.

The generator itself can be a Lake executable that imports the library's own parser and
validator. That dogfoods the core and avoids a second implementation in another language. An
elaboration-time quotation macro arrived later as an additive front end (`gql%`, in `meta/`),
reading the schema from a generated schema-fact module rather than parsing SDL at elaboration;
the generator remains the executable that renders the checked-in declarations.

### 4.4 Protocol

`GraphQL.Protocol.Http` and `GraphQL.Protocol.Sse` are the pure mappings over the pure
`Http.Value` vocabulary — `Method`, `Header`, `Status`, `Url`, `Query`, and the
`Request`/`Response` values — with the raw query component preserved for GET, and the SSE mapping
binding `Accept: text/event-stream` to its own POST request; `GraphQL.Protocol.Ws` is the pure
`graphql-transport-ws` message codec and connection state machine, with no transport and no loop.
`GraphQL.Protocol.Operation` binds a document (or canonical text), an optional operation name, and
a typed variables encoder into the `GraphQL.Protocol.Http.Request` that `postRequest` sends.
They use the pure `Http.Value` vocabulary; the `Http.Wire`
surface is permitted where a codec's constants are needed, but the mappings perform no HTTP
wire framing. They import no `Http.Session`, `Http.Engine`, or transport adapter. A client
adapter converts its GraphQL request to the `Http.Request` these mappings produce and runs a
received `Http.Response` through `classifyResponse`; a server adapter builds an `Http.Response`
through `responseFor`. Turning a received `Http.Request` back into a GraphQL request is a
separate item, not part of this module.
Using the pure HTTP core here is deliberate: it is already the shared HTTP model, and naming it
does not imply a transport.

A POST request:

```text
POST /graphql
Content-Type: application/json
Accept: application/graphql-response+json, application/json;q=0.9
{ "query": "...", "operationName": "...", "variables": { ... }, "extensions": { ... } }
```

GET is optional and carries the same parameters form-encoded in the raw query component. The raw
component is preserved so the adapter, not this mapping, owns routing. A GET is refused for a
mutation based on the *selected operation*, before execution; the server answers 405.

Response classification is by media type together with status, not status alone:

- a GraphQL media type is a GraphQL result even at 4xx, so a request-error envelope is not
  discarded for its status;
- `294 Partial Success` is a status-table case, not the definition of partial data; the envelope
  decides that;
- a legacy `application/json` response may use 200 for a request error, so its body must still be
  inspected, but arbitrary non-200 JSON is not treated as a GraphQL response;
- a response without a GraphQL media type and with a non-2xx status is an HTTP or intermediary
  failure.

### 4.5 Protocol-specific clients are out of scope

A client for a particular service — GitHub or any other — belongs in its own repository, above
this package. This package supplies the language, schema, validation, response, protocol, and
transport seams; it does not ship service policy such as authentication, a pinned service
schema, generated operations, or a rate-limit governor.

A downstream client is then a thin layer: its own schema snapshot and generated operations, a
classifier for its errors and limits, and a transport configuration. That keeps this package
pure GraphQL and lets each service's policy live where its users are. The examples in this note
use a service client only to motivate a generic layer.

## 5. Executor loops: what is intrinsic, what is caller-owned

The question is best answered by naming who owns each loop.

| work | is it a loop? | where it belongs | what the library exposes |
| --- | --- | --- | --- |
| Send one operation | No | Caller, via a transport | `send : Operation -> IO (Except Error Result)` |
| HTTP retry, redirect, connection reuse | Already implemented | `sc-http-lean` `Http.Client` policy and transport clients (`TransportStd.Client`, `TransportLeanin.Client`/`Standalone`/`OriginPool`) | Nothing new |
| GraphQL semantic retry and rate-limit backoff | Bounded loop | Client layer, with injected sleep and clock | Pure `retryDecision`, `rateLimitDecision` |
| Pagination over `pageInfo` | Yes, caller-driven | Caller | Pure `nextPage?` / `Page` value |
| Subscriptions | Intrinsic message loop | Adapter, caller-owned | Protocol state machine and a pull handle |
| Incremental delivery | Intrinsic read loop | Adapter | Pure merge plus a pull handle |
| Concurrency limit for secondary limits | Scheduler-shaped | Downstream client on LeanIn | An `acquire`/`release` seam |
| Batching / request coalescing | Queue-shaped | Not in v1 | Aliases in a document |

### 5.1 The seam to copy

`Http.Session.Transport` is already the right shape for the request/response case: one value
in, one value out, the adapter's own typed failure preserved, no runtime imported. A GraphQL
transport is the same thing one level up.

For streaming, `Http.Session.StreamHandle` is the precedent: `streamId?`, `await`, `cancel`,
`deadline`, and an `unprocessed?` predicate that binds evidence to the stream. The landed GraphQL
subscription handle has the shape `subscribe`, `pump`, `pull`, `cancel`, `reconnect`, and
`close`: the caller's loop pumps the connection's single receive and pulls each subscription's
queued results, and a caller-triggered `reconnect` opens a fresh connection and resubscribes the
active operations as fresh subscriptions. The library still never owns a thread, a timer, or an
executor.

### 5.2 Streaming is the only genuinely loop-shaped protocol

Subscriptions are a first-class GraphQL operation type. The GraphQL specification defines
`CreateSourceEventStream` and `Subscribe`, and is deliberately delivery-agnostic: it specifies
the response stream and each payload on it, but intentionally no acknowledgement, buffering,
resend, or other quality-of-service behaviour. The GraphQL-over-HTTP specification, which maps
one request to one HTTP response, notes that subscriptions are beyond its scope. The de-facto
WebSocket protocol is `graphql-transport-ws` (a community protocol, distinct from the older and
deprecated `subscriptions-transport-ws`): `connection_init` → `connection_ack`,
`subscribe` → `next`* → `complete`, with `ping`/`pong` and error termination. That is a state
machine over messages, and `sc-http-lean` already carries the whole WebSocket layer:
`Http.WebSocket.Handshake` renders the upgrade with `Sec-WebSocket-Protocol` and validates the
peer's exact echo, and the direct `WebSocketStd.Client` and `WebSocketLeanin.Client` APIs expose
`connect`, `sendText`, `receive?`, and `close`, with subprotocol negotiation
(`Config.subprotocol`), message and fragment bounds, automatic pong replies to WebSocket control
pings, and a bounded, idempotent close handshake, under the `Http.Client` policy with
`TransportStd.Client` or `TransportLeanin.Client`. The JSON message codec and the protocol state
machine live in the pure `GraphQL.Protocol.Ws` core, and `packages/transport-ws-std` drives them
over `WebSocketStd.Client` and `packages/transport-ws-leanin` over `WebSocketLeanin.Client`, each
on a caller-owned loop; the queue-backed pull handle is landed over both (`GraphQL.Protocol.Ws.Pull`,
driven by `TransportWsStd.PullHandle` and `TransportWsLeanin.PullHandle`).

Control-frame pings are answered inside the client and are not surfaced: the application-visible
`Message` is text, binary, or close. That split is correct for this protocol. RFC 6455 requires
the pong, while `graphql-transport-ws` defines its own JSON `ping`/`pong` messages for liveness,
which the state machine handles over `sendText` and `receive?`. The client cannot initiate a
control ping or observe inbound control frames; neither is needed here, and a transport-level
keepalive independent of the GraphQL protocol would be a separate feature, not a gap in this one.

Both clients expose the same application boundary, so one pure codec and transition function
serves both: inbound is a `String` (text) or `Json` message plus a clean end or a driver-classified
failure, and outbound is a rendered protocol `Message`; the driver maps these to its transport's
frames. Both accept application close codes 3000–4999, so the protocol's 4400-series codes
are available, and both answer control pings below the machine. The drivers are not identical,
and the difference stops at the driver: `websocket-leanin` offers `receiveWith?` with a per-call
stop token and deadline, while `websocket-std` exposes only `receive?`, with `Config.readDeadline`
and `Config.transport.cancel` fixed at connect. Keep three cancellations apart: `complete`
cancels one GraphQL operation, stopping a pending receive is a driver capability that may leave
the connection usable, and `close` ends the connection.

The right implementation is:

1. a pure transition from `(state, inbound)` to `(state, effects)`, where inbound is a decoded
   protocol message, a local command, a terminal event, or an ACK-deadline expiry;
2. a thin driver that renders each `send Message` effect through `sendText`, performs `close`,
   schedules the ACK deadline, and serializes its expiry with received messages;
3. a pull handle for the application over a queue the driver fills (landed as
   `GraphQL.Protocol.Ws.Pull` with the two adapters' pull handles).

Keep the timer algebra narrow for v1: an ACK deadline tied to the current handshake, not generic
timer registration or a heartbeat policy. The machine decides what expiry means; the driver owns
the clock.

One receive owner per connection. The clients answer control pings only while a read is being
pumped, so a pull handle alone provides neither idle liveness nor multiplexed progress: the
driver must keep one receive outstanding and queue what it delivers. Do not promise independent
progress for several subscriptions without that pump and an explicit queue policy; the landed
pull handle supplies both, with a queue capacity fixed per subscription at registration (default
64), a typed overflow outcome that terminates the subscription after its queued results drain,
and no blocking and no eviction of earlier results.

Incremental delivery is the same shape: a stream of JSON payloads, each merged into the prior
response tree. The merge is pure and testable; the read loop belongs to the adapter. Both cores are built as items T2 (WebSocket) and T2b (SSE/incremental) over that pure-merge shape;
the WebSocket adapters over `WebSocketStd.Client` (T3a) and `WebSocketLeanin.Client` (T3b) landed,
and the SSE/incremental adapter landed as item T5 over the `TransportLeanin.Client.openStream`
`.streaming` seam and `Http.Sse.Parser`.

### 5.2.1 The transport choice is not an HTTP/2 question

WebSocket (RFC 6455) runs over HTTP/1.1 through the `Upgrade` handshake and is the dominant
subscription transport. Running it over HTTP/2 needs the RFC 8441 extended `CONNECT`, which few
deployments use. Server-Sent Events (`text/event-stream`) run over both HTTP/1.1 and HTTP/2.
HTTP/2 changes efficiency, not possibility:

| transport | HTTP versions | client to server after the request | multiplexing | cancellation |
| --- | --- | --- | --- | --- |
| WebSocket, `graphql-transport-ws` | 1.1 via Upgrade; 2 only via RFC 8441 | yes, full duplex | many operation ids per socket | close frame or socket |
| SSE, `graphql-sse` | 1.1, 2, 3 | no | h2 streams; on h1 one connection per stream | close the request; RST_STREAM on h2 |
| `multipart/mixed`, `@defer`/`@stream` | 1.1 chunked, 2, 3 | no | h2 streams | close the request; RST_STREAM on h2 |

The HTTP/1.1 cost is connection count: a browser caps connections per origin, so one SSE stream
per subscription competes with ordinary requests. HTTP/2 removes that cap and gives per-stream
cancellation. Neither changes the subscription state machine; it changes only which adapter
carries it.

SSE deserves its own note because its asymmetry is the opposite of WebSocket's. On the client it
is a fallback: half-duplex, one request per operation in the common mode, no connection
handshake, but it passes proxies that block `Upgrade` and works over HTTP/2 and HTTP/3. On the
server it is cheaper than WebSocket: an ordinary streaming HTTP response, so it needs no `101`
handover and can be built on `Http.Server.Handler` before a WebSocket server exists. It is not
standardised for GraphQL subscriptions; like `graphql-transport-ws` it is a community convention,
so it stays behind the same transport seam. The HTTP primitive now exists in sc-http-lean
(`Http.Sse.Parser`: the event-stream parser with its reconnection state). The streaming exchange
is the `TransportLeanin.Client.openStream` `.streaming` seam under the `Http.Client` policy; the
GraphQL SSE and incremental-delivery core landed as item T2b over that seam, and the adapter
landed as item T5 in `packages/transport-sse`, where a caller close of an open stream is observed
promptly by the loopback peer before the exchange deadline and a fresh reconnect carries
`Last-Event-ID`. The incremental check drives the same stream seam directly, and the integration
check drives `Http.Client` with `TransportStd.Client`.

### 5.2.2 Capability differences are contract-visible

LeanIn is the primary path and may offer more than the portable backend. Make the difference
visible, not silently emulated:

- Prefer absence over a flag. The std driver simply does not expose controlled receive; a caller
  cannot accidentally depend on it. Use an optional operation plus a typed refusal only where a
  runtime-selected backend must present one interface, and let the operation's presence be the
  discoverability rather than maintaining a second capability table.
- No general capability registry in v1. Keep the three behaviours distinct: stopping a pending
  receive, cancelling a GraphQL operation with `complete`, and closing the connection.
- The contract matrix has one row per observable behaviour and one column per driver. Every cell
  is either the promised behaviour or the named refusal, and each has a scenario. A refusal row
  is paired with the behaviour working on the other driver, so the absence assertion has an
  affirmative control in the same run.
- Documentation advertises a behaviour only in the column that promises it; the std column
  advertises its refusal.

The core stays runtime-free and depends on neither driver, so another environment implements the
small host surface (`connect`, `send Message`, `receive`, `close`) and brings only the operations
it actually supports.

### 5.3 Retry semantics are not HTTP retry semantics

This is a concrete integration problem, not a philosophical one.

`sc-http-lean` decides replay with `Http.Policy.Retry.isIdempotent`, which is a property of the
HTTP method:

```lean
def isIdempotent : Method → Bool
  | .get => true
  | .head => true
  | .put => true
  | .delete => true
  | .post => false
  | .patch => false
```

GraphQL always POSTs, including for queries. So a GraphQL query sent through the session will
not be replayed even after a failure that provably wrote nothing — a refused connection, for
example. Conversely, a mutation must never be replayed blindly, because the server may have
executed it before the connection failed.

Idempotence here is a property of the *operation kind*, not the HTTP method. Three options:

1. send queries as GET — the specification allows it, but a service may document it only for
   introspection, so it is a compatibility bet;
2. add a replay-safety annotation to `Http.Request` — a change to `sc-http-lean`, useful beyond
   GraphQL;
3. run the GraphQL layer's retry around a session configured with `maxAttempts := 1`, so the
   GraphQL layer decides and the session only carries bytes.

For a first client, option 3 is the least invasive and the most explicit, but it is not enough
on its own. `maxAttempts := 1` still follows redirects: the session hands a followable response
to the redirect driver, so a 307/308 replays the POST body and a 301/302/303 drops it. Set the
redirect cap to zero as well when promising one exchange. The buffered replay path also gates
on the request method even when the classifier says `.unprocessed`; only the multiplexed stream
path can bypass that gate, using handle-bound evidence. Keep transience separate from proof of
non-processing: an ambiguous write or read failure is not proof.

If semantic retry is enabled above the session, it must use the actually selected operation,
preserve partial results by default, and share one absolute deadline and cancellation across
attempts and backoff. GET is a useful opt-in, not a compatibility baseline. A future per-request
replay-safety annotation could fix transport-owned replay for POST queries, but it cannot
interpret GraphQL response errors.

### 5.4 Server-side reuse and the role-neutral core

The client comes first, but the language, schema, validation, response envelope, and protocol
vocabulary are the same on both sides, so they are role-neutral from the start. A future server
adds an executor; it does not get a second model.

| module | client use | server use |
| --- | --- | --- |
| `Language` | parse authored operations | parse and validate received documents |
| `Schema` | codegen input | validation and execution input |
| `Validation` | fail the codegen build | validate each request |
| `Response` | decode | produce |
| `Protocol.Http` | encode request, classify response | build response (encode); request decode is a separate item |
| `Protocol.Ws` | client side of the messages | server side of the same messages |
| value coercion | encode variables | coerce variables, arguments, and inputs |

Role-specific, kept out of the core:

- the driver and its runtime: a client loop versus a per-connection server loop;
- the executor, resolvers, introspection execution, and subscription source streams;
- server policy: persisted documents, batching, cost limits, and authorization.

Rules that keep the door open:

- Name by the protocol, not the actor: `GraphQL.Response`, `Protocol.Http`, and one WebSocket
  `Message` vocabulary with direction validation, not `ClientMessage` / `ServerMessage`.
- The HTTP codec is request encoding (POST/GET), response encoding, and response
  classification. The client transport calls the request encoder and the response classifier;
  a server handler builds the response through `responseFor`. Decoding a received `Http.Request`
  into a GraphQL request is a separate item, not built here.
- The subscription machine's effects stay abstract (`send Message`, `close`, `deliver`,
  `armAckDeadline`), so a server driver sends `next` and `complete` through the same vocabulary.
  No client handle in the machine.
- Code generation lives in its own package, so a server can depend on the core without pulling
  the generator.
- Keep the schema model complete: interfaces, unions, input objects, defaults, directives, and
  `@oneOf` are execution inputs, not client decorations. SDL is the source of truth; decoding
  introspection JSON is a convenience, not a lossless substitute, because introspection does not
  carry every applied directive. A server must be able to produce introspection; a client may
  encounter it.

What a server needs and does not have today, tracked in `sc-http-lean` rather than here:

- `sc-http-lean#79`: a server-direction WebSocket frame codec (masked inbound decode, unmasked
  outbound encode). `Http.WebSocket.Frame` is explicitly client-side; its decoder refuses masked
  input and its encoder always masks. The message layer is not reusable unchanged either: its
  header preflight calls the same client-direction decoder and refuses a masked frame before the
  payload arrives. The same issue carries server handshake validation and `101` response
  rendering, where `Http.WebSocket.Handshake` today only renders a client request and validates
  a client's response;
- `sc-http-lean#80`: a server handler outcome that can hand the connection over on `101`.
  `Http.Server.Handler` returns a response and has no takeover path, so the adapter cannot stop
  HTTP framing and give the bytes to a WebSocket server. The draft adapter confirms the gap: it
  refuses every informational status before writing a response byte;
- `sc-http-lean#81`: the `http-server-leanin` WebSocket server adapter that ties the frame codec,
  handshake, and handover into a serving path.

A GraphQL server is then an `Http.Server.Handler`, or the existing `BufferedHandler` that
collects bounded request bytes, on top of those pieces, not a second HTTP server. Neither handler
type belongs in this package's core. None of this is built now; the point is that the client work
does not preclude it.

## 6. Integration facts from `sc-http-lean`

These are the constraints the new package must respect, verified in the `v0.33.0` tree:

| fact | consequence |
| --- | --- |
| Library sources are ordinary files, not `module` files | New files that import `Http` must also be ordinary. Ordinary files may import `module` files, so a LeanIn adapter written as ordinary is fine. |
| The library target imports no `LeanIn` and no `Std.Async` | Keep the GraphQL core dependency-free the same way. A LeanIn adapter is its own package. |
| `Http.Session.Transport` is the single-exchange seam | The GraphQL transport mirrors it. |
| The `Http.Client` policy carries the `TransportLeanin.Client.openStream` `.streaming` seam (`Http.Sse.Parser`) and the `TransportStd.Client` request/response seam; `transport-curl` is not used | Incremental delivery and SSE use the LeanIn `.streaming` seam; request/response uses `TransportStd.Client` or `TransportLeanin.Client`. |
| `WebSocketStd.Client` and `WebSocketLeanin.Client` expose `connect` / `sendText` / `receive?` / `close`, with `Config.subprotocol` and an exact-echo handshake check, under the `Http.Client` policy | The `graphql-transport-ws` adapter is a JSON codec plus a state machine, not new transport work. |
| JSON is `Lean.Json` (`Json.parse`, `Json.compress`, `ToJson`/`FromJson`) | No new JSON dependency. It is a whole-document parser; incremental or multipart parsing needs a byte-level reader. |
| `ScCrypto.sha256` and `base64` exist | A persisted-operation hash or an `@defer` multipart boundary helper can reuse them. |
| Lean `v4.35.0`, `transport-leanin` pins LeanIn `v0.34.1` (`8fd028e`) and `sc_tls` `v0.9.0` (`d6496a8`) (measured at the current release; the `v0.13.0` tree pinned LeanIn `v0.9.1`) | The new repo must pin the same toolchain; do not track `main` of a sibling. |

The last row matters because the local checkouts are ahead of their release tags in places. Every
dependency should be a tag, and the generated code should record which schema snapshot produced
it.

## 7. What is genuinely hard

1. **Code generation, not parsing.** Resolving an operation's response shape through fragments,
   aliases, interfaces, and conditional directives, then emitting a decoder that is correct for
   partial data. This is where most of the effort and most of the bugs will be.
2. **Error and partial-data semantics.** `data: null` versus absent, request errors versus field
   errors, null bubbling already performed by the server, and error paths that mix field names
   and list indices.
3. **Rate-limit behaviour.** A service's primary limit can arrive as HTTP 200 with errors; its
   secondary limit can arrive as 403 with `retry-after`; and concurrency limits mean a client
   that fans out needs a governor, not just a backoff.
4. **Streaming, if and when it is needed.** Cancellation, backpressure, reconnection, and
   resubscription are protocol design, not GraphQL parsing.
5. **Schema drift.** A large service schema changes; a pinned snapshot plus a regeneration diff
   is the only maintainable answer.
6. **Generated-code volume.** Generate only the types reachable from the shipped operations.
   Generating a whole large schema would be a large, slow build for no benefit.

Not on the list: the language, the HTTP mapping, or the document model. Those are
well-understood and small.

### 7.1 How code generation works in Lean

Status: the generator covers query, mutation, and subscription operations (one selected by
name from a multi-operation document, or a sole anonymous operation under the requested name)
over the built-in scalars, enums (open output decode, closed input encode), caller-mapped
custom scalars, input objects
with presence-aware variable encoders, list and nested variable types, aliases, inline and
compatible named fragments, parameterized fragments with spread-site argument binding (the
draft fragment-arguments syntax), abstract interface/union selections (with an injected
`__typename` and a `__typename`-discriminated sum type plus an `other` fallback), and
executable directives - `@include`/`@skip` conditions on fields, inline fragments, and
fragment spreads (literal conditions resolved at generation, variable conditions combined
into presence), custom directives on the operation, fragment definitions, fields, spreads, and
inline fragments preserved in `gqlDocument`, `@defer`/`@stream` refused as shape-changing, and
unsupported placements refused; it emits a shared schema vocabulary module per schema (presence
and array helpers, enums, input objects, mapped-scalar aliases), operation modules that import and
reference it with each operation's types, decoders, variable encoder, variables builder,
`Operation` binding, request helper, and `gqlDocument` text, with a large schema's vocabulary
limit-able to the types reachable from the selected operations. Fourteen fixtures with their
generated modules and check files are tracked under `fixtures/codegen/` and `tests/codegen/`
(and the tracked shared schema vocabulary modules `GeneratedSchema`,
`GeneratedAbstractSchema`, `GeneratedDirectivesSchema`, `GeneratedSubscriptionSchema`, and
`GeneratedGitHubSchema`), including
`get_user_card.graphql`/`GeneratedUserCard.lean`/`CheckUserCard.lean` for parameterized
fragments, `anonymous_event.graphql`/`event_added.graphql`/`multi_operation.graphql` for
operation selection and subscriptions, and
`directives_schema.graphql`/`directives.graphql`/`GeneratedDirectives.lean`/`CheckDirectives.lean`
for directives), as is the tracked GitHub schema snapshot
(`fixtures/codegen/github-schema.graphql`, provenance and the scalar mapping in
`fixtures/codegen/github-schema.md`) with generated GitHub query and mutation operations. The
broader design in this section is the intended full-generator direction; at the CG4 sweep
the corpus harness classified 278 tracked spec-corpus cases (75 generated and rendered, 203
refused with a recorded stage, category, and diagnostic, 8 sampled generated modules compiled).
After the directive coverage the same sweep measures 278 classified, 0 unhandled, 128
generated and rendered (8 of 128 sampled modules compiled, all 8 ok), and 150 refused (133
anonymous/multiple operations, 16 model-build other - 11 `@defer` refusals and 5
empty abstract selections, and 1 validation other on the outside-spec
`experimental_disableErrorPropagation` fixture). G8 re-measured and re-pinned the records; the
remaining unsupported features are listed in `tests/codegen-corpus/README.md`. The generator
does not map transports.

Generation is an ordinary Lean program, not a macro. A Lake executable in its own package
(`codegen`) imports the core's parser, schema model, and validator, reads the pinned SDL
and the authored operations, and writes Lean source: its `vocabulary` subcommand emits the
shared schema vocabulary module (optionally reachability-limited to a set of operations) and
its `operation` subcommand emits one operation module against a named vocabulary module. The generated files are checked in; the
runtime client never parses GraphQL, never sees the schema, and does not depend on the generator.

```mermaid
flowchart LR
  A["schema.docs.graphql + operations"] --> B["Language: parse"]
  B --> C["Schema: type system"]
  C --> D["Validation"]
  D --> E["selection tree"]
  E --> F["emitter"]
  F --> G["generated Lean"]
  G --> H["lake build"]
```

Why an executable rather than a `gql%` macro for generation: the schema is a large external
input, the output must be inspectable and diffable, and elaboration-time file reads make
incremental builds and error reporting worse. The `gql%` macro (M4, `meta/`) is additive: it
parses and validates a raw-string document against a generated schema-fact module at elaboration
and, in its command form, elaborates the same generator's declarations into the invoking context.

Why not a type-level schema: a large service schema is cyclic; indexing selections by type-level
names would make inference and compile times worse, and mutation inputs are deep. Generated
ordinary types give the same field-level checking with none of that.

What one operation generates (the example below is target design; the landed generator emits a
shared vocabulary module in its own namespace with `GqlPresence`, shared array/presence
helpers, `GqlEnum_<Name>`/`GqlDecodeEnum_<Name>`/`GqlEncodeEnum_<Name>`,
`GqlInput_<Name>`/`GqlEncodeInput_<Name>`, mapped-scalar aliases with their decoders/encoders,
and a string-wrapper structure for an enum exceeding the inductive constructor limit; and, in
`namespace Generated_<Operation>`, `GqlObject_<n>`, `GqlVariables_<Operation>`,
`GqlBuildVariables_<Operation>`, `GqlDecode_<Operation>`, `GqlEncodeVariables_<Operation>`,
`GqlOperation_<Operation>`, `GqlRequest_<Operation>`, the public `GqlAbstract_<id>` sum type
(with a private `GqlDecodeAbstract_<id>` decoder), and a `gqlDocument : String` binding, with
operation modules importing and opening the shared vocabulary module):

```lean
namespace GraphQL.Generated.GetOrder

def document : String := "query GetOrder($id: ID!) { order(id: $id) { ... } }"

structure Order where
  id : String
  total : String
  items : LineItemConnection

structure LineItemConnection where
  nodes : Array LineItem
  pageInfo : PageInfo

def decodeOrder : Json → Except DecodeError Order := ...

end GraphQL.Generated.GetOrder
```

The decoder calls a small hand-written helper library in the core (`field`, `index`, `asString`,
`asArray`, ...) that carries the JSON path, so a decode failure names where it happened. That
library is tested once; the generated code is only the composition.

Lean-specific decisions:

- One output structure per selection path, not per schema type. Emit leaf-first and do not
  deduplicate structurally yet. The output selection graph is finite, so it is acyclic by
  construction; the deterministic name is the operation plus the response-key path, and a
  fragment used twice may be duplicated. Input types are different: Lean 4.35 accepts
  self-recursive and mutual structures, so recursive input objects need no special encoding.
- GraphQL names are ASCII, but Lean identifiers collide. `«type»` works, including as a field
  (verified on 4.35.0), but `«mk»` collides with the generated constructor. Keep an explicit
  wire-key-to-field mapping per structure, reserve `mk`, and resolve any remaining collision
  deterministically rather than relying on escaping alone. (The landed slice instead uses a
  uniform `gql_` prefix; the escaping discussion is design rationale for the full generator.)
- Nullability is a total mapping: `T!` → `T`, `T` → `Option T`, `[T!]!` → `Array T`,
  `[T]!` → `Array (Option T)`, `[T!]` → `Option (Array T)`,
  `[T]` → `Option (Array (Option T))`.
- `@skip` / `@include` with a literal condition are resolved at generation. With a variable
  condition the field can be absent at runtime, so its type becomes `Option` even when the
  schema type is non-null. Merge selections by response key and applicable concrete type before
  deciding conditionality, and distinguish an unselected field from a selected nullable one; a
  missing required field is a decode error, not null.
- Abstract types get a collision-free `__typename` injected into the document text and decode to
  a sum type of the selected possible types plus `other` carrying the common fields and the
  typename, so a schema addition does not fail every decode.
- Enums get one constructor per known value plus `other (raw : String)` for output. The fallback
  is output-only; an input enum stays closed, because sending an unknown value is not useful.
- Custom scalars are explicit. The caller supplies a mapping (each scalar: name, Lean type,
  decoder, encoder, and optionally the `import` module providing the mapped type or
  expressions): the executable takes an optional JSON mapping file and the `Codegen` library
  takes the same mapping as configuration; an unmapped scalar is a generation error, not a
  silent `String`.
- Input objects need a presence rule, and derived JSON cannot supply it: `ToJson`/`FromJson` map
  both `none` and `some none` to `{"x":null}` and map absent and null back to `none`. Generate
  presence-aware encoders for every omittable nullable input, including variable and input-field
  defaults; a non-null field with a default may be omitted but may not be null.
- Generate a typed operation value, including its variables encoder, positional variables
  builder, `Operation` binding and request helper, and its document text, so a consumer does
  not assemble the request by hand.
- The document text is embedded as canonical printed text. The printer's stability is therefore
  part of the contract.

Generated code is checked in with the schema snapshot and the generator configuration; the
intended check runs the generator and fails on a diff (no CI workflow is tracked yet). A schema
change becomes a reviewable patch.

## 8. Staged delivery

Before any of this, one spike proves the two risky seams end to end. Use a small,
service-neutral schema and a generated operation, not a hand-written happy-path decoder:

1. Generate the operation's types and decoder; round-trip it through `sc-http-lean`'s
   `TransportStd.Client` or `TransportLeanin.Client.Standalone` to a loopback peer over one
   bounded exchange.
2. Include an alias merged through a fragment, a variable-controlled nullable field, an omittable
   input with a default, and partial data whose error path contains a list index.
3. Include a modern-media-type 4xx request-error envelope and a redirect that is observed but not
   followed.

That spike answers the only questions that can invalidate the design: whether the schema model
and generator are expressive enough for a real operation, whether the transport seam keeps HTTP
concerns out of the core, and whether one exchange really stays one exchange.

Then, in order:

| stage | outcome | depends on |
| --- | --- | --- |
| L1 | Language: AST, lexer, parser, printer, canonical text | — |
| L2 | Schema: SDL parser, type model, well-formedness | L1 |
| L3 | Validation of operations against the schema | L2 |
| L4 | Response envelope, errors, paths, scalar decoding | — (the envelope and decoder helpers do not consume the AST) |
| L5 | GraphQL-over-HTTP request/response mapping | L1, L4, `sc-http-lean` |
| L6 | Code generation for operation types and decoders | L2, L3, L4 |
| L7 | Pagination helper and connection types | L4 |
| L8 | Streaming: `graphql-transport-ws` state machine, handle, and queue-backed subscription pull handle, landed over the direct `WebSocketStd.Client` and `WebSocketLeanin.Client` adapters | L1, L4, WebSocket transport |
| L9 | Incremental delivery merge (landed) and `multipart/mixed` reader (landed) | L4, streaming transport |

L1–L7 are the library. A protocol-specific client is a separate repository on top of it, not a
stage here. L8–L9 are optional.

Deferred until there is demand: resubscribe-on-reconnect for the SSE path (its caller-triggered
fresh open carries `Last-Event-ID`), macros, pagination conventions, and the server WebSocket
integration.
None is needed to settle the core contracts.

If a server-side subscription path is wanted before the WebSocket server exists, SSE is the
cheaper first step: it is an `Http.Server.Handler` with a streaming body, not a `101` takeover.

## 9. Open questions

- Should operations be authored as GraphQL text and generated, or built with a Lean DSL and
  printed? Text plus generation is cheaper and keeps the schema as the source of truth; a DSL
  is more pleasant for small dynamic queries. Pick one for v1 and do not maintain both.
- ~~Does the protocol layer assume `application/graphql-response+json` on the first response, or
  fall back to inspecting the body whenever the media type is absent?~~ Resolved (L5):
  classification is driven by the response's declared media type. An absent or unsupported
  `Content-Type` is an HTTP failure with no body sniffing, and only a declared
  `application/json` at 200 is decoded.
- ~~Is the LeanIn driver first-class and the std driver maintained only for the operations it
  advertises, or are both held at parity?~~ Resolved: the LeanIn carriers are first-class for
  every long-running exchange (WebSocket subscriptions, SSE and incremental delivery, the
  service-model client). The std carrier is kept only for the simple request/response operations
  it advertises (`packages/transport-ws-std`, the integration check): `Std.Async` has no prompt
  client-socket close, so an open stream there drains to the exchange deadline and cannot
  express caller-driven cancellation.
- Where does a downstream consumer's concurrency governor live? A service-wide budget is not a
  per-client semaphore, so that seam belongs to the consumer, not this package.

## 10. Verified core

The hand-written pure core carries kernel-checked invariants, not only executed checks. The
proofs live under `GraphQL/Proofs/`, import the implementation modules, and are built by
`lake build`; no runtime code depends on them. The allowed axioms are `propext`, `Quot.sound`,
and `Classical.choice`; no `sorryAx` or other axiom is admitted.

What is proved, once its implementation lands:

- **Language.** On the canonical AST, parsing a printed document yields a document that prints
  to the same text, and every canonical print is accepted by the parser. Source positions and
  block-string spelling are deliberately outside the canonical AST.
- **Schema.** A well-formed schema resolves every field and argument type reference, and every
  declared interface implementation is compatible.
- **Validation.** A validated operation selects only fields declared on its parent type, uses
  only variables it declares, and has an acyclic fragment graph.
- **Response.** A successful decode is sound for the JSON it accepted (a string decoder accepts
  only a JSON string, a list decoder only an array, and so on), and a failed field decode
  reports a path ending at the failing key.
- **HTTP.** A mutation that the request uniquely selects is never encoded as a GET request; a
  request that selects no unique operation is not guessed at and is left to the caller's
  validation. A GraphQL media type with a 4xx status classifies as a GraphQL result rather than
  an HTTP failure.

Implementation items keep the definitions the proofs cite public and total. A helper written as
`partial` is outside the proof surface, or is rewritten before its proof item starts. A proof
item does not edit an implementation module; a missing lemma is a plan question, not a local
change.

What is not proved, and stays executed-check evidence: the parser's totality over arbitrary
Unicode (the canonical subset is proved), the code generator's output (a generated decoder is
checked by compiling and decoding recorded responses), the transport adapters (loopback peers),
and anything that depends on a real clock, socket, or peer. A generated decoder is not a theorem.

## 11. Work items

The fenced block below is the plan of record for the current work DAG. It is not a substitute
for an item's own plan, ledger, or journal; those stay outside the repository.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#user",
      "reason": "Use the pure Http.Value and Http.Wire core in the protocol mappings; import no session, engine, or transport adapter.",
      "changes": [
        {
          "item": "L5",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "POST and GET request encoding checks",
            "mutation-over-GET refusal",
            "Accept negotiation and 294, modern-4xx, and legacy-JSON classification",
            "request and response round-trip"
          ],
          "to": [
            "POST and GET request encoding checks",
            "mutation-over-GET refusal",
            "Accept negotiation and 294, modern-4xx, and legacy-JSON classification",
            "request and response round-trip",
            "the protocol module imports only the pure `Http.Value` and `Http.Wire` surfaces, not `Http.Session`, `Http.Engine`, or a transport adapter"
          ]
        },
        {
          "item": "L5",
          "field": "outcome",
          "kind": "criterion",
          "from": "The four role-neutral GraphQL-over-HTTP mappings implement POST and GET, negotiate the response media type, classify status and media type together, and refuse a mutation over GET.",
          "to": "The four role-neutral GraphQL-over-HTTP mappings implement POST and GET over the pure `Http.Value` request and response types, negotiate the response media type, classify status and media type together, and refuse a mutation over GET; they import no session, engine, or transport adapter."
        }
      ]
    },
    {
      "revision": 3,
      "source": "#user",
      "reason": "T5 targets the LeanIn carrier: transport-leanin closes its pooled stream promptly (Stream.close), so SSE prompt-close and reconnect are verifiable there; std stays for simple request/response only",
      "changes": [
        {
          "item": "T5",
          "field": "evidence",
          "kind": "criterion",
          "from": [
            "a loopback SSE stream delivers next/complete events end to end",
            "the incremental defer/stream merge applies the patches in order",
            "multi-line data framing and reconnection behavior"
          ],
          "to": [
            "a loopback SSE stream over transport-leanin delivers next/complete events end to end",
            "the incremental defer/stream merge applies the patches in order",
            "multi-line data framing decodes to the expected response",
            "an explicit close of an open SSE stream is observed promptly by the same loopback peer, before any deadline",
            "a caller-triggered reconnect carries the prior Last-Event-ID on the next request"
          ]
        },
        {
          "item": "T5",
          "field": "outcome",
          "kind": "criterion",
          "from": "The pure SSE and incremental-delivery core runs over sc-http-lean's Http.Sse client: a subscription or incremental POST with Accept: text/event-stream, the next/complete events, and the defer/stream merge applied in order.",
          "to": "The pure SSE and incremental-delivery core runs over the LeanIn carrier (transport-leanin's pooled incremental stream route): a subscription or incremental POST with Accept: text/event-stream, the next/complete events, the defer/stream merge applied in order, and a prompt caller close of an open stream observed by the loopback peer before any transport deadline."
        }
      ]
    }
  ],
  "collector": "dag/graphql-core",
  "base": "origin/main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop \"path:$PWD\" -c lake build",
  "interfaces": [
    {
      "id": "LANG",
      "name": "language AST and canonical printer",
      "owner": "L1",
      "surface": [
        "GraphQL/Language.lean",
        "GraphQL/Language/"
      ]
    },
    {
      "id": "SCHEMA-TYPES",
      "name": "schema type model and well-formedness",
      "owner": "L2a",
      "surface": [
        "GraphQL/Schema/Type.lean",
        "GraphQL/Schema/WellFormed.lean"
      ]
    },
    {
      "id": "SCHEMA-SDL",
      "name": "SDL parser and schema entry",
      "owner": "L2b",
      "surface": [
        "GraphQL/Schema.lean",
        "GraphQL/Schema/SDL.lean"
      ]
    },
    {
      "id": "VALID-FIELDS",
      "name": "field and argument validation",
      "owner": "L3a",
      "surface": [
        "GraphQL/Validation/Fields.lean"
      ]
    },
    {
      "id": "VALID-VARS",
      "name": "variable validation",
      "owner": "L3b",
      "surface": [
        "GraphQL/Validation/Variables.lean"
      ]
    },
    {
      "id": "VALID-FRAGS",
      "name": "fragment and field-merge validation",
      "owner": "L3c",
      "surface": [
        "GraphQL/Validation/Fragments.lean"
      ]
    },
    {
      "id": "VALID",
      "name": "composed operation validator",
      "owner": "L3d",
      "surface": [
        "GraphQL/Validation.lean"
      ]
    },
    {
      "id": "RESP",
      "name": "response envelope and decoders",
      "owner": "L4",
      "surface": [
        "GraphQL/Response.lean",
        "GraphQL/Response/"
      ]
    },
    {
      "id": "HTTP",
      "name": "GraphQL-over-HTTP mappings",
      "owner": "L5",
      "surface": [
        "GraphQL/Protocol.lean",
        "GraphQL/Protocol/"
      ]
    },
    {
      "id": "PAGE",
      "name": "pagination helpers",
      "owner": "L7",
      "surface": [
        "GraphQL/Pagination.lean",
        "GraphQL/Pagination/"
      ]
    },
    {
      "id": "GEN",
      "name": "code generator",
      "owner": "L6",
      "surface": [
        "codegen/"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "L1",
      "title": "Language",
      "outcome": "Executable GraphQL documents parse to a typed AST, print canonically, and round-trip on the canonical subset, with source positions and the specification's string rules.",
      "dependsOn": [],
      "ownedPaths": [
        "GraphQL/Language.lean",
        "GraphQL/Language/",
        "tests/language/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "parser and printer checks under tests/language",
        "round-trip fixtures with block strings, escapes, Unicode, and CRLF",
        "line and column error checks"
      ],
      "commit": "language: add the GraphQL AST, parser, and printer"
    },
    {
      "id": "L4",
      "title": "Response",
      "outcome": "A GraphQL response envelope decodes with data absent, null, or a value; errors carry paths and locations; and the decoder helpers track the JSON path.",
      "dependsOn": [],
      "ownedPaths": [
        "GraphQL/Response.lean",
        "GraphQL/Response/",
        "tests/response/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "absent, null, and value envelope checks",
        "partial data with errors and list-index paths",
        "nullability mapping and scalar decoder checks"
      ],
      "commit": "response: add the envelope, errors, and decoder helpers"
    },
    {
      "id": "L2a",
      "title": "Schema type model",
      "outcome": "The schema type model represents scalars, objects, interfaces, unions, enums, input objects, fields, arguments, directives, and default values; well-formedness checks every type reference.",
      "dependsOn": [
        "L1"
      ],
      "consumes": [
        "LANG"
      ],
      "ownedPaths": [
        "GraphQL/Schema/Type.lean",
        "GraphQL/Schema/WellFormed.lean",
        "tests/schema/type/",
        "fixtures/schema/type/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "type-model construction and lookup checks",
        "well-formedness checks for type references, input cycles, and interface compatibility",
        "invalid-schema refusals"
      ],
      "commit": "schema: add the type model and well-formedness"
    },
    {
      "id": "L2b",
      "title": "SDL parser",
      "outcome": "An SDL document parses to the type model, including extensions, descriptions, and directive definitions; a pinned snapshot is the schema input.",
      "dependsOn": [
        "L1",
        "L2a"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES"
      ],
      "ownedPaths": [
        "GraphQL/Schema/SDL.lean",
        "GraphQL/Schema.lean",
        "tests/schema/sdl/",
        "fixtures/schema/sdl/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "SDL parse checks for objects, interfaces, unions, enums, input objects, directives, extensions, and descriptions",
        "a service-neutral SDL fixture",
        "parse-error positions"
      ],
      "commit": "schema: add the SDL parser"
    },
    {
      "id": "L5",
      "title": "HTTP protocol",
      "outcome": "The four role-neutral GraphQL-over-HTTP mappings implement POST and GET over the pure `Http.Value` request and response types, negotiate the response media type, classify status and media type together, and refuse a mutation over GET; they import no session, engine, or transport adapter.",
      "dependsOn": [
        "L1",
        "L4"
      ],
      "consumes": [
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "GraphQL/Protocol.lean",
        "GraphQL/Protocol/",
        "tests/protocol/"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "POST and GET request encoding checks",
        "mutation-over-GET refusal",
        "Accept negotiation and 294, modern-4xx, and legacy-JSON classification",
        "request and response round-trip",
        "the protocol module imports only the pure `Http.Value` and `Http.Wire` surfaces, not `Http.Session`, `Http.Engine`, or a transport adapter"
      ],
      "commit": "protocol: add the GraphQL-over-HTTP mappings"
    },
    {
      "id": "L7",
      "title": "Pagination",
      "outcome": "Relay connection values expose pageInfo and a pure next-page decision; the library owns no loop.",
      "dependsOn": [
        "L4"
      ],
      "consumes": [
        "RESP"
      ],
      "ownedPaths": [
        "GraphQL/Pagination.lean",
        "GraphQL/Pagination/",
        "tests/pagination/"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "connection decode and next-page decisions, including an empty page and an end cursor"
      ],
      "commit": "pagination: add connection helpers"
    },
    {
      "id": "T2",
      "title": "Subscription protocol core",
      "outcome": "A typed, loop-free graphql-transport-ws protocol core: the message model and JSON codec, the connection and per-operation state machine transitions, and the subscription handle shape - no transport and no loop.",
      "dependsOn": [
        "L1",
        "L4"
      ],
      "consumes": [
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "GraphQL/Protocol/Ws.lean",
        "GraphQL/Protocol/Ws/",
        "tests/protocol/ws/",
        "fixtures/protocol/ws/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "message codec round-trip for every message kind, including the operation id and payload",
        "connection and per-operation state transitions: init/ack, subscribe/next/complete/error, ping/pong, and refused transitions",
        "subscription handle semantics: next, close, completion, with no I/O and no loop"
      ],
      "commit": "protocol: add the graphql-transport-ws protocol core"
    },
    {
      "id": "T2b",
      "title": "SSE and incremental protocol core",
      "outcome": "A typed, loop-free GraphQL SSE and incremental-delivery core: the subscription event payloads (next/complete/error) and the defer/stream incremental merge, over the WHATWG text/event-stream framing - no transport and no loop.",
      "dependsOn": [
        "L1",
        "L4",
        "L5"
      ],
      "consumes": [
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "GraphQL/Protocol/Sse.lean",
        "GraphQL/Protocol/Sse/",
        "GraphQL/Incremental.lean",
        "GraphQL/Incremental/",
        "tests/protocol/sse/",
        "fixtures/protocol/sse/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "event payload round-trip: next/complete/error with data and errors, through the core's pure WHATWG event-stream framing",
        "incremental defer/stream merge in order, including partial data and indexed error paths",
        "refused transitions and multi-line data framing cases"
      ],
      "commit": "protocol: add the SSE and incremental protocol core"
    },
    {
      "id": "T3a",
      "title": "WebSocket std transport adapter",
      "outcome": "The pure subscription protocol core runs over sc-http-lean's websocket-std transport: connect, subscribe/next/complete, ping/pong, and close, on the caller-owned loop, with no transport logic in the core.",
      "dependsOn": [
        "T2"
      ],
      "consumes": [
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "packages/transport-ws-std/",
        "tests/transport/ws/",
        "fixtures/transport/ws/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a loopback WebSocket peer runs subscribe/next/complete end to end through websocket-std",
        "cancellation and close semantics with the handle shape from T2",
        "connection-init/ack and ping/pong handling"
      ],
      "commit": "transport: add the websocket-std subscription adapter"
    },
    {
      "id": "T3b",
      "title": "WebSocket LeanIn transport adapter",
      "outcome": "The pure subscription protocol core runs over sc-http-lean's websocket-leanin transport: connect, subscribe/next/complete, ping/pong, and close, on the caller-owned loop, with no transport logic in the core.",
      "dependsOn": [
        "T2"
      ],
      "consumes": [
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "packages/transport-ws-leanin/",
        "tests/transport/ws-leanin/",
        "fixtures/transport/ws-leanin/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a loopback WebSocket peer runs subscribe/next/complete end to end through websocket-leanin",
        "cancellation and close semantics with the handle shape from T2",
        "connection-init/ack and ping/pong handling"
      ],
      "commit": "transport: add the websocket-leanin subscription adapter"
    },
    {
      "id": "T4",
      "title": "LeanIn service-model client",
      "outcome": "A GraphQL client that runs as a LeanIn service: operations accepted as service requests with handlers performing the exchange, cancellation and drain through the service's stop handles, and subscriptions exposed as service handles - no custom loop in the library.",
      "dependsOn": [
        "T2",
        "T3b",
        "L5",
        "T6"
      ],
      "consumes": [
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "packages/client-service-leanin/",
        "tests/service/",
        "fixtures/service/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a loopback service accepts operations, runs the handlers, and publishes results",
        "cancellation and drain settle the subscription and exchange units",
        "a subscription is exposed as a service handle without a custom loop"
      ],
      "commit": "transport: add the LeanIn service-model client"
    },
    {
      "id": "T5",
      "title": "SSE transport adapter",
      "outcome": "The pure SSE and incremental-delivery core runs over the LeanIn carrier (transport-leanin's pooled incremental stream route): a subscription or incremental POST with Accept: text/event-stream, the next/complete events, the defer/stream merge applied in order, and a prompt caller close of an open stream observed by the loopback peer before any transport deadline.",
      "dependsOn": [
        "T2b",
        "L5",
        "T6"
      ],
      "consumes": [
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "packages/transport-sse/",
        "tests/transport/sse/",
        "fixtures/transport/sse/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a loopback SSE stream over transport-leanin delivers next/complete events end to end",
        "the incremental defer/stream merge applies the patches in order",
        "multi-line data framing decodes to the expected response",
        "an explicit close of an open SSE stream is observed promptly by the same loopback peer, before any deadline",
        "a caller-triggered reconnect carries the prior Last-Event-ID on the next request"
      ],
      "commit": "transport: add the SSE subscription and incremental adapter"
    },
    {
      "id": "T6",
      "title": "Adopt sc-http-lean v0.21.0",
      "outcome": "The root package, both WebSocket adapters, the integration check, and the code generator pin and resolve sc-http-lean v0.21.0 (LeanIn v0.18.0, sc-tls-lean v0.7.0), and the root build plus the WebSocket (std and LeanIn), integration, and pure-protocol checks pass on that release; the measured pins in ROADMAP prose match.",
      "dependsOn": [],
      "ownedPaths": [
        "lakefile.lean",
        "lake-manifest.json",
        "packages/transport-ws-std/",
        "packages/transport-ws-leanin/",
        "tests/integration/",
        "tests/transport/ws/",
        "tests/transport/ws-leanin/",
        "codegen/lake-manifest.json",
        "ROADMAP.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "every require line and the seven lake-manifest files resolve to the v0.21.0 tag commit (LeanIn v0.18.0, sc-tls-lean v0.7.0)",
        "the root lake build succeeds (33 jobs) on the bumped pin",
        "the ws, ws-leanin, and integration check executables build and pass their loopback cases",
        "the pure protocol check passes"
      ],
      "commit": "deps: adopt sc-http-lean v0.21.0 and LeanIn v0.18.0"
    },
    {
      "id": "L3a",
      "title": "Field and argument validation",
      "outcome": "Field and argument validation checks field existence, argument names and types, selection shape, and field merging; a rejection names the rule, field, and source position.",
      "dependsOn": [
        "L1",
        "L2a"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES"
      ],
      "ownedPaths": [
        "GraphQL/Validation/Fields.lean",
        "tests/validation/fields/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "valid and invalid field and argument fixtures per rule",
        "field-merge checks across fragments and abstract types",
        "rejection positions"
      ],
      "commit": "validation: add field and argument checks"
    },
    {
      "id": "L3b",
      "title": "Variable validation",
      "outcome": "Variable validation checks declarations, usage, compatibility with argument types, and defaults; a rejection names the rule, variable, and source position.",
      "dependsOn": [
        "L1",
        "L2a"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES"
      ],
      "ownedPaths": [
        "GraphQL/Validation/Variables.lean",
        "tests/validation/variables/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "valid and invalid variable fixtures, including nullable and default cases",
        "undefined and unused variable refusals",
        "rejection positions"
      ],
      "commit": "validation: add variable checks"
    },
    {
      "id": "L3c",
      "title": "Fragment validation",
      "outcome": "Fragment validation checks type conditions, applicability, cycles, spreads, and fragment-driven field merging; a rejection names the rule, fragment, and source position.",
      "dependsOn": [
        "L1",
        "L2a"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES"
      ],
      "ownedPaths": [
        "GraphQL/Validation/Fragments.lean",
        "tests/validation/fragments/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "fragment applicability and cycle fixtures",
        "spread and inline-fragment refusals",
        "rejection positions"
      ],
      "commit": "validation: add fragment and merge checks"
    },
    {
      "id": "L3d",
      "title": "Composed validator",
      "outcome": "A single validate composes the field, variable, and fragment checks and reports the first rejection with its rule, location, and field or fragment.",
      "dependsOn": [
        "L3a",
        "L3b",
        "L3c"
      ],
      "consumes": [
        "VALID-FIELDS",
        "VALID-VARS",
        "VALID-FRAGS"
      ],
      "ownedPaths": [
        "GraphQL/Validation.lean",
        "tests/validation/composition/"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "composition checks: each sub-check's rejection surfacing with its rule and position",
        "an accepted operation from all three checks"
      ],
      "commit": "validation: compose the operation validator"
    },
    {
      "id": "L6",
      "title": "Code generation",
      "outcome": "A Lake executable reads a pinned SDL and an operation, validates it, and writes checked-in Lean types, decoders, and a variables encoder; regeneration is deterministic.",
      "dependsOn": [
        "L2b",
        "L3d",
        "L4"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "golden generated source for a service-neutral schema and operation",
        "the generated source compiles",
        "decode a recorded response with an alias merged through a fragment, a variable-controlled nullable field, an omittable input with a default, and partial data with a list index",
        "regeneration produces no diff"
      ],
      "commit": "codegen: generate typed operations and decoders"
    },
    {
      "id": "V1",
      "title": "Printer invariants",
      "outcome": "On the canonical AST, parsing a printed document yields a document that prints to the same text, and every canonical print is accepted by the parser.",
      "dependsOn": [
        "L1"
      ],
      "consumes": [
        "LANG"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/Printer.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove the canonical printer invariants"
    },
    {
      "id": "V4a",
      "title": "Response decode soundness",
      "outcome": "A successful decode is sound for the JSON it accepted.",
      "dependsOn": [
        "L4"
      ],
      "consumes": [
        "RESP"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/ResponseDecode.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove response decode soundness"
    },
    {
      "id": "V4b",
      "title": "Response path tracking",
      "outcome": "A failed field decode reports a path ending at the failing key.",
      "dependsOn": [
        "L4"
      ],
      "consumes": [
        "RESP"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/ResponsePath.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove response path tracking"
    },
    {
      "id": "V2a",
      "title": "Schema type-reference invariants",
      "outcome": "A well-formed schema resolves every field and argument type reference.",
      "dependsOn": [
        "L2a"
      ],
      "consumes": [
        "SCHEMA-TYPES"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/SchemaTypeRefs.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove schema type-reference resolution"
    },
    {
      "id": "V2b",
      "title": "Interface implementation invariants",
      "outcome": "A well-formed schema's declared interface implementations are compatible.",
      "dependsOn": [
        "L2a"
      ],
      "consumes": [
        "SCHEMA-TYPES"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/SchemaInterfaces.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove interface implementation compatibility"
    },
    {
      "id": "V5a",
      "title": "No mutation over GET",
      "outcome": "A mutation that the request uniquely selects is never encoded as a GET request; a request that selects no unique operation is not guessed at and is left to the caller's validation.",
      "dependsOn": [
        "L5"
      ],
      "consumes": [
        "LANG",
        "HTTP"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/HttpGet.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove the no-GET-mutation invariant"
    },
    {
      "id": "V5b",
      "title": "HTTP response classification",
      "outcome": "A GraphQL media type with a 4xx status classifies as a GraphQL result rather than an HTTP failure.",
      "dependsOn": [
        "L5"
      ],
      "consumes": [
        "LANG",
        "HTTP"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/HttpClassify.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove HTTP response classification"
    },
    {
      "id": "V3a",
      "title": "Field-existence invariant",
      "outcome": "A validated operation selects only fields declared on its parent type.",
      "dependsOn": [
        "L3a",
        "L3d"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "VALID-FIELDS"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/ValidationFields.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove field-existence soundness"
    },
    {
      "id": "V3b",
      "title": "Variable-declaration invariant",
      "outcome": "A validated operation uses only variables it declares.",
      "dependsOn": [
        "L3b"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "VALID-VARS"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/ValidationVariables.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove variable-declaration soundness"
    },
    {
      "id": "V3c",
      "title": "Fragment-acyclicity invariant",
      "outcome": "A validated operation's fragment graph is acyclic.",
      "dependsOn": [
        "L3c"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "VALID-FRAGS"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/ValidationFragments.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove fragment acyclicity"
    },
    {
      "id": "V3d",
      "title": "Validator composition invariant",
      "outcome": "The composed validate succeeds only when the field, variable, and fragment checks all succeed, and a rejection names the failing check.",
      "dependsOn": [
        "L3d"
      ],
      "consumes": [
        "VALID"
      ],
      "ownedPaths": [
        "GraphQL/Proofs/ValidationComposition.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "a formalization contract with the exact statement and a non-triviality witness",
        "a kernel-checked, sorry-free proof in the declared module",
        "an axiom report within the allowed set",
        "an omp-proof receipt for the delivered module"
      ],
      "commit": "proofs: prove validator composition"
    },
    {
      "id": "S1",
      "title": "End-to-end round trip",
      "outcome": "A generated operation is sent over one bounded HTTP exchange to a loopback peer and its response decodes, including a modern-media-type 4xx envelope and a redirect observed but not followed.",
      "dependsOn": [
        "L5",
        "L6"
      ],
      "consumes": [
        "HTTP",
        "GEN",
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "tests/integration/",
        "fixtures/integration/",
        "lakefile.lean",
        "lake-manifest.json",
        "flake.nix"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a loopback check over the HTTP transport with one bounded exchange",
        "a generated decode of a recorded response",
        "a redirect observed but not followed",
        "a modern-media-type 4xx request error"
      ],
      "commit": "tests: add the end-to-end generated round trip"
    },
    {
      "id": "CG1",
      "title": "Codegen value types and custom-scalar extension",
      "outcome": "codegen generates typed Lean for operations whose outputs or variables use custom scalars through a public caller-supplied scalar mapping (each scalar: Lean type, decoder, encoder) exposed by the Codegen library so a downstream client package can supply its own scalar types; enums (open output decoding with an `other` fallback, closed input encoding); input objects with presence-aware variable encoding (nested inputs, list fields, defaults, omittable nullable fields); list and nested variable types; and named mutation operations. An unmapped custom scalar is a generation diagnostic, and generated modules compile.",
      "dependsOn": [
        "L6"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "codegen generates a fixture operation using a mapped custom scalar in output and variables, enums in output and input, nested input objects with defaults and nullable fields, list variables, and a mutation with an input-object variable; the generated module compiles",
        "the check decodes enum output values including an unknown value into the fallback and a custom scalar through its mapped decoder, encodes variables with absent fields omitted, present nulls kept, and nested/list/enum/input values faithfully, and confirms the mutation document text",
        "an unmapped custom scalar is refused with a diagnostic and no output is written",
        "regeneration produces no diff"
      ],
      "commit": "codegen: cover custom scalars, enums, input objects, and mutations"
    },
    {
      "id": "CG2",
      "title": "Codegen abstract types and inline fragments",
      "outcome": "codegen generates a `__typename`-discriminated sum type for selections on interface and union types (common fields plus a variant per selected concrete type and an `other` fallback carrying the typename and common fields), supports inline fragments on concrete types and named fragments on compatible other types anywhere in a selection, and selects `__typename` in the generated document text; generated modules compile and decode each selected variant and an unknown-typename fallback.",
      "dependsOn": [
        "CG1"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "codegen generates a fixture selection on an interface and a union with common fields, inline fragments for concrete types, and a named fragment on a concrete type; the generated document contains `__typename` and the module compiles",
        "the check decodes a response for each selected concrete variant and an unselected or unknown typename into the fallback carrying the typename and common fields",
        "existing generated-operation checks still pass"
      ],
      "commit": "codegen: cover interfaces, unions, and inline fragments"
    },
    {
      "id": "CG3",
      "title": "Codegen on the published GitHub schema",
      "outcome": "The published GitHub GraphQL schema is tracked with its source and retrieval date, and codegen generates typed Lean for real GitHub operations under a documented GitHub custom-scalar mapping supplied through the public extension configuration: a query using pagination, an enum argument, custom scalars, and an interface or union selection, and a mutation with an input-object variable. The generated modules compile, recorded-shape responses decode, the codegen time on the full schema is recorded, and the schema's well-formedness diagnostics are documented as not a codegen gate.",
      "dependsOn": [
        "CG1",
        "CG2"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a GitHub query with pagination, an enum argument, custom scalars, and an abstract-type selection generates, compiles, and decodes a recorded-shape response",
        "a GitHub mutation with an input-object variable generates and compiles",
        "the GitHub schema fixture carries its URL and retrieval date, and the documented scalar mapping names every custom scalar the operations use",
        "the codegen command, its wall-clock time on the full schema, and the `Schema.wellFormed` diagnostics (8 interface-deprecation mismatches) are recorded"
      ],
      "commit": "codegen: generate GitHub operations against the published schema"
    },
    {
      "id": "CG4",
      "title": "Codegen conformance sweep over a spec corpus",
      "outcome": "A tracked, attributed GraphQL schema-and-operation corpus (the MIT-licensed graphql-conformance arbitrary corpus and graphql-tla spec fixtures) is swept by codegen: every case is classified as generated or refused with a specific documented diagnostic, with no unclassified failure, and a documented summary reports the counts per outcome and the remaining unsupported features; a representative sample of generated modules compiles.",
      "dependsOn": [
        "CG1",
        "CG2",
        "CG3",
        "CH1"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/",
        "tests/codegen-corpus/",
        "fixtures/codegen-corpus/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the tracked corpus carries its sources, license text, and retrieval date",
        "the sweep runs every case and prints a classification summary (generated, each refusal diagnostic, unclassified failure) with no unclassified failure",
        "a representative sample of generated modules compiles",
        "the remaining unsupported features are listed with counts as follow-up scope"
      ],
      "commit": "codegen: sweep a spec corpus for conformance"
    },
    {
      "id": "CH1",
      "title": "Codegen corpus harness over vendored spec corpora",
      "outcome": "Two MIT-licensed GraphQL corpora are vendored with attribution, license text and provenance: the graphql-conformance arbitrary corpus (a tracked subset of schemas, operations and variables) and the graphql-tla spec fixtures. A check harness runs the codegen library over every tracked case and classifies the outcome of each pipeline stage (schema parse, operation parse, validation, model build, render), printing counts per category and the remaining unsupported features, with no unhandled failure; a representative sample of generated modules compiles.",
      "dependsOn": [
        "L6"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "tests/codegen-corpus/",
        "fixtures/codegen-corpus/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the tracked corpus carries the upstream repositories, commit ids, retrieval date, license text and the selection rule",
        "the harness runs every case and prints a classification summary over the pipeline stages; no unhandled failure; every refusal names its diagnostic",
        "a representative sample of generated modules compiles",
        "the remaining unsupported features are listed with counts as follow-up scope"
      ],
      "commit": "tests: sweep codegen over a vendored GraphQL spec corpus"
    },
    {
      "id": "G1",
      "title": "Validation: implicit built-in directives",
      "outcome": "Validation makes the GraphQL specification's built-in directives (@skip, @include, @deprecated, @specifiedBy, @oneOf) available when the schema SDL does not declare them: executable applications of @skip and @include validate at their specified locations on fields, fragment spreads, and inline fragments, and a schema that declares a built-in directive keeps its declaration; unknown non-built-in directives still fail, and the built-in directives' locations, repeatability, and arguments validate against their specification definitions.",
      "dependsOn": [
        "L2b",
        "L3d"
      ],
      "consumes": [
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID-FIELDS",
        "VALID-VARS",
        "VALID-FRAGS"
      ],
      "ownedPaths": [
        "GraphQL/Validation.lean",
        "GraphQL/Validation/",
        "GraphQL/Schema.lean",
        "GraphQL/Schema/",
        "tests/validation/",
        "tests/schema/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "an operation applying @skip and @include at field, fragment-spread, and inline-fragment locations validates against a schema that declares no directives, and the built-in directive table matches the specification",
        "a schema that declares @skip keeps its declaration, and a placement outside the declared locations is refused",
        "an undeclared non-built-in directive is refused, so the outside-spec experimental-directive fixture remains a documented refusal",
        "existing validation and schema checks pass"
      ],
      "commit": "validation: make the specification built-in directives implicit"
    },
    {
      "id": "G2",
      "title": "Fragment arguments (draft RFC 1081) in language, validation, and codegen",
      "outcome": "The language parses and prints fragment definitions with parameter definitions and fragment spreads with arguments (the draft fragment-arguments syntax from graphql-spec#1081, outside every released edition), validation checks the fragment-argument rules (parameter declarations and defaults, spread argument matching, variable scoping and shadowing, unused or undefined parameters, and coercion of supplied arguments), and codegen generates operations that use parameterized fragments: the generated shape resolves each spread's arguments, and the emitted document carries valid fragment definitions and spreads with their arguments.",
      "dependsOn": [
        "G1",
        "L6"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "GraphQL/Language.lean",
        "GraphQL/Language/",
        "GraphQL/Validation.lean",
        "GraphQL/Validation/",
        "codegen/",
        "tests/language/",
        "tests/validation/",
        "tests/codegen/",
        "fixtures/codegen/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "parse and print round-trip a document with parameterized fragment definitions and argument-bearing spreads",
        "validation accepts well-formed fragment-argument uses and rejects bad argument names, missing required arguments, and out-of-scope variables with typed errors",
        "codegen generates a module for an operation using parameterized fragments, and the emitted document parses and validates as a document of the same selection",
        "the tracked corpus fragment-argument documents parse and validate"
      ],
      "commit": "graphql: support fragment arguments in language, validation, and codegen"
    },
    {
      "id": "G3",
      "title": "Codegen: anonymous and multi-operation documents, and subscriptions",
      "outcome": "Codegen selects the requested operation from a document that declares one anonymous operation or several named operations (using the requested operation name for the generated namespace and selecting the named operation by name), and generates a subscription operation like a query: the generated module carries the single-root selection's types, decoder, variable encoder, and a `subscription` document text; a document with an ambiguous choice or an unknown requested name is refused with a diagnostic.",
      "dependsOn": [
        "G2"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "an anonymous single-operation document generates under the requested operation name, and a document with several named operations generates the selected one by name",
        "a subscription operation generates a module whose decoder and variable encoder round-trip and whose emitted document is a subscription",
        "a missing requested operation name in a multi-operation document is refused with a diagnostic and no output written",
        "existing fixture/check pairs still pass"
      ],
      "commit": "codegen: select among operations and generate subscriptions"
    },
    {
      "id": "G4",
      "title": "Codegen: executable directive coverage",
      "outcome": "Codegen handles executable directives: literal @include/@skip conditions are resolved at generation time, variable-controlled @include/@skip apply to fields, inline fragments, and fragment spreads (including more than one directive on one response key, combined into the field's presence), and declared or custom directives on the operation, fragment definitions, fields, fragment spreads, and inline fragments are preserved in the emitted document text while their selections keep their ordinary shape; @defer and @stream remain refused as shape-changing directives, and unsupported directive placements are refused with a diagnostic.",
      "dependsOn": [
        "G3"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "literal @include/@skip conditions resolve to included or omitted fields and fragments at generation, and variable-controlled conditions on fields, inline fragments, and spreads produce the corresponding presence in the generated decoder",
        "two conditional directives on one response key generate combined presence and decode both included and excluded shapes",
        "a custom directive on the operation, a fragment definition, a field, a spread, and an inline fragment is preserved in the emitted document while the response shape is generated",
        "@defer or @stream is refused with a diagnostic and no output written",
        "existing fixture/check pairs still pass"
      ],
      "commit": "codegen: cover executable directives and conditional selections"
    },
    {
      "id": "G5",
      "title": "Schema: convert an introspection result to the schema model",
      "outcome": "A public conversion turns a GraphQL introspection result (`data.__schema` JSON) into the same `Schema` value the SDL parser produces: it reads types (objects, interfaces, unions, enums, input objects, scalars), fields and arguments, implemented interfaces, union members, enum values, input fields, directive definitions and locations, deprecation, descriptions, and default values, and reports a typed diagnostic for a malformed or unsupported introspection document; checks show it agrees with the SDL-parsed model on tracked fixture schemas.",
      "dependsOn": [
        "G1"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL"
      ],
      "ownedPaths": [
        "GraphQL/Schema.lean",
        "GraphQL/Schema/",
        "tests/schema/",
        "fixtures/schema/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "an introspection JSON fixture converts to a Schema whose types, fields, arguments, interfaces, unions, enums, input objects, directives, deprecations, and defaults match the same schema parsed from SDL",
        "a malformed introspection document (missing __schema, bad type kind, unresolved type reference) is refused with a typed diagnostic",
        "the converted schema validates a fixture operation the same way the SDL-parsed schema does",
        "existing schema checks pass"
      ],
      "commit": "schema: convert introspection JSON to the schema model"
    },
    {
      "id": "G6",
      "title": "Incremental delivery: multipart/mixed response reader",
      "outcome": "The incremental delivery core gains a pull-style multipart/mixed response-body reader for HTTP incremental delivery: fed response bytes in arbitrary chunks, it parses the boundary, part headers, JSON payloads, and closing boundary, decodes initial and subsequent parts with the existing ordered merge, and reports typed diagnostics for malformed framing or payloads; the GraphQL-over-HTTP mapping advertises and negotiates the multipart incremental media type, and a loopback check over the LeanIn carrier delivers a multi-part incremental response with ordered partial data and errors.",
      "dependsOn": [
        "T2b",
        "L5"
      ],
      "consumes": [
        "LANG",
        "RESP",
        "HTTP"
      ],
      "ownedPaths": [
        "GraphQL/Incremental.lean",
        "GraphQL/Incremental/",
        "GraphQL/Protocol.lean",
        "GraphQL/Protocol/Http.lean",
        "GraphQL/Protocol/Multipart.lean",
        "tests/protocol/multipart/",
        "fixtures/protocol/multipart/",
        "tests/transport/incremental/",
        "fixtures/transport/incremental/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a multi-part response fed in split chunks yields the initial result and subsequent incremental payloads merged in order, including indexed error paths",
        "malformed framing (bad boundary, missing part header terminator, truncated part) and malformed JSON are reported with typed diagnostics",
        "the HTTP mapping produces a request with the multipart incremental Accept media type and classifies a multipart/mixed response",
        "a loopback incremental response over the LeanIn carrier is read end to end through the public reader and merge"
      ],
      "commit": "protocol: add a multipart/mixed incremental reader"
    },
    {
      "id": "G7",
      "title": "WebSocket: queue-backed subscription pull handle and caller-triggered reconnect",
      "outcome": "The graphql-transport-ws layer gains a queue-backed pull handle: a pump driven by the caller's loop keeps one receive outstanding per connection and queues each delivered protocol message for its subscription, so one application loop can pull results for several concurrent subscriptions from one connection without the library owning a loop; the queue has a documented bounded policy with a typed overflow or cancellation outcome, and a caller-triggered reconnect opens a fresh connection and resubscribes the active operations (documented as fresh subscriptions, since the protocol has no resume token). Checks over loopback WebSocket peers prove multiplexed progress for two subscriptions on one connection, queued delivery, cancellation, bounded overflow, and reconnect/resubscribe.",
      "dependsOn": [
        "T2",
        "T3a",
        "T3b",
        "T6"
      ],
      "consumes": [
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "GraphQL/Protocol/Ws.lean",
        "GraphQL/Protocol/Ws/",
        "packages/transport-ws-std/",
        "packages/transport-ws-leanin/",
        "tests/protocol/ws/",
        "tests/transport/ws/",
        "tests/transport/ws-leanin/",
        "fixtures/transport/ws/",
        "fixtures/transport/ws-leanin/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "two subscriptions on one connection both deliver queued messages through the pull handle while a single receive pump is outstanding",
        "the queue applies its documented bound and reports a typed overflow or cancellation outcome",
        "a caller-triggered reconnect opens a new connection and resubscribes the active operations, and those subscriptions deliver again on the new connection",
        "existing WebSocket protocol and adapter checks pass"
      ],
      "commit": "ws: add a queue-backed subscription pull handle and reconnect"
    },
    {
      "id": "G8",
      "title": "Corpus sweep: refresh the pinned conformance records",
      "outcome": "On the finished language, validation, and generator, the tracked corpus sweep is rerun and the three standalone contracts (ProvenanceContract, CorpusContract, CompileContract) and the sweep README are refreshed for the final classification counts and the sampling rule: every tracked case is classified with zero unhandled failures, the compile sample is compiled, and the remaining refusals are documented (including the outside-spec experimental-directive fixture).",
      "dependsOn": [
        "CG1",
        "CG2",
        "CG3",
        "CG4",
        "CH1",
        "G1",
        "G2",
        "G3",
        "G4"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/",
        "tests/codegen-corpus/",
        "fixtures/codegen-corpus/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the sweep classifies every tracked case with zero unhandled failures and prints the summary and compile sample",
        "ProvenanceContract, CorpusContract, and CompileContract pass on the final bytes with the refreshed counts and sample rule",
        "the README classification tables and the remaining-refusals list match the live sweep output",
        "the representative sample of generated modules compiles"
      ],
      "commit": "tests: refresh the codegen corpus conformance records"
    },
    {
      "id": "M1",
      "title": "Core parameterized operation bundle",
      "outcome": "A pure core operation bundle in GraphQL.Protocol describes a parameterized operation: a Document, an optional operation name, and a typed variables encoder (Vars -> Except String Json); helpers compose it with GraphQL.Protocol.Http.Request and postRequest so a variables value becomes a request (absent optional members omitted, explicit nulls kept), and a document can be built from canonical text. The bundle is generic over the variables type so generated variables records need no new runtime import.",
      "dependsOn": [
        "L5"
      ],
      "consumes": [
        "LANG",
        "HTTP",
        "RESP"
      ],
      "ownedPaths": [
        "GraphQL/Protocol/Operation.lean",
        "tests/protocol/Check.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a generic operation bundle over a typed variables encoder composes with GraphQL.Protocol.Http.Request and postRequest: the printed document, operation name, and encoded variables land in the POST body, absent optional members are omitted, explicit nulls preserved",
        "a document built from canonical text prints the same text again, and unparsable text yields a typed error",
        "an encoder refusal yields a typed error and no request",
        "the existing protocol check remains green"
      ],
      "commit": "protocol: add a generic parameterized operation bundle"
    },
    {
      "id": "M2",
      "title": "Schema facts codec and schema-module generator",
      "outcome": "A compact validation-facts encoding of a GraphQL schema and a Lean schema-module generator. The codec encodes and decodes the schema facts validation reads (roots, type kinds and names, interfaces, union members, fields, arguments, type references, enum values, input fields, directive definitions, and default-value presence), dropping descriptions and default-value contents. The generator emits a deterministic Lean module for a pinned schema given as SDL or as an introspection result (GraphQL.Schema.Introspection.fromIntrospection), exposing the encoded facts and the decoded Schema. The fixture schema module is checked in and compiles; its schema validates the fixture and GitHub operations identically to the SDL-parsed schema; the published GitHub schema module's generation, compile, decode, and validation costs are recorded.",
      "dependsOn": [
        "G5"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID"
      ],
      "ownedPaths": [
        "meta/",
        "fixtures/schema-module/",
        "tests/schema-module/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the codec round-trips the tracked fixture schema and the tracked introspection fixture's schema; decoding the fixture facts reproduces the SDL-parsed schema's validation outcomes for a valid and an invalid operation",
        "the generator emits a deterministic Lean module from the fixture SDL and from the introspection JSON; regeneration produces no diff, and the tracked fixture module compiles",
        "the generator emits a module from the published GitHub schema; the module compiles and its decoded schema validates github_repository_issues.graphql and github_create_issue.graphql and rejects a synthetic bad field and a missing required argument; the generation, compile, decode and validation costs are recorded",
        "the codec contract states that descriptions and default-value contents are outside the validation-fact surface",
        "the generator command and the generated module's public names are documented"
      ],
      "commit": "schema: add a compact schema-facts codec and module generator"
    },
    {
      "id": "M3",
      "title": "Shared schema vocabulary and generated operation helpers",
      "outcome": "Schema-level Lean value types are emitted once per schema instead of per operation: the presence and array helpers, enums (with a string-wrapper fallback for an enum exceeding the Lean inductive constructor limit), input-object structures with shared encoders, and mapped-scalar aliases; operation modules reference the shared types for variables and response decoders, so one schema type value is accepted across operations and no GqlPresence, enum or input-object definition is duplicated. Generated operations also include a positional variables builder (required arguments plain, defaulted or optional presence arguments defaulted) and an Operation binding over GraphQL.Protocol.Operation. For a large schema the emitted vocabulary can be limited to the types reachable from the selected operations, and the scalar-mapping configuration can name the import or module that provides a mapped Lean type. Existing generated fixtures and checks are migrated and green.",
      "dependsOn": [
        "M1",
        "L6"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "HTTP",
        "GEN"
      ],
      "ownedPaths": [
        "codegen/",
        "tests/codegen/",
        "fixtures/codegen/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the fixture schema's shared vocabulary module is generated once and referenced by multiple operation modules: the same enum and input-object values typecheck across two operations, and decoded responses use the shared enum types",
        "the existing codegen fixtures and checks are migrated and pass (generated modules compile and all codegen checks are green); no duplicate GqlPresence, enum or input-object definition remains across generated operation modules",
        "a schema with an enum exceeding 244 constructors emits a compiling string-wrapper enum; a GitHub-shaped reachability-limited generation emits only the reachable enum, input and scalar types and records its size and compile cost",
        "a scalar mapping carrying an import or module for a mapped Lean type compiles the generated module that references it",
        "a generated positional variables builder and the Operation binding produce a GraphQL.Protocol.Http.Request from typed arguments, omitting defaults and preserving present nulls"
      ],
      "commit": "codegen: share schema vocabulary and emit operation helpers"
    },
    {
      "id": "M4",
      "title": "Elaboration-time GraphQL quotation macro",
      "outcome": "A Lean macro package above graphql and codegen provides the gql% quotation in two forms over a generated schema module. The term form parses a raw-string GraphQL document and validates it against the schema at elaboration time, elaborating to the validated Document (with the canonical printed text available). The command form validates, runs the generator for a named operation, and elaborates the generated declarations (response types, decoder, variables type and encoder, document, and shared-vocabulary references) into the invoking namespace. An invalid document fails elaboration with a diagnostic naming the GraphQL rule and a position mapped into the Lean source; generated declarations' diagnostics are remapped to the invoking source and generated-code linter noise is suppressed; the parsed schema is cached per schema constant within the elaboration process; the package builds and its checks cover valid term and command elaborations and compile-failure probes; a GitHub-scale operation validates and elaborates without parsing SDL at each expansion, with costs recorded.",
      "dependsOn": [
        "M2",
        "M3"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "HTTP",
        "GEN"
      ],
      "ownedPaths": [
        "meta/",
        "tests/macro/",
        "fixtures/macro/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "a fixture operation elaborates in the term form to the parsed document whose canonical printed text matches the printer; a fixture operation elaborates in the command form with usable generated declarations in the invoking namespace (including when the quotation sits inside another namespace)",
        "compile-failure probes (unknown field, wrong argument type, bad enum value, parse error, schema error) fail elaboration with the expected rule and a position mapped to the Lean source; a duplicate expansion fails with a diagnostic mapped to the invoking source rather than the generated one",
        "the schema-module codec supplies the schema; a second expansion of the same schema constant does not repeat the decode (cached per constant), and the GitHub schema is not SDL-parsed per expansion",
        "the GitHub-scale fixture operation validates and elaborates within the recorded cost bound, with the measured schema access, validation, generation and elaboration times recorded",
        "no linter warning from generated declarations leaks into the consumer build",
        "the package builds and its check documents the macro usage"
      ],
      "commit": "meta: add the gql% elaboration-time quotation macro"
    },
    {
      "id": "M5",
      "title": "Inferred operation name for the gql% command quotation",
      "outcome": "In command position, `gql% <schemaConstant> r#\"...\"#` can omit the operation-name argument when the document declares exactly one named operation: the macro validates the document, derives the operation name from that operation, and generates the declarations under `Generated_<name>` exactly as the explicit `gql% <schemaConstant> <operationName> r#\"...\"#` form does, with the same schema cache, mapped diagnostics, generated-command remapping, linter behavior, and timing records. A document with no operations, several operations, or a sole anonymous operation is refused in the inferred form with a diagnostic at the invoking command saying the explicit operation-name form is required; the explicit form's existing behavior (including selecting one of several operations and naming a sole anonymous operation) is unchanged.",
      "dependsOn": [
        "M4"
      ],
      "consumes": [
        "LANG",
        "SCHEMA-TYPES",
        "SCHEMA-SDL",
        "VALID",
        "RESP",
        "HTTP",
        "GEN"
      ],
      "ownedPaths": [
        "meta/",
        "tests/macro/",
        "fixtures/macro/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "an inferred `gql% <schema> r#\"...\"#` command quoting a single named fixture operation elaborates, and its generated namespace, decoder, variables type and encoder, builders, `gqlDocument`, and `GqlRequest` result match the explicit form's output",
        "inferred commands quoting a sole anonymous operation, a multi-operation document, and a document with no operations each fail elaboration at the invoking command with a diagnostic naming the explicit-name form; positive controls show the explicit form handling those same documents as before",
        "schema caching and timing records, mapped GraphQL diagnostics, generated-command diagnostic remapping, and linter suppression still hold for the inferred form",
        "the gql-macro check (existing cases unchanged, new cases documented) and the schema-module check remain green"
      ],
      "commit": "meta: infer the gql% operation name for a sole named operation"
    },
    {
      "id": "N1",
      "title": "Adopt sc-http-lean v0.33.0 at the root and pure packages",
      "outcome": "The root `graphql` package requires sc-http-lean v0.33.0, and the pure packages that inherit it (`codegen`, `meta`, `tests/codegen-corpus`, `tests/macro`, `tests/schema-module`) have manifests resolving http v0.33.0 (with the inherited LeanIn v0.34.1 and sc_tls v0.9.0 where present). The pure core and protocol mappings build against the v0.33.0 `http` package (`Http.Value` and friends) with any required compatibility adjustment contained in `GraphQL/Protocol/`, and the root build, pure protocol check, codegen/meta builds, and the macro/schema-module/codegen-corpus checks are green on the new pin.",
      "dependsOn": [
        "L5"
      ],
      "consumes": [
        "HTTP"
      ],
      "ownedPaths": [
        "lakefile.lean",
        "lake-manifest.json",
        "GraphQL/Protocol/",
        "codegen/lake-manifest.json",
        "meta/lake-manifest.json",
        "tests/codegen-corpus/lake-manifest.json",
        "tests/macro/lake-manifest.json",
        "tests/schema-module/lake-manifest.json"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the root `lake build`, `lake -d codegen build`, and `lake -d meta build` pass with every manifest in the source package set above resolving sc-http-lean v0.33.0 (and inherited LeanIn v0.34.1 / sc_tls v0.9.0 where listed)",
        "the pure protocol check (`tests/protocol/Check.lean`) passes on the v0.33.0 `http` package; any compatibility change under `GraphQL/Protocol/` is minimal and recorded",
        "`tests/macro` and `tests/schema-module` builds and their checks (`macro-check`, `schema-module-check`) remain green, and the codegen corpus check + its contracts remain green",
        "no v0.21.0 pin remains in the root lakefile/manifest or the manifests owned by this item"
      ],
      "commit": "deps: adopt sc-http-lean v0.33.0 at the root and pure packages"
    },
    {
      "id": "N2",
      "title": "Port transport-ws-leanin to sc-http-lean v0.33.0",
      "outcome": "The LeanIn WebSocket adapter (`packages/transport-ws-leanin`) is ported off the removed v0.21 `TransportLeanin`/`WebSocketLeanin` Session/PullHandle surface onto the v0.33.0 `Http.Client` policy plus `TransportLeanin.Client`/`Standalone` and the direct `WebSocketLeanin` API; the `graphql-transport-ws` protocol behavior, queue-backed pull handle (bounded per-subscription queue, single receive owner, cancel, caller-triggered reconnect with fresh resubscriptions) and loopback evidence are preserved, the package and its check pin sc-http-lean v0.33.0 and LeanIn v0.34.1, and no legacy v0.21 API name remains.",
      "dependsOn": [
        "N1"
      ],
      "consumes": [
        "HTTP",
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "packages/transport-ws-leanin/",
        "tests/transport/ws-leanin/",
        "fixtures/transport/ws-leanin/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "`tests/transport/ws-leanin` builds and its check passes on the v0.33.0 pins, covering the existing protocol and pull-handle/reconnect cases over the loopback peer",
        "the adapter keeps the same protocol behavior without the old `TransportLeanin`/`WebSocketLeanin (Session, PullHandle)` names; `packages/transport-ws-leanin` and `tests/transport/ws-leanin` lakefiles and manifests resolve sc-http-lean v0.33.0 and LeanIn v0.34.1",
        "the check's loopback evidence (including prompt close and caller-triggered reconnect) is observed on the new client seam"
      ],
      "commit": "transport-ws-leanin: port to the sc-http-lean v0.33.0 client and WebSocketLeanin surface"
    },
    {
      "id": "N3",
      "title": "Port transport-sse to the sc-http-lean v0.33.0 client stream seam",
      "outcome": "The SSE adapter (`packages/transport-sse`) is ported off `Http.Sse.Client`/`Http.Session.Pool.sendStream` onto the v0.33.0 `Http.Client` policy and `TransportLeanin.Client.openStream` `.streaming` with `Http.Sse.Parser`; SSE next/complete, ordered defer/stream merge, multi-line framing, caller close observed by the loopback peer before the exchange deadline, and reconnect carrying `Last-Event-ID` are preserved on a fresh open; the package and check pin sc-http-lean v0.33.0, LeanIn v0.34.1, and sc_tls v0.9.0.",
      "dependsOn": [
        "N1"
      ],
      "consumes": [
        "HTTP",
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "packages/transport-sse/",
        "tests/transport/sse/",
        "fixtures/transport/sse/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "`tests/transport/sse` builds and the check passes on the v0.33.0 pins (next/complete, ordered merge, multi-line framing, prompt close observed by the peer before the deadline, `Last-Event-ID` reconnect, non-200/wrong-media-type/NUL-resume controls)",
        "the adapter code uses the `TransportLeanin.Client` stream seam and `Http.Sse.Parser` (no `Http.Sse.Client` or `Http.Session.Pool.sendStream` route), and the package/check manifests resolve sc-http-lean v0.33.0"
      ],
      "commit": "transport-sse: port to the sc-http-lean v0.33.0 client stream seam"
    },
    {
      "id": "N4",
      "title": "Port transport-ws-std to sc-http-lean v0.33.0",
      "outcome": "The Std.Async WebSocket adapter (`packages/transport-ws-std`) is ported off the v0.21 `TransportStd`/`WebSocketStd` records onto the v0.33.0 `Http.Client` policy, `TransportStd.Client`, and `WebSocketStd.Client`; its `graphql-transport-ws` behavior, pull handle and loopback checks are preserved; the package and its check pin sc-http-lean v0.33.0 and no legacy v0.21 API name remains.",
      "dependsOn": [
        "N1"
      ],
      "consumes": [
        "HTTP",
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "packages/transport-ws-std/",
        "tests/transport/ws/",
        "fixtures/transport/ws/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "`tests/transport/ws` builds and its check passes on the v0.33.0 pins, preserving the existing protocol/pull-handle/reconnect cases over the loopback C peer",
        "the adapter's lakefile and manifest and the check's pin sc-http-lean v0.33.0; no v0.21 transport-std/websocket-std API name remains"
      ],
      "commit": "transport-ws-std: port to the sc-http-lean v0.33.0 client and WebSocketStd surface"
    },
    {
      "id": "N5",
      "title": "Port client-service-leanin to sc-http-lean v0.33.0",
      "outcome": "The LeanIn service-model client (`packages/client-service-leanin`) is ported off the v0.21 `TransportLeanin.Config.clientKind`, pool and `TransportWsLeanin` surface onto the v0.33.0 `Http.Client` policy, the `TransportLeanin.Client`/`Standalone`/`OriginPool` seam, and `WebSocketLeanin`; its service API (`new`/`accept`/`cancel`/`drain`/`outstanding`, request handler seam, subscription service handles) and the loopback check cases are preserved, and the package and check pin sc-http-lean v0.33.0 and LeanIn v0.34.1.",
      "dependsOn": [
        "N1"
      ],
      "consumes": [
        "HTTP",
        "LANG",
        "RESP"
      ],
      "ownedPaths": [
        "packages/client-service-leanin/",
        "tests/service/",
        "fixtures/service/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "`tests/service` builds and the service check passes on the v0.33.0/LeanIn v0.34.1 pins, covering queries, mutations, selected-subscription refusal, cancellation, drain, subscription service handles, and typed carrier/adapter failures",
        "the package and check lakefiles/manifests resolve sc-http-lean v0.33.0 and LeanIn v0.34.1; no v0.21 `clientKind`/old pool/`TransportWsLeanin` API remains",
        "any limitation or helper boundary (e.g. shared-Executor embedding arriving in v0.34.0 #257) is recorded rather than silently worked around"
      ],
      "commit": "client-service-leanin: port to the sc-http-lean v0.33.0 client and WebSocketLeanin surface"
    },
    {
      "id": "N6",
      "title": "Port the incremental and integration checks to sc-http-lean v0.33.0",
      "outcome": "The multipart incremental check (`tests/transport/incremental`) and the end-to-end integration check (`tests/integration`) are ported onto the v0.33.0 seam: the incremental check uses `TransportLeanin.Client.openStream` `.streaming` (no legacy `TransportLeanin.Pool.sendStream`), the integration check uses `Http.Client` values with `TransportStd.Client` (no legacy `TransportStd.Pool` one-shot/pool records); both packages and their manifests pin sc-http-lean v0.33.0 (LeanIn v0.34.1 where used) and their checks pass.",
      "dependsOn": [
        "N1",
        "L6"
      ],
      "consumes": [
        "HTTP",
        "LANG",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "tests/integration/",
        "tests/transport/incremental/",
        "fixtures/transport/incremental/",
        "fixtures/integration/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "`tests/transport/incremental` builds and `transport-incremental-check` passes on the v0.33.0 pins over its loopback peer",
        "`tests/integration` builds and `integration-check` passes (9 rows) on the v0.33.0 pins over its loopback peer, using the generated fixture operation and the v0.33.0 TransportStd.Client/Http.Client surface",
        "the lakefiles and manifests for both packages resolve sc-http-lean v0.33.0 and no legacy Pool API name remains; `DepsCheck` is updated by the follow-up adoption-completion item"
      ],
      "commit": "tests: port the incremental and integration checks to sc-http-lean v0.33.0"
    },
    {
      "id": "N7",
      "title": "Adoption completion: DepsCheck, measured pins, and full gate",
      "outcome": "`tests/integration/DepsCheck.lean` asserts the sc-http-lean v0.33.0 / LeanIn v0.34.1 / sc_tls v0.9.0 pins across every lakefile and tracked manifest in the repository (including the packages and checks added since the earlier subset), `ROADMAP.md`'s measured pins and transport status reflect the ported surfaces, and the merged tree passes the full gate: root/codegen/meta builds; pure protocol and codegen checks, macro/schema-module checks, corpus check + contracts; transport-ws, transport-ws-leanin, transport-sse, transport-incremental, service, and integration checks; and DepsCheck.",
      "dependsOn": [
        "N1",
        "N2",
        "N3",
        "N4",
        "N5",
        "N6"
      ],
      "consumes": [
        "HTTP",
        "LANG",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "tests/integration/DepsCheck.lean",
        "ROADMAP.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "`DepsCheck.lean` runs from the repository root and passes over the full lakefile/manifest set at the new pins (no v0.21/v0.18/v0.7 token left in tracked lakefiles or manifests)",
        "the full gate passes on the merged tree: root build, codegen build + checks, meta build, schema-module and macro checks, codegen-corpus check + contracts, protocol check, transport-ws, transport-ws-leanin, transport-sse, transport-incremental, service and integration checks, and DepsCheck",
        "the measured pins in ROADMAP.md name sc-http-lean v0.33.0 and LeanIn v0.34.1 (and the transport status reflects the ported surfaces)"
      ],
      "commit": "deps: reconcile the sc-http-lean v0.33.0 pin contracts and measured pins"
    },
    {
      "id": "N8",
      "title": "Adopt sc-http-lean v0.34.0",
      "outcome": "Every tracked pin and manifest resolves sc-http-lean v0.34.0 (commit cff057467fd38cd71c49d1e35ba64775f06e69f1) with LeanIn v0.34.1 and sc_tls-lean v0.9.0 where required; wherever the repository's adapters or checks touch a surface changed in v0.34.0 (the typed `Client.Error.streamProtocol` cause and `unprocessed` stream helpers, incremental retaining-body handling, the shared-executor helpers, HTTPS HTTP/2 streaming), they are adapted to the typed surface with no rendered error-text matching; `tests/integration/DepsCheck.lean` validates the v0.34.0 pins across all 16 lakefiles and 16 manifests with a stale-token scan; the ROADMAP measured-pin note names v0.34.0; and the full merged-tree gate passes.",
      "dependsOn": [
        "N7"
      ],
      "consumes": [
        "HTTP",
        "LANG",
        "RESP",
        "GEN"
      ],
      "ownedPaths": [
        "lakefile.lean",
        "lake-manifest.json",
        "codegen/",
        "meta/",
        "packages/",
        "tests/",
        "ROADMAP.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "all 16 lakefiles and 16 manifests pin sc-http-lean v0.34.0 (cff057467fd38cd71c49d1e35ba64775f06e69f1), LeanIn v0.34.1 and sc_tls-lean v0.9.0 where required, with complete manifests (including the path-dependency packages such as tests/schema-module inheriting codegen)",
        "any adapter or check touching the changed v0.34.0 surfaces compiles and passes against the typed surface (no rendered error-text matching), with the adaptation recorded",
        "tests/integration/DepsCheck.lean constants and stale lists updated to v0.34.0 and the check passes (all lakefiles, all manifests, stale-token scan)",
        "ROADMAP measured-pin note names sc-http-lean v0.34.0 (cff057467fd38cd71c49d1e35ba64775f06e69f1) with LeanIn v0.34.1 and sc_tls-lean v0.9.0",
        "full merged-tree gate green: root/codegen/meta builds; pure protocol check; 22 codegen checks; macro-check 35/35; schema-module-check 23/23; codegen-corpus 278/128 + sample + 3 contracts; transport ws (WS1-WS12), ws-leanin (LI1-LI14 + contracts), sse (SSE1-SSE8), incremental (INC1-INC2); service-check 9; integration-check 9; DepsCheck"
      ],
      "commit": "deps: adopt sc-http-lean v0.34.0"
    }
  ]
}
```
