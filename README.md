# sc-graphql-lean

A pure GraphQL library for Lean 4: the language, schema, validation, response decoding,
GraphQL-over-HTTP mapping, and the loop-free SSE, WebSocket, and incremental protocol cores, with
transport seams separate from the core.

The core has no runtime dependency. It models executable documents and the schema, validates an
operation, decodes a response envelope, and maps a request and response over HTTP. Transport
adapters and code generation sit above it: `packages/transport-ws-std` and
`packages/transport-ws-leanin` run the `graphql-transport-ws` protocol core over the
`websocket-std` and `websocket-leanin` clients respectively, and expose a queue-backed
subscription pull handle over it (`TransportWsStd.PullHandle`, `TransportWsLeanin.PullHandle`)
whose caller-triggered `reconnect` opens a fresh connection and resubscribes the active operations
as fresh subscriptions, `packages/transport-sse` runs the
SSE and incremental-delivery core over the LeanIn carrier (`transport-leanin`),
`packages/client-service-leanin` runs the client as a LeanIn service (operations as service
requests, subscriptions as service handles), and the code generator is its own package. A client for a particular service belongs in its own
repository.

Status: v0.2.0. The layer order, the deferred work, and the open decisions are in [ROADMAP.md](ROADMAP.md).

## Build

```sh
nix develop "path:$PWD" -c lake build
```

## License

Apache License 2.0. Copyright 2026 Scidonia Limited. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
