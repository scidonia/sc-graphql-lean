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
requests, subscriptions as service handles), and the code generator is its own package. The
schema-module package (`meta/`, package `schema-module`) carries the validation-facts schema codec
(`SchemaModule.Facts`) and the `schema-module-gen` generator; its generated fixture modules live
under `fixtures/schema-module/` and its check package is `tests/schema-module/`. A client for a
particular service belongs in its own repository.

Status: v0.3.0. The layer order, the deferred work, and the open decisions are in [ROADMAP.md](ROADMAP.md).

## Build

```sh
nix develop "path:$PWD" -c lake build
```

The schema-module package builds separately with
`nix develop "path:$PWD" -c lake -d meta build`; its check package builds with
`nix develop "path:$PWD" -c lake -d tests/schema-module build` and runs from the repository root as
`tests/schema-module/.lake/build/bin/schema-module-check`.

## License

Apache License 2.0. Copyright 2026 Scidonia Limited. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
