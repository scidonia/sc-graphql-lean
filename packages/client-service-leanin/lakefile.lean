import Lake
open System Lake DSL

/-!
The `client-service-leanin` package: a GraphQL client that runs as a LeanIn service.

Operations are accepted as service requests, one handler performs each HTTP exchange, and the
exchange result is published through the service's publication computation. The HTTP mapping is
the pure `GraphQL.Protocol.Http` one; the carrier is sc-http-lean v0.34.0's
`TransportLeanin.Client`/`Standalone` over the `Http.Client` policy, and the subscription session
is a local wrapper over `WebSocketLeanin` and `GraphQL.Protocol.Ws`. The service shell is LeanIn's
`LeanIn.Async.Service`, so the package adds no scheduler, loop, or dispatch machinery of its own.

The sc-http-lean and LeanIn packages are pinned directly, as the sibling adapter packages do, so
this package's lock does not depend on a path into a build directory.
-/

package «client-service-leanin» where
  version := v!"0.5.0"
  description := "A GraphQL query/mutation client that runs as a LeanIn service."
  keywords := #["graphql", "client", "leanin", "http"]
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure GraphQL-over-HTTP request and response mapping. -/
require graphql from "../.."

/-- The shared HTTP values, policy, and engine the transport adapter builds on. -/
require http from git "https://github.com/scidonia/sc-http-lean"@"v0.34.0"

/-- The HTTP client/standalone carrier this service exchanges over. -/
require «transport-leanin» from
  git "https://github.com/scidonia/sc-http-lean"@"v0.34.0" / "packages/transport-leanin"

/-- The WebSocket client the local graphql-transport-ws subscription session runs over. -/
require «websocket-leanin» from
  git "https://github.com/scidonia/sc-http-lean"@"v0.34.0" / "packages/websocket-leanin"

/-- The concurrency runtime whose service shell accepts and dispatches the operations. -/
require leanin from git "https://github.com/scidonia/leanin"@"v0.34.1"

/-- The shared TLS session the carrier's verified `https` route uses. -/
require sc_tls from git "https://github.com/scidonia/sc-tls-lean.git"@"v0.9.0"

/-- The service library. The root module is `ClientServiceLeanin`, and the submodule glob adds
every module under `ClientServiceLeanin/`. -/
@[default_target]
lean_lib ClientServiceLeanin where
  globs := #[.one `ClientServiceLeanin, .submodules `ClientServiceLeanin]
