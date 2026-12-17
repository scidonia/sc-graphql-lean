import Lake
open System Lake DSL

/-!
The `client-service-leanin` package: a GraphQL client that runs as a LeanIn service.

Operations are accepted as service requests, one handler performs each HTTP exchange, and the
exchange result is published through the service's publication computation. The HTTP mapping is
the pure `GraphQL.Protocol.Http` one; the carrier is sc-http's `transport-leanin` adapter over
LeanIn. The service shell is LeanIn's `LeanIn.Async.Service`, so the package adds no scheduler,
loop, or dispatch machinery of its own.

The sc-http-lean and LeanIn packages are pinned directly, as the sibling adapter packages do, so
this package's lock does not depend on a path into a build directory.
-/

package «client-service-leanin» where
  version := v!"0.3.0"
  description := "A GraphQL query/mutation client that runs as a LeanIn service."
  keywords := #["graphql", "client", "leanin", "http"]
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure GraphQL-over-HTTP request and response mapping. -/
require graphql from "../.."

/-- The shared HTTP values and engine the transport adapter builds on. -/
require http from git "https://github.com/scidonia/sc-http-lean.git"@"v0.21.0"

/-- The HTTP carrier this service exchanges over. -/
require «transport-leanin» from
  git "https://github.com/scidonia/sc-http-lean.git"@"v0.21.0" / "packages/transport-leanin"

/-- The graphql-transport-ws adapter subscription sessions run over. -/
require «transport-ws-leanin» from "../transport-ws-leanin"

/-- The concurrency runtime whose service shell accepts and dispatches the operations. -/
require leanin from git "https://github.com/scidonia/leanin"@"v0.18.0"

/-- The service library. The root module is `ClientServiceLeanin`, and the submodule glob adds
every module under `ClientServiceLeanin/`. -/
@[default_target]
lean_lib ClientServiceLeanin where
  globs := #[.one `ClientServiceLeanin, .submodules `ClientServiceLeanin]
