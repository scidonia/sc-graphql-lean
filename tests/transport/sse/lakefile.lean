import Lake
open System Lake DSL

/-!
The GraphQL SSE transport check: a native executable driven against a loopback HTTP/SSE peer the
check starts on `127.0.0.1`.

The package is separate from the adapter so a plain build of either library does not build a
check driver. It requires the root package for the pure SSE and incremental cores, the adapter
package under test, and the LeanIn HTTP carrier the check hands to the adapter's public open
operations. Those requirements pin `http`, `transport-leanin`, and `leanin` to the releases the
root package uses. `-luv` is the libuv library LeanIn's socket shim wraps; `-lssl -lcrypto` are
the OpenSSL libraries the pinned TLS bridge wrapped by that carrier needs at link time.
-/

package «transport-sse-check» where
  version := v!"0.5.0"
  description := "Loopback evidence for the GraphQL SSE and incremental adapter."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure event-stream, subscription, and incremental cores the check
asserts on. -/
require graphql from "../../.."

/-- The adapter under test. -/
require «transport-sse» from "../../../packages/transport-sse"

/-- The shared HTTP package whose client stream seam the adapter uses and the check's client
speaks, pinned by the root package's tag. -/
require http from git "https://github.com/scidonia/sc-http-lean.git"@"v0.34.0"

/-- The LeanIn HTTP client the check builds its owner-lane client from, pinned by the shared HTTP
package's tag. -/
require «transport-leanin» from
  git "https://github.com/scidonia/sc-http-lean.git"@"v0.34.0" / "packages/transport-leanin"

/-- The LeanIn runtime the client's operations run on, pinned to its release tag. -/
require leanin from git "https://github.com/scidonia/leanin"@"v0.34.1"

/-- The check executable. Its root module `Main` lives beside this file; compiling does not run
it. -/
@[default_target]
lean_exe «transport-sse-check» where
  root := `Main
  srcDir := "."
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]
