import Lake
open System Lake DSL

/-!
The GraphQL incremental transport check: a native executable driven against a loopback HTTP peer
the check starts on `127.0.0.1`.

The package is separate from the adapter so a plain build of either library does not build a
check driver. It requires the root package for the pure incremental and multipart cores and the
LeanIn HTTP carrier the check drives directly. Those requirements pin `http`,
`transport-leanin`, and `leanin` to the releases the root package uses. `-luv` is the libuv
library LeanIn's socket shim wraps; `-lssl -lcrypto` are the OpenSSL libraries the pinned TLS
bridge wrapped by that carrier needs at link time.
-/

package «transport-incremental-check» where
  version := v!"0.2.0"
  description := "Loopback evidence for the GraphQL multipart incremental reader over the LeanIn carrier."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure incremental, multipart, and protocol cores the check asserts on. -/
require graphql from "../../.."

/-- The shared HTTP package whose carrier route the check speaks, pinned by the root package's tag. -/
require http from git "https://github.com/scidonia/sc-http-lean.git"@"v0.21.0"

/-- The LeanIn HTTP carrier the check drives directly, pinned by the shared HTTP package's tag. -/
require «transport-leanin» from
  git "https://github.com/scidonia/sc-http-lean.git"@"v0.21.0" / "packages/transport-leanin"

/-- The LeanIn runtime the carrier's operations run on, pinned to its release tag. -/
require leanin from git "https://github.com/scidonia/leanin"@"v0.18.0"

/-- The check executable. Its root module `Main` lives beside this file; compiling does not run
it. -/
@[default_target]
lean_exe «transport-incremental-check» where
  root := `Main
  srcDir := "."
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]
