import Lake
open System Lake DSL

/-!
The `graphql-transport-ws` LeanIn transport check: a native executable driven against a loopback
WebSocket peer the check starts on `127.0.0.1`.

The package is separate from the adapter so a plain build of either library does not build a
check driver. It requires the root package for the pure protocol values and the adapter package
for the session over the pinned `websocket-leanin` client; the adapter's own requirements pin
`http`, `transport-leanin`, `websocket-leanin`, and `leanin` to the releases the root package
uses. `-luv` is the libuv library LeanIn's socket shim wraps; `-lssl -lcrypto` are the OpenSSL
libraries the pinned TLS bridge wrapped by that client needs at link time.
-/

package «transport-ws-leanin-check» where
  version := v!"0.2.0"
  description := "Loopback evidence for the graphql-transport-ws LeanIn adapter."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure protocol codec and connection transitions the check asserts on. -/
require graphql from "../../.."

/-- The adapter under test. -/
require «transport-ws-leanin» from "../../../packages/transport-ws-leanin"

/-- The check executable. Its root module `Main` lives beside this file; compiling does not run
it. -/
@[default_target]
lean_exe «transport-ws-leanin-check» where
  root := `Main
  srcDir := "."
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]
