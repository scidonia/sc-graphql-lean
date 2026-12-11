import Lake
open System Lake DSL

/-!
The `graphql-transport-ws` transport check: a native executable driven against a loopback
WebSocket peer the check starts on `127.0.0.1`.

The package is separate from the adapter so a plain build of either library does not build a
check driver. It requires the root package for the pure protocol values and the adapter package
for the session over the pinned `websocket-std` client; the adapter's own requirements pin
`http`, `transport-std`, and `websocket-std` to the sc-http-lean release the root package uses.
`-lssl -lcrypto` are the OpenSSL libraries the pinned TLS bridge wrapped by that client needs at
link time.
-/

package «transport-ws» where
  version := v!"0.1.0"
  description := "Loopback evidence for the graphql-transport-ws adapter."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure protocol codec and connection transitions the check asserts on. -/
require graphql from "../../.."

/-- The adapter under test. -/
require «transport-ws-std» from "../../../packages/transport-ws-std"

/-- The check executable. Its root module `Main` lives beside this file; compiling does not run
it. -/
@[default_target]
lean_exe «transport-ws-check» where
  root := `Main
  srcDir := "."
  supportInterpreter := true
  moreLinkArgs := #["-lssl", "-lcrypto"]
