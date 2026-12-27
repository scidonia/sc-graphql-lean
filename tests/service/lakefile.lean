import Lake
open System Lake DSL

/-!
The service-boundary check: a loopback service accepts operations, runs the handlers, and
publishes the results through the `client-service-leanin` public surface.

The package is separate from the library so a plain build of either does not build a check
driver. It requires the root package for the pure GraphQL-over-HTTP request and response mapping
and the service package under test; the service package's own requirements pin `http`,
`transport-leanin`, `websocket-leanin`, `leanin`, and `sc_tls` to sc-http-lean v0.34.0,
LeanIn v0.34.1, and `sc_tls` v0.9.0, and the subscription session runs over
`WebSocketLeanin`. `-luv` is the libuv library LeanIn's socket shim wraps; `-lssl -lcrypto` are
the OpenSSL libraries the pinned TLS bridge wrapped by that carrier needs at link time.
-/

package service where
  version := v!"0.5.0"
  description := "Loopback evidence for the LeanIn service-model client."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure protocol mapping the check builds its operations with. -/
require graphql from "../.."

/-- The service package under test. -/
require «client-service-leanin» from "../../packages/client-service-leanin"

/-- The check executable. Its root module `Main` lives beside this file; compiling does not run
it. -/
@[default_target]
lean_exe «service-check» where
  root := `Main
  srcDir := "."
  moreLinkArgs := #["-luv", "-lssl", "-lcrypto"]
