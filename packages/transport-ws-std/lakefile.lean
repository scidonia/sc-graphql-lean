import Lake
open System Lake DSL

/-!
The `transport-ws-std` package: the `graphql-transport-ws` driver over the `websocket-std` client.

The package carries no protocol logic of its own. `GraphQL.Protocol.Ws` owns the message codec and
the connection and subscription transitions; `websocket-std` owns the RFC 6455 frames and the
HTTP upgrade. This library offers the subprotocol on every connection, renders the protocol
messages the caller asks it to send, decodes the text messages it receives, applies the core
transitions, and answers a protocol `ping` with the matching `pong`. It opens no thread, timer, or
loop: the caller decides when to receive, send, cancel an operation, and close.

The three sc-http-lean packages are pinned to the same release the root package uses. Naming them
directly keeps this package's lock portable: a consumer inherits the git pin rather than a path
into a build directory.
-/

package «transport-ws-std» where
  version := v!"0.1.0"
  description := "The graphql-transport-ws driver over the websocket-std client."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure protocol codec and connection transitions this driver applies. -/
require graphql from "../.."

/-- The shared HTTP package the WebSocket client builds on, pinned by the root package's tag. -/
require http from git "https://github.com/scidonia/sc-http-lean.git"@"v0.18.0"

/-- The `Std.Async` HTTP carrier the WebSocket client upgrades. -/
require «transport-std» from
  git "https://github.com/scidonia/sc-http-lean.git"@"v0.18.0" / "packages/transport-std"

/-- The RFC 6455 client whose public operations this driver calls. -/
require «websocket-std» from
  git "https://github.com/scidonia/sc-http-lean.git"@"v0.18.0" / "packages/websocket-std"

/-- The driver library. The root module is `TransportWsStd`, and the submodule glob adds every
module under `TransportWsStd/`. -/
@[default_target]
lean_lib TransportWsStd where
  globs := #[.one `TransportWsStd, .submodules `TransportWsStd]
