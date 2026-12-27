import Lake
open System Lake DSL

/-!
The `transport-ws-leanin` package: the `graphql-transport-ws` driver over the
`websocket-leanin` client.

The package carries no protocol logic of its own. `GraphQL.Protocol.Ws` owns the message codec
and the connection and subscription transitions; `websocket-leanin` owns the RFC 6455 frames and
the HTTP upgrade on LeanIn's carrier. This library offers the subprotocol on every connection,
renders the protocol messages the caller asks it to send, decodes the text messages it receives,
and applies the core transitions. Every operation is a `LeanIn.Task.EAsync` computation the
caller runs on its own carrier loop; this package opens no loop, thread, or timer, so the caller
decides when to connect, initialize, subscribe, send, and receive. A subscribe returns the
session with the operation's pure subscription handle, which delivers the result addressed to
that id and reports the completed state when the peer completes the operation. The protocol's
liveness probes run in both directions: a received `ping` is answered with a matching `pong`,
and a caller's `ping` reaches the peer with its payload. Cancelling an active operation sends the
protocol's `complete` for its id, closes only that handle, and leaves the session ready for another
subscription. Closing sends the caller's close code and reason and returns once the peer's
answering close frame completes the handshake.

The sc-http-lean packages are pinned to the same release the root package uses, and LeanIn to
the release that WebSocket client requires. Naming them directly keeps this package's lock
portable: a consumer inherits the git pins rather than a path into a build directory.
-/

package «transport-ws-leanin» where
  version := v!"0.4.0"
  description := "The graphql-transport-ws driver over the websocket-leanin client."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the pure protocol codec and connection transitions this driver applies. -/
require graphql from "../.."

/-- The shared HTTP package the WebSocket client builds on, pinned by the root package's tag. -/
require http from git "https://github.com/scidonia/sc-http-lean.git"@"v0.33.0"

/-- The LeanIn HTTP carrier the WebSocket client upgrades, whose controls this driver's
operations are run under. -/
require «transport-leanin» from
  git "https://github.com/scidonia/sc-http-lean.git"@"v0.33.0" / "packages/transport-leanin"

/-- The RFC 6455 client whose public operations this driver calls. -/
require «websocket-leanin» from
  git "https://github.com/scidonia/sc-http-lean.git"@"v0.33.0" / "packages/websocket-leanin"

/-- The LeanIn runtime the client and this driver's effects run on, pinned to its release tag. -/
require leanin from git "https://github.com/scidonia/leanin"@"v0.34.1"

/-- The driver library. The root module is `TransportWsLeanin`, and the submodule glob adds every
module under `TransportWsLeanin/`. -/
@[default_target]
lean_lib TransportWsLeanin where
  globs := #[.one `TransportWsLeanin, .submodules `TransportWsLeanin]
  precompileModules := true
