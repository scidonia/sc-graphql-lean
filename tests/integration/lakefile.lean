import Lake
open Lake DSL

/-!
The end-to-end integration check: one generated GraphQL operation carried over the pinned
`Std.Async` transport against a loopback peer the check starts.

The package is separate from the root library so a plain `lake build` at the root still compiles
only `GraphQL`. It requires the root package for the pure protocol mapping and the pinned
`transport-std` subpackage for the bounded standalone client route. The generated operation is
compiled from the tracked `fixtures/codegen/Generated.lean` source, which stays read-only.
-/

package integration where
  version := v!"0.4.0"
  description := "End-to-end GraphQL-over-HTTP evidence for a generated operation."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root library: the pure protocol mapping and response decoder. -/
require graphql from "../.."

/-- The shared HTTP package, pinned by the same tag the adapter requires. Naming it directly keeps
this package's lock portable: a consumer inherits the git pin rather than a path into a build
directory. -/
require http from git "https://github.com/scidonia/sc-http-lean.git"@"v0.33.0"

/-- The shared `Std.Async` adapter, pinned by the same tag as the root package. The adapter's own
`require http from "../.."` resolves to the `http` package pinned above, so both share one HTTP
source tree. -/
require «transport-std» from
  git "https://github.com/scidonia/sc-http-lean.git"@"v0.33.0" / "packages/transport-std"

/-- The tracked generated module. It is compiled from its source location without being edited. -/
lean_lib Generated where
  srcDir := "../../fixtures/codegen"
  globs := #[.one `Generated, .one `GeneratedSchema]

/-- The check executable. It binds one loopback peer and performs bounded exchanges through the
standalone transport client; compiling does not run it. -/
@[default_target]
lean_exe «integration-check» where
  root := `Main
  supportInterpreter := true
  moreLinkArgs := #["-lssl", "-lcrypto"]
