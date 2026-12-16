import Lake
open System Lake DSL

/-!
The `graphql` package: a pure GraphQL library for Lean 4.

The `GraphQL` library is the only default target. Its root module `GraphQL` imports nothing, so
a plain `lake build` compiles the library and nothing else. The submodules arrive as the layers
land, and the globs below pick a module up without a second list to maintain. A test module
stays out of this target.

The `http` dependency supplies the HTTP values the protocol mappings name. The pure core does not
invoke it; an adapter package carries its effects. The WebSocket protocol core imports only
`Lean.Data.Json`, not the HTTP WebSocket message type.
-/

package graphql where
  version := v!"0.1.0"
  description := "A pure GraphQL library for Lean 4."
  keywords := #["graphql", "client", "schema", "parser"]
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  fixedToolchain := true

require http from git "https://github.com/scidonia/sc-http-lean"@"v0.21.0"

/-- The GraphQL library. Its root module is `GraphQL`, and the submodule glob adds every module
under `GraphQL/` as the language, schema, validation, response, and protocol work lands it. Test
modules stay out of this target. -/
@[default_target]
lean_lib GraphQL where
  globs := #[.one `GraphQL, .submodules `GraphQL]
