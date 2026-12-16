import Lake
open Lake DSL

package codegen where
  version := v!"0.1.0"
  description := "GraphQL code generation for a pinned schema and operation."
  license := "Apache-2.0"
  fixedToolchain := true

require graphql from "../"

lean_lib Codegen where
  globs := #[.one `Codegen, .submodules `Codegen]

@[default_target]
lean_exe codegen where
  root := `Main
  supportInterpreter := true
