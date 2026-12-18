import Lake
open Lake DSL

/-!
The `schema-module` package: the validation-facts codec for a pinned GraphQL schema.

The codec imports only `GraphQL.Schema.Type` and the language types it re-exports, so a
generated schema module consumes it without a `Lean` meta dependency. The package is separate
from the root library so a plain root `lake build` still compiles only `GraphQL`.
-/

package «schema-module» where
  version := v!"0.3.0"
  description := "Validation-facts codec and schema module generator for a pinned GraphQL schema."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the GraphQL schema type model and language types. -/
require graphql from "../"

/-- The code-generation package: shared vocabulary and operation renderer. -/
require codegen from "../codegen"

/-- The validation-facts codec library. -/
@[default_target]
lean_lib SchemaModule where
  globs := #[.one `SchemaModule, .submodules `SchemaModule]

/-- The elaboration-time macro library. -/
@[default_target]
lean_lib GqlMacro where
  globs := #[.one `GqlMacro, .submodules `GqlMacro]

/-- The schema-module generator executable. Compiling does not run it. -/
@[default_target]
lean_exe «schema-module-gen» where
  root := `Main
  supportInterpreter := true
