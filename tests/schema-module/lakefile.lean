import Lake
open Lake DSL

/-!
The schema-module check: one package that runs the validation-facts codec scenarios, drives the
`schema-module-gen` executable, compiles generated and tracked schema modules, and observes
validation agreement at fixture and GitHub scale. It requires the root package for the GraphQL
schema, parser, and validation layers and the `schema-module` package for the codec and generator.
The executable is the default target and is run from the repository root with the root, `meta`,
and check packages built.
-/

package «schema-module-check» where
  version := v!"0.3.0"
  description := "Checks for the validation-facts codec, schema-module generator, and generated schema modules."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the GraphQL schema type model, parser, and validation layers. -/
require graphql from "../.."

/-- The schema-module package: the validation-facts codec and generator executable. -/
require «schema-module» from "../../meta"

/-- The check harness and contract scenario modules. -/
lean_lib SchemaModuleCheck where
  globs := #[.submodules `SchemaModuleCheck]

/-- The check executable. Compiling does not run it. -/
@[default_target]
lean_exe «schema-module-check» where
  root := `Main
  supportInterpreter := true
