import Lake
open Lake DSL

/-!
The gql-macro check: one package that runs the elaboration-time quotation macro scenarios,
compiles tracked schema and vocabulary fixtures into temporary directories, drives the
`schema-module-gen` executable for GitHub-scale codec modules, and spawns bounded `lean`
consumer and compile-failure probes. The executable is the default target and is run from the
repository root after the root, `codegen`, and `meta` packages are built.
-/

package «gql-macro-check» where
  version := v!"0.4.0"
  description := "Checks for the elaboration-time GraphQL quotation macro."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the GraphQL schema, language, validation, response, and protocol modules. -/
require graphql from "../.."

/-- The code-generation package: the operation model, renderer, and vocabulary renderer. -/
require codegen from "../../codegen"

/-- The schema-module package: the validation-facts codec and the macro library. -/
require «schema-module» from "../../meta"

/-- The check harness and scenario modules. -/
lean_lib MacroCheck where
  globs := #[.submodules `MacroCheck]

/-- The check executable. Compiling does not run it. -/
@[default_target]
lean_exe «macro-check» where
  root := `Main
  supportInterpreter := true
