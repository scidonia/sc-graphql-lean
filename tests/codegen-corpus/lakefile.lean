import Lake
open Lake DSL

/-!
The codegen corpus check: one package that runs the `codegen` library in-process over every
tracked corpus case under `fixtures/codegen-corpus/` and classifies each pipeline stage's
outcome. It requires the root package for the GraphQL parser, schema, and validation layers and
the `codegen` package for the operation model and renderer. The executable is the default target
and is run from the repository root; no subprocess is started by the check itself.
-/

package «codegen-corpus» where
  version := v!"0.1.0"
  description := "In-process classification of the tracked codegen corpus."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the GraphQL language, schema, and validation layers. -/
require graphql from "../.."

/-- The code-generation package: `buildOperation` and `render`. -/
require codegen from "../../codegen"

/-- The corpus scan, classification, and summary library. -/
lean_lib CodegenCorpus where
  globs := #[.one `CodegenCorpus, .submodules `CodegenCorpus]

/-- The classification check executable. Compiling does not run it. -/
@[default_target]
lean_exe «codegen-corpus-check» where
  root := `Main
  supportInterpreter := true
