import Lake
open Lake DSL

/-!
The codegen corpus check: one package that runs the `codegen` library in-process over every
tracked corpus case under `fixtures/codegen-corpus/`, classifies each pipeline stage's outcome,
and compiles a deterministic representative sample of the render-success modules with the
repository toolchain. It requires the root package for the GraphQL parser, schema, and response
layers and the `codegen` package for the operation model and renderer. The executable is the
default target and is run from the repository root with the root and `codegen` libraries built.
-/

package «codegen-corpus» where
  version := v!"0.4.0"
  description := "Classification and representative-sample compilation of the tracked codegen corpus."
  license := "Apache-2.0"
  fixedToolchain := true

/-- The root package: the GraphQL language, schema, and validation layers. -/
require graphql from "../.."

/-- The code-generation package: `buildOperation` and `render`. -/
require codegen from "../../codegen"

/-- The corpus scan, classification, summary, and sample-compile library. -/
lean_lib CodegenCorpus where
  globs := #[.one `CodegenCorpus, .submodules `CodegenCorpus]

/-- The classification and representative-sample compile check executable. Compiling does not
run it. -/
@[default_target]
lean_exe «codegen-corpus-check» where
  root := `Main
  supportInterpreter := true
