import Codegen.Model
import Codegen.Vocabulary
import Codegen.Render

/-!
# `Codegen`

The code-generation package: the supported-operation model, the shared schema vocabulary
renderer, and the deterministic operation renderer. The model resolves fragment-argument
bindings and conditional directives into the operation's output shapes, preserves declared or
custom directives on the operation, its reached fragment definitions, and its selections, and
records the selection structure. `renderVocabulary` emits one shared module of schema-level
helpers, mapped-scalar aliases, enums, and input objects; `render` emits an operation module that
imports and opens that vocabulary module and references its shared declarations. The executable
in `Main.lean` selects an operation, checks it, and writes the rendered modules.
-/
