import Codegen.Model
import Codegen.Render

/-!
# `Codegen`

The code-generation package: the supported-operation model and the deterministic renderer. The
model resolves fragment-argument bindings into the operation's output shapes and records the
spread structure, and the renderer reconstructs the document with its spread entries and the
fragment definitions they reach. The executable in `Main.lean` selects an operation, checks it,
and writes the rendered module.
-/
