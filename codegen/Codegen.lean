import Codegen.Model
import Codegen.Render

/-!
# `Codegen`

The code-generation package: the supported-operation model and the deterministic renderer. The
model resolves fragment-argument bindings and conditional directives into the operation's output
shapes, preserves declared or custom directives on the operation, its reached fragment
definitions, and its selections, and records the selection structure; the renderer reconstructs
the document with those directives, entries, and the fragment definitions they reach. The
executable in `Main.lean` selects an operation, checks it, and writes the rendered module.
-/
