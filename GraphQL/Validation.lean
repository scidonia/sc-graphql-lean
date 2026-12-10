import GraphQL.Language
import GraphQL.Schema.Type
import GraphQL.Validation.Fields
import GraphQL.Validation.Variables
import GraphQL.Validation.Fragments

/-!
# `GraphQL.Validation`

The composed validation entry point: one call checks a located executable document against a
schema with the validators of `GraphQL.Validation.Fields`, `GraphQL.Validation.Variables`, and
`GraphQL.Validation.Fragments`, and reports at most one rejection as the exact typed error of the
first layer that refuses the document. The layers run unchanged; `validate` states their order.

Parsing happens before this boundary, and the check is pure and total like the layers it
composes.
-/

namespace GraphQL.Validation

open GraphQL.Language
open GraphQL.Schema

/-! ## Result types -/

/-- The validation layer that produced a rejection. The layers are checked in this order. -/
inductive ValidationLayer where
  /-- The field validator, `validateFields`. -/
  | fields
  /-- The variable validator, `validateVariables`. -/
  | variables
  /-- The fragment validator, `validateFragments`. -/
  | fragments
deriving Repr, BEq, DecidableEq

/-- The rejection of a located executable document, tagged with the layer that produced it. A
rule error keeps the layer's own error type unchanged, and a location-path failure keeps the
layer's exact `LocationPathFailure`. -/
inductive ValidationError where
  /-- The field layer rejected the document. -/
  | fields (error : FieldError)
  /-- The variable layer rejected the document. -/
  | variables (error : VariableError)
  /-- The fragment layer rejected the document. -/
  | fragments (error : FragmentError)
  /-- A layer generated a structural path the located document does not resolve. The path is
  preserved exactly and `layer` names the layer that hit it. -/
  | locationPathFailure (layer : ValidationLayer) (failure : LocationPathFailure)
deriving Repr, DecidableEq

/-- The layer that produced `error`. -/
def ValidationError.layer : ValidationError → ValidationLayer
  | .fields _ => .fields
  | .variables _ => .variables
  | .fragments _ => .fragments
  | .locationPathFailure layer _ => layer

/-! ## Composition -/

/-- The rejection one layer would produce, tagged with that layer: a location-path failure is
returned exactly as the layer reported it, and the layer's first rule error is returned as that
layer's own typed error. `.ok ()` means the layer accepted the document. -/
private def layerRejection {α : Type} (layer : ValidationLayer) (tag : α → ValidationError)
    (result : Except LocationPathFailure (Array α)) : Except ValidationError Unit :=
  match result with
  | .error failure => .error (.locationPathFailure layer failure)
  | .ok errors =>
    match errors[0]? with
    | some error => .error (tag error)
    | none => .ok ()

/-- Validate a located executable document against `schema`.

The document is checked in a fixed priority order, and the first rejection among these steps is
the result:

1. `validateFields` — the field, argument, selection-shape, field-merge, and directive rules;
2. `validateVariables` — the variable declaration and usage rules;
3. `validateFragments` — the fragment condition, spread, applicability, cycle, and
   fragment-driven merge rules.

Each layer runs unchanged, and a layer is reached only when every earlier layer accepted the
document. The first layer that reports a non-empty error array rejects the document: its first
element is returned as the exact typed `FieldError`, `VariableError`, or `FragmentError` the
layer produced, so a later layer's lower-priority error never replaces it. When the field layer
and the fragment layer both reject the same fragment-driven merge, the two rejections describe
the same overlap and the field-layer `FieldError` is returned instead of the later fragment
origin-chain diagnostic. A layer's unresolved location path stops the check at that point too
and is returned as `ValidationError.locationPathFailure` with the exact `LocationPathFailure`
and the layer that generated it. The document is accepted — `.ok ()` — only when all three
layers report no error. -/
def validate (schema : Schema) (located : LocatedDocument) : Except ValidationError Unit := do
  let _ ← layerRejection ValidationLayer.fields ValidationError.fields
    (validateFields schema located)
  let _ ← layerRejection ValidationLayer.variables ValidationError.variables
    (validateVariables schema located)
  layerRejection ValidationLayer.fragments ValidationError.fragments
    (validateFragments schema located)

end GraphQL.Validation
