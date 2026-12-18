import GraphQL.Response

/-!
Shared schema vocabulary; operation modules import and open its namespace.
Regenerate with the codegen executable; do not edit.
-/

namespace GeneratedAbstractSchema

open Lean (Json JsonNumber)
open GraphQL.Response

/-- A value the request may omit, kept apart from a present value. -/
inductive GqlPresence (α : Type) where
  | omitted
  | present (value : α)
deriving Repr, BEq

def GqlDecodePresent (gqlName : String) (gqlDecode : Json → Except DecodeError α)
    (gqlJson : Json) : Except DecodeError (GqlPresence α) :=
  match gqlJson with
  | .obj _ =>
    match member? gqlJson gqlName with
    | none => .ok .omitted
    | some _ => (field gqlName gqlDecode gqlJson).map .present
  | _ => .error { path := #[PathSegment.field gqlName],
                  message := s!"expected an object at member {gqlName}" }

def GqlDecodeArray (gqlDecode : Json → Except DecodeError α) (gqlJson : Json) :
    Except DecodeError (Array α) := do
  let gqlValues ← asArray gqlJson
  gqlValues.mapIdxM fun gqlIndex gqlValue =>
    (gqlDecode gqlValue).mapError fun gqlError =>
      { gqlError with path := #[PathSegment.index gqlIndex] ++ gqlError.path }

def GqlEncodeArray (gqlEncode : α → Except String Json) (gqlValues : Array α) :
    Except String Json := do
  let gqlEncoded ← gqlValues.mapM gqlEncode
  return Json.arr gqlEncoded

def GqlDecodeFloat (gqlJson : Json) : Except DecodeError Float :=
  match gqlJson.getNum? with
  | .ok gqlNumber => .ok gqlNumber.toFloat
  | .error gqlMessage => .error { message := gqlMessage }

def GqlEncodeFloat (gqlValue : Float) : Except String Json :=
  match JsonNumber.fromFloat? gqlValue with
  | .inl gqlMessage => .error gqlMessage
  | .inr gqlNumber => .ok (Json.num gqlNumber)
