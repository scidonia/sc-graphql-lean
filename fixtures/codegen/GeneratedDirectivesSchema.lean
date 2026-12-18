import GraphQL.Response

/-!
Shared schema vocabulary; operation modules import and open its namespace.
Regenerate with the codegen executable; do not edit.
-/

namespace GeneratedDirectivesSchema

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

abbrev GqlScalar_DateTime := String
def GqlDecodeScalar_DateTime : Json → Except DecodeError GqlScalar_DateTime := asString
def GqlEncodeScalar_DateTime : GqlScalar_DateTime → Except String Json := fun gqlValue => .ok (Json.str gqlValue)

inductive GqlEnum_EventStatus where
  | «SCHEDULED»
  | «LIVE»
  | «CONCLUDED»
  | other (raw : String)
deriving Repr, BEq

def GqlDecodeEnum_EventStatus (gqlJson : Json) : Except DecodeError GqlEnum_EventStatus := do
  let gqlText ← asString gqlJson
  match gqlText with
  | "SCHEDULED" => .ok (.«SCHEDULED»)
  | "LIVE" => .ok (.«LIVE»)
  | "CONCLUDED" => .ok (.«CONCLUDED»)
  | gqlOther => .ok (.other gqlOther)

def GqlEncodeEnum_EventStatus (gqlValue : GqlEnum_EventStatus) : Except String Json :=
  match gqlValue with
  | .«SCHEDULED» => .ok (Json.str "SCHEDULED")
  | .«LIVE» => .ok (Json.str "LIVE")
  | .«CONCLUDED» => .ok (Json.str "CONCLUDED")
  | .other gqlRaw => .error s!"enum type EventStatus has no declared value {gqlRaw}; only declared values can be encoded"

structure GqlInput_EventWindow where
  gql_startsAt : GqlScalar_DateTime
  gql_endsAt : GqlPresence (Option GqlScalar_DateTime)
deriving Repr, BEq

def GqlEncodeInput_EventWindow (gqlInput : GqlInput_EventWindow) : Except String Json := do
  let mut gqlMembers : Array (String × Json) := #[]
  let gqlEncoded ← GqlEncodeScalar_DateTime gqlInput.gql_startsAt
  gqlMembers := gqlMembers.push ("startsAt", gqlEncoded)
  match gqlInput.gql_endsAt with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => GqlEncodeScalar_DateTime gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("endsAt", gqlEncoded)
  return Json.mkObj gqlMembers.toList

structure GqlInput_EventFilter where
  gql_status : GqlEnum_EventStatus
  gql_tags : GqlPresence (Option (Array String))
  gql_windows : Array GqlInput_EventWindow
  gql_statuses : GqlPresence (Option (Array GqlEnum_EventStatus))
  gql_limit : GqlPresence Int
  gql_note : GqlPresence (Option String)
  gql_when : GqlPresence (Option GqlScalar_DateTime)
deriving Repr, BEq

def GqlEncodeInput_EventFilter (gqlInput : GqlInput_EventFilter) : Except String Json := do
  let mut gqlMembers : Array (String × Json) := #[]
  let gqlEncoded ← GqlEncodeEnum_EventStatus gqlInput.gql_status
  gqlMembers := gqlMembers.push ("status", gqlEncoded)
  match gqlInput.gql_tags with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (GqlEncodeArray (fun gqlValue => .ok (Json.str gqlValue))) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("tags", gqlEncoded)
  let gqlEncoded ← (GqlEncodeArray GqlEncodeInput_EventWindow) gqlInput.gql_windows
  gqlMembers := gqlMembers.push ("windows", gqlEncoded)
  match gqlInput.gql_statuses with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (GqlEncodeArray GqlEncodeEnum_EventStatus) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("statuses", gqlEncoded)
  match gqlInput.gql_limit with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun (gqlValue : Int) => .ok (Json.num gqlValue)) gqlValue
      gqlMembers := gqlMembers.push ("limit", gqlEncoded)
  match gqlInput.gql_note with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("note", gqlEncoded)
  match gqlInput.gql_when with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => GqlEncodeScalar_DateTime gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("when", gqlEncoded)
  return Json.mkObj gqlMembers.toList
