import GraphQL.Response

/-!
Shared schema vocabulary; operation modules import and open its namespace.
Regenerate with the codegen executable; do not edit.
-/

namespace GeneratedGitHubSchema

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

abbrev GqlScalar_URI := String
def GqlDecodeScalar_URI : Json → Except DecodeError GqlScalar_URI := asString
def GqlEncodeScalar_URI : GqlScalar_URI → Except String Json := fun gqlValue => .ok (Json.str gqlValue)

inductive GqlEnum_IssueEventConfidenceLevel where
  | «HIGH»
  | «LOW»
  | «MEDIUM»
  | other (raw : String)
deriving Repr, BEq

def GqlDecodeEnum_IssueEventConfidenceLevel (gqlJson : Json) : Except DecodeError GqlEnum_IssueEventConfidenceLevel := do
  let gqlText ← asString gqlJson
  match gqlText with
  | "HIGH" => .ok (.«HIGH»)
  | "LOW" => .ok (.«LOW»)
  | "MEDIUM" => .ok (.«MEDIUM»)
  | gqlOther => .ok (.other gqlOther)

def GqlEncodeEnum_IssueEventConfidenceLevel (gqlValue : GqlEnum_IssueEventConfidenceLevel) : Except String Json :=
  match gqlValue with
  | .«HIGH» => .ok (Json.str "HIGH")
  | .«LOW» => .ok (Json.str "LOW")
  | .«MEDIUM» => .ok (Json.str "MEDIUM")
  | .other gqlRaw => .error s!"enum type IssueEventConfidenceLevel has no declared value {gqlRaw}; only declared values can be encoded"

inductive GqlEnum_IssueOrderField where
  | «COMMENTS»
  | «CREATED_AT»
  | «UPDATED_AT»
  | other (raw : String)
deriving Repr, BEq

def GqlDecodeEnum_IssueOrderField (gqlJson : Json) : Except DecodeError GqlEnum_IssueOrderField := do
  let gqlText ← asString gqlJson
  match gqlText with
  | "COMMENTS" => .ok (.«COMMENTS»)
  | "CREATED_AT" => .ok (.«CREATED_AT»)
  | "UPDATED_AT" => .ok (.«UPDATED_AT»)
  | gqlOther => .ok (.other gqlOther)

def GqlEncodeEnum_IssueOrderField (gqlValue : GqlEnum_IssueOrderField) : Except String Json :=
  match gqlValue with
  | .«COMMENTS» => .ok (Json.str "COMMENTS")
  | .«CREATED_AT» => .ok (Json.str "CREATED_AT")
  | .«UPDATED_AT» => .ok (Json.str "UPDATED_AT")
  | .other gqlRaw => .error s!"enum type IssueOrderField has no declared value {gqlRaw}; only declared values can be encoded"

inductive GqlEnum_OrderDirection where
  | «ASC»
  | «DESC»
  | other (raw : String)
deriving Repr, BEq

def GqlDecodeEnum_OrderDirection (gqlJson : Json) : Except DecodeError GqlEnum_OrderDirection := do
  let gqlText ← asString gqlJson
  match gqlText with
  | "ASC" => .ok (.«ASC»)
  | "DESC" => .ok (.«DESC»)
  | gqlOther => .ok (.other gqlOther)

def GqlEncodeEnum_OrderDirection (gqlValue : GqlEnum_OrderDirection) : Except String Json :=
  match gqlValue with
  | .«ASC» => .ok (Json.str "ASC")
  | .«DESC» => .ok (Json.str "DESC")
  | .other gqlRaw => .error s!"enum type OrderDirection has no declared value {gqlRaw}; only declared values can be encoded"

inductive GqlEnum_SearchType where
  | «DISCUSSION»
  | «ISSUE»
  | «ISSUE_ADVANCED»
  | «ISSUE_HYBRID»
  | «ISSUE_SEMANTIC»
  | «REPOSITORY»
  | «USER»
  | other (raw : String)
deriving Repr, BEq

def GqlDecodeEnum_SearchType (gqlJson : Json) : Except DecodeError GqlEnum_SearchType := do
  let gqlText ← asString gqlJson
  match gqlText with
  | "DISCUSSION" => .ok (.«DISCUSSION»)
  | "ISSUE" => .ok (.«ISSUE»)
  | "ISSUE_ADVANCED" => .ok (.«ISSUE_ADVANCED»)
  | "ISSUE_HYBRID" => .ok (.«ISSUE_HYBRID»)
  | "ISSUE_SEMANTIC" => .ok (.«ISSUE_SEMANTIC»)
  | "REPOSITORY" => .ok (.«REPOSITORY»)
  | "USER" => .ok (.«USER»)
  | gqlOther => .ok (.other gqlOther)

def GqlEncodeEnum_SearchType (gqlValue : GqlEnum_SearchType) : Except String Json :=
  match gqlValue with
  | .«DISCUSSION» => .ok (Json.str "DISCUSSION")
  | .«ISSUE» => .ok (Json.str "ISSUE")
  | .«ISSUE_ADVANCED» => .ok (Json.str "ISSUE_ADVANCED")
  | .«ISSUE_HYBRID» => .ok (Json.str "ISSUE_HYBRID")
  | .«ISSUE_SEMANTIC» => .ok (Json.str "ISSUE_SEMANTIC")
  | .«REPOSITORY» => .ok (Json.str "REPOSITORY")
  | .«USER» => .ok (Json.str "USER")
  | .other gqlRaw => .error s!"enum type SearchType has no declared value {gqlRaw}; only declared values can be encoded"

structure GqlInput_AgentAssignmentInput where
  gql_baseRef : GqlPresence (Option String)
  gql_customAgent : GqlPresence (Option String)
  gql_customInstructions : GqlPresence (Option String)
  gql_targetRepositoryId : GqlPresence (Option String)
deriving Repr, BEq

def GqlEncodeInput_AgentAssignmentInput (gqlInput : GqlInput_AgentAssignmentInput) : Except String Json := do
  let mut gqlMembers : Array (String × Json) := #[]
  match gqlInput.gql_baseRef with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("baseRef", gqlEncoded)
  match gqlInput.gql_customAgent with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("customAgent", gqlEncoded)
  match gqlInput.gql_customInstructions with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("customInstructions", gqlEncoded)
  match gqlInput.gql_targetRepositoryId with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("targetRepositoryId", gqlEncoded)
  return Json.mkObj gqlMembers.toList

structure GqlInput_IssueFieldCreateOrUpdateInput where
  gql_confidence : GqlPresence (Option GqlEnum_IssueEventConfidenceLevel)
  gql_dateValue : GqlPresence (Option String)
  gql_delete : GqlPresence (Option Bool)
  gql_fieldId : String
  gql_multiSelectOptionIds : GqlPresence (Option (Array String))
  gql_numberValue : GqlPresence (Option Float)
  gql_rationale : GqlPresence (Option String)
  gql_singleSelectOptionId : GqlPresence (Option String)
  gql_suggest : GqlPresence (Option Bool)
  gql_textValue : GqlPresence (Option String)
deriving Repr, BEq

def GqlEncodeInput_IssueFieldCreateOrUpdateInput (gqlInput : GqlInput_IssueFieldCreateOrUpdateInput) : Except String Json := do
  let mut gqlMembers : Array (String × Json) := #[]
  match gqlInput.gql_confidence with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => GqlEncodeEnum_IssueEventConfidenceLevel gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("confidence", gqlEncoded)
  match gqlInput.gql_dateValue with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("dateValue", gqlEncoded)
  match gqlInput.gql_delete with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.bool gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("delete", gqlEncoded)
  let gqlEncoded ← (fun gqlValue => .ok (Json.str gqlValue)) gqlInput.gql_fieldId
  gqlMembers := gqlMembers.push ("fieldId", gqlEncoded)
  match gqlInput.gql_multiSelectOptionIds with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (GqlEncodeArray (fun gqlValue => .ok (Json.str gqlValue))) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("multiSelectOptionIds", gqlEncoded)
  match gqlInput.gql_numberValue with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => GqlEncodeFloat gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("numberValue", gqlEncoded)
  match gqlInput.gql_rationale with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("rationale", gqlEncoded)
  match gqlInput.gql_singleSelectOptionId with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("singleSelectOptionId", gqlEncoded)
  match gqlInput.gql_suggest with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.bool gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("suggest", gqlEncoded)
  match gqlInput.gql_textValue with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("textValue", gqlEncoded)
  return Json.mkObj gqlMembers.toList

structure GqlInput_CreateIssueInput where
  gql_agentAssignment : GqlPresence (Option GqlInput_AgentAssignmentInput)
  gql_assigneeIds : GqlPresence (Option (Array String))
  gql_body : GqlPresence (Option String)
  gql_clientMutationId : GqlPresence (Option String)
  gql_issueFields : GqlPresence (Option (Array GqlInput_IssueFieldCreateOrUpdateInput))
  gql_issueTemplate : GqlPresence (Option String)
  gql_issueTypeId : GqlPresence (Option String)
  gql_labelIds : GqlPresence (Option (Array String))
  gql_milestoneId : GqlPresence (Option String)
  gql_parentIssueId : GqlPresence (Option String)
  gql_projectIds : GqlPresence (Option (Array String))
  gql_projectV2Ids : GqlPresence (Option (Array String))
  gql_repositoryId : String
  gql_statusId : GqlPresence (Option String)
  gql_title : String
deriving Repr, BEq

def GqlEncodeInput_CreateIssueInput (gqlInput : GqlInput_CreateIssueInput) : Except String Json := do
  let mut gqlMembers : Array (String × Json) := #[]
  match gqlInput.gql_agentAssignment with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => GqlEncodeInput_AgentAssignmentInput gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("agentAssignment", gqlEncoded)
  match gqlInput.gql_assigneeIds with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (GqlEncodeArray (fun gqlValue => .ok (Json.str gqlValue))) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("assigneeIds", gqlEncoded)
  match gqlInput.gql_body with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("body", gqlEncoded)
  match gqlInput.gql_clientMutationId with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("clientMutationId", gqlEncoded)
  match gqlInput.gql_issueFields with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (GqlEncodeArray GqlEncodeInput_IssueFieldCreateOrUpdateInput) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("issueFields", gqlEncoded)
  match gqlInput.gql_issueTemplate with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("issueTemplate", gqlEncoded)
  match gqlInput.gql_issueTypeId with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("issueTypeId", gqlEncoded)
  match gqlInput.gql_labelIds with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (GqlEncodeArray (fun gqlValue => .ok (Json.str gqlValue))) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("labelIds", gqlEncoded)
  match gqlInput.gql_milestoneId with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("milestoneId", gqlEncoded)
  match gqlInput.gql_parentIssueId with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("parentIssueId", gqlEncoded)
  match gqlInput.gql_projectIds with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (GqlEncodeArray (fun gqlValue => .ok (Json.str gqlValue))) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("projectIds", gqlEncoded)
  match gqlInput.gql_projectV2Ids with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (GqlEncodeArray (fun gqlValue => .ok (Json.str gqlValue))) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("projectV2Ids", gqlEncoded)
  let gqlEncoded ← (fun gqlValue => .ok (Json.str gqlValue)) gqlInput.gql_repositoryId
  gqlMembers := gqlMembers.push ("repositoryId", gqlEncoded)
  match gqlInput.gql_statusId with
  | .omitted => pure ()
  | .present gqlValue => do
      let gqlEncoded ← (fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => (fun gqlValue => .ok (Json.str gqlValue)) gqlInner) gqlValue
      gqlMembers := gqlMembers.push ("statusId", gqlEncoded)
  let gqlEncoded ← (fun gqlValue => .ok (Json.str gqlValue)) gqlInput.gql_title
  gqlMembers := gqlMembers.push ("title", gqlEncoded)
  return Json.mkObj gqlMembers.toList

structure GqlInput_IssueOrder where
  gql_direction : GqlEnum_OrderDirection
  gql_field : GqlEnum_IssueOrderField
deriving Repr, BEq

def GqlEncodeInput_IssueOrder (gqlInput : GqlInput_IssueOrder) : Except String Json := do
  let mut gqlMembers : Array (String × Json) := #[]
  let gqlEncoded ← GqlEncodeEnum_OrderDirection gqlInput.gql_direction
  gqlMembers := gqlMembers.push ("direction", gqlEncoded)
  let gqlEncoded ← GqlEncodeEnum_IssueOrderField gqlInput.gql_field
  gqlMembers := gqlMembers.push ("field", gqlEncoded)
  return Json.mkObj gqlMembers.toList
