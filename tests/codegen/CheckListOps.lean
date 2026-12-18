import GeneratedListOps
import GeneratedSchema

/-!
# Generated ListOps module behavior checks

Actor: a package consumer of the generated `GetEventsByList` module.

Boundary: the variable encoder `Generated_GetEventsByList.GqlEncodeVariables_GetEventsByList`,
compiled from the tracked `fixtures/codegen/GeneratedListOps.lean` against the shared enum
encoder `GqlEncodeEnum_EventStatus` from `GeneratedSchema`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSchema.lean` and then `fixtures/codegen/GeneratedListOps.lean` into a
directory on `LEAN_PATH` before running the check; no case reaches a network, clock, or external
service.
-/

open Lean (Json)
open GeneratedSchema
open Generated_GetEventsByList

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Take the value of a present option, or fail with `message`. -/
private def expectSome {α : Type} (value : Option α) (message : String) : Except String α :=
  match value with
  | some value => .ok value
  | none => .error message

/-- The value of an object member, if the value is an object that has it. -/
private def objectMember? (json : Json) (name : String) : Option Json :=
  (json.getObjVal? name).toOption

/-- Parse a JSON literal, reporting `label` on failure. -/
private def parseJson (label text : String) : Except String Json :=
  match Json.parse text with
  | .ok json => .ok json
  | .error message => .error s!"{label} is not valid JSON: {message}"

/-- Actor: a package consumer of the generated `GetEventsByList` module constructing typed
variables.
Boundary: `GqlEncodeVariables_GetEventsByList`.
Outcome: a required list variable is written even when empty and binds its element order and
values, omitted nullable list variables produce no member, and a present null nullable list
variable produces a JSON null member distinct from omitted while other members stay present. -/
private def checkListVariableEncoding : IO (Except String Unit) := do
  let base : GqlVariables_GetEventsByList := {
    gql_ids := #[]
    gql_tags := .omitted
    gql_matrix := .omitted
    gql_statuses := .omitted
    gql_windows := .omitted
  }
  pure do
    let encoded ← GqlEncodeVariables_GetEventsByList base
    let emptyIds ← expectSome (objectMember? encoded "ids")
      "the encoded variables omit the required ids member"
    let expectedEmpty ← parseJson "the expected empty ids array" "[]"
    let _ ← expect (emptyIds == expectedEmpty)
      s!"the encoded ids was {emptyIds.compress}, expected []"
    let _ ← expect ((objectMember? encoded "tags").isNone)
      "an omitted nullable $tags produced a tags member"
    let _ ← expect ((objectMember? encoded "matrix").isNone)
      "an omitted nullable $matrix produced a matrix member"
    let _ ← expect ((objectMember? encoded "statuses").isNone)
      "an omitted nullable $statuses produced a statuses member"
    let _ ← expect ((objectMember? encoded "windows").isNone)
      "an omitted nullable $windows produced a windows member"
    let withIds ← GqlEncodeVariables_GetEventsByList { base with gql_ids := #["id-1", "id-2"] }
    let idsMember ← expectSome (objectMember? withIds "ids")
      "the encoded variables omit the required ids member"
    let expectedIds ← parseJson "the expected ids array" "[\"id-1\",\"id-2\"]"
    let _ ← expect (idsMember == expectedIds)
      s!"the encoded ids was {idsMember.compress}, expected [id-1, id-2]"
    let withNullTags ← GqlEncodeVariables_GetEventsByList
      { base with gql_ids := #["id-1"], gql_tags := .present none }
    let presentIds ← expectSome (objectMember? withNullTags "ids")
      "the encoded variables omit the required ids member"
    let expectedPresentIds ← parseJson "the expected ids array" "[\"id-1\"]"
    let _ ← expect (presentIds == expectedPresentIds)
      s!"the encoded ids was {presentIds.compress}, expected [id-1]"
    let nullTags ← expectSome (objectMember? withNullTags "tags")
      "an explicitly present null $tags produced no tags member"
    let _ ← expect (nullTags == Json.null)
      s!"the encoded tags was {nullTags.compress}, expected null"
    let withAlpha ← GqlEncodeVariables_GetEventsByList
      { base with gql_tags := .present (some #["alpha"]) }
    let alphaTags ← expectSome (objectMember? withAlpha "tags")
      "a supplied $tags produced no tags member"
    let expectedAlpha ← parseJson "the expected tags array" "[\"alpha\"]"
    expect (alphaTags == expectedAlpha)
      s!"the encoded tags was {alphaTags.compress}, expected [alpha]"

/-- Actor: a package consumer of the generated `GetEventsByList` module constructing typed
variables.
Boundary: `GqlEncodeVariables_GetEventsByList`.
Outcome: nullable elements encode null at their own positions, a nested list and its inner null
and empty-array slots encode at their own positions with JSON number elements, and omitted
siblings stay absent. -/
private def checkNestedListEncoding : IO (Except String Unit) := do
  let base : GqlVariables_GetEventsByList := {
    gql_ids := #["id-1"]
    gql_tags := .omitted
    gql_matrix := .omitted
    gql_statuses := .omitted
    gql_windows := .omitted
  }
  pure do
    let withTags ← GqlEncodeVariables_GetEventsByList
      { base with gql_tags := .present (some #[none, some "urgent"]) }
    let tagsMember ← expectSome (objectMember? withTags "tags")
      "a supplied $tags produced no tags member"
    let expectedTags ← parseJson "the expected nullable-element tags array"
      "[null,\"urgent\"]"
    let _ ← expect (tagsMember == expectedTags)
      s!"the encoded tags was {tagsMember.compress}, expected [null, urgent]"
    let withMatrix ← GqlEncodeVariables_GetEventsByList
      { base with gql_matrix := .present (some #[some #[1, 2], none, some #[]]) }
    let matrixMember ← expectSome (objectMember? withMatrix "matrix")
      "a supplied $matrix produced no matrix member"
    let expectedMatrix ← parseJson "the expected nested matrix array"
      "[[1,2],null,[]]"
    expect (matrixMember == expectedMatrix)
      s!"the encoded matrix was {matrixMember.compress}, expected [[1,2],null,[]]"

/-- Actor: a package consumer of the generated `GetEventsByList` module constructing typed
variables.
Boundary: `GqlEncodeVariables_GetEventsByList` routing list elements through
`GqlEncodeEnum_EventStatus` and the mapped `DateTime` encoder.
Outcome: enum and mapped-scalar elements encode in order through their own encoders, and an
undeclared enum element refuses the encoding with the exact enum diagnostic naming the enum
type and the raw value. -/
private def checkElementEncoderDispatch : IO (Except String Unit) := do
  let base : GqlVariables_GetEventsByList := {
    gql_ids := #["id-1"]
    gql_tags := .omitted
    gql_matrix := .omitted
    gql_statuses := .omitted
    gql_windows := .omitted
  }
  pure do
    let withStatuses ← GqlEncodeVariables_GetEventsByList
      { base with gql_statuses := .present (some #[.«SCHEDULED», .«LIVE»]) }
    let statusesMember ← expectSome (objectMember? withStatuses "statuses")
      "a supplied $statuses produced no statuses member"
    let expectedStatuses ← parseJson "the expected statuses array"
      "[\"SCHEDULED\",\"LIVE\"]"
    let _ ← expect (statusesMember == expectedStatuses)
      s!"the encoded statuses was {statusesMember.compress}, expected [SCHEDULED, LIVE]"
    let withWindows ← GqlEncodeVariables_GetEventsByList
      { base with
        gql_windows := .present (some #["2026-01-01T08:00:00Z", "2026-02-01T09:30:00Z"]) }
    let windowsMember ← expectSome (objectMember? withWindows "windows")
      "a supplied $windows produced no windows member"
    let expectedWindows ← parseJson "the expected windows array"
      "[\"2026-01-01T08:00:00Z\",\"2026-02-01T09:30:00Z\"]"
    let _ ← expect (windowsMember == expectedWindows)
      s!"the encoded windows was {windowsMember.compress}, expected the mapped scalar strings"
    let refused := GqlEncodeVariables_GetEventsByList
      { base with gql_statuses := .present (some #[.«LIVE», .other "POSTPONED"]) }
    match refused with
    | .ok encodedJson =>
      throw s!"an undeclared enum element encoded to {encodedJson.compress}, expected a refusal"
    | .error message =>
      expect (message == "enum type EventStatus has no declared value POSTPONED; only declared values can be encoded")
        s!"the refusal was {repr message}, expected the undeclared-value diagnostic for EventStatus and POSTPONED"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("VT8 the generated ListOps module encodes required and nullable list variables",
      checkListVariableEncoding),
    ("VT9 the generated ListOps module encodes nullable elements and nested lists elementwise",
      checkNestedListEncoding),
    ("VT10 the generated ListOps module encodes enum and mapped-scalar elements and propagates an element refusal",
      checkElementEncoderDispatch)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all generated listops checks passed"
  else
    IO.println s!"{failures} generated listops check(s) failed"
    IO.Process.exit 1
