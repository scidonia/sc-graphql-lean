import GeneratedFilteredEvents
import GeneratedSchema

/-!
# Generated FilteredEvents module behavior checks

Actor: a package consumer of the generated `GetFilteredEvents` module.

Boundary: the generated public variable encoder `GqlEncodeVariables_GetFilteredEvents`, compiled
from the tracked `fixtures/codegen/GeneratedFilteredEvents.lean` against the shared input-object
encoders `GqlEncodeInput_EventFilter` and `GqlEncodeInput_EventWindow` and enum encoder
`GqlEncodeEnum_EventStatus` from `GeneratedSchema`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSchema.lean` and then `fixtures/codegen/GeneratedFilteredEvents.lean`
into a directory on `LEAN_PATH` before running the check; no case reaches a network, clock, or
external service.
-/

open Lean (Json)
open GeneratedSchema
open Generated_GetFilteredEvents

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

/-- The `filter` member of the encoded variables, failing unless it is a JSON object. -/
private def filterObject (json : Json) : Except String Json := do
  let value ← expectSome (objectMember? json "filter")
    "the encoded variables omit the required filter member"
  match Json.getObj? value with
  | .ok _ => pure value
  | .error _ => throw "the encoded filter member is not a JSON object"

/-- Actor: a package consumer constructing the generated typed variables value.
Boundary: `GqlEncodeVariables_GetFilteredEvents` with `GqlInput_EventFilter`.
Outcome: a required input-object variable is written directly as an object, its required enum
and list fields are written even when the list is empty, and omitted omittable fields produce no
members. -/
private def checkRequiredAndOmittedFields : IO (Except String Unit) := do
  let filter : GqlInput_EventFilter := {
    gql_status := .«SCHEDULED»
    gql_tags := .omitted
    gql_windows := #[]
    gql_statuses := .omitted
    gql_limit := .omitted
    gql_note := .omitted
    gql_when := .omitted
  }
  let variables : GqlVariables_GetFilteredEvents := {
    gql_filter := filter
    gql_alt := .omitted
  }
  pure do
    let encoded ← GqlEncodeVariables_GetFilteredEvents variables
    let filterValue ← filterObject encoded
    let statusValue ← expectSome (objectMember? filterValue "status")
      "the encoded filter omits the required status member"
    let _ ← expect (statusValue == Json.str "SCHEDULED")
      s!"the encoded status was {statusValue.compress}, expected SCHEDULED"
    let windowsValue ← expectSome (objectMember? filterValue "windows")
      "the encoded filter omits the required windows member"
    let expectedEmptyWindows ← parseJson "the expected empty windows array" "[]"
    let _ ← expect (windowsValue == expectedEmptyWindows)
      s!"the encoded windows was {windowsValue.compress}, expected []"
    let _ ← expect ((objectMember? filterValue "tags").isNone)
      "an omitted defaulted tags produced a tags member"
    let _ ← expect ((objectMember? filterValue "limit").isNone)
      "an omitted defaulted limit produced a limit member"
    let _ ← expect ((objectMember? filterValue "statuses").isNone)
      "an omitted nullable statuses produced a statuses member"
    let _ ← expect ((objectMember? filterValue "note").isNone)
      "an omitted nullable note produced a note member"
    expect ((objectMember? filterValue "when").isNone)
      "an omitted nullable when produced a when member"

/-- Actor: a package consumer constructing the generated typed variables value.
Boundary: `GqlEncodeVariables_GetFilteredEvents` with `GqlInput_EventFilter`.
Outcome: a present null omittable field stays distinct from an omitted member, explicit values
on defaulted fields are written as supplied, and a mapped custom scalar encodes through the
mapping. -/
private def checkPresentNullAndExplicitValues : IO (Except String Unit) := do
  let filter : GqlInput_EventFilter := {
    gql_status := .«LIVE»
    gql_tags := .present (some #["general"])
    gql_windows := #[]
    gql_statuses := .omitted
    gql_limit := .present 25
    gql_note := .present none
    gql_when := .present (some "2026-03-01T10:00:00Z")
  }
  let variables : GqlVariables_GetFilteredEvents := {
    gql_filter := filter
    gql_alt := .omitted
  }
  pure do
    let encoded ← GqlEncodeVariables_GetFilteredEvents variables
    let filterValue ← filterObject encoded
    let noteValue ← expectSome (objectMember? filterValue "note")
      "an explicitly present null note produced no note member"
    let _ ← expect (noteValue == Json.null)
      s!"the encoded note was {noteValue.compress}, expected null"
    let limitValue ← expectSome (objectMember? filterValue "limit")
      "a supplied limit produced no limit member"
    let _ ← expect (limitValue == Json.num 25)
      s!"the encoded limit was {limitValue.compress}, expected 25"
    let tagsValue ← expectSome (objectMember? filterValue "tags")
      "a supplied tags produced no tags member"
    let expectedTags ← parseJson "the expected tags array" "[\"general\"]"
    let _ ← expect (tagsValue == expectedTags)
      s!"the encoded tags was {tagsValue.compress}, expected [general]"
    let whenValue ← expectSome (objectMember? filterValue "when")
      "a supplied when produced no when member"
    expect (whenValue == Json.str "2026-03-01T10:00:00Z")
      s!"the encoded when was {whenValue.compress}, expected 2026-03-01T10:00:00Z"

/-- Actor: a package consumer constructing the generated typed variables value.
Boundary: `GqlEncodeVariables_GetFilteredEvents` routing the `windows` list field through
`GqlEncodeInput_EventWindow`.
Outcome: each window recurses through the nested input-object encoder, each window's own
`endsAt` presence is decided at its own element position, and the mapped `DateTime` leaves encode
through the mapping. -/
private def checkNestedInputEncoding : IO (Except String Unit) := do
  let filter : GqlInput_EventFilter := {
    gql_status := .«SCHEDULED»
    gql_tags := .omitted
    gql_windows := #[
      { gql_startsAt := "2026-01-01T08:00:00Z", gql_endsAt := .omitted },
      { gql_startsAt := "2026-02-01T09:30:00Z",
        gql_endsAt := .present (some "2026-02-01T17:00:00Z") }
    ]
    gql_statuses := .omitted
    gql_limit := .omitted
    gql_note := .omitted
    gql_when := .omitted
  }
  let variables : GqlVariables_GetFilteredEvents := {
    gql_filter := filter
    gql_alt := .omitted
  }
  pure do
    let encoded ← GqlEncodeVariables_GetFilteredEvents variables
    let filterValue ← filterObject encoded
    let windowsValue ← expectSome (objectMember? filterValue "windows")
      "the encoded filter omits the required windows member"
    let expectedWindows ← parseJson "the expected nested windows array"
      "[{\"startsAt\":\"2026-01-01T08:00:00Z\"},{\"startsAt\":\"2026-02-01T09:30:00Z\",\"endsAt\":\"2026-02-01T17:00:00Z\"}]"
    expect (windowsValue == expectedWindows)
      s!"the encoded windows was {windowsValue.compress}, expected the nested window objects"

/-- Actor: a package consumer constructing a generated input-object value.
Boundary: `GqlEncodeInput_EventFilter` routing its enum list field through
`GqlEncodeEnum_EventStatus` and its enum field through the same encoder.
Outcome: enum list elements encode as declared names in order, and an undeclared enum field
refuses the encoding with the exact enum diagnostic naming the enum type and the raw value. -/
private def checkEnumFieldEncoding : IO (Except String Unit) := do
  let base : GqlInput_EventFilter := {
    gql_status := .«SCHEDULED»
    gql_tags := .omitted
    gql_windows := #[]
    gql_statuses := .omitted
    gql_limit := .omitted
    gql_note := .omitted
    gql_when := .omitted
  }
  pure do
    match GqlEncodeInput_EventFilter
        { base with gql_statuses := .present (some #[.«SCHEDULED», .«LIVE»]) } with
    | .ok encoded =>
      let statusesValue ← expectSome (objectMember? encoded "statuses")
        "a supplied statuses produced no statuses member"
      let expectedStatuses ← parseJson "the expected statuses array"
        "[\"SCHEDULED\",\"LIVE\"]"
      expect (statusesValue == expectedStatuses)
        s!"the encoded statuses was {statusesValue.compress}, expected [SCHEDULED, LIVE]"
    | .error message =>
      throw s!"the declared statuses refused the encoding: {message}"
    match GqlEncodeInput_EventFilter { base with gql_status := .other "POSTPONED" } with
    | .ok encodedJson =>
      throw s!"an undeclared enum field encoded to {encodedJson.compress}, expected a refusal"
    | .error message =>
      expect (message == "enum type EventStatus has no declared value POSTPONED; only declared values can be encoded")
        s!"the refusal was {repr message}, expected the undeclared-value diagnostic for EventStatus and POSTPONED"

/-- Actor: a package consumer constructing the generated typed variables value.
Boundary: `GqlEncodeVariables_GetFilteredEvents` over its required `GqlInput_EventFilter`
variable and its omittable `GqlPresence (Option GqlInput_EventWindow)` variable.
Outcome: the required variable is written directly while an omitted omittable variable produces
no member, a supplied window encodes through the nested input-object encoder with the required
variable still present, and a present null omittable variable produces a JSON null member with
the required variable still present. -/
private def checkInputObjectVariables : IO (Except String Unit) := do
  let filter : GqlInput_EventFilter := {
    gql_status := .«SCHEDULED»
    gql_tags := .omitted
    gql_windows := #[]
    gql_statuses := .omitted
    gql_limit := .omitted
    gql_note := .omitted
    gql_when := .omitted
  }
  pure do
    let omitted ← GqlEncodeVariables_GetFilteredEvents
      { gql_filter := filter, gql_alt := .omitted }
    let _ ← filterObject omitted
    let _ ← expect ((objectMember? omitted "alt").isNone)
      "an omitted nullable $alt produced an alt member"
    let present ← GqlEncodeVariables_GetFilteredEvents
      { gql_filter := filter
        gql_alt := .present (some {
          gql_startsAt := "2026-04-01T12:00:00Z"
          gql_endsAt := .omitted
        }) }
    let _ ← filterObject present
    let altValue ← expectSome (objectMember? present "alt")
      "a supplied $alt produced no alt member"
    let expectedAlt ← parseJson "the expected alt object"
      "{\"startsAt\":\"2026-04-01T12:00:00Z\"}"
    let _ ← expect (altValue == expectedAlt)
      s!"the encoded alt was {altValue.compress}, expected the nested window object"
    let nullAlt ← GqlEncodeVariables_GetFilteredEvents
      { gql_filter := filter, gql_alt := .present none }
    let _ ← filterObject nullAlt
    let altNull ← expectSome (objectMember? nullAlt "alt")
      "an explicitly present null $alt produced no alt member"
    expect (altNull == Json.null)
      s!"the encoded alt was {altNull.compress}, expected null"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("VT12 the generated FilteredEvents module writes required input-object fields and omits omitted ones",
      checkRequiredAndOmittedFields),
    ("VT13 the generated FilteredEvents module encodes present null and explicit omittable values",
      checkPresentNullAndExplicitValues),
    ("VT14 the generated FilteredEvents module recurses into nested input objects and encodes lists elementwise",
      checkNestedInputEncoding),
    ("VT15 the generated FilteredEvents module encodes enum fields and propagates an enum refusal",
      checkEnumFieldEncoding),
    ("VT16 the generated FilteredEvents module writes a required input object directly and presence-wraps an omittable one",
      checkInputObjectVariables)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all generated filtered events checks passed"
  else
    IO.println s!"{failures} generated filtered events check(s) failed"
    IO.Process.exit 1
