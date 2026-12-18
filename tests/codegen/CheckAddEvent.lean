import GeneratedAddEvent
import GeneratedSchema

/-!
# Generated AddEvent module behavior checks

Actor: a package consumer of the generated `AddEvent` module.

Boundary: the generated document constant `Generated_AddEvent.gqlDocument` and variable encoder
`Generated_AddEvent.GqlEncodeVariables_AddEvent` routing its input-object variable through the
shared `GeneratedSchema.GqlEncodeInput_EventWindow`, compiled from the tracked
`fixtures/codegen/GeneratedAddEvent.lean` against the shared vocabulary `GeneratedSchema`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSchema.lean` and then `fixtures/codegen/GeneratedAddEvent.lean` into a
directory on `LEAN_PATH` before running the check; no case reaches a network, clock, or external
service.
-/

open Lean (Json)
open GeneratedSchema
open Generated_AddEvent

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

/-- Actor: a package consumer of the generated `AddEvent` module.
Boundary: `Generated_AddEvent.gqlDocument`.
Outcome: the document constant equals the mutation operation text exactly, and followed by a
newline it equals the tracked `fixtures/codegen/add_event.graphql` bytes. -/
private def checkDocumentText : IO (Except String Unit) := do
  let expected := "mutation AddEvent($input: EventWindow!, $title: String!) {\n  createEvent(title: $title, window: $input) {\n    id\n    title\n    startsAt\n    status\n    tags\n  }\n}"
  let trackedBytes ← IO.FS.readBinFile "fixtures/codegen/add_event.graphql"
  pure do
    let _ ← expect (Generated_AddEvent.gqlDocument == expected)
      s!"the document constant was {repr Generated_AddEvent.gqlDocument}, expected {repr expected}"
    expect ((Generated_AddEvent.gqlDocument ++ "\n").toUTF8 == trackedBytes)
      "the document constant followed by a newline differs from fixtures/codegen/add_event.graphql"

/-- Actor: a package consumer of the generated `AddEvent` module constructing typed variables.
Boundary: `GqlEncodeVariables_AddEvent` routing `gql_input : GqlInput_EventWindow` through
`GqlEncodeInput_EventWindow`.
Outcome: the `input` member encodes through the nested input-object encoder with its required
`startsAt` written and a present `endsAt` written, an omitted `endsAt` produces no member, and
the required scalar `title` variable is written directly in both encodes. -/
private def checkInputObjectVariableEncoding : IO (Except String Unit) := do
  let base : GqlVariables_AddEvent := {
    gql_input := {
      gql_startsAt := "2026-05-01T09:00:00Z"
      gql_endsAt := .omitted
    }
    gql_title := "Standup"
  }
  pure do
    let present ← GqlEncodeVariables_AddEvent
      { base with gql_input := { base.gql_input with
          gql_endsAt := .present (some "2026-05-01T11:00:00Z") } }
    let presentInput ← expectSome (objectMember? present "input")
      "the encoded variables omit the required input member"
    let expectedPresentInput ← parseJson "the expected present input object"
      "{\"startsAt\":\"2026-05-01T09:00:00Z\",\"endsAt\":\"2026-05-01T11:00:00Z\"}"
    let _ ← expect (presentInput == expectedPresentInput)
      s!"the encoded input was {presentInput.compress}, expected {expectedPresentInput.compress}"
    let presentTitle ← expectSome (objectMember? present "title")
      "the encoded variables omit the required title member"
    let _ ← expect (presentTitle == Json.str "Standup")
      s!"the encoded title was {presentTitle.compress}, expected Standup"
    let omitted ← GqlEncodeVariables_AddEvent base
    let omittedInput ← expectSome (objectMember? omitted "input")
      "the encoded variables omit the required input member"
    let expectedOmittedInput ← parseJson "the expected omitted input object"
      "{\"startsAt\":\"2026-05-01T09:00:00Z\"}"
    let _ ← expect (omittedInput == expectedOmittedInput)
      s!"the encoded input was {omittedInput.compress}, expected {expectedOmittedInput.compress}"
    let _ ← expect ((objectMember? omittedInput "endsAt").isNone)
      "an omitted endsAt produced an endsAt member"
    let omittedTitle ← expectSome (objectMember? omitted "title")
      "the encoded variables omit the required title member"
    expect (omittedTitle == Json.str "Standup")
      s!"the encoded title was {omittedTitle.compress}, expected Standup"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("VT18 the generated AddEvent module reconstructs the operation document",
      checkDocumentText),
    ("VT20 the generated AddEvent module encodes its input-object variable through the nested encoder",
      checkInputObjectVariableEncoding)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all generated add event checks passed"
  else
    IO.println s!"{failures} generated add event check(s) failed"
    IO.Process.exit 1
