import GeneratedEvent
import GeneratedSchema

/-!
# Generated Event module behavior checks

Actor: a package consumer of the generated `GetEvent` module.

Boundary: the generated public decoder `Generated_GetEvent.GqlDecode_GetEvent`, variable
encoder `Generated_GetEvent.GqlEncodeVariables_GetEvent`, and document constant
`Generated_GetEvent.gqlDocument`, compiled from the tracked
`fixtures/codegen/GeneratedEvent.lean` against the shared vocabulary `GeneratedSchema`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSchema.lean` and then `fixtures/codegen/GeneratedEvent.lean` into a
directory on `LEAN_PATH` before running the check; no case reaches a network, clock, or external
service.
-/

open Lean (Json)
open GraphQL.Response
open GeneratedSchema
open Generated_GetEvent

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

/-- Decode a response envelope through the generated public decoder and take its `event`
object. -/
private def decodeEvent (json : Json) : Except String GqlObject_1 := do
  match GqlDecode_GetEvent json with
  | .error error => throw s!"decode failed at {repr error.path}: {error.message}"
  | .ok response =>
    let root ← match response.data with
      | .value root => pure root
      | .absent => throw "response data is absent, expected a present value"
      | .null => throw "response data is null, expected a present value"
    expectSome root.gql_event "event decoded to null, expected an object"

/-- Parse a JSON literal, reporting `label` on failure. -/
private def parseJson (label text : String) : Except String Json :=
  match Json.parse text with
  | .ok json => .ok json
  | .error message => .error s!"{label} is not valid JSON: {message}"

/-- Actor: a package consumer of the generated `GetEvent` module.
Boundary: `GqlDecode_GetEvent` and `GqlEncodeVariables_GetEvent`.
Outcome: `DateTime` fields and variables decode and encode through the mapping's string decoder
and encoder, with non-null, nullable present, nullable null, and list positions bound to their
own keys and values. -/
private def checkEventScalarMapping : IO (Except String Unit) := do
  let presentEnvelope :=
    "{\"data\":{\"event\":{\"id\":\"event-1\",\"startsAt\":\"2026-01-01T08:00:00Z\",\"recordedAt\":\"2026-01-05T10:00:00Z\",\"milestones\":[\"2026-02-02T09:00:00Z\",\"2026-03-03T09:00:00Z\"]}}}"
  let nullEnvelope :=
    "{\"data\":{\"event\":{\"id\":\"event-1\",\"startsAt\":\"2026-01-01T08:00:00Z\",\"recordedAt\":null,\"milestones\":[\"2026-02-02T09:00:00Z\",\"2026-03-03T09:00:00Z\"]}}}"
  match parseJson "the present envelope" presentEnvelope with
  | .error message => pure (.error message)
  | .ok presentJson =>
    match parseJson "the null envelope" nullEnvelope with
    | .error message => pure (.error message)
    | .ok nullJson =>
      pure do
        let event ← decodeEvent presentJson
        let _ ← expect (event.gql_startsAt == "2026-01-01T08:00:00Z")
          s!"startsAt decoded to {event.gql_startsAt}, expected 2026-01-01T08:00:00Z"
        let _ ← expect (event.gql_recordedAt == some "2026-01-05T10:00:00Z")
          s!"recordedAt decoded to {repr event.gql_recordedAt}, expected 2026-01-05T10:00:00Z"
        let expectedMilestones : Array String :=
          #["2026-02-02T09:00:00Z", "2026-03-03T09:00:00Z"]
        let _ ← expect (event.gql_milestones == some expectedMilestones)
          s!"milestones decoded to {repr event.gql_milestones}, expected {repr expectedMilestones}"
        let nullEvent ← decodeEvent nullJson
        let _ ← expect (nullEvent.gql_recordedAt == none)
          s!"a present null recordedAt decoded to {repr nullEvent.gql_recordedAt}, expected none"
        let untilValue := "2026-01-10T00:00:00Z"
        let base : GqlVariables_GetEvent := {
          gql_id := "event-1"
          gql_since := .omitted
          gql_until := untilValue
        }
        let omitted ← GqlEncodeVariables_GetEvent base
        let untilMember ← expectSome (objectMember? omitted "until")
          "the encoded variables omit the required until member"
        let _ ← expect (untilMember == Json.str untilValue)
          s!"the encoded until was {untilMember.compress}, expected {untilValue}"
        let _ ← expect ((objectMember? omitted "since").isNone)
          "an omitted $since produced a since member"
        let nullSince ← GqlEncodeVariables_GetEvent { base with gql_since := .present none }
        let nullSinceMember ← expectSome (objectMember? nullSince "since")
          "an explicitly present null $since produced no since member"
        let _ ← expect (nullSinceMember == Json.null)
          s!"the encoded since was {nullSinceMember.compress}, expected null"
        let supplied := "2026-04-01T00:00:00Z"
        let suppliedSince ← GqlEncodeVariables_GetEvent
          { base with gql_since := .present (some supplied) }
        let suppliedSinceMember ← expectSome (objectMember? suppliedSince "since")
          "a supplied $since produced no since member"
        expect (suppliedSinceMember == Json.str supplied)
          s!"the encoded since was {suppliedSinceMember.compress}, expected {supplied}"

/-- Actor: a package consumer of the generated `GetEvent` module.
Boundary: `Generated_GetEvent.gqlDocument`.
Outcome: the document constant equals the operation text exactly, and followed by a newline it
equals the tracked `fixtures/codegen/get_event.graphql` bytes. -/
private def checkDocumentText : IO (Except String Unit) := do
  let expected := "query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) {\n  event(id: $id, since: $since, until: $until) {\n    id\n    startsAt\n    recordedAt\n    milestones\n  }\n}"
  let trackedBytes ← IO.FS.readBinFile "fixtures/codegen/get_event.graphql"
  pure do
    let _ ← expect (Generated_GetEvent.gqlDocument == expected)
      s!"the document constant was {repr Generated_GetEvent.gqlDocument}, expected {repr expected}"
    expect ((Generated_GetEvent.gqlDocument ++ "\n").toUTF8 == trackedBytes)
      "the document constant followed by a newline differs from fixtures/codegen/get_event.graphql"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("VT3 a mapped custom scalar decodes and encodes through the generated Event module",
      checkEventScalarMapping),
    ("VT19 the generated Event module reconstructs the operation document",
      checkDocumentText)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all generated event checks passed"
  else
    IO.println s!"{failures} generated event check(s) failed"
    IO.Process.exit 1
