import GeneratedTournament
import GeneratedSchema

/-!
# Generated Tournament module behavior checks

Actor: a package consumer of the generated `GetTournament` module.

Boundary: the generated public decoder `Generated_GetTournament.GqlDecode_GetTournament` and
variable encoder `Generated_GetTournament.GqlEncodeVariables_GetTournament`, compiled from the
tracked `fixtures/codegen/GeneratedTournament.lean` against the shared enum inductive
`GqlEnum_EventStatus` from `GeneratedSchema`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSchema.lean` and then `fixtures/codegen/GeneratedTournament.lean` into
a directory on `LEAN_PATH` before running the check; no case reaches a network, clock, or
external service.
-/

open Lean (Json)
open GraphQL.Response
open GeneratedSchema
open Generated_GetTournament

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

/-- Decode a response envelope through the generated public decoder and take its `events` list. -/
private def decodeEvents (json : Json) : Except String (Array GqlObject_1) := do
  match GqlDecode_GetTournament json with
  | .error error => throw s!"decode failed at {repr error.path}: {error.message}"
  | .ok response =>
    let root ← match response.data with
      | .value root => pure root
      | .absent => throw "response data is absent, expected a present value"
      | .null => throw "response data is null, expected a present value"
    pure root.gql_events

/-- Actor: a package consumer of the generated `GetTournament` module.
Boundary: `GqlDecode_GetTournament` and `GqlEnum_EventStatus`.
Outcome: an unknown enum output value decodes to `other` carrying the raw response value, a
declared value decodes to its constructor, list elements decode in order to their own
constructors and raw values, and present null nullable enum and list positions decode to
`none`. -/
private def checkEnumOutputDecoding : IO (Except String Unit) := do
  let unknownEnvelope :=
    "{\"data\":{\"events\":[{\"id\":\"event-1\",\"status\":\"POSTPONED\",\"previousStatus\":\"LIVE\",\"statusHistory\":[\"SCHEDULED\",\"POSTPONED\",\"LIVE\"]}]}}"
  let declaredEnvelope :=
    "{\"data\":{\"events\":[{\"id\":\"event-2\",\"status\":\"LIVE\",\"previousStatus\":null,\"statusHistory\":null}]}}"
  match parseJson "the unknown-value envelope" unknownEnvelope with
  | .error message => pure (.error message)
  | .ok unknownJson =>
    match parseJson "the declared-value envelope" declaredEnvelope with
    | .error message => pure (.error message)
    | .ok declaredJson =>
      pure do
        let events ← decodeEvents unknownJson
        let _ ← expect (events.size == 1)
          s!"the unknown-value envelope decoded to {events.size} events, expected 1"
        let event ← expectSome events[0]? "the unknown-value envelope has no element 0"
        let _ ← expect (event.gql_id == "event-1")
          s!"the event id decoded to {event.gql_id}, expected event-1"
        let expectedStatus : GqlEnum_EventStatus := .other "POSTPONED"
        let _ ← expect (event.gql_status == expectedStatus)
          s!"status decoded to {repr event.gql_status}, expected {repr expectedStatus}"
        let expectedPrevious : Option GqlEnum_EventStatus := some .«LIVE»
        let _ ← expect (event.gql_previousStatus == expectedPrevious)
          s!"previousStatus decoded to {repr event.gql_previousStatus}, expected {repr expectedPrevious}"
        let expectedHistory : Option (Array GqlEnum_EventStatus) :=
          some #[.«SCHEDULED», .other "POSTPONED", .«LIVE»]
        let _ ← expect (event.gql_statusHistory == expectedHistory)
          s!"statusHistory decoded to {repr event.gql_statusHistory}, expected {repr expectedHistory}"
        let declaredEvents ← decodeEvents declaredJson
        let _ ← expect (declaredEvents.size == 1)
          s!"the declared-value envelope decoded to {declaredEvents.size} events, expected 1"
        let declaredEvent ← expectSome declaredEvents[0]?
          "the declared-value envelope has no element 0"
        let _ ← expect (declaredEvent.gql_id == "event-2")
          s!"the event id decoded to {declaredEvent.gql_id}, expected event-2"
        let expectedDeclared : GqlEnum_EventStatus := .«LIVE»
        let _ ← expect (declaredEvent.gql_status == expectedDeclared)
          s!"status decoded to {repr declaredEvent.gql_status}, expected {repr expectedDeclared}"
        let _ ← expect (declaredEvent.gql_previousStatus == none)
          s!"a present null previousStatus decoded to {repr declaredEvent.gql_previousStatus}, expected none"
        expect (declaredEvent.gql_statusHistory == none)
          s!"a present null statusHistory decoded to {repr declaredEvent.gql_statusHistory}, expected none"

/-- Actor: a package consumer of the generated `GetTournament` module constructing typed
variables.
Boundary: `GqlEncodeVariables_GetTournament`.
Outcome: a declared enum constructor encodes to its exact declared name, an omitted nullable
enum produces no member, a present enum and present null encode distinctly, and an undeclared
enum value is refused with the exact diagnostic naming the enum type and raw value. -/
private def checkEnumInputEncoding : IO (Except String Unit) := do
  let base : GqlVariables_GetTournament := {
    gql_status := .omitted
    gql_requiredStatus := .«SCHEDULED»
  }
  pure do
    let encoded ← GqlEncodeVariables_GetTournament base
    let requiredMember ← expectSome (objectMember? encoded "requiredStatus")
      "the encoded variables omit the required requiredStatus member"
    let _ ← expect (requiredMember == Json.str "SCHEDULED")
      s!"the encoded requiredStatus was {requiredMember.compress}, expected SCHEDULED"
    let _ ← expect ((objectMember? encoded "status").isNone)
      "an omitted nullable $status produced a status member"
    let withLive ← GqlEncodeVariables_GetTournament
      { base with gql_status := .present (some .«LIVE») }
    let liveMember ← expectSome (objectMember? withLive "status")
      "a supplied $status produced no status member"
    let _ ← expect (liveMember == Json.str "LIVE")
      s!"the encoded status was {liveMember.compress}, expected LIVE"
    let withNull ← GqlEncodeVariables_GetTournament { base with gql_status := .present none }
    let nullMember ← expectSome (objectMember? withNull "status")
      "an explicitly present null $status produced no status member"
    let _ ← expect (nullMember == Json.null)
      s!"the encoded status was {nullMember.compress}, expected null"
    let refused := GqlEncodeVariables_GetTournament
      { base with gql_requiredStatus := .other "POSTPONED" }
    match refused with
    | .ok encodedJson =>
      throw s!"an undeclared enum value encoded to {encodedJson.compress}, expected a refusal"
    | .error message =>
      expect (message == "enum type EventStatus has no declared value POSTPONED; only declared values can be encoded")
        s!"the refusal was {repr message}, expected the undeclared-value diagnostic for EventStatus and POSTPONED"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("VT5 the generated Tournament module decodes enum output openly",
      checkEnumOutputDecoding),
    ("VT6 the generated Tournament module encodes enum input closed",
      checkEnumInputEncoding)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all generated tournament checks passed"
  else
    IO.println s!"{failures} generated tournament check(s) failed"
    IO.Process.exit 1
