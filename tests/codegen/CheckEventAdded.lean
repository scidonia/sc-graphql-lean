import GeneratedEventAdded
import GeneratedSubscriptionSchema
import GraphQL.Language
import GraphQL.Response

/-!
# Generated EventAdded module behavior checks

Actor: a package consumer of the generated `EventAdded` module.

Boundary: the generated public document constant `Generated_EventAdded.gqlDocument`, decoder
`Generated_EventAdded.GqlDecode_EventAdded`, variable encoder
`Generated_EventAdded.GqlEncodeVariables_EventAdded`, and the tracked
`fixtures/codegen/GeneratedEventAdded.lean` module compiled from the tracked subscription schema
`fixtures/codegen/subscription_schema.graphql` and operation
`fixtures/codegen/event_added.graphql` against the shared vocabulary
`GeneratedSubscriptionSchema`; the document constant is parsed with
`GraphQL.Language.parseLocated`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSubscriptionSchema.lean` and then
`fixtures/codegen/GeneratedEventAdded.lean` into a directory on `LEAN_PATH` before running the
check; no case reaches a network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Language
open GraphQL.Response
open GeneratedSubscriptionSchema
open Generated_EventAdded

private def generatedFixture : String := "fixtures/codegen/GeneratedEventAdded.lean"
private def operationFixture : String := "fixtures/codegen/event_added.graphql"

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Take the value of a present option, or fail with `message`. -/
private def expectSome {α : Type} (value : Option α) (message : String) : Except String α :=
  match value with
  | some value => .ok value
  | none => .error message

/-- Parse an emitted `gqlDocument` string as a GraphQL executable document. -/
private def parseDocument (label text : String) : Except String Document :=
  match GraphQL.Language.parseLocated text with
  | .ok located => .ok located.document
  | .error error =>
    .error s!"{label} failed to parse at {error.position.line}:{error.position.column}: {error.message}"

/-- The operation definitions of a parsed document, in document order. -/
private def operationDefinitions (document : Document) : List OperationDefinition :=
  document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none

/-- The root response keys of an operation, taken from its direct field selections. -/
private def rootResponseKeys (operation : OperationDefinition) : List String :=
  operation.selectionSet.filterMap fun selection =>
    match selection with
    | .field alias name _ _ _ => some (alias.getD name)
    | _ => none

/-- Actor: a package consumer of the generated `EventAdded` module.
Boundary: the tracked module's namespace declaration and `Generated_EventAdded.gqlDocument`.
Outcome: the module declares the exact line `namespace Generated_EventAdded`; the document
constant equals the tracked `fixtures/codegen/event_added.graphql` bytes followed by a newline,
with its constant text matching the fixture without the trailing newline; and the constant
parses to exactly one operation definition named `some EventAdded` whose operation type is
`subscription` and whose root response keys contain `eventAdded`. -/
private def checkDocumentText : IO (Except String Unit) := do
  let expected :=
    "subscription EventAdded($status: EventStatus!) {\n  eventAdded(status: $status) {\n    id\n    title\n    status\n  }\n}"
  let moduleText ← IO.FS.readFile generatedFixture
  let trackedBytes ← IO.FS.readBinFile operationFixture
  pure do
    let lines := moduleText.splitOn "\n"
    let _ ← expect (lines.contains "namespace Generated_EventAdded")
      "the tracked module does not declare the exact line namespace Generated_EventAdded"
    let _ ← expect (Generated_EventAdded.gqlDocument == expected)
      s!"the document constant was {repr Generated_EventAdded.gqlDocument}, expected {repr expected}"
    let _ ← expect ((Generated_EventAdded.gqlDocument ++ "\n").toUTF8 == trackedBytes)
      "the document constant followed by a newline differs from fixtures/codegen/event_added.graphql"
    let document ← parseDocument "the document constant" Generated_EventAdded.gqlDocument
    let operation ← match operationDefinitions document with
      | [operation] => pure operation
      | operations =>
        throw s!"the document constant declared {operations.length} operation definitions, expected exactly one"
    let _ ← expect (operation.name == some "EventAdded")
      s!"the operation name was {repr operation.name}, expected some EventAdded"
    let _ ← expect (operation.operationType == .subscription)
      s!"the operation type was {repr operation.operationType}, expected subscription"
    let keys := rootResponseKeys operation
    expect (keys.contains "eventAdded")
      s!"the operation's root response keys were {repr keys}, expected to contain eventAdded"

/-- Actor: a package consumer of the generated `EventAdded` module.
Boundary: `GqlDecode_EventAdded` and `GqlEncodeVariables_EventAdded`.
Outcome: the response envelope
`{"data":{"eventAdded":{"id":"e1","title":"Launch","status":"LIVE"}}}` decodes to a present
`eventAdded` whose `id` is `e1`, `title` is `Launch`, and `status` is the emitted `LIVE` enum
variant; and the variable encoder maps the variables structure whose `status` field is the
emitted `SCHEDULED` variant to a JSON object whose exactly-one member is `status` carrying
`"SCHEDULED"`. -/
private def checkRoundTrip : IO (Except String Unit) := do
  let responseText :=
    "{\"data\":{\"eventAdded\":{\"id\":\"e1\",\"title\":\"Launch\",\"status\":\"LIVE\"}}}"
  match Json.parse responseText with
  | .error message => pure (.error s!"the response envelope is not valid JSON: {message}")
  | .ok json =>
    pure do
      let response ← match GqlDecode_EventAdded json with
        | .error error => throw s!"decode failed at {repr error.path}: {error.message}"
        | .ok response => pure response
      let root ← match response.data with
        | .value root => pure root
        | .absent => throw "response data is absent, expected a present value"
        | .null => throw "response data is null, expected a present value"
      let eventAdded ← expectSome root.gql_eventAdded
        "eventAdded decoded to null, expected an object"
      let _ ← expect (eventAdded.gql_id == "e1")
        s!"the decoded id was {eventAdded.gql_id}, expected e1"
      let _ ← expect (eventAdded.gql_title == "Launch")
        s!"the decoded title was {eventAdded.gql_title}, expected Launch"
      let _ ← expect (eventAdded.gql_status == .«LIVE»)
        s!"the decoded status was {repr eventAdded.gql_status}, expected LIVE"
      let variables : GqlVariables_EventAdded := { gql_status := .«SCHEDULED» }
      let encoded ← match GqlEncodeVariables_EventAdded variables with
        | .error message => throw s!"the variable encoder refused the variables: {message}"
        | .ok encoded => pure encoded
      let encodedJson ← match Json.parse encoded.compress with
        | .error message => throw s!"the encoder emitted invalid JSON: {message}"
        | .ok encodedJson => pure encodedJson
      match encodedJson.getObj? with
      | .error message => throw s!"the encoder emitted a non-object JSON value: {message}"
      | .ok members =>
        let _ ← expect (members.size == 1)
          s!"the encoded variables had {members.size} members, expected exactly one"
        let statusValue ← expectSome (members.get? "status")
          "the encoded variables have no status member"
        expect (statusValue == Json.str "SCHEDULED")
          s!"the encoded status was {statusValue.compress}, expected SCHEDULED"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("EA1 the generated EventAdded module emits the subscription document equal to the fixture",
      checkDocumentText),
    ("EA2 the generated EventAdded decoder and variable encoder round-trip",
      checkRoundTrip)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all generated EventAdded checks passed"
  else
    IO.println s!"{failures} generated EventAdded check(s) failed"
    IO.Process.exit 1
