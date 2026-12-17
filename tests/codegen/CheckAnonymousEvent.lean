import GeneratedAnonymousEvent
import GeneratedSchema
import GraphQL.Language
import GraphQL.Response

/-!
# Generated AnonymousEvent module behavior checks

Actor: a package consumer of the generated `AnonymousEvent` module.

Boundary: the generated public document constant `Generated_AnonymousEvent.gqlDocument`,
decoder `Generated_AnonymousEvent.GqlDecode_AnonymousEvent`, and the tracked
`fixtures/codegen/GeneratedAnonymousEvent.lean` module compiled from the tracked
`fixtures/codegen/anonymous_event.graphql` anonymous operation against the shared vocabulary
`GeneratedSchema`; the document constant is parsed with `GraphQL.Language.parseLocated`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSchema.lean` and then
`fixtures/codegen/GeneratedAnonymousEvent.lean` into a directory on `LEAN_PATH` before running
the check; no case reaches a network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Language
open GraphQL.Response
open GeneratedSchema
open Generated_AnonymousEvent

private def generatedFixture : String := "fixtures/codegen/GeneratedAnonymousEvent.lean"
private def operationFixture : String := "fixtures/codegen/anonymous_event.graphql"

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

/-- Actor: a package consumer of the generated `AnonymousEvent` module.
Boundary: the tracked module's namespace declaration and `Generated_AnonymousEvent.gqlDocument`.
Outcome: the module declares the exact line `namespace Generated_AnonymousEvent`; the document
constant equals the tracked `fixtures/codegen/anonymous_event.graphql` bytes followed by a
newline, with its constant text matching the fixture without the trailing newline; and the
constant parses to exactly one operation definition whose name is `none`, whose operation type
is `query`, and whose root response keys contain `event`. -/
private def checkDocumentText : IO (Except String Unit) := do
  let expected :=
    "query {\n  event(id: \"e1\", until: \"2024-01-01T00:00:00Z\") {\n    id\n    title\n    status\n  }\n}"
  let moduleText ← IO.FS.readFile generatedFixture
  let trackedBytes ← IO.FS.readBinFile operationFixture
  pure do
    let lines := moduleText.splitOn "\n"
    let _ ← expect (lines.contains "namespace Generated_AnonymousEvent")
      "the tracked module does not declare the exact line namespace Generated_AnonymousEvent"
    let _ ← expect (Generated_AnonymousEvent.gqlDocument == expected)
      s!"the document constant was {repr Generated_AnonymousEvent.gqlDocument}, expected {repr expected}"
    let _ ← expect ((Generated_AnonymousEvent.gqlDocument ++ "\n").toUTF8 == trackedBytes)
      "the document constant followed by a newline differs from fixtures/codegen/anonymous_event.graphql"
    let document ← parseDocument "the document constant" Generated_AnonymousEvent.gqlDocument
    let operation ← match operationDefinitions document with
      | [operation] => pure operation
      | operations =>
        throw s!"the document constant declared {operations.length} operation definitions, expected exactly one"
    let _ ← expect operation.name.isNone
      s!"the operation name was {repr operation.name}, expected none"
    let _ ← expect (operation.operationType == .query)
      s!"the operation type was {repr operation.operationType}, expected query"
    let keys := rootResponseKeys operation
    expect (keys.contains "event")
      s!"the operation's root response keys were {repr keys}, expected to contain event"

/-- Actor: a package consumer of the generated `AnonymousEvent` module.
Boundary: `GqlDecode_AnonymousEvent`.
Outcome: the response envelope `{"data":{"event":{"id":"e1","title":"Launch","status":"LIVE"}}}`
decodes to a present `event` whose `id` is `e1`, `title` is `Launch`, and `status` is the
emitted `LIVE` enum variant. -/
private def checkDecoderRoundTrip : IO (Except String Unit) := do
  let responseText :=
    "{\"data\":{\"event\":{\"id\":\"e1\",\"title\":\"Launch\",\"status\":\"LIVE\"}}}"
  match Json.parse responseText with
  | .error message => pure (.error s!"the response envelope is not valid JSON: {message}")
  | .ok json =>
    pure do
      let response ← match GqlDecode_AnonymousEvent json with
        | .error error => throw s!"decode failed at {repr error.path}: {error.message}"
        | .ok response => pure response
      let root ← match response.data with
        | .value root => pure root
        | .absent => throw "response data is absent, expected a present value"
        | .null => throw "response data is null, expected a present value"
      let event ← expectSome root.gql_event "event decoded to null, expected an object"
      let _ ← expect (event.gql_id == "e1")
        s!"the decoded id was {event.gql_id}, expected e1"
      let _ ← expect (event.gql_title == "Launch")
        s!"the decoded title was {event.gql_title}, expected Launch"
      expect (event.gql_status == .«LIVE»)
        s!"the decoded status was {repr event.gql_status}, expected LIVE"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("AE1 the generated AnonymousEvent module emits an anonymous document equal to the fixture",
      checkDocumentText),
    ("AE2 the generated AnonymousEvent decoder round-trips the event response",
      checkDecoderRoundTrip)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all generated AnonymousEvent checks passed"
  else
    IO.println s!"{failures} generated AnonymousEvent check(s) failed"
    IO.Process.exit 1
