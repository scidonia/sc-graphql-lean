import GeneratedSelectedOperation
import GeneratedSchema
import GraphQL.Language
import GraphQL.Response

/-!
# Generated SelectedOperation module behavior checks

Actor: a package consumer of the generated `SelectedOperation` module.

Boundary: the generated public document constant `Generated_SelectedOperation.gqlDocument`,
decoder `Generated_SelectedOperation.GqlDecode_SelectedOperation`, and the tracked
`fixtures/codegen/GeneratedSelectedOperation.lean` module compiled from the tracked
multi-operation fixture `fixtures/codegen/multi_operation.graphql` against the shared vocabulary
`GeneratedSchema`; the document constant is parsed with `GraphQL.Language.parseLocated`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSchema.lean` and then
`fixtures/codegen/GeneratedSelectedOperation.lean` into a directory on `LEAN_PATH` before
running the check; no case reaches a network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Language
open GraphQL.Response
open GeneratedSchema
open Generated_SelectedOperation

private def generatedFixture : String := "fixtures/codegen/GeneratedSelectedOperation.lean"
private def operationFixture : String := "fixtures/codegen/multi_operation.graphql"

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Take the value of a present option, or fail with `message`. -/
private def expectSome {α : Type} (value : Option α) (message : String) : Except String α :=
  match value with
  | some value => .ok value
  | none => .error message

/-- Parse a GraphQL executable document, reporting `label` on failure. -/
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

/-- The declared operation names of a parsed document, in document order. -/
private def operationNames (document : Document) : List (Option String) :=
  (operationDefinitions document).map fun operation => operation.name

/-- The root response keys of an operation, taken from its direct field selections. -/
private def rootResponseKeys (operation : OperationDefinition) : List String :=
  operation.selectionSet.filterMap fun selection =>
    match selection with
    | .field alias name _ _ _ => some (alias.getD name)
    | _ => none

/-- Actor: a package consumer of the generated `SelectedOperation` module.
Boundary: the tracked multi-operation fixture, the tracked module's namespace declaration, and
`Generated_SelectedOperation.gqlDocument`.
Outcome: the tracked multi-operation fixture declares the two named operations `SelectedOperation`
and `OtherOperation`; the tracked module declares the exact line
`namespace Generated_SelectedOperation`; the document constant equals the selected operation's
document text; and the constant parses to exactly one operation definition named
`some SelectedOperation` whose operation type is `query` and whose root response keys contain
`event` and do not contain `users`. -/
private def checkDocumentText : IO (Except String Unit) := do
  let expected :=
    "query SelectedOperation {\n  event(id: \"e1\", until: \"2024-01-01T00:00:00Z\") {\n    id\n    title\n  }\n}"
  let sourceText ← IO.FS.readFile operationFixture
  let moduleText ← IO.FS.readFile generatedFixture
  pure do
    let sourceDocument ← parseDocument operationFixture sourceText
    let names := operationNames sourceDocument
    let _ ← expect (names.contains (some "SelectedOperation"))
      s!"the tracked multi-operation fixture's operation names were {repr names}, expected SelectedOperation"
    let _ ← expect (names.contains (some "OtherOperation"))
      s!"the tracked multi-operation fixture's operation names were {repr names}, expected OtherOperation"
    let lines := moduleText.splitOn "\n"
    let _ ← expect (lines.contains "namespace Generated_SelectedOperation")
      "the tracked module does not declare the exact line namespace Generated_SelectedOperation"
    let _ ← expect (Generated_SelectedOperation.gqlDocument == expected)
      s!"the document constant was {repr Generated_SelectedOperation.gqlDocument}, expected {repr expected}"
    let document ← parseDocument "the document constant" Generated_SelectedOperation.gqlDocument
    let operation ← match operationDefinitions document with
      | [operation] => pure operation
      | operations =>
        throw s!"the document constant declared {operations.length} operation definitions, expected exactly one"
    let _ ← expect (operation.name == some "SelectedOperation")
      s!"the operation name was {repr operation.name}, expected some SelectedOperation"
    let _ ← expect (operation.operationType == .query)
      s!"the operation type was {repr operation.operationType}, expected query"
    let keys := rootResponseKeys operation
    let _ ← expect (keys.contains "event")
      s!"the operation's root response keys were {repr keys}, expected to contain event"
    expect (!keys.contains "users")
      s!"the operation's root response keys were {repr keys}, expected not to contain users"

/-- Actor: a package consumer of the generated `SelectedOperation` module.
Boundary: `GqlDecode_SelectedOperation`.
Outcome: the response envelope `{"data":{"event":{"id":"e1","title":"Launch"}}}` decodes to a
present `event` whose `id` is `e1` and `title` is `Launch`. -/
private def checkDecoderRoundTrip : IO (Except String Unit) := do
  let responseText := "{\"data\":{\"event\":{\"id\":\"e1\",\"title\":\"Launch\"}}}"
  match Json.parse responseText with
  | .error message => pure (.error s!"the response envelope is not valid JSON: {message}")
  | .ok json =>
    pure do
      let response ← match GqlDecode_SelectedOperation json with
        | .error error => throw s!"decode failed at {repr error.path}: {error.message}"
        | .ok response => pure response
      let root ← match response.data with
        | .value root => pure root
        | .absent => throw "response data is absent, expected a present value"
        | .null => throw "response data is null, expected a present value"
      let event ← expectSome root.gql_event "event decoded to null, expected an object"
      let _ ← expect (event.gql_id == "e1")
        s!"the decoded id was {event.gql_id}, expected e1"
      expect (event.gql_title == "Launch")
        s!"the decoded title was {event.gql_title}, expected Launch"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("SO1 the generated SelectedOperation module emits the selected named operation",
      checkDocumentText),
    ("SO2 the generated SelectedOperation decoder round-trips the event response",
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
    IO.println "all generated SelectedOperation checks passed"
  else
    IO.println s!"{failures} generated SelectedOperation check(s) failed"
    IO.Process.exit 1
