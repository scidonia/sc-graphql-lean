import GeneratedCreateIssue
import GeneratedGitHubSchema

/-!
# Generated CreateIssue module behavior checks

Actor: a package consumer of the generated `CreateIssue` module.

Boundary: the generated public decoder `Generated_CreateIssue.GqlDecode_CreateIssue`, variable
encoder `Generated_CreateIssue.GqlEncodeVariables_CreateIssue` routing its input-object
variable through the shared `GeneratedGitHubSchema.GqlEncodeInput_CreateIssueInput`, and
document constant `Generated_CreateIssue.gqlDocument`, compiled from the tracked
`fixtures/codegen/GeneratedCreateIssue.lean` against the shared vocabulary
`GeneratedGitHubSchema`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedGitHubSchema.lean` and then
`fixtures/codegen/GeneratedCreateIssue.lean` into a directory on `LEAN_PATH` before running
the check; no case reaches a network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Response
open GeneratedGitHubSchema
open Generated_CreateIssue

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

/-- Decode a response envelope literal through the generated public decoder. -/
private def decodeResponseLiteral (label text : String) :
    Except String (Response GqlObject_0) := do
  let json ← parseJson label text
  match GqlDecode_CreateIssue json with
  | .error error => throw s!"decode failed at {repr error.path}: {error.message}"
  | .ok response => pure response

/-- Decode a response envelope literal whose `data` must be a present value. -/
private def decodeRoot (label text : String) : Except String GqlObject_0 := do
  let response ← decodeResponseLiteral label text
  match response.data with
  | .value root => pure root
  | .absent => throw s!"{label}: response data is absent, expected a present value"
  | .null => throw s!"{label}: response data is null, expected a present value"

/-- Actor: a package consumer of the generated `CreateIssue` module.
Boundary: `GqlDecode_CreateIssue` over a mutation response envelope.
Outcome: `createIssue.clientMutationId` binds to its own field and the nested `issue` object
binds id, number, title, mapped `URI` url, and mapped `DateTime` createdAt to their own fields. -/
private def checkMutationEnvelope : Except String Unit := do
  let root ← decodeRoot "the mutation envelope"
    "{\"data\":{\"createIssue\":{\"clientMutationId\":\"mutation-abc\",\"issue\":{\"id\":\"I_kwDOA\",\"number\":42,\"title\":\"Crash on startup\",\"url\":\"https://github.com/octo/repo/issues/42\",\"createdAt\":\"2026-12-16T10:11:12Z\"}}}}"
  let payload ← expectSome root.gql_createIssue
    "the mutation envelope's createIssue decoded to none"
  let _ ← expect (payload.gql_clientMutationId == some "mutation-abc")
    s!"createIssue clientMutationId decoded to {repr payload.gql_clientMutationId}, expected some mutation-abc"
  let issue ← expectSome payload.gql_issue
    "the mutation envelope's issue decoded to none"
  let _ ← expect (issue.gql_id == "I_kwDOA")
    s!"issue id decoded to {issue.gql_id}, expected I_kwDOA"
  let _ ← expect (issue.gql_number == 42)
    s!"issue number decoded to {issue.gql_number}, expected 42"
  let _ ← expect (issue.gql_title == "Crash on startup")
    s!"issue title decoded to {issue.gql_title}, expected Crash on startup"
  let _ ← expect (issue.gql_url == "https://github.com/octo/repo/issues/42")
    s!"issue url decoded to {issue.gql_url}, expected https://github.com/octo/repo/issues/42"
  expect (issue.gql_createdAt == "2026-12-16T10:11:12Z")
    s!"issue createdAt decoded to {issue.gql_createdAt}, expected 2026-12-16T10:11:12Z"

/-- Actor: a package consumer of the generated `CreateIssue` module.
Boundary: `GqlDecode_CreateIssue` over envelopes with null nullable positions.
Outcome: a null `issue` and a null `clientMutationId` decode to `none`, and a null
`createIssue` payload decodes to `none`. -/
private def checkNullablePositions : Except String Unit := do
  let root ← decodeRoot "the null-position envelope"
    "{\"data\":{\"createIssue\":{\"clientMutationId\":null,\"issue\":null}}}"
  let payload ← expectSome root.gql_createIssue
    "the null-position envelope's createIssue decoded to none"
  let _ ← expect (payload.gql_clientMutationId == none)
    s!"a null clientMutationId decoded to {repr payload.gql_clientMutationId}, expected none"
  let _ ← expect (payload.gql_issue == none)
    s!"a null issue decoded to {repr payload.gql_issue}, expected none"
  let nullRoot ← decodeRoot "the null-payload envelope"
    "{\"data\":{\"createIssue\":null}}"
  expect (nullRoot.gql_createIssue == none)
    s!"a null createIssue decoded to {repr nullRoot.gql_createIssue}, expected none"

/-- Actor: a package consumer of the generated `CreateIssue` module.
Boundary: `GqlDecode_CreateIssue` over response envelopes without a `data` value.
Outcome: an absent `data` member decodes to `.absent` with its error entries retained, and an
explicit null `data` member decodes to `.null`. -/
private def checkEnvelopeStates : Except String Unit := do
  let absent ← decodeResponseLiteral "the absent-data envelope"
    "{\"errors\":[{\"message\":\"Resource not accessible\",\"path\":[\"createIssue\"]}]}"
  let _ ← expect (absent.data == .absent)
    s!"an absent data member decoded to {repr absent.data}, expected .absent"
  let _ ← expect (absent.errors.size == 1)
    s!"the absent-data envelope retained {absent.errors.size} errors, expected 1"
  let firstError ← match absent.errors[0]? with
    | some error => pure error
    | none => throw "the absent-data envelope's retained error at index 0 is missing"
  let _ ← expect (firstError.message == "Resource not accessible")
    s!"the retained error message was {repr firstError.message}, expected Resource not accessible"
  let _ ← expect (firstError.path == #[.field "createIssue"])
    s!"the retained error path was {repr firstError.path}, expected #[.field createIssue]"
  let nullData ← decodeResponseLiteral "the null-data envelope"
    "{\"data\":null}"
  expect (nullData.data == .null)
    s!"a null data member decoded to {repr nullData.data}, expected .null"

/-- Actor: a package consumer of the generated `CreateIssue` module constructing typed variables.
Boundary: `GqlEncodeVariables_CreateIssue` routing `gql_input : GqlInput_CreateIssueInput`
through `GqlEncodeInput_CreateIssueInput`.
Outcome: the required `repositoryId` and `title` members are always written; an omitted `body`
and `clientMutationId` produce no member, a present string binds the member to its value, and
an explicitly present null binds the member to JSON null, distinct from omission. -/
private def checkInputObjectVariableEncoding : Except String Unit := do
  let base : GqlVariables_CreateIssue := {
    gql_input := {
      gql_agentAssignment := .omitted
      gql_assigneeIds := .omitted
      gql_body := .omitted
      gql_clientMutationId := .omitted
      gql_issueFields := .omitted
      gql_issueTemplate := .omitted
      gql_issueTypeId := .omitted
      gql_labelIds := .omitted
      gql_milestoneId := .omitted
      gql_parentIssueId := .omitted
      gql_projectIds := .omitted
      gql_projectV2Ids := .omitted
      gql_repositoryId := "R_kgDO"
      gql_statusId := .omitted
      gql_title := "Crash on startup"
    }
  }
  let result : Except String Unit := do
    let omitted ← GqlEncodeVariables_CreateIssue base
    let omittedInput ← expectSome (objectMember? omitted "input")
      "the encoded variables omit the required input member"
    let expectedOmittedInput ← parseJson "the expected omitted input object"
      "{\"repositoryId\":\"R_kgDO\",\"title\":\"Crash on startup\"}"
    let _ ← expect (omittedInput == expectedOmittedInput)
      s!"the encoded omitted input was {omittedInput.compress}, expected {expectedOmittedInput.compress}"
    let _ ← expect ((objectMember? omittedInput "repositoryId") == some (Json.str "R_kgDO"))
      s!"the encoded input's repositoryId was {repr ((objectMember? omittedInput "repositoryId").map Json.compress)}, expected R_kgDO"
    let _ ← expect ((objectMember? omittedInput "title") == some (Json.str "Crash on startup"))
      s!"the encoded input's title was {repr ((objectMember? omittedInput "title").map Json.compress)}, expected Crash on startup"
    let _ ← expect ((objectMember? omittedInput "body").isNone)
      "an omitted body produced a body member"
    let _ ← expect ((objectMember? omittedInput "clientMutationId").isNone)
      "an omitted clientMutationId produced a clientMutationId member"
    let present ← GqlEncodeVariables_CreateIssue
      { base with gql_input := { base.gql_input with
          gql_body := .present (some "Steps to reproduce")
          gql_clientMutationId := .present (some "mutation-1") } }
    let presentInput ← expectSome (objectMember? present "input")
      "the encoded variables omit the required input member"
    let expectedPresentInput ← parseJson "the expected present input object"
      "{\"body\":\"Steps to reproduce\",\"clientMutationId\":\"mutation-1\",\"repositoryId\":\"R_kgDO\",\"title\":\"Crash on startup\"}"
    let _ ← expect (presentInput == expectedPresentInput)
      s!"the encoded present input was {presentInput.compress}, expected {expectedPresentInput.compress}"
    let _ ← expect (objectMember? presentInput "body" == some (Json.str "Steps to reproduce"))
      s!"the encoded input's body was {repr ((objectMember? presentInput "body").map Json.compress)}, expected Steps to reproduce"
    let _ ← expect (objectMember? presentInput "clientMutationId" == some (Json.str "mutation-1"))
      s!"the encoded input's clientMutationId was {repr ((objectMember? presentInput "clientMutationId").map Json.compress)}, expected mutation-1"
    let nullPresent ← GqlEncodeVariables_CreateIssue
      { base with gql_input := { base.gql_input with
          gql_body := .present none
          gql_clientMutationId := .present none } }
    let nullInput ← expectSome (objectMember? nullPresent "input")
      "the encoded variables omit the required input member"
    let expectedNullInput ← parseJson "the expected present-null input object"
      "{\"body\":null,\"clientMutationId\":null,\"repositoryId\":\"R_kgDO\",\"title\":\"Crash on startup\"}"
    let _ ← expect (nullInput == expectedNullInput)
      s!"the encoded present-null input was {nullInput.compress}, expected {expectedNullInput.compress}"
    let _ ← expect (objectMember? nullInput "body" == some Json.null)
      s!"the encoded input's present-null body was {repr ((objectMember? nullInput "body").map Json.compress)}, expected null"
    expect (objectMember? nullInput "clientMutationId" == some Json.null)
      s!"the encoded input's present-null clientMutationId was {repr ((objectMember? nullInput "clientMutationId").map Json.compress)}, expected null"
  result

/-- Actor: a package consumer of the generated `CreateIssue` module.
Boundary: `Generated_CreateIssue.gqlDocument`.
Outcome: the document constant equals the operation text exactly, and followed by a newline it
equals the tracked `fixtures/codegen/github_create_issue.graphql` bytes. -/
private def checkDocumentText : IO (Except String Unit) := do
  let expected := "mutation CreateIssue($input: CreateIssueInput!) {\n  createIssue(input: $input) {\n    clientMutationId\n    issue {\n      id\n      number\n      title\n      url\n      createdAt\n    }\n  }\n}"
  let trackedBytes ← IO.FS.readBinFile "fixtures/codegen/github_create_issue.graphql"
  pure do
    let _ ← expect (Generated_CreateIssue.gqlDocument == expected)
      s!"the document constant was {repr Generated_CreateIssue.gqlDocument}, expected {repr expected}"
    expect ((Generated_CreateIssue.gqlDocument ++ "\n").toUTF8 == trackedBytes)
      "the document constant followed by a newline differs from fixtures/codegen/github_create_issue.graphql"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("CI1 the generated CreateIssue module decodes a mutation envelope with its nested issue",
      pure checkMutationEnvelope),
    ("CI2 nullable positions decode to none in the generated CreateIssue module",
      pure checkNullablePositions),
    ("CI3 absent and null data envelopes behave per the generated CreateIssue decoder",
      pure checkEnvelopeStates),
    ("CI4 the generated CreateIssue module encodes its input-object variable with present/omitted distinctions",
      pure checkInputObjectVariableEncoding),
    ("CI5 the generated CreateIssue module reconstructs the operation document",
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
    IO.println "all create-issue checks passed"
  else
    IO.println s!"{failures} create-issue check(s) failed"
    IO.Process.exit 1
