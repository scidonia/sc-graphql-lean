import GeneratedRepositoryIssues
import GeneratedGitHubSchema

/-!
# Generated RepositoryIssues module behavior checks

Actor: a package consumer of the generated `RepositoryIssues` module.

Boundary: the generated public decoder `Generated_RepositoryIssues.GqlDecode_RepositoryIssues`,
variable encoder `Generated_RepositoryIssues.GqlEncodeVariables_RepositoryIssues`, and document
constant `Generated_RepositoryIssues.gqlDocument`, compiled from the tracked
`fixtures/codegen/GeneratedRepositoryIssues.lean` against the shared vocabulary
`GeneratedGitHubSchema`.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedGitHubSchema.lean` and then
`fixtures/codegen/GeneratedRepositoryIssues.lean` into a directory on `LEAN_PATH` before running
the check; no case reaches a network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Response
open GeneratedGitHubSchema
open Generated_RepositoryIssues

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

/-- Parse a response envelope literal and decode it through the generated public decoder. -/
private def decodeRoot (label text : String) : Except String GqlObject_0 := do
  let json ← match Json.parse text with
    | .ok json => pure json
    | .error message => throw s!"{label} is not valid JSON: {message}"
  match GqlDecode_RepositoryIssues json with
  | .error error => throw s!"decode failed at {repr error.path}: {error.message}"
  | .ok response =>
    match response.data with
    | .value root => pure root
    | .absent => throw s!"{label}: response data is absent, expected a present value"
    | .null => throw s!"{label}: response data is null, expected a present value"

/-- Actor: a package consumer of the generated `RepositoryIssues` module.
Boundary: `GqlDecode_RepositoryIssues` over a repository response envelope.
Outcome: repository id, nameWithOwner, mapped `DateTime` createdAt, and mapped `URI` url bind to
their own fields; pageInfo hasNextPage and endCursor bind; the issue nodes decode with a `User`
author (common login, specific name and createdAt), an `Organization` author (common login,
specific name), and an unselected `EnterpriseUserAccount` typename into `.other` carrying the
common `__typename` and `login` fields. -/
private def checkRepositoryEnvelope : Except String Unit := do
  let root ← decodeRoot "the repository envelope"
    "{\"data\":{\"repository\":{\"id\":\"R_1\",\"nameWithOwner\":\"octo/repo\",\"createdAt\":\"2020-01-01T00:00:00Z\",\"url\":\"https://github.com/octo/repo\",\"issues\":{\"pageInfo\":{\"hasNextPage\":true,\"endCursor\":\"cursor-2\"},\"nodes\":[{\"__typename\":\"Issue\",\"id\":\"I_1\",\"number\":7,\"title\":\"First issue\",\"createdAt\":\"2024-01-02T03:04:05Z\",\"url\":\"https://github.com/octo/repo/issues/7\",\"author\":{\"__typename\":\"User\",\"login\":\"alice\",\"name\":\"Alice\",\"createdAt\":\"2019-05-06T07:08:09Z\"}},{\"__typename\":\"Issue\",\"id\":\"I_2\",\"number\":8,\"title\":\"Org issue\",\"createdAt\":\"2024-01-03T03:04:05Z\",\"url\":\"https://github.com/octo/repo/issues/8\",\"author\":{\"__typename\":\"Organization\",\"login\":\"octo-org\",\"name\":\"Octo Org\"}},{\"__typename\":\"Issue\",\"id\":\"I_3\",\"number\":9,\"title\":\"Service issue\",\"createdAt\":\"2024-01-04T03:04:05Z\",\"url\":\"https://github.com/octo/repo/issues/9\",\"author\":{\"__typename\":\"EnterpriseUserAccount\",\"login\":\"svc-bot\"}}]}},\"search\":{\"nodes\":[]}}}"
  let repository ← expectSome root.gql_repository
    "the repository envelope's repository decoded to none"
  let _ ← expect (repository.gql_id == "R_1")
    s!"repository id decoded to {repository.gql_id}, expected R_1"
  let _ ← expect (repository.gql_nameWithOwner == "octo/repo")
    s!"repository nameWithOwner decoded to {repository.gql_nameWithOwner}, expected octo/repo"
  let _ ← expect (repository.gql_createdAt == "2020-01-01T00:00:00Z")
    s!"repository createdAt decoded to {repository.gql_createdAt}, expected 2020-01-01T00:00:00Z"
  let _ ← expect (repository.gql_url == "https://github.com/octo/repo")
    s!"repository url decoded to {repository.gql_url}, expected https://github.com/octo/repo"
  let _ ← expect (repository.gql_issues.gql_pageInfo.gql_hasNextPage == true)
    s!"pageInfo hasNextPage decoded to {repository.gql_issues.gql_pageInfo.gql_hasNextPage}, expected true"
  let _ ← expect (repository.gql_issues.gql_pageInfo.gql_endCursor == some "cursor-2")
    s!"pageInfo endCursor decoded to {repr repository.gql_issues.gql_pageInfo.gql_endCursor}, expected some cursor-2"
  let nodes ← expectSome repository.gql_issues.gql_nodes
    "issues nodes decoded to none, expected an array"
  let firstSlot ← expectSome (nodes[0]?) "issues nodes has no element at index 0"
  let firstNode ← expectSome firstSlot "issues node 0 decoded to none, expected a node"
  let _ ← expect (firstNode.gql___typename == "Issue")
    s!"node 0 __typename decoded to {firstNode.gql___typename}, expected Issue"
  let _ ← expect (firstNode.gql_id == "I_1")
    s!"node 0 id decoded to {firstNode.gql_id}, expected I_1"
  let _ ← expect (firstNode.gql_number == 7)
    s!"node 0 number decoded to {firstNode.gql_number}, expected 7"
  let _ ← expect (firstNode.gql_title == "First issue")
    s!"node 0 title decoded to {firstNode.gql_title}, expected First issue"
  let _ ← expect (firstNode.gql_createdAt == "2024-01-02T03:04:05Z")
    s!"node 0 createdAt decoded to {firstNode.gql_createdAt}, expected 2024-01-02T03:04:05Z"
  let _ ← expect (firstNode.gql_url == "https://github.com/octo/repo/issues/7")
    s!"node 0 url decoded to {firstNode.gql_url}, expected https://github.com/octo/repo/issues/7"
  let userAuthor ← expectSome firstNode.gql_author "node 0 author decoded to none"
  match userAuthor with
  | .«User» common specific =>
    let _ ← expect (common.gql___typename == "User")
      s!"User author common __typename decoded to {common.gql___typename}, expected User"
    let _ ← expect (common.gql_login == "alice")
      s!"User author common login decoded to {common.gql_login}, expected alice"
    let _ ← expect (specific.gql_name == some "Alice")
      s!"User author specific name decoded to {repr specific.gql_name}, expected some Alice"
    let _ ← expect (specific.gql_createdAt == "2019-05-06T07:08:09Z")
      s!"User author specific createdAt decoded to {specific.gql_createdAt}, expected 2019-05-06T07:08:09Z"
    pure ()
  | other => throw s!"node 0 author decoded to {repr other}, expected the User variant"
  let secondSlot ← expectSome (nodes[1]?) "issues nodes has no element at index 1"
  let secondNode ← expectSome secondSlot "issues node 1 decoded to none, expected a node"
  let orgAuthor ← expectSome secondNode.gql_author "node 1 author decoded to none"
  match orgAuthor with
  | .«Organization» common specific =>
    let _ ← expect (common.gql___typename == "Organization")
      s!"Organization author common __typename decoded to {common.gql___typename}, expected Organization"
    let _ ← expect (common.gql_login == "octo-org")
      s!"Organization author common login decoded to {common.gql_login}, expected octo-org"
    let _ ← expect (specific.gql_name == some "Octo Org")
      s!"Organization author specific name decoded to {repr specific.gql_name}, expected some Octo Org"
    pure ()
  | other => throw s!"node 1 author decoded to {repr other}, expected the Organization variant"
  let thirdSlot ← expectSome (nodes[2]?) "issues nodes has no element at index 2"
  let thirdNode ← expectSome thirdSlot "issues node 2 decoded to none, expected a node"
  let otherAuthor ← expectSome thirdNode.gql_author "node 2 author decoded to none"
  match otherAuthor with
  | .other common =>
    let _ ← expect (common.gql___typename == "EnterpriseUserAccount")
      s!"unknown author fallback __typename decoded to {common.gql___typename}, expected EnterpriseUserAccount"
    let _ ← expect (common.gql_login == "svc-bot")
      s!"unknown author fallback login decoded to {common.gql_login}, expected svc-bot"
    pure ()
  | other => throw s!"node 2 author decoded to {repr other}, expected the other fallback"

/-- Actor: a package consumer of the generated `RepositoryIssues` module.
Boundary: `GqlDecode_RepositoryIssues` over envelopes with null nullable positions.
Outcome: a null `endCursor` and a null `author` decode to `none`; a null element in the nullable
`nodes` array decodes to `none`; a null `repository` and a null `search.nodes` decode to `none`. -/
private def checkNullablePositions : Except String Unit := do
  let root ← decodeRoot "the null-position envelope"
    "{\"data\":{\"repository\":{\"id\":\"R_2\",\"nameWithOwner\":\"octo/repo\",\"createdAt\":\"2021-02-03T04:05:06Z\",\"url\":\"https://github.com/octo/repo\",\"issues\":{\"pageInfo\":{\"hasNextPage\":false,\"endCursor\":null},\"nodes\":[null,{\"__typename\":\"Issue\",\"id\":\"I_9\",\"number\":9,\"title\":\"No author\",\"createdAt\":\"2024-02-03T04:05:06Z\",\"url\":\"https://github.com/octo/repo/issues/9\",\"author\":null}]}},\"search\":{\"nodes\":[]}}}"
  let repository ← expectSome root.gql_repository
    "the null-position envelope's repository decoded to none"
  let _ ← expect (repository.gql_issues.gql_pageInfo.gql_hasNextPage == false)
    s!"pageInfo hasNextPage decoded to {repository.gql_issues.gql_pageInfo.gql_hasNextPage}, expected false"
  let _ ← expect (repository.gql_issues.gql_pageInfo.gql_endCursor == none)
    s!"a null endCursor decoded to {repr repository.gql_issues.gql_pageInfo.gql_endCursor}, expected none"
  let nodes ← expectSome repository.gql_issues.gql_nodes
    "issues nodes decoded to none, expected an array"
  let firstSlot ← expectSome (nodes[0]?)
    "issues nodes has no element at index 0"
  let _ ← expect firstSlot.isNone
    s!"a null issues node element decoded to a present value, expected none"
  let secondSlot ← expectSome (nodes[1]?)
    "issues nodes has no element at index 1"
  let node ← expectSome secondSlot
    "issues node 1 decoded to none, expected a node"
  let _ ← expect (node.gql_author == none)
    s!"a null author decoded to {repr node.gql_author}, expected none"
  let emptyRoot ← decodeRoot "the null-root envelope"
    "{\"data\":{\"repository\":null,\"search\":{\"nodes\":null}}}"
  let _ ← expect (emptyRoot.gql_repository == none)
    s!"a null repository decoded to {repr emptyRoot.gql_repository}, expected none"
  expect (emptyRoot.gql_search.gql_nodes == none)
    s!"a null search nodes decoded to {repr emptyRoot.gql_search.gql_nodes}, expected none"

/-- Actor: a package consumer of the generated `RepositoryIssues` module.
Boundary: `GqlDecode_RepositoryIssues` over a search response envelope.
Outcome: an `Issue` search node binds its specific id, number, and title; a `Repository`
search node binds its specific id and nameWithOwner; an unselected-but-declared `Discussion`
union member decodes to `.other` carrying the common `__typename`. -/
private def checkSearchEnvelope : Except String Unit := do
  let root ← decodeRoot "the search envelope"
    "{\"data\":{\"repository\":null,\"search\":{\"nodes\":[{\"__typename\":\"Issue\",\"id\":\"I_10\",\"number\":10,\"title\":\"Search hit\"},{\"__typename\":\"Repository\",\"id\":\"R_10\",\"nameWithOwner\":\"octo/search-repo\"},{\"__typename\":\"Discussion\",\"id\":\"D_10\"}]}}}"
  let nodes ← expectSome root.gql_search.gql_nodes
    "search nodes decoded to none, expected an array"
  let issueSlot ← expectSome (nodes[0]?) "search nodes has no element at index 0"
  let issueNode ← expectSome issueSlot "search node 0 decoded to none, expected a node"
  match issueNode with
  | .«Issue» common specific =>
    let _ ← expect (common.gql___typename == "Issue")
      s!"Issue search common __typename decoded to {common.gql___typename}, expected Issue"
    let _ ← expect (specific.gql_id == "I_10")
      s!"Issue search specific id decoded to {specific.gql_id}, expected I_10"
    let _ ← expect (specific.gql_number == 10)
      s!"Issue search specific number decoded to {specific.gql_number}, expected 10"
    let _ ← expect (specific.gql_title == "Search hit")
      s!"Issue search specific title decoded to {specific.gql_title}, expected Search hit"
    pure ()
  | other => throw s!"search node 0 decoded to {repr other}, expected the Issue variant"
  let repSlot ← expectSome (nodes[1]?) "search nodes has no element at index 1"
  let repNode ← expectSome repSlot "search node 1 decoded to none, expected a node"
  match repNode with
  | .«Repository» common specific =>
    let _ ← expect (common.gql___typename == "Repository")
      s!"Repository search common __typename decoded to {common.gql___typename}, expected Repository"
    let _ ← expect (specific.gql_id == "R_10")
      s!"Repository search specific id decoded to {specific.gql_id}, expected R_10"
    let _ ← expect (specific.gql_nameWithOwner == "octo/search-repo")
      s!"Repository search specific nameWithOwner decoded to {specific.gql_nameWithOwner}, expected octo/search-repo"
    pure ()
  | other => throw s!"search node 1 decoded to {repr other}, expected the Repository variant"
  let discussionSlot ← expectSome (nodes[2]?) "search nodes has no element at index 2"
  let discussionNode ← expectSome discussionSlot "search node 2 decoded to none, expected a node"
  match discussionNode with
  | .other common =>
    expect (common.gql___typename == "Discussion")
      s!"Discussion fallback __typename decoded to {common.gql___typename}, expected Discussion"
  | other => throw s!"search node 2 decoded to {repr other}, expected the other fallback"

/-- Actor: a package consumer of the generated `RepositoryIssues` module.
Boundary: `GqlEncodeVariables_RepositoryIssues` and `GqlEncodeInput_IssueOrder`.
Outcome: `$after` omitted produces no `after` member, a supplied `$after` binds the member to its
value, an explicit null `$after` binds the member to null; `$orderBy` encodes through
`GqlInput_IssueOrder` with field `CREATED_AT` and direction `ASC`; `$searchType` encodes as
`ISSUE`; and every required member is always written. -/
private def checkVariableEncoding : Except String Unit := do
  let base : GqlVariables_RepositoryIssues := {
    gql_owner := "octo"
    gql_name := "repo"
    gql_pageSize := 25
    gql_after := .omitted
    gql_orderBy := {
      gql_direction := .«ASC»
      gql_field := .«CREATED_AT»
    }
    gql_query := "is:issue"
    gql_searchType := .«ISSUE»
  }
  let omitted ← GqlEncodeVariables_RepositoryIssues base
  let _ ← expect (objectMember? omitted "owner" == some (Json.str "octo"))
    s!"required owner member was {repr ((objectMember? omitted "owner").map Json.compress)}, expected octo"
  let _ ← expect (objectMember? omitted "name" == some (Json.str "repo"))
    s!"required name member was {repr ((objectMember? omitted "name").map Json.compress)}, expected repo"
  let _ ← expect (objectMember? omitted "pageSize" == some (Json.num 25))
    s!"required pageSize member was {repr ((objectMember? omitted "pageSize").map Json.compress)}, expected 25"
  let _ ← expect (objectMember? omitted "query" == some (Json.str "is:issue"))
    s!"required query member was {repr ((objectMember? omitted "query").map Json.compress)}, expected is:issue"
  let _ ← expect (objectMember? omitted "searchType" == some (Json.str "ISSUE"))
    s!"required searchType member was {repr ((objectMember? omitted "searchType").map Json.compress)}, expected ISSUE"
  let _ ← expect (objectMember? omitted "after" |>.isNone)
    "an omitted $after produced an after member"
  let orderBy ← expectSome (objectMember? omitted "orderBy")
    "the encoded variables omit the required orderBy member"
  let _ ← expect (objectMember? orderBy "field" == some (Json.str "CREATED_AT"))
    s!"encoded orderBy field was {repr ((objectMember? orderBy "field").map Json.compress)}, expected CREATED_AT"
  let _ ← expect (objectMember? orderBy "direction" == some (Json.str "ASC"))
    s!"encoded orderBy direction was {repr ((objectMember? orderBy "direction").map Json.compress)}, expected ASC"
  let supplied ← GqlEncodeVariables_RepositoryIssues
    { base with gql_after := .present (some "cursor-0") }
  let suppliedAfter ← expectSome (objectMember? supplied "after")
    "a supplied $after produced no after member"
  let _ ← expect (suppliedAfter == Json.str "cursor-0")
    s!"the encoded after was {suppliedAfter.compress}, expected cursor-0"
  let _ ← expect (objectMember? supplied "searchType" == some (Json.str "ISSUE"))
    s!"supplied-variables required searchType member was {repr ((objectMember? supplied "searchType").map Json.compress)}, expected ISSUE"
  let nullAfter ← GqlEncodeVariables_RepositoryIssues
    { base with gql_after := .present none }
  let nullAfterMember ← expectSome (objectMember? nullAfter "after")
    "an explicitly present null $after produced no after member"
  expect (nullAfterMember == Json.null)
    s!"the encoded null after was {nullAfterMember.compress}, expected null"

/-- Actor: a package consumer of the generated `RepositoryIssues` module.
Boundary: `Generated_RepositoryIssues.gqlDocument`.
Outcome: the document constant equals the operation text exactly, and followed by a newline it
equals the tracked `fixtures/codegen/github_repository_issues.graphql` bytes. -/
private def checkDocumentText : IO (Except String Unit) := do
  let expected := "query RepositoryIssues($owner: String!, $name: String!, $pageSize: Int!, $after: String, $orderBy: IssueOrder!, $query: String!, $searchType: SearchType!) {\n  repository(owner: $owner, name: $name) {\n    id\n    nameWithOwner\n    createdAt\n    url\n    issues(first: $pageSize, after: $after, orderBy: $orderBy) {\n      pageInfo {\n        hasNextPage\n        endCursor\n      }\n      nodes {\n        __typename\n        id\n        number\n        title\n        createdAt\n        url\n        author {\n          __typename\n          login\n          ... on User {\n            name\n            createdAt\n          }\n          ... on Organization {\n            name\n          }\n          ... on Bot {\n            id\n          }\n        }\n      }\n    }\n  }\n  search(query: $query, type: $searchType, first: 5) {\n    nodes {\n      __typename\n      ... on Issue {\n        id\n        number\n        title\n      }\n      ... on Repository {\n        id\n        nameWithOwner\n      }\n    }\n  }\n}"
  let trackedBytes ← IO.FS.readBinFile "fixtures/codegen/github_repository_issues.graphql"
  pure do
    let _ ← expect (Generated_RepositoryIssues.gqlDocument == expected)
      s!"the document constant was {repr Generated_RepositoryIssues.gqlDocument}, expected {repr expected}"
    expect ((Generated_RepositoryIssues.gqlDocument ++ "\n").toUTF8 == trackedBytes)
      "the document constant followed by a newline differs from fixtures/codegen/github_repository_issues.graphql"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("RI1 the generated RepositoryIssues module decodes a repository envelope with an interface fallback",
      pure checkRepositoryEnvelope),
    ("RI2 nullable positions decode to none in the generated RepositoryIssues module",
      pure checkNullablePositions),
    ("RI3 the generated RepositoryIssues module decodes a search union envelope with an unselected member",
      pure checkSearchEnvelope),
    ("RI4 the generated RepositoryIssues module encodes its variables and nested enum input object",
      pure checkVariableEncoding),
    ("RI5 the generated RepositoryIssues module reconstructs the operation document",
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
    IO.println "all repository-issues checks passed"
  else
    IO.println s!"{failures} repository-issues check(s) failed"
    IO.Process.exit 1
