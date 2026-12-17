import GeneratedAbstractTypes
import GeneratedAbstractSchema
import GraphQL.Language
import GraphQL.Schema
import GraphQL.Validation

/-!
# Abstract selection code generation checks

Actor: a package consumer of the codegen executable, and a package consumer of the generated
`GetAbstractTypes` module.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root with the `operation` subcommand over an embedded
interface/union schema and operation written into a temporary directory, and the generated public
`GqlDecode_GetAbstractTypes` decoder and `gqlDocument` constant compiled onto `LEAN_PATH` against
the shared vocabulary `GeneratedAbstractSchema`, together with the public GraphQL language,
schema, and validation library.

Every case prints one result and the run exits nonzero when a case does not hold. The check writes
only into a temporary directory and reaches no network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Language
open GraphQL.Response
open GeneratedAbstractSchema
open Generated_GetAbstractTypes

private def generatedFixture : String := "fixtures/codegen/GeneratedAbstractTypes.lean"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

private def abstractSchemaText : String := "interface Node {\n  id: ID!\n  label: String\n}\n\ntype AdminUser implements Node {\n  id: ID!\n  label: String\n  adminLevel: Int!\n}\n\ntype GuestUser implements Node {\n  id: ID!\n  label: String\n  guestSince: String\n}\n\ntype Event implements Node {\n  id: ID!\n  label: String\n  title: String!\n  score: Int\n}\n\nunion SearchResult = AdminUser | Event\n\ntype Query {\n  node(id: ID!): Node\n  search(query: String!): SearchResult\n}\n"

private def abstractOperationText : String := "query GetAbstractTypes($id: ID!, $query: String!) {\n  node(id: $id) {\n    id\n    label\n    ...NodeFields\n    ... on AdminUser { adminLevel }\n    ... on GuestUser { guestSince }\n  }\n  search(query: $query) {\n    ...NodeFields\n    ... on Event { title }\n    ...AdminCard\n  }\n}\n\nfragment NodeFields on Node {\n  id\n}\n\nfragment AdminCard on AdminUser {\n  adminLevel\n}\n"

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Take the value of a present option, or fail with `message`. -/
private def expectSome {α : Type} (value : Option α) (message : String) : Except String α :=
  match value with
  | some value => .ok value
  | none => .error message

/-- Run the built executable with the repository root as its working directory. -/
private def runCodegen (schema operation operationName output vocabularyModule : String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["operation", schema, operation, operationName, output, vocabularyModule]
    cwd := some "."
  }

/-- The direct field selection set a name selects, refusing an aliased selection. -/
private def directFieldChildren? (selections : List Selection) (name : String) :
    Option (List Selection) :=
  selections.findSome? fun selection =>
    match selection with
    | .field alias fieldName _ _ children =>
      if alias.isNone && fieldName == name then some (children.getD []) else none
    | _ => none

/-- Whether `selections` directly contains a field named `name`. -/
private def hasDirectField (selections : List Selection) (name : String) : Bool :=
  (directFieldChildren? selections name).isSome

/-- Whether `selection` is a direct, unaliased `__typename` field with no child selection set. -/
private def isTypenameField : Selection → Bool
  | .field alias name _ _ children =>
    alias.isNone && name == "__typename" && children.isNone
  | _ => false

/-- The selection set of an unaliased inline fragment with the given type condition and no
directives, when one is present. -/
private def inlineFragmentChildren? (selections : List Selection) (typeCondition : String) :
    Option (List Selection) :=
  selections.findSome? fun selection =>
    match selection with
    | .inlineFragment (some condition) directives children =>
      if condition == typeCondition && directives.isEmpty then some children else none
    | _ => none

/-- The named operation definition in a parsed document, when present. -/
private def operationNamed? (document : Document) (name : String) : Option OperationDefinition :=
  document.definitions.findSome? fun definition =>
    match definition with
    | .operation operation =>
      if operation.name == some name then some operation else none
    | .fragment _ => none

/-- Decode a response envelope through the generated public decoder. -/
private def decodeEnvelope (json : Json) : Except String (Response GqlObject_0) :=
  match GqlDecode_GetAbstractTypes json with
  | .ok response => .ok response
  | .error error => .error s!"decode failed at {repr error.path}: {error.message}"

/-- Parse an inline envelope literal and return its decoded data root. -/
private def decodedRoot (text : String) : Except String GqlObject_0 := do
  let json ← match Json.parse text with
    | .ok json => pure json
    | .error message => throw s!"inline envelope is not valid JSON: {message}"
  let response ← decodeEnvelope json
  match response.data with
  | .value root => pure root
  | .absent => throw "response data is absent, expected a present value"
  | .null => throw "response data is null, expected a present value"

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over the embedded interface/union schema and the pinned
`GetAbstractTypes` operation written into a temporary directory.
Outcome: the CLI exits 0, writes the requested output artifact, and its bytes equal the tracked
`fixtures/codegen/GeneratedAbstractTypes.lean` byte for byte. -/
private def checkGeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "abstract_schema.graphql"
    let operation := directory / "get_abstract_types.graphql"
    let output := directory / "GeneratedAbstractTypes.lean"
    IO.FS.writeFile schema abstractSchemaText
    IO.FS.writeFile operation abstractOperationText
    let run ← runCodegen schema.toString operation.toString "GetAbstractTypes" output.toString
      "GeneratedAbstractSchema"
    let wroteOutput ← output.pathExists
    let outputBytes ← if wroteOutput then IO.FS.readBinFile output else pure ByteArray.empty
    let trackedBytes ← IO.FS.readBinFile generatedFixture
    pure do
      let _ ← expect (run.exitCode == 0)
        s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
      let _ ← expect wroteOutput
        s!"the CLI exited 0 but wrote no {output}"
      expect (outputBytes == trackedBytes)
        s!"the output differs from {generatedFixture} ({outputBytes.size} and {trackedBytes.size} bytes)"

/-- Actor: a package consumer of the generated module and the public GraphQL schema and
validation library.
Boundary: the generated `gqlDocument` parsed with `GraphQL.Language.Located.parseLocated` and
validated with `GraphQL.Validation.validate` against the embedded schema parsed with
`GraphQL.Schema.SDL.parse`.
Outcome: the `node` selection set directly selects `__typename`, common `id` and `label`, and
inline fragments on `AdminUser` (with `adminLevel`) and `GuestUser` (with `guestSince`); the
`search` selection set directly selects `__typename` and inline fragments on `AdminUser` (with
`id` and `adminLevel`) and `Event` (with `id` and `title`); and the parsed document validates
against the fixture schema. -/
private def checkDocumentRelation : Except String Unit := do
  let located ← match GraphQL.Language.parseLocated gqlDocument with
    | .ok located => pure located
    | .error error =>
      throw s!"gqlDocument failed to parse at {error.position.line}:{error.position.column}: {error.message}"
  let operation ← expectSome (operationNamed? located.document "GetAbstractTypes")
    "the parsed gqlDocument has no GetAbstractTypes operation"
  let node ← expectSome (directFieldChildren? operation.selectionSet "node")
    "the GetAbstractTypes operation has no direct node field with a selection set"
  let _ ← expect (node.any isTypenameField)
    "the node selection set has no direct __typename field"
  let _ ← expect (hasDirectField node "id") "the node selection set does not select the common field id"
  let _ ← expect (hasDirectField node "label") "the node selection set does not select the common field label"
  let nodeAdmin ← expectSome (inlineFragmentChildren? node "AdminUser")
    "the node selection set has no inline fragment on AdminUser"
  let _ ← expect (hasDirectField nodeAdmin "adminLevel")
    "the node AdminUser inline fragment does not select adminLevel"
  let nodeGuest ← expectSome (inlineFragmentChildren? node "GuestUser")
    "the node selection set has no inline fragment on GuestUser"
  let _ ← expect (hasDirectField nodeGuest "guestSince")
    "the node GuestUser inline fragment does not select guestSince"
  let search ← expectSome (directFieldChildren? operation.selectionSet "search")
    "the GetAbstractTypes operation has no direct search field with a selection set"
  let _ ← expect (search.any isTypenameField)
    "the search selection set has no direct __typename field"
  let searchAdmin ← expectSome (inlineFragmentChildren? search "AdminUser")
    "the search selection set has no inline fragment on AdminUser"
  let _ ← expect (hasDirectField searchAdmin "id")
    "the search AdminUser inline fragment does not select the narrowed id field"
  let _ ← expect (hasDirectField searchAdmin "adminLevel")
    "the search AdminUser inline fragment does not select the inlined adminLevel field"
  let searchEvent ← expectSome (inlineFragmentChildren? search "Event")
    "the search selection set has no inline fragment on Event"
  let _ ← expect (hasDirectField searchEvent "id")
    "the search Event inline fragment does not select the narrowed id field"
  let _ ← expect (hasDirectField searchEvent "title")
    "the search Event inline fragment does not select title"
  let schema ← match GraphQL.Schema.SDL.parse abstractSchemaText with
    | .ok schema => pure schema
    | .error error =>
      throw s!"the embedded schema failed to parse at {error.position.line}:{error.position.column}: {error.message}"
  match GraphQL.Validation.validate schema located with
  | .ok () => pure ()
  | .error error => throw s!"the generated gqlDocument is invalid against the fixture schema: {repr error}"

/-- Actor: a package consumer of the generated module.
Boundary: `GqlDecode_GetAbstractTypes` over inline interface response envelopes.
Outcome: an `AdminUser` node decodes to the `.«AdminUser»` variant and a `GuestUser` node decodes
to the `.«GuestUser»` variant, each carrying the exact typename, common values, and concrete
field from its envelope. -/
private def checkInterfaceVariants : Except String Unit := do
  let adminRoot ← decodedRoot "{\"data\":{\"node\":{\"__typename\":\"AdminUser\",\"id\":\"node-admin-1\",\"label\":\"Ada\",\"adminLevel\":9},\"search\":null}}"
  let admin ← expectSome adminRoot.gql_node "the AdminUser envelope's node decoded to null"
  match admin with
  | .«AdminUser» common specific =>
    let _ ← expect (common.gql___typename == "AdminUser")
      s!"the AdminUser common typename was {common.gql___typename}, expected AdminUser"
    let _ ← expect (common.gql_id == "node-admin-1")
      s!"the AdminUser common id was {common.gql_id}, expected node-admin-1"
    let _ ← expect (common.gql_label == some "Ada")
      s!"the AdminUser common label was {repr common.gql_label}, expected some Ada"
    let _ ← expect (specific.gql_adminLevel == 9)
      s!"the AdminUser specific adminLevel was {specific.gql_adminLevel}, expected 9"
    pure ()
  | other => throw s!"the AdminUser envelope decoded to {repr other}, expected the AdminUser variant"
  let guestRoot ← decodedRoot "{\"data\":{\"node\":{\"__typename\":\"GuestUser\",\"id\":\"node-guest-2\",\"label\":\"Grace\",\"guestSince\":\"2024-02-03\"},\"search\":null}}"
  let guest ← expectSome guestRoot.gql_node "the GuestUser envelope's node decoded to null"
  match guest with
  | .«GuestUser» common specific =>
    let _ ← expect (common.gql___typename == "GuestUser")
      s!"the GuestUser common typename was {common.gql___typename}, expected GuestUser"
    let _ ← expect (common.gql_id == "node-guest-2")
      s!"the GuestUser common id was {common.gql_id}, expected node-guest-2"
    let _ ← expect (common.gql_label == some "Grace")
      s!"the GuestUser common label was {repr common.gql_label}, expected some Grace"
    let _ ← expect (specific.gql_guestSince == some "2024-02-03")
      s!"the GuestUser specific guestSince was {repr specific.gql_guestSince}, expected some 2024-02-03"
    pure ()
  | other => throw s!"the GuestUser envelope decoded to {repr other}, expected the GuestUser variant"

/-- Actor: a package consumer of the generated module.
Boundary: `GqlDecode_GetAbstractTypes` over inline union response envelopes.
Outcome: an `Event` search decodes to the `.«Event»` variant with the exact narrowed `id` and
`title`, and an `AdminUser` search decodes to the `.«AdminUser»` variant with the exact narrowed
`id` and fragment-contributed `adminLevel`; each common projection carries exactly the injected
typename. -/
private def checkUnionVariants : Except String Unit := do
  let eventRoot ← decodedRoot "{\"data\":{\"node\":null,\"search\":{\"__typename\":\"Event\",\"id\":\"event-3\",\"title\":\"Launch\"}}}"
  let event ← expectSome eventRoot.gql_search "the Event envelope's search decoded to null"
  match event with
  | .«Event» common specific =>
    let _ ← expect (common.gql___typename == "Event")
      s!"the Event common typename was {common.gql___typename}, expected Event"
    let _ ← expect (specific.gql_id == "event-3")
      s!"the Event specific id was {specific.gql_id}, expected event-3"
    let _ ← expect (specific.gql_title == "Launch")
      s!"the Event specific title was {specific.gql_title}, expected Launch"
    pure ()
  | other => throw s!"the Event envelope decoded to {repr other}, expected the Event variant"
  let adminRoot ← decodedRoot "{\"data\":{\"node\":null,\"search\":{\"__typename\":\"AdminUser\",\"id\":\"event-admin-4\",\"adminLevel\":42}}}"
  let admin ← expectSome adminRoot.gql_search "the AdminUser search envelope's search decoded to null"
  match admin with
  | .«AdminUser» common specific =>
    let _ ← expect (common.gql___typename == "AdminUser")
      s!"the AdminUser search common typename was {common.gql___typename}, expected AdminUser"
    let _ ← expect (specific.gql_id == "event-admin-4")
      s!"the AdminUser search specific id was {specific.gql_id}, expected event-admin-4"
    let _ ← expect (specific.gql_adminLevel == 42)
      s!"the AdminUser search specific adminLevel was {specific.gql_adminLevel}, expected 42"
    pure ()
  | other => throw s!"the AdminUser search envelope decoded to {repr other}, expected the AdminUser variant"

/-- Actor: a package consumer of the generated module.
Boundary: `GqlDecode_GetAbstractTypes` over inline envelopes carrying an unselected typename.
Outcome: a `BotUser` node decodes to `.other` carrying the exact typename and common `id`/`label`,
and a `SponsoredResult` search decodes to `.other` carrying only the exact typename common field. -/
private def checkUnknownTypenames : Except String Unit := do
  let nodeRoot ← decodedRoot "{\"data\":{\"node\":{\"__typename\":\"BotUser\",\"id\":\"bot-5\",\"label\":\"Automaton\"},\"search\":null}}"
  let node ← expectSome nodeRoot.gql_node "the BotUser envelope's node decoded to null"
  match node with
  | .other common =>
    let _ ← expect (common.gql___typename == "BotUser")
      s!"the BotUser fallback typename was {common.gql___typename}, expected BotUser"
    let _ ← expect (common.gql_id == "bot-5")
      s!"the BotUser fallback id was {common.gql_id}, expected bot-5"
    let _ ← expect (common.gql_label == some "Automaton")
      s!"the BotUser fallback label was {repr common.gql_label}, expected some Automaton"
    pure ()
  | other => throw s!"the BotUser envelope decoded to {repr other}, expected the other fallback"
  let searchRoot ← decodedRoot "{\"data\":{\"node\":null,\"search\":{\"__typename\":\"SponsoredResult\"}}}"
  let search ← expectSome searchRoot.gql_search "the SponsoredResult envelope's search decoded to null"
  match search with
  | .other common =>
    expect (common.gql___typename == "SponsoredResult")
      s!"the SponsoredResult fallback typename was {common.gql___typename}, expected SponsoredResult"
  | other => throw s!"the SponsoredResult envelope decoded to {repr other}, expected the other fallback"

def main : IO Unit := do
  let runChecks : List (String × IO (Except String Unit)) := [
    ("AT1 the abstract operation generates the tracked module through the public CLI",
      checkGeneration),
    ("AT2 the generated document binds __typename and abstract selections and validates",
      pure checkDocumentRelation),
    ("AT3 interface variants decode to their selected constructors and projections",
      pure checkInterfaceVariants),
    ("AT4 union variants decode to their selected constructors and projections",
      pure checkUnionVariants),
    ("AT5 unknown abstract typenames decode to other with the common projection",
      pure checkUnknownTypenames)
  ]
  let mut failures := 0
  for (scenario, check) in runChecks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all abstract-types codegen checks passed"
  else
    IO.println s!"{failures} abstract-types codegen check(s) failed"
    IO.Process.exit 1
