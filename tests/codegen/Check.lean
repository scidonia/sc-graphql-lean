import Generated
import GeneratedSchema
import GraphQL.Language

/-!
# Code generation behavior checks

Actor: a package consumer of the codegen executable, and a package consumer of the generated
`GetUser` module.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root with the `operation` and `vocabulary` subcommands,
and the generated public decoder and variable encoder in `Generated` against the shared
vocabulary `GeneratedSchema`.

Every case prints one result and the run exits nonzero when a case does not hold. The cases read
the tracked `fixtures/codegen/` inputs and write only into a temporary directory. Build the
executable, compile `fixtures/codegen/GeneratedSchema.lean` into a directory on `LEAN_PATH`, and
then compile `fixtures/codegen/Generated.lean` into that directory before running the check. The
check itself also verifies that every tracked generated module under `fixtures/codegen/` compiles
after the shared vocabulary modules; no case reaches a network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Response
open GeneratedSchema
open Generated_GetUser

private def responseFixture : String := "fixtures/codegen/response.json"
private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def operationFixture : String := "fixtures/codegen/get_user.graphql"
private def generatedFixture : String := "fixtures/codegen/Generated.lean"
private def eventOperationFixture : String := "fixtures/codegen/get_event.graphql"
private def scalarMappingFixture : String := "fixtures/codegen/scalar-mapping.json"
private def generatedEventFixture : String := "fixtures/codegen/GeneratedEvent.lean"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

private def eventSchemaText : String := "directive @include(if: Boolean!) on FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT\ndirective @skip(if: Boolean!) on FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT\n\nscalar DateTime\n\nenum EventStatus {\n  SCHEDULED\n  LIVE\n  CONCLUDED\n}\n\ntype User {\n  id: ID!\n  name: String!\n  nickname: String\n  friends: [User]\n  bestFriend: User\n}\n\ntype Event {\n  id: ID!\n  title: String!\n  startsAt: DateTime!\n  recordedAt: DateTime\n  milestones: [DateTime!]\n  status: EventStatus!\n  previousStatus: EventStatus\n  statusHistory: [EventStatus!]\n  tags: [EventStatus!]\n}\n\ninput EventWindow {\n  startsAt: DateTime!\n  endsAt: DateTime\n}\n\ninput EventFilter {\n  status: EventStatus!\n  tags: [String!] = [\"general\"]\n  windows: [EventWindow!]!\n  statuses: [EventStatus!]\n  limit: Int! = 10\n  note: String\n  when: DateTime\n}\n\ntype Query {\n  user(id: ID!): User\n  users(first: Int = 10, status: String): [User]\n  event(id: ID!, since: DateTime, until: DateTime!): Event\n  events(status: EventStatus, requiredStatus: EventStatus!): [Event!]!\n  eventsByIds(ids: [ID!]!, tags: [String], matrix: [[Int!]], statuses: [EventStatus!], windows: [DateTime!]): [Event!]!\n  filterEvents(filter: EventFilter!, alt: EventWindow): [Event!]\n}\n\ntype Mutation {\n  createEvent(title: String!, window: EventWindow!, tags: [EventStatus!] = []): Event\n}\n"

private def eventOperationText : String := "query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) {\n  event(id: $id, since: $since, until: $until) {\n    id\n    startsAt\n    recordedAt\n    milestones\n  }\n}\n"

private def eventMappingText : String := "[\n  {\n    \"name\": \"DateTime\",\n    \"leanType\": \"String\",\n    \"decoder\": \"asString\",\n    \"encoder\": \"fun gqlValue => .ok (Json.str gqlValue)\"\n  }\n]\n"

private def tournamentOperationText : String := "query GetTournament($status: EventStatus, $requiredStatus: EventStatus!) {\n  events(status: $status, requiredStatus: $requiredStatus) {\n    id\n    status\n    previousStatus\n    statusHistory\n  }\n}\n"
private def generatedTournamentFixture : String := "fixtures/codegen/GeneratedTournament.lean"
private def tournamentOperationFixture : String := "fixtures/codegen/get_tournament.graphql"

private def listOperationText : String := "query GetEventsByList($ids: [ID!]!, $tags: [String], $matrix: [[Int!]], $statuses: [EventStatus!], $windows: [DateTime!]) {\n  eventsByIds(ids: $ids, tags: $tags, matrix: $matrix, statuses: $statuses, windows: $windows) {\n    id\n  }\n}\n"
private def generatedListOpsFixture : String := "fixtures/codegen/GeneratedListOps.lean"
private def listOperationFixture : String := "fixtures/codegen/get_events_by_list.graphql"

private def filteredOperationText : String := "query GetFilteredEvents($filter: EventFilter!, $alt: EventWindow) {\n  filterEvents(filter: $filter, alt: $alt) {\n    id\n    status\n  }\n}\n"
private def generatedFilteredEventsFixture : String := "fixtures/codegen/GeneratedFilteredEvents.lean"
private def filteredOperationFixture : String := "fixtures/codegen/create_event_filter.graphql"

private def addEventOperationText : String := "mutation AddEvent($input: EventWindow!, $title: String!) {\n  createEvent(title: $title, window: $input) {\n    id\n    title\n    startsAt\n    status\n    tags\n  }\n}\n"
private def generatedAddEventFixture : String := "fixtures/codegen/GeneratedAddEvent.lean"
private def addEventOperationFixture : String := "fixtures/codegen/add_event.graphql"

private def subscriptionOperationText : String := "subscription OnEventAdded { eventAdded { id } }\n"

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

/-- Decode a Lean string literal whose escapes are the emitter's set (`\"`, `\\`, `\n`, `\r`,
`\t`). The emitter writes `gqlDocument` as one such literal. -/
private def decodeStringLiteral (literal : String) : Except String String := do
  let inner ← match literal.toList with
    | '"' :: rest =>
      match rest.reverse with
      | '"' :: revBody => pure revBody.reverse
      | _ => throw s!"the string literal is not terminated: {literal}"
    | _ => throw s!"the value is not a string literal: {literal}"
  let rec decode : List Char → Except String (List Char)
    | [] => pure []
    | '\\' :: escaped :: rest => do
      let char ← match escaped with
        | '"' => pure '"'
        | '\\' => pure '\\'
        | 'n' => pure '\n'
        | 'r' => pure '\r'
        | 't' => pure '\t'
        | other => throw s!"unsupported string-literal escape \\{other}"
      let tail ← decode rest
      pure (char :: tail)
    | '\\' :: [] => throw "the string literal ends in a dangling escape"
    | char :: rest => do
      let tail ← decode rest
      pure (char :: tail)
  pure (String.ofList (← decode inner))

/-- Extract the string literal assigned to `gqlDocument` in an emitted module. -/
private def extractGqlDocument (moduleText : String) : Except String String :=
  let constantHead := "def gqlDocument : String := "
  match (moduleText.splitOn "\n").find? (fun line => line.startsWith constantHead) with
  | none => .error "the emitted module defines no gqlDocument constant"
  | some line =>
    decodeStringLiteral ((line.drop constantHead.length).trimAscii.toString)

/-- Parse an emitted `gqlDocument` string as a GraphQL executable document. -/
private def parseEmittedDocument (emittedDocument : String) :
    Except String GraphQL.Language.Document :=
  match GraphQL.Language.parseLocated emittedDocument with
  | .ok located => .ok located.document
  | .error error =>
    .error s!"the emitted gqlDocument failed to parse at {error.position.line}:{error.position.column}: {error.message}"

/-- The operation definitions of a parsed document, in document order. -/
private def operationDefinitions (document : GraphQL.Language.Document) :
    List GraphQL.Language.OperationDefinition :=
  document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none

/-- Read and parse the tracked response fixture, fresh for each case that needs it. -/
private def loadFixture : IO (Except String Json) := do
  let text ← IO.FS.readFile responseFixture
  pure <| match Json.parse text with
    | .ok json => .ok json
    | .error message => .error s!"{responseFixture} is not valid JSON: {message}"

/-- Decode a response envelope through the generated public decoder. -/
private def decodeEnvelope (json : Json) : Except String (Response GqlObject_0) :=
  match GqlDecode_GetUser json with
  | .ok response => .ok response
  | .error error => .error s!"decode failed at {repr error.path}: {error.message}"

/-- The decoded `user` object of a response document. -/
private def decodedUser (json : Json) : Except String GqlObject_1 := do
  let response ← decodeEnvelope json
  let root ← match response.data with
    | .value root => pure root
    | .absent => throw "response data is absent, expected a present value"
    | .null => throw "response data is null, expected a present value"
  expectSome root.gql_user "user decoded to null, expected an object"

/-- Run the built executable with the repository root as its working directory. -/
private def runCodegen (schema operation operationName output vocabularyModule : String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["operation", schema, operation, operationName, output, vocabularyModule]
    cwd := some "."
  }

/-- Run the built executable with a scalar-mapping spec and the repository root as its working
directory. -/
private def runCodegenWithMapping (schema operation operationName output vocabularyModule
    mapping : String) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["operation", schema, operation, operationName, output, vocabularyModule, mapping]
    cwd := some "."
  }

/-- The `LEAN_PATH` for a spawned `lean` child: the temporary directory, the repository root
build, the http dependency build, and the inherited `LEAN_PATH` entries. -/
private def leanPathWith (directory : System.FilePath) : IO String := do
  let current ← IO.currentDir
  let rootBuild := (current.join ".lake/build/lib/lean").toString
  let httpBuild := (current.join ".lake/packages/http/.lake/build/lib/lean").toString
  let inherited ← IO.getEnv "LEAN_PATH"
  let inheritedParts :=
    match inherited with
    | some value => value.splitOn ":"
    | none => []
  let parts := [directory.toString, rootBuild, httpBuild] ++ inheritedParts
  pure (String.intercalate ":" (parts.filter fun part => !part.isEmpty))

/-- Derive an operation by one textual replacement, refusing a derivation that changed nothing
or did not produce the replacement. -/
private def derive (source : String) (needle replacement label : String) :
    Except String String := do
  let derived := source.replace needle replacement
  if derived == source then
    throw s!"deriving {label} changed nothing; the tracked operation does not contain {repr needle}"
  if !derived.contains replacement then
    throw s!"deriving {label} did not produce {repr replacement}"
  pure derived

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over an operation derived from the tracked one by renaming only the
`user(id: $id)` variable use to `$missingId`.
Outcome: the CLI exits nonzero with a variable-validation diagnostic and does not create the
requested output file. -/
private def checkUndefinedVariable : IO (Except String Unit) := do
  let source ← IO.FS.readFile operationFixture
  match derive source "user(id: $id)" "user(id: $missingId)" "the undefined-variable operation" with
  | .error message => pure (.error message)
  | .ok derived =>
    IO.FS.withTempDir fun directory => do
      let operation := directory / "undefined_variable.graphql"
      let output := directory / "undefined_variable.lean"
      IO.FS.writeFile operation derived
      let run ← runCodegen schemaFixture operation.toString "GetUser" output.toString "GeneratedSchema"
      let wroteOutput ← output.pathExists
      pure do
        let _ ← expect (run.exitCode != 0)
          "the CLI accepted user(id: $missingId) with exit 0; an undefined variable must be rejected"
        let _ ← expect (!wroteOutput)
          s!"the CLI wrote {output} for an operation with an undefined variable"
        let _ ← expect (run.stderr.contains "variable rules")
          s!"the diagnostic did not name variable validation: {run.stderr}"
        expect (run.stderr.contains "missingId")
          s!"the diagnostic did not name the undefined variable: {run.stderr}"

/-- Actor: a package consumer decoding the tracked response fixture through the generated public
decoder.
Boundary: `GqlDecode_GetUser`.
Outcome: `displayName: name` decodes from the response key `displayName`, not the field-name
decoy, and the same merged friend carries both the direct `id` and the fragment's aliased
`displayName` selection. -/
private def checkAliasBinding : IO (Except String Unit) := do
  match ← loadFixture with
  | .error message => pure (.error message)
  | .ok json =>
    match decodeEnvelope json with
    | .error message => pure (.error message)
    | .ok response =>
      pure do
        let root ← match response.data with
          | .value root => pure root
          | .absent => throw "response data is absent, expected the fixture's value"
          | .null => throw "response data is null, expected the fixture's value"
        let user ← expectSome root.gql_user "user decoded to null, expected an object"
        let _ ← expect (user.gql_id == "user-1") s!"user id was {user.gql_id}, expected user-1"
        let _ ← expect (user.gql_displayName == "alias-ada")
          s!"the displayName projection was {user.gql_displayName}, expected the response key displayName's value alias-ada"
        let friends ← expectSome user.gql_friends
          "friends decoded to null, expected the fixture's list"
        let firstSlot ← expectSome friends[0]? "friends has no element 0"
        let first ← expectSome firstSlot "friends[0] decoded to null, expected the merged friend"
        let _ ← expect (first.gql_id == "friend-1")
          s!"the merged friend's id was {first.gql_id}, expected friend-1"
        expect (first.gql_displayName == "friend-alias")
          s!"the merged friend's displayName was {first.gql_displayName}, expected friend-alias"

/-- Remove only the `nickname` member of the fixture's `user` object, from a fresh parsed copy. -/
private def removeNickname (envelope : Json) : Except String Json := do
  let data ← envelope.getObjVal? "data"
  let user ← data.getObjVal? "user"
  let members ← Json.getObj? user
  match members.get? "nickname" with
  | none => throw "the fixture's user has no nickname member to remove"
  | some _ =>
    let userWithout := Json.obj (members.erase "nickname")
    pure (envelope.setObjVal! "data" (data.setObjVal! "user" userWithout))

/-- Actor: a package consumer decoding a generated response and reading the conditional
`nickname` field.
Boundary: `GqlDecode_GetUser`.
Outcome: the fixture's present `null` member decodes as present null, and a fresh copy with only
that member removed decodes as omitted. -/
private def checkNicknamePresence : IO (Except String Unit) := do
  match ← loadFixture with
  | .error message => pure (.error message)
  | .ok json =>
    pure do
      let presentUser ← decodedUser json
      match presentUser.gql_nickname with
      | .present none => pure ()
      | state => throw s!"a present null nickname decoded to {repr state}, expected present null"
      let omittedJson ← removeNickname json
      let omittedUser ← decodedUser omittedJson
      match omittedUser.gql_nickname with
      | .omitted => pure ()
      | state => throw s!"a removed nickname member decoded to {repr state}, expected omitted"

/-- Actor: a package consumer decoding the tracked response envelope through the generated
public decoder.
Boundary: `GqlDecode_GetUser`.
Outcome: the partial data keeps the user, the first friend, and the null list element, and the
decoded envelope keeps the error's exact typed path `field "user"`, `field "friends"`,
`index 1`, its source location, and the top-level extensions. -/
private def checkPartialData : IO (Except String Unit) := do
  match ← loadFixture with
  | .error message => pure (.error message)
  | .ok json =>
    match decodeEnvelope json with
    | .error message => pure (.error message)
    | .ok response =>
      pure do
        let root ← match response.data with
          | .value root => pure root
          | .absent => throw "response data is absent, expected the fixture's partial data"
          | .null => throw "response data is null, expected the fixture's partial data"
        let user ← expectSome root.gql_user "user decoded to null, expected the fixture's user"
        let friends ← expectSome user.gql_friends
          "friends decoded to null, expected the fixture's list"
        let _ ← expect (friends.size == 2)
          s!"friends had {friends.size} elements, expected the fixture's two"
        let secondSlot ← expectSome friends[1]? "friends has no element 1"
        let _ ← expect (secondSlot.isNone)
          "friends[1] decoded to an object, expected the fixture's null element"
        let firstSlot ← expectSome friends[0]? "friends has no element 0"
        let first ← expectSome firstSlot "friends[0] decoded to null, expected the fixture's friend"
        let _ ← expect (first.gql_id == "friend-1")
          s!"the first friend's id was {first.gql_id}, expected friend-1"
        let expectedPath : Path := #[.field "user", .field "friends", .index 1]
        let _ ← expect (response.errors.size == 1)
          s!"the envelope held {response.errors.size} errors, expected one"
        let error ← expectSome response.errors[0]? "the envelope held no error"
        let _ ← expect (error.path == expectedPath)
          s!"the error path was {repr error.path}, expected {repr expectedPath}"
        let expectedLocations : Array Location := #[{ line := 12, column := 5 }]
        let _ ← expect (error.locations == expectedLocations)
          s!"the error locations were {repr error.locations}, expected {repr expectedLocations}"
        let expectedExtensions := json.getObjValD "extensions"
        expect (response.extensions == some expectedExtensions)
          "the envelope did not retain the fixture's top-level extensions"

/-- Encode typed variables and parse the emitted JSON text back into a value. -/
private def encodeVariables (variables : GqlVariables_GetUser) : Except String Json := do
  let encoded ← GqlEncodeVariables_GetUser variables
  match Json.parse encoded.compress with
  | .ok json => pure json
  | .error message => .error s!"the encoder emitted invalid JSON: {message}"

/-- Actor: a package consumer constructing the generated typed variables value.
Boundary: `GqlEncodeVariables_GetUser`.
Outcome: an omitted defaulted `$limit` and an omitted nullable `$status` produce no member, a
supplied `$limit` produces its exact numeric member, and an explicitly present null `$status`
produces a `status` member with a JSON null. -/
private def checkVariableEncoding : IO (Except String Unit) := do
  let base : GqlVariables_GetUser := {
    gql_id := "user-1"
    gql_withNickname := true
    gql_limit := .omitted
    gql_status := .omitted
  }
  pure do
    let omitted ← encodeVariables base
    let idValue ← expectSome (objectMember? omitted "id")
      "the encoded variables omit the required id member"
    let _ ← expect (idValue == Json.str "user-1")
      s!"the encoded id was {idValue.compress}, expected user-1"
    let withNickname ← expectSome (objectMember? omitted "withNickname")
      "the encoded variables omit the required withNickname member"
    let _ ← expect (withNickname == Json.bool true)
      s!"the encoded withNickname was {withNickname.compress}, expected true"
    let _ ← expect ((objectMember? omitted "limit").isNone)
      "an omitted defaulted $limit produced a limit member"
    let _ ← expect ((objectMember? omitted "status").isNone)
      "an omitted nullable $status produced a status member"
    let withLimit ← encodeVariables { base with gql_limit := .present 25 }
    let limitValue ← expectSome (objectMember? withLimit "limit")
      "a supplied $limit produced no limit member"
    let _ ← expect (limitValue == Json.num 25)
      s!"the encoded limit was {limitValue.compress}, expected 25"
    let withNullStatus ← encodeVariables { base with gql_status := .present none }
    let statusValue ← expectSome (objectMember? withNullStatus "status")
      "an explicitly present null $status produced no status member"
    expect (statusValue == Json.null)
      s!"the encoded status was {statusValue.compress}, expected null"

/-- Actor: a package consumer invoking the built executable twice.
Boundary: the codegen CLI with the tracked schema, operation, and `GetUser` operation name,
writing to two distinct temporary output paths.
Outcome: both invocations exit zero, the two raw output byte arrays are equal, and they equal
the tracked checked-in generated module. -/
private def checkRegeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let first := directory / "first.lean"
    let second := directory / "second.lean"
    let firstRun ← runCodegen schemaFixture operationFixture "GetUser" first.toString "GeneratedSchema"
    if firstRun.exitCode != 0 then
      return .error s!"the first invocation exited {firstRun.exitCode}: {firstRun.stderr}"
    let secondRun ← runCodegen schemaFixture operationFixture "GetUser" second.toString "GeneratedSchema"
    if secondRun.exitCode != 0 then
      return .error s!"the second invocation exited {secondRun.exitCode}: {secondRun.stderr}"
    let firstExists ← first.pathExists
    if !firstExists then
      return .error s!"the first invocation exited zero but wrote no {first}"
    let secondExists ← second.pathExists
    if !secondExists then
      return .error s!"the second invocation exited zero but wrote no {second}"
    let firstBytes ← IO.FS.readBinFile first
    let secondBytes ← IO.FS.readBinFile second
    let trackedBytes ← IO.FS.readBinFile generatedFixture
    pure do
      let _ ← expect (firstBytes == secondBytes)
        s!"the two invocations differ ({firstBytes.size} and {secondBytes.size} bytes)"
      expect (firstBytes == trackedBytes)
        s!"the invocation differs from the tracked {generatedFixture} ({firstBytes.size} and {trackedBytes.size} bytes)"

/-- Run the CLI on one derived operation and assert the generator-boundary refusal: nonzero
exit, no output artifact, and the diagnostic for that unsupported shape rather than a parse or
validation failure. -/
private def checkRefusal (directory : System.FilePath) (label derived fileStem diagnostic :
    String) : IO (Except String Unit) := do
  let operation := directory / s!"{fileStem}.graphql"
  let output := directory / s!"{fileStem}.lean"
  IO.FS.writeFile operation derived
  let run ← runCodegen schemaFixture operation.toString "GetUser" output.toString "GeneratedSchema"
  let wroteOutput ← output.pathExists
  pure do
    let _ ← expect (run.exitCode != 0) s!"{label}: the CLI accepted the operation with exit 0"
    let _ ← expect (!wroteOutput)
      s!"{label}: the CLI wrote {output} for a refused operation"
    expect (run.stderr.contains diagnostic)
      s!"{label}: the diagnostic was not the generator's unsupported-shape refusal: {run.stderr}"

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over an operation derived from the tracked one by adding a same-type
inline fragment under `user`.
Outcome: the input parses and validates, and the generator accepts it, exiting 0 and writing the
requested output artifact. -/
private def checkInlineFragmentGeneration : IO (Except String Unit) := do
  let source ← IO.FS.readFile operationFixture
  match derive source "  user(id: $id) {\n" "  user(id: $id) {\n    ... on User { id }\n"
      "the inline-fragment operation" with
  | .error message => pure (.error message)
  | .ok inlineDerived =>
    IO.FS.withTempDir fun directory => do
      let operation := directory / "inline_fragment.graphql"
      let output := directory / "inline_fragment.lean"
      IO.FS.writeFile operation inlineDerived
      let run ← runCodegen schemaFixture operation.toString "GetUser" output.toString "GeneratedSchema"
      let wroteOutput ← output.pathExists
      pure do
        let _ ← expect (run.exitCode == 0)
          s!"the inline-fragment operation exited {run.exitCode}, expected 0: {run.stderr}"
        expect wroteOutput
          s!"the CLI exited 0 but wrote no {output} for the inline-fragment operation"

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over an operation derived from the tracked one by adding a
variable-guarded `pal: bestFriend { name }` occurrence beside the fragment's unconditional
`pal: bestFriend { id }`.
Outcome: the input parses and validates, and the generator refuses it explicitly with a nonzero
exit, a distinguishing unsupported-shape diagnostic, and no output artifact. -/
private def checkGuardedSameKeyRefusal : IO (Except String Unit) := do
  let source ← IO.FS.readFile operationFixture
  match derive source "    ...UserDetail\n"
      "    pal: bestFriend @include(if: $withNickname) { name }\n    ...UserDetail\n"
      "the guarded same-key child operation" with
  | .error message => pure (.error message)
  | .ok guardedDerived =>
    IO.FS.withTempDir fun directory =>
      checkRefusal directory "the guarded same-key child operation" guardedDerived
        "guarded_pal"
        "selected under different presence conditions with different child selections"

/-- Actor: a package consumer invoking the built executable with the `operation` subcommand and
a vocabulary module.
Boundary: the codegen CLI over a schema declaring a custom scalar, an operation selecting and
taking that scalar, and a scalar-mapping spec supplying its decoder and encoder.
Outcome: the CLI exits 0, the generated output file equals the tracked
`fixtures/codegen/GeneratedEvent.lean` byte for byte, and the embedded inputs equal the tracked
schema, operation, and mapping fixtures byte for byte. -/
private def checkScalarMappingGeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "get_event.graphql"
    let mapping := directory / "scalar-mapping.json"
    let output := directory / "GeneratedEvent.lean"
    IO.FS.writeFile schema eventSchemaText
    IO.FS.writeFile operation eventOperationText
    IO.FS.writeFile mapping eventMappingText
    let run ← runCodegenWithMapping schema.toString operation.toString "GetEvent"
      output.toString "GeneratedSchema" mapping.toString
    if run.exitCode != 0 then
      return .error s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let outputBytes ← IO.FS.readBinFile output
    let trackedBytes ← IO.FS.readBinFile generatedEventFixture
    let trackedSchema ← IO.FS.readBinFile schemaFixture
    let trackedOperation ← IO.FS.readBinFile eventOperationFixture
    let trackedMapping ← IO.FS.readBinFile scalarMappingFixture
    pure do
      let _ ← expect (outputBytes == trackedBytes)
        s!"the output differs from {generatedEventFixture} ({outputBytes.size} and {trackedBytes.size} bytes)"
      let _ ← expect (eventSchemaText.toUTF8 == trackedSchema)
        s!"the embedded schema differs from {schemaFixture}"
      let _ ← expect (eventOperationText.toUTF8 == trackedOperation)
        s!"the embedded operation differs from {eventOperationFixture}"
      expect (eventMappingText.toUTF8 == trackedMapping)
        s!"the embedded mapping differs from {scalarMappingFixture}"

/-- Actor: a package consumer invoking the built executable with the `operation` subcommand, a
vocabulary module, and an empty scalar-mapping spec covering no scalar.
Boundary: the codegen CLI over a schema declaring `DateTime` and an operation using it, with a
mapping spec that is an empty array.
Outcome: the CLI exits nonzero, writes no output file, and prints exactly one nonempty diagnostic
line naming the unmapped custom scalar. -/
private def checkUnmappedScalarRefusal : IO (Except String Unit) := do
  let mappingText := "[]"
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "get_event.graphql"
    let mapping := directory / "scalar-mapping.json"
    let output := directory / "GeneratedEvent.lean"
    IO.FS.writeFile schema eventSchemaText
    IO.FS.writeFile operation eventOperationText
    IO.FS.writeFile mapping mappingText
    let run ← runCodegenWithMapping schema.toString operation.toString "GetEvent"
      output.toString "GeneratedSchema" mapping.toString
    let wroteOutput ← output.pathExists
    pure do
      let _ ← expect (run.exitCode != 0)
        "the CLI accepted the operation with an unmapped custom scalar at exit 0"
      let _ ← expect (!wroteOutput)
        s!"the CLI wrote {output} for an operation with an unmapped custom scalar"
      let lines := (run.stderr.splitOn "\n").filter fun line =>
        !line.trimAscii.toString.isEmpty
      let _ ← expect (lines.length == 1)
        s!"expected exactly one nonempty diagnostic line, got {lines.length}: {run.stderr}"
      let diagnostic := (lines[0]?).getD ""
      let _ ← expect (diagnostic.contains "error:")
        s!"the diagnostic was not an error line: {run.stderr}"
      let _ ← expect (diagnostic.contains "DateTime")
        s!"the diagnostic did not name DateTime: {run.stderr}"
      expect (diagnostic.contains "not mapped")
        s!"the diagnostic did not report the unmapped scalar: {run.stderr}"

/-- Actor: a package consumer invoking the built executable with the `operation` subcommand and
a vocabulary module.
Boundary: the codegen CLI over a schema declaring an enum and an operation returning and taking
that enum, with a scalar-mapping spec.
Outcome: the CLI exits 0, the generated output file equals the tracked
`fixtures/codegen/GeneratedTournament.lean` byte for byte, and the embedded operation equals the
tracked `fixtures/codegen/get_tournament.graphql` byte for byte. -/
private def checkTournamentEnumGeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "get_tournament.graphql"
    let mapping := directory / "scalar-mapping.json"
    let output := directory / "GeneratedTournament.lean"
    IO.FS.writeFile schema eventSchemaText
    IO.FS.writeFile operation tournamentOperationText
    IO.FS.writeFile mapping eventMappingText
    let run ← runCodegenWithMapping schema.toString operation.toString "GetTournament"
      output.toString "GeneratedSchema" mapping.toString
    if run.exitCode != 0 then
      return .error s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let outputBytes ← IO.FS.readBinFile output
    let trackedBytes ← IO.FS.readBinFile generatedTournamentFixture
    let trackedOperation ← IO.FS.readBinFile tournamentOperationFixture
    pure do
      let _ ← expect (outputBytes == trackedBytes)
        s!"the output differs from {generatedTournamentFixture} ({outputBytes.size} and {trackedBytes.size} bytes)"
      expect (tournamentOperationText.toUTF8 == trackedOperation)
        s!"the embedded operation differs from {tournamentOperationFixture}"

/-- Actor: a package consumer invoking the built executable with the `operation` subcommand and
a vocabulary module.
Boundary: the codegen CLI over the `GetEventsByList` operation taking required and nullable
list variables against the shared event schema.
Outcome: the CLI exits 0, writes the output file, the output file equals the tracked
`fixtures/codegen/GeneratedListOps.lean` byte for byte, and the embedded operation equals the
tracked `fixtures/codegen/get_events_by_list.graphql` byte for byte. -/
private def checkListOperationGeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "get_events_by_list.graphql"
    let mapping := directory / "scalar-mapping.json"
    let output := directory / "GeneratedListOps.lean"
    IO.FS.writeFile schema eventSchemaText
    IO.FS.writeFile operation listOperationText
    IO.FS.writeFile mapping eventMappingText
    let run ← runCodegenWithMapping schema.toString operation.toString "GetEventsByList"
      output.toString "GeneratedSchema" mapping.toString
    if run.exitCode != 0 then
      return .error s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let outputBytes ← IO.FS.readBinFile output
    let trackedBytes ← IO.FS.readBinFile generatedListOpsFixture
    let trackedOperation ← IO.FS.readBinFile listOperationFixture
    pure do
      let _ ← expect (outputBytes == trackedBytes)
        s!"the output differs from {generatedListOpsFixture} ({outputBytes.size} and {trackedBytes.size} bytes)"
      expect (listOperationText.toUTF8 == trackedOperation)
        s!"the embedded operation differs from {listOperationFixture}"

/-- Actor: a package consumer invoking the built executable with the `operation` subcommand and
a vocabulary module.
Boundary: the codegen CLI over the named `AddEvent` mutation against the shared event schema
carrying the mutation root, with a scalar-mapping spec.
Outcome: the CLI exits 0, writes the output file, the output file equals the tracked
`fixtures/codegen/GeneratedAddEvent.lean` byte for byte, and the embedded operation equals the
tracked `fixtures/codegen/add_event.graphql` byte for byte. -/
private def checkAddEventGeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "add_event.graphql"
    let mapping := directory / "scalar-mapping.json"
    let output := directory / "GeneratedAddEvent.lean"
    IO.FS.writeFile schema eventSchemaText
    IO.FS.writeFile operation addEventOperationText
    IO.FS.writeFile mapping eventMappingText
    let run ← runCodegenWithMapping schema.toString operation.toString "AddEvent"
      output.toString "GeneratedSchema" mapping.toString
    if run.exitCode != 0 then
      return .error s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let outputBytes ← IO.FS.readBinFile output
    let trackedBytes ← IO.FS.readBinFile generatedAddEventFixture
    let trackedOperation ← IO.FS.readBinFile addEventOperationFixture
    pure do
      let _ ← expect (outputBytes == trackedBytes)
        s!"the output differs from {generatedAddEventFixture} ({outputBytes.size} and {trackedBytes.size} bytes)"
      expect (addEventOperationText.toUTF8 == trackedOperation)
        s!"the embedded operation differs from {addEventOperationFixture}"

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over a schema derived from the shared event schema by declaring a
`Subscription` root, and an embedded subscription operation, invoked as
`codegen operation <schema.graphql> <operation.graphql> <operation-name> <output.lean>
GeneratedSubscriptionSchema`.
Outcome: the CLI exits 0, writes the output file, and the module's `gqlDocument` parses to
exactly one operation definition named `some OnEventAdded` whose operation type is
`subscription`. -/
private def checkSubscriptionGeneration : IO (Except String Unit) := do
  match derive eventSchemaText "type Mutation {"
      "type Subscription { eventAdded: Event }\n\ntype Mutation {"
      "the subscription schema" with
  | .error message => pure (.error message)
  | .ok subscriptionSchema =>
    IO.FS.withTempDir fun directory => do
      let schema := directory / "schema.graphql"
      let operation := directory / "on_event_added.graphql"
      let output := directory / "OnEventAdded.lean"
      IO.FS.writeFile schema subscriptionSchema
      IO.FS.writeFile operation subscriptionOperationText
      let run ← runCodegen schema.toString operation.toString "OnEventAdded" output.toString
        "GeneratedSubscriptionSchema"
      let wroteOutput ← output.pathExists
      let moduleText ← if wroteOutput then IO.FS.readFile output else pure ""
      pure do
        let _ ← expect (run.exitCode == 0)
          s!"the subscription operation exited {run.exitCode}, expected 0: {run.stderr}"
        let _ ← expect wroteOutput
          s!"the CLI exited 0 but wrote no {output}"
        let emittedDocument ← extractGqlDocument moduleText
        let document ← parseEmittedDocument emittedDocument
        let operations := operationDefinitions document
        let operation ← match operations with
          | [operation] => pure operation
          | operations =>
            throw s!"the emitted gqlDocument declared {operations.length} operation definitions, expected exactly one"
        let _ ← expect (operation.name == some "OnEventAdded")
          s!"the emitted operation name was {repr operation.name}, expected some OnEventAdded"
        expect (operation.operationType == .subscription)
          s!"the emitted operation type was {repr operation.operationType}, expected subscription"

/-- Actor: a package consumer invoking the built executable with the `operation` subcommand and
a vocabulary module.
Boundary: the codegen CLI over the `GetFilteredEvents` operation taking required and nullable
input-object variables against the shared event schema.
Outcome: the CLI exits 0, writes the output file, the output file equals the tracked
`fixtures/codegen/GeneratedFilteredEvents.lean` byte for byte, and the embedded operation equals
the tracked `fixtures/codegen/create_event_filter.graphql` byte for byte. -/
private def checkFilteredEventsGeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "create_event_filter.graphql"
    let mapping := directory / "scalar-mapping.json"
    let output := directory / "GeneratedFilteredEvents.lean"
    IO.FS.writeFile schema eventSchemaText
    IO.FS.writeFile operation filteredOperationText
    IO.FS.writeFile mapping eventMappingText
    let run ← runCodegenWithMapping schema.toString operation.toString "GetFilteredEvents"
      output.toString "GeneratedSchema" mapping.toString
    if run.exitCode != 0 then
      return .error s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let outputBytes ← IO.FS.readBinFile output
    let trackedBytes ← IO.FS.readBinFile generatedFilteredEventsFixture
    let trackedOperation ← IO.FS.readBinFile filteredOperationFixture
    pure do
      let _ ← expect (outputBytes == trackedBytes)
        s!"the output differs from {generatedFilteredEventsFixture} ({outputBytes.size} and {trackedBytes.size} bytes)"
      expect (filteredOperationText.toUTF8 == trackedOperation)
        s!"the embedded operation differs from {filteredOperationFixture}"

/-- Actor: a maintainer running the codegen check from the repository root.
Boundary: the check run itself, which enumerates every tracked generated module under
`fixtures/codegen/`, compiles the shared vocabulary modules first and then the operation modules
with the vocabulary oleans on `LEAN_PATH`, with each compiler invocation through
`IO.Process.output`.
Outcome: the enumeration includes every tracked generated module without pinning the set closed,
the vocabulary modules precede the operation modules, and each enumerated module's compiler
invocation exits 0 and writes its requested olean in the scenario's temporary directory. -/
private def checkFixtureModules : IO (Except String Unit) := do
  let fixtureDirectory : System.FilePath := "fixtures/codegen"
  let entries ← System.FilePath.readDir fixtureDirectory
  let modules := (entries.map fun entry => entry.fileName).filter fun name =>
    name.startsWith "Generated" && name.endsWith ".lean"
  let sortedModules := modules.qsort fun a b => a < b
  let tracked :=
    ["Generated.lean", "GeneratedAddEvent.lean", "GeneratedAnonymousEvent.lean",
      "GeneratedDirectives.lean", "GeneratedEvent.lean", "GeneratedEventAdded.lean",
      "GeneratedFilteredEvents.lean", "GeneratedListOps.lean", "GeneratedSelectedOperation.lean",
      "GeneratedTournament.lean", "GeneratedSchema.lean", "GeneratedGitHubSchema.lean",
      "GeneratedDirectivesSchema.lean", "GeneratedSubscriptionSchema.lean",
      "GeneratedAbstractSchema.lean"]
  let missing := tracked.filter fun name => !sortedModules.contains name
  if !missing.isEmpty then
    return .error s!"the generated-module enumeration missed {repr missing}; it found {repr sortedModules}"
  let vocabularyModules := sortedModules.filter fun name => name.endsWith "Schema.lean"
  let operationModules := sortedModules.filter fun name => !name.endsWith "Schema.lean"
  IO.FS.withTempDir fun directory => do
    let leanPath ← leanPathWith directory
    for name in vocabularyModules do
      let source := fixtureDirectory / name
      let olean := directory / (name.replace ".lean" ".olean")
      let run ← IO.Process.output {
        cmd := "lean"
        args := #["-o", olean.toString, source.toString]
        cwd := some "."
        env := #[("LEAN_PATH", some leanPath)]
      }
      if run.exitCode != 0 then
        return .error s!"{name} did not compile (exit {run.exitCode}): {run.stderr}"
      let oleanExists ← olean.pathExists
      if !oleanExists then
        return .error s!"{name} compiled with exit 0 but produced no {olean}"
    for name in operationModules do
      let source := fixtureDirectory / name
      let olean := directory / (name.replace ".lean" ".olean")
      let run ← IO.Process.output {
        cmd := "lean"
        args := #["-o", olean.toString, source.toString]
        cwd := some "."
        env := #[("LEAN_PATH", some leanPath)]
      }
      if run.exitCode != 0 then
        return .error s!"{name} did not compile (exit {run.exitCode}): {run.stderr}"
      let oleanExists ← olean.pathExists
      if !oleanExists then
        return .error s!"{name} compiled with exit 0 but produced no {olean}"
    pure (.ok ())

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("CG1 an undefined variable is rejected before generation", checkUndefinedVariable),
    ("CG2 alias binding and the merged friend", checkAliasBinding),
    ("CG3 conditional nickname omission differs from present null", checkNicknamePresence),
    ("CG4 partial list data keeps its null element and indexed error path", checkPartialData),
    ("CG5 variable defaults and nullable presence encode distinctly", checkVariableEncoding),
    ("CG6 regeneration is deterministic and matches the checked-in module", checkRegeneration),
    ("CG7a an inline fragment generates through the public CLI", checkInlineFragmentGeneration),
    ("CG7b a guarded same-key child selection is refused through the public CLI",
      checkGuardedSameKeyRefusal),
    ("VT1 a mapped custom scalar generates through the public CLI",
      checkScalarMappingGeneration),
    ("VT2 an unmapped custom scalar is refused through the public CLI",
      checkUnmappedScalarRefusal),
    ("VT4 the enum operation generates through the public CLI",
      checkTournamentEnumGeneration),
    ("VT7 the list operation generates through the public CLI",
      checkListOperationGeneration),
    ("VT11 the input-object operation generates through the public CLI",
      checkFilteredEventsGeneration),
    ("VT17 the mutation operation generates through the public CLI",
      checkAddEventGeneration),
    ("VT21 the subscription operation generates through the public CLI",
      checkSubscriptionGeneration),
    ("VT22 every tracked generated module compiles", checkFixtureModules)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all codegen checks passed"
  else
    IO.println s!"{failures} codegen check(s) failed"
    IO.Process.exit 1
