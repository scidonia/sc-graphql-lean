import GeneratedUserCard
import GeneratedSchema
import GraphQL.Language
import GraphQL.Schema.SDL
import GraphQL.Validation

/-!
# Generated UserCard module behavior checks

Actor: a package consumer of the codegen executable, and a package consumer of the generated
`GetUserCard` module.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root with the `operation` subcommand, and the generated
public decoder, variable encoder, and document constant in `GeneratedUserCard` against the shared
vocabulary `GeneratedSchema`. The fragment-argument case writes an embedded schema and operation
into a temporary directory before invoking the CLI.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedSchema.lean` and then `fixtures/codegen/GeneratedUserCard.lean` into a
directory on `LEAN_PATH` before running the check; the document case reads
`fixtures/codegen/get_user_card.graphql` and `fixtures/codegen/schema.graphql` by relative path.
No case reaches a network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Language
open GraphQL.Response
open GeneratedSchema
open Generated_GetUserCard

private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def operationFixture : String := "fixtures/codegen/get_user_card.graphql"
private def generatedFixture : String := "fixtures/codegen/GeneratedUserCard.lean"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Report every failing assertion in `results`, joined, rather than stopping at the first. -/
private def expectAll (results : List (Bool × String)) : Except String Unit :=
  let failures := (results.filter fun result => !result.1).map Prod.snd
  if failures.isEmpty then .ok () else .error (String.intercalate "; " failures)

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

/-- Run the built executable with the repository root as its working directory. -/
private def runCodegen (schema operation operationName output vocabularyModule : String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["operation", schema, operation, operationName, output, vocabularyModule]
    cwd := some "."
  }

/-- Extract the string literal assigned to `gqlDocument` in an emitted module. The emitter writes
the constant on one line as a Lean string literal whose escapes are also valid JSON escapes. -/
private def extractGqlDocument (moduleText : String) : Except String String :=
  let constantHead := "def gqlDocument : String := "
  match (moduleText.splitOn "\n").find? (fun line => line.startsWith constantHead) with
  | none => .error "the emitted module defines no gqlDocument constant"
  | some line =>
    let literal := (line.drop constantHead.length).trimAscii.toString
    if !literal.startsWith "\"" || !literal.endsWith "\"" then
      .error s!"the emitted gqlDocument is not a string literal: {literal}"
    else
      match Json.parse literal with
      | .ok (.str value) => .ok value
      | .ok _ => .error s!"the emitted gqlDocument literal is not a JSON string: {literal}"
      | .error message => .error s!"the emitted gqlDocument literal failed to parse: {message}"

/-- One argument of a fragment spread in the parsed document. -/
private def spreadArgument (spread : FragmentSpread) (name : String) : Option Argument :=
  spread.arguments.find? fun argument => argument.name == name

/-- The named fragment definitions in the parsed document, in document order, paired with their
parameter names. -/
private def fragmentParameters (document : Document) : List (String × List String) :=
  document.definitions.filterMap fun definition =>
    match definition with
    | .fragment fragment =>
      some (fragment.name, fragment.parameters.map fun parameter => parameter.name)
    | .operation _ => none

/-- The named operation definition in a parsed document, when present. -/
private def operationNamed? (document : Document) (name : String) : Option OperationDefinition :=
  document.definitions.findSome? fun definition =>
    match definition with
    | .operation operation =>
      if operation.name == some name then some operation else none
    | .fragment _ => none

/-- The direct field selection a name selects, refusing an aliased selection. -/
private def fieldChildren? (selections : List Selection) (name : String) :
    Option (List Selection) :=
  selections.findSome? fun selection =>
    match selection with
    | .field alias fieldName _ _ children =>
      if alias.isNone && fieldName == name then some (children.getD []) else none
    | _ => none

/-- The fragment spread a selection set contains for the named fragment. -/
private def spreadNamed? (selections : List Selection) (name : String) :
    Option FragmentSpread :=
  selections.findSome? fun selection =>
    match selection with
    | .fragmentSpread spread =>
      if spread.name == name then some spread else none
    | _ => none

/-- The direct, unaliased field selection named `name`, with its arguments and child selections. -/
private def fieldSelection? (selections : List Selection) (name : String) :
    Option (List Argument × List Selection) :=
  selections.findSome? fun selection =>
    match selection with
    | .field alias fieldName arguments _ children =>
      if alias.isNone && fieldName == name then some (arguments, children.getD []) else none
    | _ => none

/-- The value of the named argument in an argument list, when present. -/
private def argumentValue? (arguments : List Argument) (name : String) : Option Value :=
  (arguments.find? fun argument => argument.name == name).map fun argument => argument.value

/-- The selection set of an unaliased inline fragment with the given type condition and no
directives, when present. -/
private def inlineFragmentChildren? (selections : List Selection) (typeCondition : String) :
    Option (List Selection) :=
  selections.findSome? fun selection =>
    match selection with
    | .inlineFragment (some condition) directives children =>
      if condition == typeCondition && directives.isEmpty then some children else none
    | _ => none

/-- The named fragment definition in a parsed document, when present. -/
private def fragmentNamed? (document : Document) (name : String) : Option FragmentDefinition :=
  document.definitions.findSome? fun definition =>
    match definition with
    | .fragment fragment =>
      if fragment.name == name then some fragment else none
    | .operation _ => none

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over the tracked schema and `GetUserCard` operation fixtures, writing
into a temporary output path, and the `gqlDocument` constant the emitted module carries, parsed
with `parseLocated`, reprinted with `printDocument`, and validated against the fixture schema.
Outcome: the CLI exits 0 and writes an output module whose `gqlDocument` equals the tracked
operation fixture text, parses to one operation carrying two spreads with their written arguments
and two parameterized fragment definitions in order, reprints unchanged, and validates. The
CLI output bytes also equal the tracked `fixtures/codegen/GeneratedUserCard.lean`. -/
private def checkGeneration : IO (Except String Unit) := do
  let operationBytes ← IO.FS.readBinFile operationFixture
  let schemaText ← IO.FS.readFile schemaFixture
  IO.FS.withTempDir fun directory => do
    let output := directory / "GeneratedUserCard.lean"
    let run ← runCodegen schemaFixture operationFixture "GetUserCard" output.toString "GeneratedSchema"
    if run.exitCode != 0 then
      return .error s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let moduleText ← IO.FS.readFile output
    let outputBytes ← IO.FS.readBinFile output
    let emittedDocument ← match extractGqlDocument moduleText with
      | .ok document => pure document
      | .error message => return .error message
    let located ← match parseLocated emittedDocument with
      | .ok located => pure located
      | .error error =>
        return .error s!"the emitted gqlDocument failed to parse at {error.position.line}:{error.position.column}: {error.message}"
    let operation? := operationNamed? located.document "GetUserCard"
    let userChildren? := match operation? with
      | some operation => fieldChildren? operation.selectionSet "user"
      | none => none
    let userSpread? := match userChildren? with
      | some children => spreadNamed? children "UserCard"
      | none => none
    let userWithNickname? := match userSpread? with
      | some spread => spreadArgument spread "withNickname"
      | none => none
    let usersChildren? := match operation? with
      | some operation => fieldChildren? operation.selectionSet "users"
      | none => none
    let usersSpread? := match usersChildren? with
      | some children => spreadNamed? children "UserCard"
      | none => none
    let usersWithNickname? := match usersSpread? with
      | some spread => spreadArgument spread "withNickname"
      | none => none
    let usersShowName? := match usersSpread? with
      | some spread => spreadArgument spread "showName"
      | none => none
    let validationCheck : Bool × String :=
      match GraphQL.Schema.SDL.parse schemaText with
      | .error error =>
        (false, s!"the fixture schema failed to parse at {error.position.line}:{error.position.column}: {error.message}")
      | .ok schema =>
        match GraphQL.Validation.validate schema located with
        | .ok () => (true, "")
        | .error error =>
          (false, s!"the emitted gqlDocument is invalid against the fixture schema: {repr error}")
    let results : List (Bool × String) := [
      ((emittedDocument ++ "\n").toUTF8 == operationBytes,
        "the emitted gqlDocument differs from fixtures/codegen/get_user_card.graphql"),
      (printDocument located.document == emittedDocument,
        "reprinting the parsed emitted gqlDocument differed from the emitted document text"),
      (fragmentParameters located.document ==
          [("UserCard", ["withNickname", "showName"]),
            ("UserDetails", ["showFriends", "includeId"])],
        s!"the emitted document declared fragments {repr (fragmentParameters located.document)}, expected UserCard and UserDetails with their parameters in order"),
      (operation?.isSome,
        "the emitted gqlDocument has no GetUserCard operation"),
      (userChildren?.isSome,
        "the emitted GetUserCard operation has no direct user field with a selection set"),
      (userSpread?.isSome,
        "the emitted user selection set does not spread UserCard"),
      (match userWithNickname? with
        | some argument => argument.value == .boolean true
        | none => false,
        "the emitted user UserCard spread does not supply withNickname: true"),
      (usersChildren?.isSome,
        "the emitted GetUserCard operation has no direct users field with a selection set"),
      (usersSpread?.isSome,
        "the emitted users selection set does not spread UserCard"),
      (match usersWithNickname? with
        | some argument => argument.value == .variable "withNickname"
        | none => false,
        "the emitted users UserCard spread does not supply withNickname: $withNickname"),
      (match usersShowName? with
        | some argument => argument.value == .boolean false
        | none => false,
        "the emitted users UserCard spread does not supply showName: false"),
      validationCheck
    ]
    match expectAll results with
    | .error message => pure (.error message)
    | .ok () =>
      let trackedPath : System.FilePath := generatedFixture
      if ← trackedPath.pathExists then
        let trackedBytes ← IO.FS.readBinFile trackedPath
        pure do
          expect (outputBytes == trackedBytes)
            s!"the output differs from {generatedFixture} ({outputBytes.size} and {trackedBytes.size} bytes)"
      else
        pure (.error s!"the determinism guard cannot run: {generatedFixture} is absent")

/-- Decode a response envelope literal and take its present data root. -/
private def decodeRoot (label text : String) : Except String GqlObject_0 := do
  let json ← parseJson label text
  match GqlDecode_GetUserCard json with
  | .error error => throw s!"decode failed at {repr error.path}: {error.message}"
  | .ok response =>
    match response.data with
    | .value root => pure root
    | .absent => throw s!"{label}: response data is absent, expected a present value"
    | .null => throw s!"{label}: response data is null, expected a present value"

/-- Decode a response envelope and take its present `user` member. -/
private def decodeUser (label text : String) : Except String GqlObject_1 := do
  let root ← decodeRoot label text
  expectSome root.gql_user s!"{label}: user decoded to null"

/-- Decode a response envelope and take its present `users` member. -/
private def decodeUsers (label text : String) : Except String (Array (Option GqlObject_3)) := do
  let root ← decodeRoot label text
  expectSome root.gql_users s!"{label}: users decoded to null"

/-- Decode a response envelope and take the first `users` element. -/
private def firstUser (label text : String) : Except String GqlObject_3 := do
  let users ← decodeUsers label text
  match users[0]? with
  | some (some user) => pure user
  | some none => throw s!"{label}: users[0] decoded to null"
  | none => throw s!"{label}: users has no element 0"

/-- Assert that a response envelope is refused by the generated decoder. -/
private def expectDecodeRefused (label text : String) : Except String Unit :=
  match parseJson label text with
  | .error message => .error message
  | .ok json =>
    match GqlDecode_GetUserCard json with
    | .error _ => .ok ()
    | .ok _ => .error s!"{label}: decoded successfully, expected a refusal"

/-- Actor: a package consumer of the generated `GetUserCard` module.
Boundary: `GqlDecode_GetUserCard` over the `user` response of the operation.
Outcome: the literal `withNickname: true` drops `nickname` from the shape (so a present nickname
decodes to the same value as an absent one), the defaulted `showName` makes `name` required, and
the forwarded literal makes `friends` required but nullable. -/
private def checkUserShape : Except String Unit := do
  let base := "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Ada\",\"friends\":[{\"id\":\"f1\"},null]},\"users\":null}}"
  let user ← decodeUser "the user envelope" base
  let _ ← expect (user.gql_id == "u1")
    s!"the decoded user id was {user.gql_id}, expected u1"
  let withNickname ← decodeUser "the user envelope with nickname"
    "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Ada\",\"nickname\":\"ignored\",\"friends\":[{\"id\":\"f1\"},null]},\"users\":null}}"
  let _ ← expect (withNickname == user)
    s!"a present nickname changed the decoded user: {repr withNickname} vs {repr user}"
  let otherId ← decodeUser "the user envelope with another id"
    "{\"data\":{\"user\":{\"id\":\"u2\",\"name\":\"Ada\",\"friends\":[{\"id\":\"f1\"},null]},\"users\":null}}"
  let _ ← expect (otherId != user)
    "users differing only in id decoded equal"
  let otherName ← decodeUser "the user envelope with another name"
    "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Bob\",\"friends\":[{\"id\":\"f1\"},null]},\"users\":null}}"
  let _ ← expect (otherName != user)
    "users differing only in name decoded equal"
  let nullFriends ← decodeUser "the user envelope with null friends"
    "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Ada\",\"friends\":null},\"users\":null}}"
  let _ ← expect (nullFriends != user)
    "a user with null friends decoded equal to one with a friend list"
  let otherFriends ← decodeUser "the user envelope with different friends"
    "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Ada\",\"friends\":[{\"id\":\"f2\"}]},\"users\":null}}"
  let _ ← expect (otherFriends != user)
    "users differing only in friend content decoded equal"
  let _ ← expectDecodeRefused "the user envelope without name"
    "{\"data\":{\"user\":{\"id\":\"u1\",\"friends\":[]},\"users\":null}}"
  expectDecodeRefused "the user envelope without friends"
    "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Ada\"},\"users\":null}}"

/-- Actor: a package consumer of the generated `GetUserCard` module.
Boundary: `GqlDecode_GetUserCard` over the `users` response of the operation.
Outcome: the literal `showName: false` drops `name` from the shape, the operation variable
supplied to `withNickname` keeps `nickname` a conditional presence field, and the forwarded
variable keeps `friends` a conditional presence field, so an omitted member, a present null, and
a present value each decode distinctly. -/
private def checkUsersShape : Except String Unit := do
  let base := "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u1\"}]}}"
  let user ← firstUser "the users envelope" base
  let _ ← expect (user.gql_id == "u1")
    s!"the decoded users item id was {user.gql_id}, expected u1"
  let withName ← firstUser "the users envelope with name"
    "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u1\",\"name\":\"Ada\"}]}}"
  let _ ← expect (withName == user)
    s!"a name member changed the decoded users item: {repr withName} vs {repr user}"
  let nicknameValue ← firstUser "the users envelope with nickname"
    "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u1\",\"nickname\":\"nick\"}]}}"
  let nicknameNull ← firstUser "the users envelope with null nickname"
    "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u1\",\"nickname\":null}]}}"
  let nicknameOther ← firstUser "the users envelope with another nickname"
    "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u1\",\"nickname\":\"other\"}]}}"
  let _ ← expect (nicknameValue != user)
    "a present nickname decoded equal to an omitted nickname"
  let _ ← expect (nicknameNull != user)
    "a present null nickname decoded equal to an omitted nickname"
  let _ ← expect (nicknameValue != nicknameNull)
    "a present nickname decoded equal to a present null nickname"
  let _ ← expect (nicknameValue != nicknameOther)
    "users differing only in nickname value decoded equal"
  let friendsValue ← firstUser "the users envelope with friends"
    "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u1\",\"friends\":[{\"id\":\"f1\"}]}]}}"
  let friendsNull ← firstUser "the users envelope with null friends"
    "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u1\",\"friends\":null}]}}"
  let friendsOther ← firstUser "the users envelope with another friend list"
    "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u1\",\"friends\":[{\"id\":\"f1\"},null]}]}}"
  let _ ← expect (friendsValue != user)
    "a present friends list decoded equal to an omitted friends member"
  let _ ← expect (friendsNull != user)
    "a present null friends member decoded equal to an omitted friends member"
  let _ ← expect (friendsValue != friendsNull)
    "a present friends list decoded equal to a present null friends member"
  let _ ← expect (friendsValue != friendsOther)
    "users differing only in friends content decoded equal"
  let otherId ← firstUser "the users envelope with another id"
    "{\"data\":{\"user\":null,\"users\":[{\"id\":\"u2\"}]}}"
  expect (otherId != user)
    "users differing only in id decoded equal"

/-- Actor: a package consumer constructing the generated typed variables value.
Boundary: `GqlEncodeVariables_GetUserCard`.
Outcome: an omitted defaulted `$limit` produces no member, a supplied `$limit` produces its
numeric member, and a present null cannot occur because `$limit` is non-null. -/
private def checkVariableEncoding : Except String Unit := do
  let base : GqlVariables_GetUserCard := {
    gql_id := "user-1"
    gql_withNickname := true
    gql_limit := .omitted
  }
  let encoded ← GqlEncodeVariables_GetUserCard base
  let json ← parseJson "the encoded variables" encoded.compress
  let idValue ← expectSome (objectMember? json "id") "the encoded variables omit id"
  let _ ← expect (idValue == Json.str "user-1")
    s!"the encoded id was {idValue.compress}, expected user-1"
  let withNickname ← expectSome (objectMember? json "withNickname")
    "the encoded variables omit withNickname"
  let _ ← expect (withNickname == Json.bool true)
    s!"the encoded withNickname was {withNickname.compress}, expected true"
  let _ ← expect ((objectMember? json "limit").isNone)
    "an omitted defaulted $limit produced a limit member"
  let supplied ← GqlEncodeVariables_GetUserCard { base with gql_limit := .present 25 }
  let suppliedJson ← parseJson "the encoded variables with limit" supplied.compress
  let limitValue ← expectSome (objectMember? suppliedJson "limit")
    "a supplied $limit produced no limit member"
  expect (limitValue == Json.num 25)
    s!"the encoded limit was {limitValue.compress}, expected 25"

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over the tracked schema and an inline operation whose fragment
parameter is nullable, has no default, is referenced by a field argument, and is omitted at its
spread.
Outcome: validation accepts the document, and the generator refuses it with a nonzero exit, no
output artifact, and a diagnostic naming the fragment, parameter, and spread and the unbound
state. -/
private def checkUnboundParameterRefusal : IO (Except String Unit) := do
  let operationText :=
    "query GetUnbound($id: ID!) {\n  ...RootFrag\n}\n\nfragment RootFrag($first: Int) on Query {\n  users(first: $first) {\n    id\n  }\n  user(id: $id) {\n    id\n  }\n}\n"
  IO.FS.withTempDir fun directory => do
    let operation := directory / "get_unbound.graphql"
    let output := directory / "GetUnbound.lean"
    IO.FS.writeFile operation operationText
    let run ← runCodegen schemaFixture operation.toString "GetUnbound" output.toString "GeneratedSchema"
    let wroteOutput ← output.pathExists
    let results : List (Bool × String) := [
      (run.exitCode != 0,
        s!"the CLI accepted an unbound fragment parameter with exit 0 (stderr: {run.stderr})"),
      (!wroteOutput,
        s!"the CLI wrote {output} for an operation with an unbound fragment parameter"),
      (run.stderr.contains "fragment RootFrag",
        s!"the diagnostic did not name the fragment: {run.stderr}"),
      (run.stderr.contains "parameter $first",
        s!"the diagnostic did not name the parameter: {run.stderr}"),
      (run.stderr.contains "spread RootFrag",
        s!"the diagnostic did not name the spread: {run.stderr}"),
      (run.stderr.contains "unbound",
        s!"the diagnostic did not report the unbound parameter: {run.stderr}")
    ]
    pure (expectAll results)

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over an embedded interface schema and a `GetFragmentArguments` operation
written into a temporary directory, and the emitted `gqlDocument` parsed with `parseLocated`. The
operation spreads a parameterized fragment from an abstract interface selection, supplying a
literal to the fragment parameter, and also spreads the same fragment from a concrete object
selection, supplying an operation variable.
Outcome: the abstract selection's emitted `... on Item` inline fragment resolves the field
argument to the spread's literal (`items(flag: true)`), while the emitted `ItemItems` fragment
definition keeps the parameter reference verbatim (`items(flag: $flagged)`). -/
private def checkFragmentArgumentSubstitution : IO (Except String Unit) := do
  let schemaText :=
    "interface Node {\n  id: ID!\n  items(flag: Boolean!): [String!]!\n}\n\ntype Item implements Node {\n  id: ID!\n  items(flag: Boolean!): [String!]!\n}\n\ntype Query {\n  node: Node\n  item: Item\n}\n"
  let operationText :=
    "query GetFragmentArguments($flag: Boolean!) {\n  node {\n    ...ItemItems(flagged: true)\n  }\n  item {\n    ...ItemItems(flagged: $flag)\n  }\n}\n\nfragment ItemItems($flagged: Boolean!) on Item {\n  items(flag: $flagged)\n}\n"
  IO.FS.withTempDir fun directory => do
    let schema := directory / "fragment_argument_schema.graphql"
    let operation := directory / "get_fragment_arguments.graphql"
    let output := directory / "GetFragmentArguments.lean"
    IO.FS.writeFile schema schemaText
    IO.FS.writeFile operation operationText
    let run ← runCodegen schema.toString operation.toString "GetFragmentArguments" output.toString "GeneratedVocabulary"
    if run.exitCode != 0 then
      return .error s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
    if !(← output.pathExists) then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let moduleText ← IO.FS.readFile output
    let emittedDocument ← match extractGqlDocument moduleText with
      | .ok document => pure document
      | .error message => return .error message
    let located ← match parseLocated emittedDocument with
      | .ok located => pure located
      | .error error =>
        return .error s!"the emitted gqlDocument failed to parse at {error.position.line}:{error.position.column}: {error.message}"
    let operation? := operationNamed? located.document "GetFragmentArguments"
    let nodeChildren? := operation?.bind fun definition =>
      (fieldSelection? definition.selectionSet "node").map Prod.snd
    let inlineChildren? := nodeChildren?.bind fun children =>
      inlineFragmentChildren? children "Item"
    let abstractArgument? := inlineChildren?.bind fun children =>
      (fieldSelection? children "items").bind fun (arguments, _) =>
        argumentValue? arguments "flag"
    let concreteArgument? := (fragmentNamed? located.document "ItemItems").bind fun fragment =>
      (fieldSelection? fragment.selectionSet "items").bind fun (arguments, _) =>
        argumentValue? arguments "flag"
    let results : List (Bool × String) := [
      (match abstractArgument? with
        | some value => value == .boolean true
        | none => false,
        s!"the emitted node Item inline fragment does not carry the resolved literal flag: true; got {repr abstractArgument?} in the emitted document: {emittedDocument}"),
      (match concreteArgument? with
        | some value => value == .variable "flagged"
        | none => false,
        s!"the emitted ItemItems fragment definition does not carry the parameter reference flag: $flagged verbatim; got {repr concreteArgument?} in the emitted document: {emittedDocument}")
    ]
    pure (expectAll results)

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("UC1 the parameterized operation emits its document and regenerates the tracked module through the public CLI",
      checkGeneration),
    ("UC2 the literal withNickname site drops nickname and requires name and friends",
      pure checkUserShape),
    ("UC3 the users site drops name and keeps nickname and friends presence distinct",
      pure checkUsersShape),
    ("UC4 variable defaults and presence encode distinctly", pure checkVariableEncoding),
    ("UC5 an unbound referenced fragment parameter is refused through the public CLI",
      checkUnboundParameterRefusal),
    ("UC6 fragment arguments resolve into abstract inline fragments while fragment definitions keep the parameter reference verbatim",
      checkFragmentArgumentSubstitution)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all user-card codegen checks passed"
  else
    IO.println s!"{failures} user-card codegen check(s) failed"
    IO.Process.exit 1
