import GeneratedDirectives
import GeneratedDirectivesSchema
import GraphQL.Language
import GraphQL.Schema.SDL
import GraphQL.Validation

/-!
# Generated Directives module behavior checks

Actor: a package consumer of the generated `Directives` module, and a package consumer invoking
the built codegen executable.

Boundary: the generated public document constant `Generated_Directives.gqlDocument` parsed with
`GraphQL.Language.parseLocated` and validated against `fixtures/codegen/directives_schema.graphql`;
the generated decoder `GqlDecode_Directives` and variable encoder `GqlEncodeVariables_Directives`
compiled from `fixtures/codegen/GeneratedDirectives.lean` against the shared vocabulary
`GeneratedDirectivesSchema`; and the codegen CLI over the tracked schema and operation fixtures
writing into a temporary directory.

Every case prints one result and the run exits nonzero when a case does not hold. Compile
`fixtures/codegen/GeneratedDirectivesSchema.lean` and then
`fixtures/codegen/GeneratedDirectives.lean` into a directory on `LEAN_PATH` before running the
check; no case reaches a network, clock, or external service.
-/

open Lean (Json)
open GraphQL.Language
open GraphQL.Response
open GeneratedDirectivesSchema
open Generated_Directives

private def schemaFixture : String := "fixtures/codegen/directives_schema.graphql"
private def operationFixture : String := "fixtures/codegen/directives.graphql"
private def generatedFixture : String := "fixtures/codegen/GeneratedDirectives.lean"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

private def traceDirective (label : String) : Directive :=
  { name := "trace", arguments := [{ name := "label", value := .string label }] }

private def conditionDirective (name variableName : String) : Directive :=
  { name := name, arguments := [{ name := "if", value := .variable variableName }] }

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

/-- The operation definitions of a parsed document, in document order. -/
private def operationDefinitions (document : Document) : List OperationDefinition :=
  document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none

/-- The named operation definition in a parsed document, when present. -/
private def operationNamed? (document : Document) (name : String) :
    Option OperationDefinition :=
  document.definitions.findSome? fun definition =>
    match definition with
    | .operation operation =>
      if operation.name == some name then some operation else none
    | .fragment _ => none

/-- The named fragment definition in a parsed document, when present. -/
private def fragmentNamed? (document : Document) (name : String) :
    Option FragmentDefinition :=
  document.definitions.findSome? fun definition =>
    match definition with
    | .fragment fragment => if fragment.name == name then some fragment else none
    | .operation _ => none

/-- One direct field selection of a selection set, reduced to what the checks read. -/
private structure FieldView where
  alias : Option String
  name : String
  arguments : List Argument
  directives : List Directive
  children : Option (List Selection)
deriving Repr

/-- The direct field selected under `key` (its alias when present, otherwise its field name). -/
private def fieldByKey? (selections : List Selection) (key : String) : Option FieldView :=
  selections.findSome? fun selection =>
    match selection with
    | .field alias name arguments directives children =>
      if alias.getD name == key then
        some { alias, name, arguments, directives, children }
      else none
    | _ => none

/-- The direct field response keys of a selection set, in source order. -/
private def directFieldKeys (selections : List Selection) : List String :=
  selections.filterMap fun selection =>
    match selection with
    | .field alias name _ _ _ => some (alias.getD name)
    | _ => none

/-- The fragment spread selections of a selection set, in source order. -/
private def spreadSelections (selections : List Selection) : List FragmentSpread :=
  selections.filterMap fun selection =>
    match selection with
    | .fragmentSpread spread => some spread
    | _ => none

/-- The inline fragments of a selection set as type-condition, directives, and nested selections. -/
private def inlineFragments (selections : List Selection) :
    List (Option String × List Directive × List Selection) :=
  selections.filterMap fun selection =>
    match selection with
    | .inlineFragment typeCondition directives nested =>
      some (typeCondition, directives, nested)
    | _ => none

/-- Actor: a package consumer of the generated `Directives` module.
Boundary: `Generated_Directives.gqlDocument` parsed with `parseLocated` and validated against the
tracked schema, plus the tracked module's namespace declaration.
Outcome: the operation and fragment definition carry their custom directives, fields/spreads/
inline fragments bind their exact directives in source order, literal `@include`/`@skip`
directives are absent from emitted selections, excluded `nickname` is absent, and both
conditional directives on the fragment's `friends` field are present side by side. -/
private def checkDocumentAndDirectives : IO (Except String Unit) := do
  let moduleText ← IO.FS.readFile generatedFixture
  let schemaText ← IO.FS.readFile schemaFixture
  match parseLocated Generated_Directives.gqlDocument with
  | .error error =>
    pure (.error s!"the emitted gqlDocument failed to parse at {error.position.line}:{error.position.column}: {error.message}")
  | .ok located => do
    let document := located.document
    let operation? := operationNamed? document "Directives"
    let fragment? := fragmentNamed? document "DirectiveFields"
    let operationSelections :=
      match operation? with
      | some operation => operation.selectionSet
      | none => []
    let user? := fieldByKey? operationSelections "user"
    let userSelections :=
      match user? with
      | some user => user.children.getD []
      | none => []
    let id? := fieldByKey? userSelections "id"
    let name? := fieldByKey? userSelections "name"
    let bestFriend? := fieldByKey? userSelections "bestFriend"
    let bestFriendChildren :=
      match bestFriend? with
      | some bestFriend => bestFriend.children.getD []
      | none => []
    let inlineList := inlineFragments userSelections
    let inlineChildren :=
      match inlineList with
      | (_, _, children) :: _ => children
      | [] => []
    let aliasName? := fieldByKey? inlineChildren "aliasName"
    let spreads := spreadSelections userSelections
    let spreadView :=
      match spreads with
      | [spread] => some (spread.name, spread.arguments, spread.directives)
      | _ => none
    let fragmentSelections :=
      match fragment? with
      | some fragment => fragment.selectionSet
      | none => []
    let friends? := fieldByKey? fragmentSelections "friends"
    let friendsChildren :=
      match friends? with
      | some friends => friends.children.getD []
      | none => []
    let validationResult : Bool × String :=
      match GraphQL.Schema.SDL.parse schemaText with
      | .error error =>
        (false, s!"the fixture schema failed to parse at {error.position.line}:{error.position.column}: {error.message}")
      | .ok schema =>
        match GraphQL.Validation.validate schema located with
        | .ok () => (true, "")
        | .error error =>
          (false, s!"the emitted gqlDocument is invalid against the fixture schema: {repr error}")
    let lines := moduleText.splitOn "\n"
    pure do
      let _ ← expect (lines.contains "namespace Generated_Directives")
        "the tracked module does not declare the exact line namespace Generated_Directives"
      let _ ← expect ((operationDefinitions document).length == 1)
        "the emitted gqlDocument declared a number of operations other than one"
      let _ ← expect (operation?.map (fun operation => operation.directives) ==
          some [traceDirective "operation"])
        "the emitted operation does not carry exactly trace(label: \"operation\")"
      let _ ← expect (operation?.map (fun operation =>
          operation.variableDefinitions.map fun definition => definition.name) ==
          some ["showName", "hideId", "withNickname"])
        "the operation variable definitions are not showName, hideId, withNickname in order"
      let _ ← expect (user?.map (fun user => user.directives) == some [])
        "the user field carries unexpected directives"
      let _ ← expect (user?.map (fun user => user.arguments) ==
          some [{ name := "id", value := .string "u1" }])
        "the user field does not carry its literal id argument"
      let _ ← expect (directFieldKeys userSelections == ["id", "name", "bestFriend"])
        s!"the user direct field keys were {repr (directFieldKeys userSelections)}, expected [id, name, bestFriend]"
      let _ ← expect (id?.map (fun field => (field.alias, field.name, field.directives)) ==
          some (none, "id", [conditionDirective "skip" "hideId"]))
        "the id field does not carry exactly skip(if: $hideId)"
      let _ ← expect (id?.map (fun field => field.children.isNone) == some true)
        "the id field unexpectedly has a selection set"
      let _ ← expect (name?.map (fun field => (field.alias, field.name, field.directives)) ==
          some (none, "name", [traceDirective "field"]))
        "the name field does not carry exactly trace(label: \"field\")"
      let _ ← expect (bestFriend?.map (fun field => (field.alias, field.name, field.directives)) ==
          some (none, "bestFriend", []))
        "the literal-resolved @include(if: true) directive was not stripped from bestFriend"
      let _ ← expect (directFieldKeys bestFriendChildren == ["id"])
        "the bestFriend selection does not select exactly id"
      let _ ← expect ((fieldByKey? userSelections "nickname").isNone)
        "the excluded literal @include(if: false) nickname field is present"
      let inlineViews := inlineList.map fun (typeCondition, directives, _) =>
        (typeCondition, directives)
      let _ ← expect (inlineViews ==
          [(some "User", [traceDirective "inline", conditionDirective "include" "showName"])])
        s!"the user inline fragments were {repr inlineViews}, expected one User fragment carrying trace and include in source order"
      let _ ← expect (aliasName?.map (fun field =>
          (field.alias, field.name, field.directives, field.children.isNone)) ==
          some (some "aliasName", "nickname", [conditionDirective "skip" "hideId"], true))
        "the aliasName: nickname field does not carry exactly skip(if: $hideId)"
      let _ ← expect (spreadView ==
          some ("DirectiveFields", [], [traceDirective "spread", conditionDirective "include" "withNickname"]))
        s!"the user fragment spreads were {repr spreadView}, expected DirectiveFields with its trace and include directives"
      let _ ← expect (fragment?.map (fun fragment =>
          (fragment.name, fragment.typeCondition, fragment.directives)) ==
          some ("DirectiveFields", "User", [traceDirective "fragment"]))
        "the DirectiveFields fragment definition does not carry exactly trace(label: \"fragment\")"
      let _ ← expect (friends?.map (fun field => (field.alias, field.name, field.directives)) ==
          some (none, "friends", [conditionDirective "include" "showName", conditionDirective "skip" "hideId"]))
        "the fragment friends field does not carry include(if: $showName) and skip(if: $hideId) side by side"
      let _ ← expect (directFieldKeys friendsChildren == ["id"])
        "the fragment friends selection does not select exactly id"
      expect validationResult.1 validationResult.2

/-- Decode a response envelope and take its present `user` member. -/
private def decodeUser (label text : String) : Except String GqlObject_1 := do
  let json ← parseJson label text
  match GqlDecode_Directives json with
  | .error error => throw s!"{label}: decode failed at {repr error.path}: {error.message}"
  | .ok response =>
    match response.data with
    | .value root => expectSome root.gql_user s!"{label}: user decoded to null"
    | .absent => throw s!"{label}: response data is absent, expected a present value"
    | .null => throw s!"{label}: response data is null, expected a present value"

/-- Assert that a response envelope is refused by the generated decoder. -/
private def expectDecodeRefused (label text : String) : Except String Unit :=
  match parseJson label text with
  | .error message => .error message
  | .ok json =>
    match GqlDecode_Directives json with
    | .error _ => .ok ()
    | .ok _ => .error s!"{label}: decoded successfully, expected a refusal"

/-- Actor: a package consumer of the generated `Directives` module.
Boundary: `GqlDecode_Directives` over response envelopes for the `Directives` operation.
Outcome: `id`, `aliasName`, and `friends` decode as `GqlPresence` with distinct present,
omitted, and present-null states; `name` is required and `bestFriend` is an ordinary nullable
field whose missing member is refused; an extra excluded `nickname` member is ignored. -/
private def checkDecoderPresence : Except String Unit := do
  let presentEnvelope :=
    "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Ada\",\"bestFriend\":{\"id\":\"u2\"},\"aliasName\":\"AdaNick\",\"friends\":[{\"id\":\"f1\"},null],\"nickname\":\"ignored\"}}}"
  let presentWithoutNickname :=
    "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Ada\",\"bestFriend\":{\"id\":\"u2\"},\"aliasName\":\"AdaNick\",\"friends\":[{\"id\":\"f1\"},null]}}}"
  let user ← decodeUser "the present envelope" presentEnvelope
  let userWithoutNickname ← decodeUser "the present envelope without nickname" presentWithoutNickname
  let friendId := match user.gql_bestFriend with
    | some friend => friend.gql_id
    | none => "<missing>"
  let friendsShape := match user.gql_friends with
    | .present (some friends) =>
      match friends[0]?, friends[1]? with
      | some (some first), some none =>
        match first with
        | { gql_id := "f1" } => "present [f1, null]"
        | _ => "<wrong first friend>"
      | _, _ => "<wrong friends shape>"
    | .present none => "<present null>"
    | .omitted => "<omitted>"
  let _ ← expect (user.gql_id == .present "u1")
    s!"id decoded to {repr user.gql_id}, expected present u1"
  let _ ← expect (user.gql_name == "Ada")
    s!"name decoded to {user.gql_name}, expected Ada"
  let _ ← expect (friendId == "u2")
    s!"bestFriend id was {friendId}, expected u2"
  let _ ← expect (user.gql_aliasName == .present (some "AdaNick"))
    s!"aliasName decoded to {repr user.gql_aliasName}, expected present some AdaNick"
  let _ ← expect (friendsShape == "present [f1, null]")
    s!"friends decoded to {friendsShape}, expected present [f1, null]"
  let _ ← expect (user == userWithoutNickname)
    "an extra excluded nickname member changed the decoded user"
  let omitted ← decodeUser "the omitted envelope"
    "{\"data\":{\"user\":{\"name\":\"Ada\",\"bestFriend\":null}}}"
  let _ ← expect (omitted.gql_id == .omitted)
    s!"an absent id decoded to {repr omitted.gql_id}, expected omitted"
  let _ ← expect (omitted.gql_aliasName == .omitted)
    s!"an absent aliasName decoded to {repr omitted.gql_aliasName}, expected omitted"
  let _ ← expect (omitted.gql_friends == .omitted)
    s!"an absent friends member decoded to {repr omitted.gql_friends}, expected omitted"
  let _ ← expect (omitted.gql_bestFriend.isNone)
    "a present null bestFriend decoded to some object"
  let _ ← expect (omitted.gql_name == "Ada")
    s!"name decoded to {omitted.gql_name}, expected Ada"
  let nullable ← decodeUser "the present-null envelope"
    "{\"data\":{\"user\":{\"name\":\"Ada\",\"bestFriend\":null,\"aliasName\":null,\"id\":\"u1\",\"friends\":null}}}"
  let _ ← expect (nullable.gql_aliasName == .present none)
    s!"a present null aliasName decoded to {repr nullable.gql_aliasName}, expected present none"
  let _ ← expect (nullable.gql_id == .present "u1")
    s!"id decoded to {repr nullable.gql_id}, expected present u1"
  let _ ← expect (nullable.gql_friends == .present none)
    s!"a present null friends member decoded to {repr nullable.gql_friends}, expected present none"
  let _ ← expectDecodeRefused "the envelope missing name"
    "{\"data\":{\"user\":{\"id\":\"u1\",\"bestFriend\":null}}}"
  expectDecodeRefused "the envelope missing bestFriend"
    "{\"data\":{\"user\":{\"name\":\"Ada\"}}}"

/-- Actor: a package consumer constructing the generated typed variables value.
Boundary: `GqlEncodeVariables_Directives`.
Outcome: the three required Boolean variables encode in declaration order with their supplied
values. -/
private def checkVariables : Except String Unit := do
  let encoded ← GqlEncodeVariables_Directives {
    gql_showName := true
    gql_hideId := false
    gql_withNickname := true
  }
  let showName ← expectSome (objectMember? encoded "showName")
    "the encoded variables omit showName"
  let _ ← expect (showName == Json.bool true)
    s!"the encoded showName was {showName.compress}, expected true"
  let hideId ← expectSome (objectMember? encoded "hideId")
    "the encoded variables omit hideId"
  let _ ← expect (hideId == Json.bool false)
    s!"the encoded hideId was {hideId.compress}, expected false"
  let withNickname ← expectSome (objectMember? encoded "withNickname")
    "the encoded variables omit withNickname"
  let _ ← expect (withNickname == Json.bool true)
    s!"the encoded withNickname was {withNickname.compress}, expected true"
  let flipped ← GqlEncodeVariables_Directives {
    gql_showName := false
    gql_hideId := true
    gql_withNickname := false
  }
  let showNameFlipped ← expectSome (objectMember? flipped "showName")
    "the flipped encoded variables omit showName"
  let _ ← expect (showNameFlipped == Json.bool false)
    s!"the flipped encoded showName was {showNameFlipped.compress}, expected false"
  let hideIdFlipped ← expectSome (objectMember? flipped "hideId")
    "the flipped encoded variables omit hideId"
  let _ ← expect (hideIdFlipped == Json.bool true)
    s!"the flipped encoded hideId was {hideIdFlipped.compress}, expected true"
  let withNicknameFlipped ← expectSome (objectMember? flipped "withNickname")
    "the flipped encoded variables omit withNickname"
  expect (withNicknameFlipped == Json.bool false)
    s!"the flipped encoded withNickname was {withNicknameFlipped.compress}, expected false"

/-- Actor: a package consumer invoking the built codegen executable.
Boundary: the codegen CLI over the tracked `directives_schema.graphql` and `directives.graphql`
fixtures writing into a temporary output path.
Outcome: the CLI exits 0, writes the output module, and its bytes equal the tracked
`fixtures/codegen/GeneratedDirectives.lean` byte for byte. -/
private def checkRegeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let output := directory / "GeneratedDirectives.lean"
    let run ← runCodegen schemaFixture operationFixture "Directives" output.toString
      "GeneratedDirectivesSchema"
    if run.exitCode != 0 then
      return .error s!"the CLI exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let outputBytes ← IO.FS.readBinFile output
    let trackedBytes ← IO.FS.readBinFile generatedFixture
    pure do
      expect (outputBytes == trackedBytes)
        s!"the regenerated module differs from {generatedFixture} ({outputBytes.size} and {trackedBytes.size} bytes)"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("DR1 the generated Directives module binds directives and document structure",
      checkDocumentAndDirectives),
    ("DR2 the generated Directives decoder separates presence, required, and excluded fields",
      pure checkDecoderPresence),
    ("DR3 the generated Directives variables encode with their supplied values",
      pure checkVariables),
    ("DR4 regeneration from tracked fixtures matches the tracked Directives module",
      checkRegeneration)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all generated Directives checks passed"
  else
    IO.println s!"{failures} generated Directives check(s) failed"
    IO.Process.exit 1
