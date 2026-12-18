import GraphQL.Language

/-!
# Conditional directive code generation checks

Boundary: the built `codegen/.lake/build/bin/codegen` executable invoked through
`IO.Process.output` from the repository root over the tracked schema
`fixtures/codegen/schema.graphql` and a scratch operation document written into a temporary
directory, writing a companion `GeneratedVocabulary` vocabulary module (generated with
`fixtures/codegen/scalar-mapping.json` and compiled before the operation module) and a generated
module to fresh temporary output paths; the emitted module's `gqlDocument` constant parsed with
`GraphQL.Language.parseLocated`; and the generated module compiled with `lean -o` and exercised
by an embedded assertion program importing and opening `GeneratedVocabulary` and run through
`lean --run`.

Every case prints one result and the run exits nonzero when a case does not hold. Build the
executable before running the check. The check writes only into a temporary directory and
reaches no network, clock, or external service.
-/

open GraphQL.Language

private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def scalarMappingFixture : String := "fixtures/codegen/scalar-mapping.json"
private def vocabularyModule : String := "GeneratedVocabulary"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

private def literalFieldsOperationText : String :=
  "query LiteralFields {\n  user(id: \"u1\") {\n    id @include(if: true)\n    name @skip(if: false)\n    nickname @include(if: false)\n    friends @skip(if: true) {\n      id\n    }\n  }\n}"

private def literalFragmentsOperationText : String :=
  "query LiteralFragments {\n  user(id: \"u1\") {\n    ... on User @include(if: true) {\n      id\n    }\n    ... on User @skip(if: true) {\n      nickname\n    }\n    ...IncludedFields @include(if: true)\n    ...ExcludedFields @skip(if: true)\n  }\n}\n\nfragment IncludedFields on User {\n  name\n}\n\nfragment ExcludedFields on User {\n  bestFriend {\n    id\n  }\n}"

private def variableConditionsOperationText : String :=
  "query VariableConditions($showName: Boolean!, $hideId: Boolean!, $withNickname: Boolean!) {\n  user(id: \"u1\") {\n    id @skip(if: $hideId)\n    ... on User @include(if: $showName) {\n      name\n    }\n    ...ConditionalNickname @include(if: $withNickname)\n  }\n}\n\nfragment ConditionalNickname on User {\n  nickname\n}"

private def combinedPresenceOperationText : String :=
  "query CombinedPresence($a: Boolean!, $b: Boolean!) {\n  user(id: \"u1\") {\n    id\n    name @include(if: $a) @skip(if: $b)\n  }\n}"

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Run the built executable with the repository root as its working directory. -/
private def runCodegen (schema operation operationName output vocabularyModule : String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["operation", schema, operation, operationName, output, vocabularyModule]
    cwd := some "."
  }

/-- Run the built executable's vocabulary subcommand with a scalar-mapping spec. -/
private def runVocabulary (schema output vocabularyModule mapping : String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["vocabulary", schema, output, vocabularyModule, "--mapping", mapping]
    cwd := some "."
  }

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
    Except String Document :=
  match GraphQL.Language.parseLocated emittedDocument with
  | .ok located => .ok located.document
  | .error error =>
    .error s!"the emitted gqlDocument failed to parse at {error.position.line}:{error.position.column}: {error.message}"

/-- The operation definitions of a parsed document, in document order. -/
private def operationDefinitions (document : Document) : List OperationDefinition :=
  document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none

/-- The fragment definitions of a parsed document, in document order. -/
private def fragmentDefinitions (document : Document) : List FragmentDefinition :=
  document.definitions.filterMap fun definition =>
    match definition with
    | .operation _ => none
    | .fragment fragment => some fragment

/-- The single operation definition, requiring the expected name. -/
private def singleOperation (document : Document) (expectedName : String) :
    Except String OperationDefinition := do
  match operationDefinitions document with
  | [operation] =>
    if operation.name == some expectedName then pure operation
    else throw s!"the emitted operation name was {repr operation.name}, expected some {expectedName}"
  | operations =>
    throw s!"the emitted gqlDocument declared {operations.length} operation definitions, expected exactly one"

/-- The nested selection set of the unique direct field named `name`. -/
private def uniqueFieldSelection (selections : List Selection) (name : String) :
    Except String (List Selection) := do
  let found := selections.filterMap fun selection =>
    match selection with
    | .field _ fieldName _ _ children =>
      if fieldName == name then some (children.getD []) else none
    | _ => none
  match found with
  | [children] => pure children
  | found => throw s!"expected exactly one field {name}, found {found.length}"

/-- The direct field selections of a selection set, failing on any non-field selection. -/
private def directFieldSelections :
    List Selection → Except String (List (String × List Directive))
  | [] => .ok []
  | .field _ name _ directives _ :: rest => do
    let tail ← directFieldSelections rest
    pure ((name, directives) :: tail)
  | .fragmentSpread _ :: _ =>
    .error "expected only direct field selections, found a fragment spread"
  | .inlineFragment .. :: _ =>
    .error "expected only direct field selections, found an inline fragment"

/-- Every field name appearing in a selection tree, including nested selections. -/
private partial def selectionFieldNames : Selection → List String
  | .field _ name _ _ children =>
    name :: (children.getD []).flatMap selectionFieldNames
  | .fragmentSpread _ => []
  | .inlineFragment _ _ nested => nested.flatMap selectionFieldNames

/-- Every fragment spread name appearing in a selection tree, including nested selections. -/
private partial def selectionSpreadNames : Selection → List String
  | .field _ _ _ _ children => (children.getD []).flatMap selectionSpreadNames
  | .fragmentSpread spread => [spread.name]
  | .inlineFragment _ _ nested => nested.flatMap selectionSpreadNames

/-- The unique directive with the given name carrying exactly one `if` argument bound to the
named variable. -/
private def directiveWithVariable (name variableName : String) : Directive :=
  { name := name, arguments := [{ name := "if", value := .variable variableName }] }

/-- Direct field selections of a selection set as `(name, directives)` pairs, ignoring nothing. -/
private def directFieldPairs (selections : List Selection) :
    List (String × List Directive) :=
  selections.filterMap fun selection =>
    match selection with
    | .field _ name _ directives _ => some (name, directives)
    | _ => none

/-- The inline fragments of a selection set as `(typeCondition, directives, nested)` triples. -/
private def inlineFragmentTriples (selections : List Selection) :
    List (Option String × List Directive × List Selection) :=
  selections.filterMap fun selection =>
    match selection with
    | .inlineFragment typeCondition directives nested =>
      some (typeCondition, directives, nested)
    | _ => none

/-- The fragment spreads of a selection set. -/
private def spreadSelections (selections : List Selection) : List FragmentSpread :=
  selections.filterMap fun selection =>
    match selection with
    | .fragmentSpread spread => some spread
    | _ => none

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

/-- Compile a generated module into an olean with a spawned `lean -o`. -/
private def compileModule (directory : System.FilePath) (source olean : System.FilePath) :
    IO IO.Process.Output := do
  let leanPath ← leanPathWith directory
  IO.Process.output {
    cmd := "lean"
    args := #["-o", olean.toString, source.toString]
    cwd := some directory
    env := #[("LEAN_PATH", some leanPath)]
  }

/-- Run a Lean assertion program with a spawned `lean --run`. -/
private def runAssertionProgram (directory program : System.FilePath) :
    IO IO.Process.Output := do
  let leanPath ← leanPathWith directory
  IO.Process.output {
    cmd := "lean"
    args := #["--run", program.toString]
    cwd := some directory
    env := #[("LEAN_PATH", some leanPath)]
  }

/-! ## Embedded assertion programs -/

/-- Common lines of an embedded assertion program: module import, namespaces, and helpers. -/
private def assertionPrelude (moduleName namespaceName : String) : List String :=
  [ s!"import {moduleName}"
  , s!"import {vocabularyModule}"
  , "open Lean (Json)"
  , "open GraphQL.Response"
  , s!"open {namespaceName}"
  , s!"open {vocabularyModule}"
  , ""
  , "private def expect (condition : Bool) (message : String) : Except String Unit :="
  , "  if condition then .ok () else .error message"
  , ""
  , "private def expectSome {α : Type} (value : Option α) (message : String) : Except String α :="
  , "  match value with"
  , "  | some value => .ok value"
  , "  | none => .error message"
  , ""
  , "private def parseJson (text : String) : Except String Json :="
  , "  match Json.parse text with"
  , "  | .ok json => .ok json"
  , "  | .error message => .error s!\"the response envelope is not valid JSON: {message}\""
  , ""
  , "private def report (checks : List (String × Except String Unit)) : IO Unit := do"
  , "  let mut failures := 0"
  , "  for (label, result) in checks do"
  , "    match result with"
  , "    | .ok () => IO.println s!\"ok   {label}\""
  , "    | .error message =>"
  , "      failures := failures + 1"
  , "      IO.println s!\"FAIL {label}: {message}\""
  , "  if failures == 0 then"
  , "    IO.println \"all assertions passed\""
  , "  else"
  , "    IO.Process.exit 1"
  ]

/-- Presence-helper lines for assertion programs whose generated module has `GqlPresence`. -/
private def presencePrelude : List String :=
  [ ""
  , "private def expectPresent {α : Type} [BEq α] [Repr α] (actual : GqlPresence α) (expected : α)"
  , "    (label : String) : Except String Unit :="
  , "  match actual with"
  , "  | .present value =>"
  , "    expect (value == expected) s!\"{label} was present {repr value}, expected present {repr expected}\""
  , "  | .omitted => .error s!\"{label} was omitted, expected present {repr expected}\""
  , ""
  , "private def expectOmitted {α : Type} (actual : GqlPresence α) (label : String) :"
  , "    Except String Unit :="
  , "  match actual with"
  , "  | .omitted => .ok ()"
  , "  | .present _ => .error s!\"{label} was present, expected omitted\""
  ]

/-- Build the embedded assertion program for LITF1: four decode assertions. -/
private def literalFieldsAssertionProgram : String :=
  String.intercalate "\n" (assertionPrelude "GeneratedLiteralFields" "Generated_LiteralFields" ++ [
    "",
    "private def decodeFull := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"name\\\":\\\"Ada\\\",\\\"nickname\\\":\\\"extra\\\",\\\"friends\\\":[{\\\"id\\\":\\\"f1\\\"}]}}}\"",
    "  match GqlDecode_LiteralFields json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def fullUser := do",
    "  let response ← decodeFull",
    "  match response.data with",
    "  | .value root => expectSome root.gql_user \"user decoded to null, expected an object\"",
    "  | .absent => throw \"response data is absent, expected a present value\"",
    "  | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def checkFullId : Except String Unit := do",
    "  let user ← fullUser",
    "  expect (user.gql_id == \"u1\") s!\"the decoded id was {user.gql_id}, expected u1\"",
    "",
    "private def checkFullName : Except String Unit := do",
    "  let user ← fullUser",
    "  expect (user.gql_name == \"Ada\") s!\"the decoded name was {user.gql_name}, expected Ada\"",
    "",
    "private def checkMissingNameFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\"}}}\"",
    "  match GqlDecode_LiteralFields json with",
    "  | .ok _ => throw \"decoding a response without name succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "private def checkMissingIdFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"name\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_LiteralFields json with",
    "  | .ok _ => throw \"decoding a response without id succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "def main : IO Unit := report [",
    "  (\"the complete response decodes to id u1\", checkFullId),",
    "  (\"the complete response decodes to name Ada\", checkFullName),",
    "  (\"a response missing the included name fails to decode\", checkMissingNameFails),",
    "  (\"a response missing the included id fails to decode\", checkMissingIdFails)",
    "]"
  ])

/-- Build the embedded assertion program for LITFR1: four decode assertions. -/
private def literalFragmentsAssertionProgram : String :=
  String.intercalate "\n" (assertionPrelude "GeneratedLiteralFragments" "Generated_LiteralFragments" ++ [
    "",
    "private def decodeFull := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"name\\\":\\\"Ada\\\",\\\"nickname\\\":\\\"extra\\\"}}}\"",
    "  match GqlDecode_LiteralFragments json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def fullUser := do",
    "  let response ← decodeFull",
    "  match response.data with",
    "  | .value root => expectSome root.gql_user \"user decoded to null, expected an object\"",
    "  | .absent => throw \"response data is absent, expected a present value\"",
    "  | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def checkFullId : Except String Unit := do",
    "  let user ← fullUser",
    "  expect (user.gql_id == \"u1\") s!\"the decoded id was {user.gql_id}, expected u1\"",
    "",
    "private def checkFullName : Except String Unit := do",
    "  let user ← fullUser",
    "  expect (user.gql_name == \"Ada\") s!\"the decoded name was {user.gql_name}, expected Ada\"",
    "",
    "private def checkMissingIdFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"name\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_LiteralFragments json with",
    "  | .ok _ => throw \"decoding a response without id succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "private def checkMissingNameFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\"}}}\"",
    "  match GqlDecode_LiteralFragments json with",
    "  | .ok _ => throw \"decoding a response without name succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "def main : IO Unit := report [",
    "  (\"the complete response decodes to id u1\", checkFullId),",
    "  (\"the complete response decodes to name Ada\", checkFullName),",
    "  (\"a response missing the id from the included inline fragment fails to decode\", checkMissingIdFails),",
    "  (\"a response missing the name from the included spread fails to decode\", checkMissingNameFails)",
    "]"
  ])

/-- Build the embedded assertion program for VFRAG1: nine decode assertions. -/
private def variableConditionsAssertionProgram : String :=
  String.intercalate "\n"
    (assertionPrelude "GeneratedVariableConditions" "Generated_VariableConditions" ++
      presencePrelude ++ [
    "",
    "private def decodeFull := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"name\\\":\\\"Ada\\\",\\\"nickname\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_VariableConditions json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def decodeEmpty := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{}}}\"",
    "  match GqlDecode_VariableConditions json with",
    "  | .error error => throw s!\"the generated decoder rejected the empty user response: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def decodeNullNickname := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"nickname\\\":null}}}\"",
    "  match GqlDecode_VariableConditions json with",
    "  | .error error => throw s!\"the generated decoder rejected the null nickname response: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def fullUser := do",
    "  let response ← decodeFull",
    "  match response.data with",
    "  | .value root => expectSome root.gql_user \"user decoded to null, expected an object\"",
    "  | .absent => throw \"response data is absent, expected a present value\"",
    "  | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def emptyUser := do",
    "  let response ← decodeEmpty",
    "  match response.data with",
    "  | .value root => expectSome root.gql_user \"user decoded to null, expected an object\"",
    "  | .absent => throw \"response data is absent, expected a present value\"",
    "  | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def nullNicknameUser := do",
    "  let response ← decodeNullNickname",
    "  match response.data with",
    "  | .value root => expectSome root.gql_user \"user decoded to null, expected an object\"",
    "  | .absent => throw \"response data is absent, expected a present value\"",
    "  | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def checkFullId : Except String Unit := do",
    "  let user ← fullUser",
    "  expectPresent user.gql_id \"u1\" \"gql_id\"",
    "",
    "private def checkFullName : Except String Unit := do",
    "  let user ← fullUser",
    "  expectPresent user.gql_name \"Ada\" \"gql_name\"",
    "",
    "private def checkFullNickname : Except String Unit := do",
    "  let user ← fullUser",
    "  expectPresent user.gql_nickname (some \"Ada\" : Option String) \"gql_nickname\"",
    "",
    "private def checkEmptyId : Except String Unit := do",
    "  let user ← emptyUser",
    "  expectOmitted user.gql_id \"gql_id\"",
    "",
    "private def checkEmptyName : Except String Unit := do",
    "  let user ← emptyUser",
    "  expectOmitted user.gql_name \"gql_name\"",
    "",
    "private def checkEmptyNickname : Except String Unit := do",
    "  let user ← emptyUser",
    "  expectOmitted user.gql_nickname \"gql_nickname\"",
    "",
    "private def checkNullNickname : Except String Unit := do",
    "  let user ← nullNicknameUser",
    "  expectPresent user.gql_nickname (none : Option String) \"gql_nickname\"",
    "",
    "private def checkNullNicknameId : Except String Unit := do",
    "  let user ← nullNicknameUser",
    "  expectOmitted user.gql_id \"gql_id\"",
    "",
    "private def checkNullNicknameName : Except String Unit := do",
    "  let user ← nullNicknameUser",
    "  expectOmitted user.gql_name \"gql_name\"",
    "",
    "def main : IO Unit := report [",
    "  (\"the complete response decodes gql_id to present u1\", checkFullId),",
    "  (\"the complete response decodes gql_name to present Ada\", checkFullName),",
    "  (\"the complete response decodes gql_nickname to present some Ada\", checkFullNickname),",
    "  (\"the empty user decodes gql_id to omitted\", checkEmptyId),",
    "  (\"the empty user decodes gql_name to omitted\", checkEmptyName),",
    "  (\"the empty user decodes gql_nickname to omitted\", checkEmptyNickname),",
    "  (\"the null nickname decodes gql_nickname to present none\", checkNullNickname),",
    "  (\"the null nickname decodes gql_id to omitted\", checkNullNicknameId),",
    "  (\"the null nickname decodes gql_name to omitted\", checkNullNicknameName)",
    "]"
  ])

/-- Build the embedded assertion program for COMB1: five decode assertions. -/
private def combinedPresenceAssertionProgram : String :=
  String.intercalate "\n"
    (assertionPrelude "GeneratedCombinedPresence" "Generated_CombinedPresence" ++
      presencePrelude ++ [
    "",
    "private def decodeFull := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"name\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_CombinedPresence json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def decodeWithoutName := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\"}}}\"",
    "  match GqlDecode_CombinedPresence json with",
    "  | .error error => throw s!\"the generated decoder rejected the response without name: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def fullUser := do",
    "  let response ← decodeFull",
    "  match response.data with",
    "  | .value root => expectSome root.gql_user \"user decoded to null, expected an object\"",
    "  | .absent => throw \"response data is absent, expected a present value\"",
    "  | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def withoutNameUser := do",
    "  let response ← decodeWithoutName",
    "  match response.data with",
    "  | .value root => expectSome root.gql_user \"user decoded to null, expected an object\"",
    "  | .absent => throw \"response data is absent, expected a present value\"",
    "  | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def checkFullId : Except String Unit := do",
    "  let user ← fullUser",
    "  expect (user.gql_id == \"u1\") s!\"the decoded id was {user.gql_id}, expected u1\"",
    "",
    "private def checkFullName : Except String Unit := do",
    "  let user ← fullUser",
    "  expectPresent user.gql_name \"Ada\" \"gql_name\"",
    "",
    "private def checkWithoutNameId : Except String Unit := do",
    "  let user ← withoutNameUser",
    "  expect (user.gql_id == \"u1\") s!\"the decoded id was {user.gql_id}, expected u1\"",
    "",
    "private def checkWithoutNameName : Except String Unit := do",
    "  let user ← withoutNameUser",
    "  expectOmitted user.gql_name \"gql_name\"",
    "",
    "private def checkMissingIdFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"name\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_CombinedPresence json with",
    "  | .ok _ => throw \"decoding a response without id succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "def main : IO Unit := report [",
    "  (\"the complete response decodes gql_id to u1\", checkFullId),",
    "  (\"the complete response decodes gql_name to present Ada\", checkFullName),",
    "  (\"the response without name decodes gql_id to u1\", checkWithoutNameId),",
    "  (\"the response without name decodes gql_name to omitted\", checkWithoutNameName),",
    "  (\"a response missing the required id fails to decode\", checkMissingIdFails)",
    "]"
  ])

/-- Run the codegen CLI, verify the emitted module's namespace and AST, compile it, and run the
given assertion program in the temporary directory. -/
private def runCase (operationText operationName outputFileName : String)
    (assertions : String → Except String Unit)
    (assertionProgram : String) (expectedOkLines : Nat) : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let operation := directory / "operation.graphql"
    let output := directory / outputFileName
    IO.FS.writeFile operation operationText
    let vocabularyOutput := directory / "GeneratedVocabulary.lean"
    let vocabularyRun ← runVocabulary schemaFixture vocabularyOutput.toString vocabularyModule
      scalarMappingFixture
    if vocabularyRun.exitCode != 0 then
      return .error s!"the vocabulary generation exited {vocabularyRun.exitCode}, expected 0: {vocabularyRun.stderr}"
    let wroteVocabulary ← vocabularyOutput.pathExists
    if !wroteVocabulary then
      return .error s!"the vocabulary CLI exited 0 but wrote no {vocabularyOutput}"
    let run ← runCodegen schemaFixture operation.toString operationName output.toString vocabularyModule
    if run.exitCode != 0 then
      return .error s!"the {operationName} operation exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let moduleText ← IO.FS.readFile output
    match assertions moduleText with
    | .error message => return .error message
    | .ok () => pure ()
    let vocabularyOlean := directory / "GeneratedVocabulary.olean"
    let vocabularyCompile ← compileModule directory vocabularyOutput vocabularyOlean
    if vocabularyCompile.exitCode != 0 then
      return .error s!"the vocabulary module did not compile (exit {vocabularyCompile.exitCode}): {vocabularyCompile.stderr}"
    let vocabularyOleanExists ← vocabularyOlean.pathExists
    if !vocabularyOleanExists then
      return .error s!"the vocabulary module compiled with exit 0 but produced no {vocabularyOlean}"
    let olean := directory / (outputFileName.replace ".lean" ".olean")
    let compileRun ← compileModule directory output olean
    if compileRun.exitCode != 0 then
      return .error s!"the generated module did not compile (exit {compileRun.exitCode}): {compileRun.stderr}"
    let oleanExists ← olean.pathExists
    if !oleanExists then
      return .error s!"the generated module compiled with exit 0 but produced no {olean}"
    let program := directory / "assertion.lean"
    IO.FS.writeFile program assertionProgram
    let assertionRun ← runAssertionProgram directory program
    let okLines := (assertionRun.stdout.splitOn "\n").filter fun line => line.startsWith "ok "
    pure do
      let _ ← expect (assertionRun.exitCode == 0)
        s!"the assertion program exited {assertionRun.exitCode}, expected 0: {assertionRun.stdout}{assertionRun.stderr}"
      expect (okLines.length == expectedOkLines)
        s!"the assertion program printed {okLines.length} ok results, expected one per assertion ({expectedOkLines}): {assertionRun.stdout}{assertionRun.stderr}"

/-- The namespace line assertion shared by all four modules. -/
private def namespaceDeclared (moduleText namespaceLine : String) : Except String Unit := do
  let lines := moduleText.splitOn "\n"
  expect (lines.contains namespaceLine)
    s!"the emitted module does not declare the exact line {namespaceLine}"

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedLiteralFields` module.
Boundary: the codegen CLI over the tracked schema and the literal-fields operation, writing
`GeneratedLiteralFields.lean`, and that module compiled and exercised by its assertion program.
Outcome: LITF1 — literal conditions resolve to the included fields id and name and drop nickname
and friends, and the decoder requires id and name. -/
private def checkLiteralFields : IO (Except String Unit) :=
  runCase literalFieldsOperationText "LiteralFields" "GeneratedLiteralFields.lean"
    (fun moduleText => do
      let _ ← namespaceDeclared moduleText "namespace Generated_LiteralFields"
      let emittedDocument ← extractGqlDocument moduleText
      let document ← parseEmittedDocument emittedDocument
      let operation ← singleOperation document "LiteralFields"
      let userSelections ← uniqueFieldSelection operation.selectionSet "user"
      let fields ← directFieldSelections userSelections
      let _ ← expect (fields == [("id", []), ("name", [])])
        s!"the user selection's direct fields were {repr fields}, expected id and name with no directives"
      let allFields := operation.selectionSet.flatMap selectionFieldNames
      let _ ← expect (!allFields.contains "nickname")
        s!"a nickname field occurs in the operation selection: {repr allFields}"
      let _ ← expect (!allFields.contains "friends")
        s!"a friends field occurs in the operation selection: {repr allFields}"
      expect ((fragmentDefinitions document).isEmpty)
        s!"the document declared fragment definitions: {repr ((fragmentDefinitions document).map fun f => f.name)}")
    literalFieldsAssertionProgram 4

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedLiteralFragments` module.
Boundary: the codegen CLI over the tracked schema and the literal-fragments operation, writing
`GeneratedLiteralFragments.lean`, and that module compiled and exercised by its assertion program.
Outcome: LITFR1 — literal conditions resolve to the included inline fragment and spread and drop
the excluded ones and their fields, and the decoder requires the included fields. -/
private def checkLiteralFragments : IO (Except String Unit) :=
  runCase literalFragmentsOperationText "LiteralFragments" "GeneratedLiteralFragments.lean"
    (fun moduleText => do
      let _ ← namespaceDeclared moduleText "namespace Generated_LiteralFragments"
      let emittedDocument ← extractGqlDocument moduleText
      let document ← parseEmittedDocument emittedDocument
      let operation ← singleOperation document "LiteralFragments"
      let userSelections ← uniqueFieldSelection operation.selectionSet "user"
      let inlineFragments := inlineFragmentTriples userSelections
      let _ ← match inlineFragments with
        | [(typeCondition, directives, nested)] => do
          let _ ← expect (typeCondition == some "User")
            s!"the inline fragment type condition was {repr typeCondition}, expected some User"
          let _ ← expect (directives.isEmpty)
            s!"the inline fragment carried directives {repr directives}, expected none"
          let nestedFields ← directFieldSelections nested
          expect (nestedFields == [("id", [])])
            s!"the inline fragment's direct fields were {repr nestedFields}, expected id with no directives"
        | _ => throw s!"found {inlineFragments.length} inline fragments, expected exactly one"
      let spreads := spreadSelections userSelections
      let _ ← match spreads with
        | [spread] => do
          let _ ← expect (spread.name == "IncludedFields")
            s!"the spread name was {repr spread.name}, expected IncludedFields"
          let _ ← expect (spread.arguments.isEmpty)
            s!"the spread carried arguments {repr spread.arguments}, expected none"
          expect (spread.directives.isEmpty)
            s!"the spread carried directives {repr spread.directives}, expected none"
        | _ => throw s!"found {spreads.length} fragment spreads, expected exactly one"
      let allFields := userSelections.flatMap selectionFieldNames
      let _ ← expect (!allFields.contains "nickname")
        s!"a nickname field occurs in the user selection: {repr allFields}"
      let _ ← expect (!allFields.contains "bestFriend")
        s!"a bestFriend field occurs in the user selection: {repr allFields}"
      let allSpreads := userSelections.flatMap selectionSpreadNames
      let _ ← expect (!allSpreads.contains "ExcludedFields")
        s!"the excluded fragment spread occurs in the user selection: {repr allSpreads}"
      let definitions := fragmentDefinitions document
      let definitionNames := definitions.map fun definition => definition.name
      let _ ← expect (definitionNames == ["IncludedFields"])
        s!"the fragment definitions were {repr definitionNames}, expected exactly IncludedFields"
      match definitions with
      | [definition] => do
        let fields ← directFieldSelections definition.selectionSet
        expect (fields == [("name", [])])
          s!"the IncludedFields selection was {repr fields}, expected name with no directives"
      | _ => throw s!"found {definitions.length} fragment definitions, expected exactly one")
    literalFragmentsAssertionProgram 4

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedVariableConditions` module.
Boundary: the codegen CLI over the tracked schema and the variable-conditions operation, writing
`GeneratedVariableConditions.lean`, and that module compiled and exercised by its assertion program.
Outcome: VFRAG1 — variable-controlled conditions stay on the field, inline fragment, and spread;
the decoder maps the three fields to presence values. -/
private def checkVariableConditions : IO (Except String Unit) :=
  runCase variableConditionsOperationText "VariableConditions" "GeneratedVariableConditions.lean"
    (fun moduleText => do
      let _ ← namespaceDeclared moduleText "namespace Generated_VariableConditions"
      let emittedDocument ← extractGqlDocument moduleText
      let document ← parseEmittedDocument emittedDocument
      let operation ← singleOperation document "VariableConditions"
      let variableNames := operation.variableDefinitions.map fun input => input.name
      let _ ← expect (variableNames == ["showName", "hideId", "withNickname"])
        s!"the variable definitions were {repr variableNames}, expected showName, hideId, withNickname"
      let _ ← expect (operation.variableDefinitions.all fun input =>
          decide (input.typeRef = .nonNull (.named "Boolean")))
        s!"not every variable definition had non-null type Boolean: {repr (operation.variableDefinitions.map fun v => v.typeRef)}"
      let userSelections ← uniqueFieldSelection operation.selectionSet "user"
      let fields := directFieldPairs userSelections
      let _ ← expect (fields == [("id", [directiveWithVariable "skip" "hideId"])])
        s!"the user selection's direct fields were {repr fields}, expected id with skip hideId"
      let inlineFragments := inlineFragmentTriples userSelections
      let _ ← match inlineFragments with
        | [(typeCondition, directives, nested)] => do
          let _ ← expect (typeCondition == some "User")
            s!"the inline fragment type condition was {repr typeCondition}, expected some User"
          let _ ← expect (directives == [directiveWithVariable "include" "showName"])
            s!"the inline fragment directives were {repr directives}, expected include showName"
          let nestedFields ← directFieldSelections nested
          expect (nestedFields == [("name", [])])
            s!"the inline fragment's direct fields were {repr nestedFields}, expected name with no directives"
        | _ => throw s!"found {inlineFragments.length} inline fragments, expected exactly one"
      let spreads := spreadSelections userSelections
      let _ ← match spreads with
        | [spread] => do
          let _ ← expect (spread.name == "ConditionalNickname")
            s!"the spread name was {repr spread.name}, expected ConditionalNickname"
          let _ ← expect (spread.arguments.isEmpty)
            s!"the spread carried arguments {repr spread.arguments}, expected none"
          expect (spread.directives == [directiveWithVariable "include" "withNickname"])
            s!"the spread directives were {repr spread.directives}, expected include withNickname"
        | _ => throw s!"found {spreads.length} fragment spreads, expected exactly one"
      let definitions := fragmentDefinitions document
      let definitionNames := definitions.map fun definition => definition.name
      let _ ← expect (definitionNames == ["ConditionalNickname"])
        s!"the fragment definitions were {repr definitionNames}, expected exactly ConditionalNickname"
      match definitions with
      | [definition] => do
        let fields ← directFieldSelections definition.selectionSet
        expect (fields == [("nickname", [])])
          s!"the ConditionalNickname selection was {repr fields}, expected nickname with no directives"
      | _ => throw s!"found {definitions.length} fragment definitions, expected exactly one")
    variableConditionsAssertionProgram 9

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedCombinedPresence` module.
Boundary: the codegen CLI over the tracked schema and the combined-presence operation, writing
`GeneratedCombinedPresence.lean`, and that module compiled and exercised by its assertion program.
Outcome: COMB1 — two condition directives on one response key stay in source order and combine
into one presence, and the unconditioned id stays required. -/
private def checkCombinedPresence : IO (Except String Unit) :=
  runCase combinedPresenceOperationText "CombinedPresence" "GeneratedCombinedPresence.lean"
    (fun moduleText => do
      let _ ← namespaceDeclared moduleText "namespace Generated_CombinedPresence"
      let emittedDocument ← extractGqlDocument moduleText
      let document ← parseEmittedDocument emittedDocument
      let operation ← singleOperation document "CombinedPresence"
      let variableNames := operation.variableDefinitions.map fun input => input.name
      let _ ← expect (variableNames == ["a", "b"])
        s!"the variable definitions were {repr variableNames}, expected a, b"
      let _ ← expect (operation.variableDefinitions.all fun input =>
          decide (input.typeRef = .nonNull (.named "Boolean")))
        s!"not every variable definition had non-null type Boolean: {repr (operation.variableDefinitions.map fun v => v.typeRef)}"
      let userSelections ← uniqueFieldSelection operation.selectionSet "user"
      let fields ← directFieldSelections userSelections
      expect (fields == [("id", []), ("name", [directiveWithVariable "include" "a", directiveWithVariable "skip" "b"])])
        s!"the user selection's direct fields were {repr fields}, expected id with no directives and name with include a then skip b")
    combinedPresenceAssertionProgram 5

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("LITF1 literal @include/@skip conditions resolve to included and omitted fields",
      checkLiteralFields),
    ("LITFR1 literal conditions resolve to included and omitted fragments",
      checkLiteralFragments),
    ("VFRAG1 variable conditions on a field, inline fragment, and spread produce presence",
      checkVariableConditions),
    ("COMB1 two conditional directives on one response key combine into one presence",
      checkCombinedPresence)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all directive-condition checks passed"
  else
    IO.println s!"{failures} directive-condition check(s) failed"
    IO.Process.exit 1
