import GraphQL.Language

/-!
# Custom directive preservation code generation checks

Actor: a package consumer invoking the built codegen executable, and a package consumer of the
generated `GeneratedTracedQuery` and `GeneratedTaggedSelection` modules.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root over a schema derived from the tracked
`fixtures/codegen/schema.graphql` by inserting custom directive definitions and a scratch
operation written into a temporary directory, writing a companion `GeneratedVocabulary`
vocabulary module (generated with `fixtures/codegen/scalar-mapping.json` and compiled before the
operation module) and a generated module to fresh temporary output paths; the emitted module's
`gqlDocument` constant parsed with `GraphQL.Language.parseLocated`; and the generated module
compiled with `lean -o` and exercised by an embedded assertion program importing and opening
`GeneratedVocabulary` and run through `lean --run`.

Every case prints one result and the run exits nonzero when a case does not hold. Build the
executable before running the check. The check writes only into temporary directories and reaches
no network, clock, or external service.
-/

open GraphQL.Language

private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def scalarMappingFixture : String := "fixtures/codegen/scalar-mapping.json"
private def vocabularyModule : String := "GeneratedVocabulary"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

private def skipDeclarationLine : String :=
  "directive @skip(if: Boolean!) on FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT"

private def traceDeclaration : String :=
  "directive @trace(label: String) on QUERY | FRAGMENT_DEFINITION"

private def tagDeclaration : String :=
  "directive @tag(note: String) on FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT"

private def tracedQueryOperationText : String :=
  String.intercalate "\n" [
    "query TracedQuery @trace(label: \"operation\") {",
    "  user(id: \"u1\") {",
    "    ...TracedFields",
    "  }",
    "}",
    "",
    "fragment TracedFields on User @trace(label: \"fragment\") {",
    "  id",
    "  name",
    "}"
  ]

private def taggedSelectionOperationText : String :=
  String.intercalate "\n" [
    "query TaggedSelection {",
    "  user(id: \"u1\") {",
    "    id @tag(note: \"field\")",
    "    ... on User @tag(note: \"inline\") {",
    "      name",
    "    }",
    "    ...TaggedFields @tag(note: \"spread\")",
    "  }",
    "}",
    "",
    "fragment TaggedFields on User {",
    "  nickname",
    "}"
  ]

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

/-- Insert `inserted` immediately after the tracked `@skip` declaration line, refusing a
derivation that changed nothing or did not produce the inserted declaration. -/
private def insertAfterSkipLine (source inserted what : String) : Except String String := do
  let lines := source.splitOn "\n"
  let skippedLines := lines.filter fun line =>
    line.trimAscii.toString == skipDeclarationLine
  if skippedLines.isEmpty then
    throw s!"deriving the {what} schema changed nothing; the tracked schema does not contain the line {repr skipDeclarationLine}"
  let derived := String.intercalate "\n" (lines.flatMap fun line =>
    if line.trimAscii.toString == skipDeclarationLine then [line, inserted] else [line])
  if derived == source then
    throw s!"deriving the {what} schema changed nothing"
  if !derived.contains inserted then
    throw s!"deriving the {what} schema did not produce the inserted declaration {repr inserted}"
  pure derived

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

/-- The unique directive with the given name carrying exactly one string argument. -/
private def directiveWithStringArgument (name argument value : String) : Directive :=
  { name := name, arguments := [{ name := argument, value := .string value }] }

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

/-- Build the embedded assertion program for PRESOP1: three decode assertions. -/
private def tracedAssertionProgram : String :=
  String.intercalate "\n" (assertionPrelude "GeneratedTracedQuery" "Generated_TracedQuery" ++ [
    "",
    "private def decodeFull := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"name\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_TracedQuery json with",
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
    "  match GqlDecode_TracedQuery json with",
    "  | .ok _ => throw \"decoding a response without name succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "def main : IO Unit := report [",
    "  (\"the decoded user has id u1\", checkFullId),",
    "  (\"the decoded user has name Ada\", checkFullName),",
    "  (\"a response missing the required name fails to decode\", checkMissingNameFails)",
    "]"
  ])

/-- Build the embedded assertion program for PRESEL1: six decode assertions. -/
private def taggedAssertionProgram : String :=
  String.intercalate "\n" (assertionPrelude "GeneratedTaggedSelection" "Generated_TaggedSelection" ++ [
    "",
    "private def decodeFull := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"name\\\":\\\"Ada\\\",\\\"nickname\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_TaggedSelection json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def decodeNullNickname := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"name\\\":\\\"Ada\\\",\\\"nickname\\\":null}}}\"",
    "  match GqlDecode_TaggedSelection json with",
    "  | .error error => throw s!\"the generated decoder rejected the response with null nickname: {repr error}\"",
    "  | .ok response => pure response",
    "",
    "private def fullUser := do",
    "  let response ← decodeFull",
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
    "  expect (user.gql_id == \"u1\") s!\"the decoded id was {user.gql_id}, expected u1\"",
    "",
    "private def checkFullName : Except String Unit := do",
    "  let user ← fullUser",
    "  expect (user.gql_name == \"Ada\") s!\"the decoded name was {user.gql_name}, expected Ada\"",
    "",
    "private def checkFullNickname : Except String Unit := do",
    "  let user ← fullUser",
    "  expect (user.gql_nickname == some \"Ada\") s!\"the decoded nickname was {repr user.gql_nickname}, expected some Ada\"",
    "",
    "private def checkMissingNicknameFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"name\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_TaggedSelection json with",
    "  | .ok _ => throw \"decoding a response without nickname succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "private def checkNullNickname : Except String Unit := do",
    "  let user ← nullNicknameUser",
    "  expect (user.gql_nickname == none) s!\"the decoded nickname was {repr user.gql_nickname}, expected none\"",
    "",
    "private def checkMissingNameFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"user\\\":{\\\"id\\\":\\\"u1\\\",\\\"nickname\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_TaggedSelection json with",
    "  | .ok _ => throw \"decoding a response without name succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "def main : IO Unit := report [",
    "  (\"the decoded user has id u1\", checkFullId),",
    "  (\"the decoded user has name Ada\", checkFullName),",
    "  (\"the decoded user has nickname some Ada\", checkFullNickname),",
    "  (\"a response without nickname fails to decode\", checkMissingNicknameFails),",
    "  (\"a response with null nickname decodes nickname to none\", checkNullNickname),",
    "  (\"a response missing the required name fails to decode\", checkMissingNameFails)",
    "]"
  ])

/-- The namespace line assertion shared by both modules. -/
private def namespaceDeclared (moduleText namespaceLine : String) : Except String Unit := do
  let lines := moduleText.splitOn "\n"
  expect (lines.contains namespaceLine)
    s!"the emitted module does not declare the exact line {namespaceLine}"

/-- Run the codegen CLI over the derived schema and operation, verify the emitted module's
namespace and AST, compile it, and run the given assertion program in the temporary directory. -/
private def runCase (schemaText operationText operationName outputFileName : String)
    (assertions : String → Except String Unit)
    (assertionProgram : String) (expectedOkLines : Nat) : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "operation.graphql"
    let output := directory / outputFileName
    IO.FS.writeFile schema schemaText
    IO.FS.writeFile operation operationText
    let vocabularyOutput := directory / "GeneratedVocabulary.lean"
    let vocabularyRun ← runVocabulary schema.toString vocabularyOutput.toString vocabularyModule
      scalarMappingFixture
    if vocabularyRun.exitCode != 0 then
      return .error s!"the vocabulary generation exited {vocabularyRun.exitCode}, expected 0: {vocabularyRun.stderr}"
    let wroteVocabulary ← vocabularyOutput.pathExists
    if !wroteVocabulary then
      return .error s!"the vocabulary CLI exited 0 but wrote no {vocabularyOutput}"
    let run ← runCodegen schema.toString operation.toString operationName output.toString vocabularyModule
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

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedTracedQuery` module.
Boundary: the codegen CLI over a schema with `directive @trace(label: String) on QUERY |
FRAGMENT_DEFINITION` inserted after `@skip` and the scratch TracedQuery operation, writing
`GeneratedTracedQuery.lean`, and that module compiled and exercised by its assertion program.
Outcome: PRESOP1 — the operation's and fragment definition's `@trace` directives are preserved,
the user selection holds the TracedFields spread, and the decoder keeps the ordinary required
response shape. -/
private def checkTracedQuery : IO (Except String Unit) := do
  match insertAfterSkipLine (← IO.FS.readFile schemaFixture) traceDeclaration "preservation (trace)" with
  | .error message => pure (.error message)
  | .ok schemaText =>
    runCase schemaText tracedQueryOperationText "TracedQuery" "GeneratedTracedQuery.lean"
      (fun moduleText => do
        let _ ← namespaceDeclared moduleText "namespace Generated_TracedQuery"
        let emittedDocument ← extractGqlDocument moduleText
        let document ← parseEmittedDocument emittedDocument
        let operation ← singleOperation document "TracedQuery"
        let _ ← expect (operation.variableDefinitions.isEmpty)
          s!"the operation declared variable definitions {repr operation.variableDefinitions}, expected none"
        let operationDirective := directiveWithStringArgument "trace" "label" "operation"
        let _ ← expect (operation.directives == [operationDirective])
          s!"the operation directives were {repr operation.directives}, expected exactly [{repr operationDirective}]"
        let userSelections ← uniqueFieldSelection operation.selectionSet "user"
        let spreads := spreadSelections userSelections
        let _ ← expect (userSelections.length == 1)
          s!"the user selection had {userSelections.length} selections {repr userSelections}, expected exactly one TracedFields spread"
        let _ ← match spreads with
          | [spread] => do
            let _ ← expect (spread.name == "TracedFields")
              s!"the spread name was {repr spread.name}, expected TracedFields"
            let _ ← expect (spread.arguments.isEmpty)
              s!"the spread carried arguments {repr spread.arguments}, expected none"
            expect (spread.directives.isEmpty)
              s!"the spread carried directives {repr spread.directives}, expected none"
          | _ => throw s!"found {spreads.length} fragment spreads, expected exactly one"
        let definitions := fragmentDefinitions document
        match definitions with
        | [definition] => do
          let _ ← expect (definition.name == "TracedFields")
            s!"the fragment definition name was {repr definition.name}, expected TracedFields"
          let fragmentDirective := directiveWithStringArgument "trace" "label" "fragment"
          let _ ← expect (definition.directives == [fragmentDirective])
            s!"the TracedFields directives were {repr definition.directives}, expected exactly [{repr fragmentDirective}]"
          let fields ← directFieldSelections definition.selectionSet
          expect (fields == [("id", []), ("name", [])])
            s!"the TracedFields direct fields were {repr fields}, expected id then name with no directives"
        | _ => throw s!"the document declared {definitions.length} fragment definitions, expected exactly one")
      tracedAssertionProgram 3

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedTaggedSelection` module.
Boundary: the codegen CLI over a schema with `directive @tag(note: String) on FIELD |
FRAGMENT_SPREAD | INLINE_FRAGMENT` inserted after `@skip` and the scratch TaggedSelection
operation, writing `GeneratedTaggedSelection.lean`, and that module compiled and exercised by its
assertion program.
Outcome: PRESEL1 — the field, inline-fragment, and spread `@tag` directives are preserved at their
own AST locations, the fragment definition carries no directives, and the decoder keeps the
ordinary selected-field response shape. -/
private def checkTaggedSelection : IO (Except String Unit) := do
  match insertAfterSkipLine (← IO.FS.readFile schemaFixture) tagDeclaration "preservation (tag)" with
  | .error message => pure (.error message)
  | .ok schemaText =>
    runCase schemaText taggedSelectionOperationText "TaggedSelection" "GeneratedTaggedSelection.lean"
      (fun moduleText => do
        let _ ← namespaceDeclared moduleText "namespace Generated_TaggedSelection"
        let emittedDocument ← extractGqlDocument moduleText
        let document ← parseEmittedDocument emittedDocument
        let operation ← singleOperation document "TaggedSelection"
        let _ ← expect (operation.variableDefinitions.isEmpty)
          s!"the operation declared variable definitions {repr operation.variableDefinitions}, expected none"
        let _ ← expect (operation.directives.isEmpty)
          s!"the operation directives were {repr operation.directives}, expected none"
        let userSelections ← uniqueFieldSelection operation.selectionSet "user"
        let fields := directFieldPairs userSelections
        let fieldDirective := directiveWithStringArgument "tag" "note" "field"
        let _ ← expect (fields == [("id", [fieldDirective])])
          s!"the user selection's direct fields were {repr fields}, expected exactly id with tag note field"
        let inlineFragments := inlineFragmentTriples userSelections
        let inlineDirective := directiveWithStringArgument "tag" "note" "inline"
        let _ ← match inlineFragments with
          | [(typeCondition, directives, nested)] => do
            let _ ← expect (typeCondition == some "User")
              s!"the inline fragment type condition was {repr typeCondition}, expected some User"
            let _ ← expect (directives == [inlineDirective])
              s!"the inline fragment directives were {repr directives}, expected exactly [{repr inlineDirective}]"
            let nestedFields ← directFieldSelections nested
            expect (nestedFields == [("name", [])])
              s!"the inline fragment's direct fields were {repr nestedFields}, expected name with no directives"
          | _ => throw s!"found {inlineFragments.length} inline fragments, expected exactly one"
        let spreads := spreadSelections userSelections
        let spreadDirective := directiveWithStringArgument "tag" "note" "spread"
        let _ ← match spreads with
          | [spread] => do
            let _ ← expect (spread.name == "TaggedFields")
              s!"the spread name was {repr spread.name}, expected TaggedFields"
            let _ ← expect (spread.arguments.isEmpty)
              s!"the spread carried arguments {repr spread.arguments}, expected none"
            expect (spread.directives == [spreadDirective])
              s!"the spread directives were {repr spread.directives}, expected exactly [{repr spreadDirective}]"
          | _ => throw s!"found {spreads.length} fragment spreads, expected exactly one"
        let definitions := fragmentDefinitions document
        match definitions with
        | [definition] => do
          let _ ← expect (definition.name == "TaggedFields")
            s!"the fragment definition name was {repr definition.name}, expected TaggedFields"
          let _ ← expect (definition.directives.isEmpty)
            s!"the TaggedFields directives were {repr definition.directives}, expected none"
          let fields ← directFieldSelections definition.selectionSet
          expect (fields == [("nickname", [])])
            s!"the TaggedFields direct fields were {repr fields}, expected nickname with no directives"
        | _ => throw s!"the document declared {definitions.length} fragment definitions, expected exactly one")
      taggedAssertionProgram 6

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("PRESOP1 operation and fragment-definition custom directives are preserved in the emitted document",
      checkTracedQuery),
    ("PRESEL1 field, spread, and inline-fragment custom directives are preserved with an ordinary response shape",
      checkTaggedSelection)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all directive-preservation checks passed"
  else
    IO.println s!"{failures} directive-preservation check(s) failed"
    IO.Process.exit 1
