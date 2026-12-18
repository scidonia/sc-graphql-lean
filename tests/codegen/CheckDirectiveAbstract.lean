import GraphQL.Language

/-!
# Abstract selection directive emission code generation checks

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractDirectives` module.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root over an embedded interface schema and operation
written into a temporary directory, writing a companion `GeneratedVocabulary` vocabulary module
(compiled before the operation module) and a generated module to fresh temporary output paths;
the emitted module's `gqlDocument` constant parsed with `GraphQL.Language.parseLocated`; and the
generated module compiled with `lean -o` and exercised by an embedded assertion program importing
and opening `GeneratedVocabulary` and run through `lean --run`.

Every case prints one result and the run exits nonzero when a case does not hold. Build the
executable before running the check. The check writes only into temporary directories and reaches
no network, clock, or external service.
-/

open GraphQL.Language

private def vocabularyModule : String := "GeneratedVocabulary"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

private def abstractDirectivesSchemaText : String :=
  String.intercalate "\n" [
    "interface Node {",
    "  id: ID!",
    "  label: String",
    "}",
    "",
    "type AdminUser implements Node {",
    "  id: ID!",
    "  label: String",
    "  adminLevel: Int!",
    "}",
    "",
    "type GuestUser implements Node {",
    "  id: ID!",
    "  label: String",
    "  guestSince: String",
    "}",
    "",
    "type Query {",
    "  node(id: ID!): Node",
    "}"
  ]

private def abstractDirectivesOperationText : String :=
  String.intercalate "\n" [
    "query AbstractDirectives($showLabel: Boolean!, $showId: Boolean!, $showAdmin: Boolean!, $showGuest: Boolean!) {",
    "  node(id: \"n1\") {",
    "    ... on Node @include(if: $showLabel) {",
    "      label",
    "    }",
    "    ...NodeFields @include(if: $showId)",
    "    ...AdminCard @include(if: $showAdmin)",
    "    ... on GuestUser @include(if: $showGuest) {",
    "      guestSince",
    "    }",
    "  }",
    "}",
    "",
    "fragment NodeFields on Node {",
    "  id",
    "}",
    "",
    "fragment AdminCard on AdminUser {",
    "  adminLevel",
    "}"
  ]

private def nestedAbstractDirectivesOperationText : String :=
  String.intercalate "\n" [
    "query AbstractNestedDirectives($nested: Boolean!, $spread: Boolean!) {",
    "  node(id: \"n1\") {",
    "    ... on AdminUser {",
    "      ... on AdminUser @include(if: $nested) {",
    "        adminLevel",
    "      }",
    "      ...NestedLabel @include(if: $spread)",
    "    }",
    "  }",
    "}",
    "",
    "fragment NestedLabel on AdminUser {",
    "  label",
    "}"
  ]

private def abstractRepeatedFieldsSchemaText : String :=
  String.intercalate "\n" [
    "directive @trace(label: String!) on FIELD",
    "",
    "interface Node {",
    "  id: ID!",
    "  label: String",
    "}",
    "",
    "type AdminUser implements Node {",
    "  id: ID!",
    "  label: String",
    "  adminLevel: Int!",
    "}",
    "",
    "type GuestUser implements Node {",
    "  id: ID!",
    "  label: String",
    "  guestSince: String",
    "}",
    "",
    "type Query {",
    "  node(id: ID!): Node",
    "}"
  ]

private def abstractRepeatedFieldsOperationText : String :=
  String.intercalate "\n" [
    "query AbstractRepeatedFields($showLabel: Boolean!) {",
    "  node(id: \"n1\") {",
    "    label @include(if: $showLabel)",
    "    label",
    "    id @trace(label: \"a\")",
    "    id @trace(label: \"b\")",
    "  }",
    "}"
  ]

private def abstractCoveringNestingSchemaText : String :=
  String.intercalate "\n" [
    "directive @trace(label: String!) on FIELD | INLINE_FRAGMENT",
    "",
    "interface Node {",
    "  id: ID!",
    "  label: String",
    "}",
    "",
    "type AdminUser implements Node {",
    "  id: ID!",
    "  label: String",
    "  adminLevel: Int!",
    "}",
    "",
    "type GuestUser implements Node {",
    "  id: ID!",
    "  label: String",
    "  guestSince: String",
    "}",
    "",
    "type Query {",
    "  node(id: ID!): Node",
    "}"
  ]

private def abstractCoveringNestingOperationText : String :=
  String.intercalate "\n" [
    "query AbstractCoveringNesting($wrapAdmin: Boolean!, $wrapSpread: Boolean!) {",
    "  node(id: \"n1\") {",
    "    ... on Node @include(if: $wrapAdmin) {",
    "      ... on AdminUser {",
    "        adminLevel",
    "      }",
    "    }",
    "    ...NodeAdminSpread @include(if: $wrapSpread)",
    "    ... on Node @trace(label: \"wrap\") {",
    "      ... on GuestUser {",
    "        guestSince",
    "      }",
    "    }",
    "  }",
    "}",
    "",
    "fragment NodeAdminSpread on Node {",
    "  ... on AdminUser {",
    "    aliasLevel: adminLevel",
    "  }",
    "}"
  ]

private def abstractPartialSuppressionOperationText : String :=
  String.intercalate "\n" [
    "query AbstractPartialSuppression($wrapAdmin: Boolean!) {",
    "  node(id: \"n1\") {",
    "    ... on Node @include(if: $wrapAdmin) {",
    "      ... on AdminUser {",
    "        adminLevel",
    "      }",
    "    }",
    "    ... on AdminUser {",
    "      label @include(if: false)",
    "    }",
    "  }",
    "}"
  ]

private def abstractPartialSuppressionIncludedOperationText : String :=
  String.intercalate "\n" [
    "query AbstractPartialSuppressionIncluded($wrapAdmin: Boolean!) {",
    "  node(id: \"n1\") {",
    "    ... on Node @include(if: $wrapAdmin) {",
    "      ... on AdminUser {",
    "        suppressedLevel: adminLevel",
    "      }",
    "    }",
    "    ... on AdminUser {",
    "      adminLevel @include(if: true)",
    "    }",
    "  }",
    "}"
  ]

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Run every independent check, reporting all failures rather than stopping at the first. -/
private def collect (checks : List (Except String Unit)) : Except String Unit :=
  let errors := checks.filterMap fun check =>
    match check with
    | .ok () => none
    | .error message => some message
  match errors with
  | [] => .ok ()
  | _ => .error (String.intercalate "; " errors)

/-- Run the built executable with the repository root as its working directory. -/
private def runCodegen (schema operation operationName output vocabularyModule : String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["operation", schema, operation, operationName, output, vocabularyModule]
    cwd := some "."
  }

/-- Run the built executable's vocabulary subcommand. -/
private def runVocabulary (schema output : String) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["vocabulary", schema, output, vocabularyModule]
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

/-- Direct field selections of a selection set as `(name, directives)` pairs, ignoring inline
fragments and spreads. -/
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

/-- The unique inline fragment on `typeCondition` with its directives and nested selections. -/
private def inlineFragmentFor (selections : List Selection) (typeCondition : String) :
    Except String (List Directive × List Selection) := do
  let found := (inlineFragmentTriples selections).filter fun entry =>
    entry.1 == some typeCondition
  match found with
  | [(_, directives, nested)] => pure (directives, nested)
  | _ => throw s!"expected exactly one inline fragment on {typeCondition}, found {found.length}"

/-- The fragment spreads of a selection set. -/
private def spreadSelections (selections : List Selection) : List FragmentSpread :=
  selections.filterMap fun selection =>
    match selection with
    | .fragmentSpread spread => some spread
    | _ => none

/-- The unique fragment spread named `name`. -/
private def spreadNamed (selections : List Selection) (name : String) :
    Except String FragmentSpread := do
  let found := (spreadSelections selections).filter fun spread => spread.name == name
  match found with
  | [spread] => pure spread
  | _ => throw s!"expected exactly one fragment spread named {name}, found {found.length}"

/-- The inline fragment at `index` in selection order, with its type condition, directives, and
nested selections. -/
private def inlineFragmentAt (selections : List Selection) (index : Nat) :
    Except String (Option String × List Directive × List Selection) := do
  match ((inlineFragmentTriples selections).drop index).head? with
  | some entry => pure entry
  | none =>
    throw s!"expected an inline fragment at index {index}, found {(inlineFragmentTriples selections).length} inline fragments"

/-- Assert the wrapper at `index` is a `Node` inline fragment with `expectedDirectives` and no
direct fields or spreads, holding exactly one nested `AdminUser` inline fragment with no
directives whose sole field has the given alias and field name with no directives and no
selection set. -/
private def expectAliasedNodeWrapper (selections : List Selection) (index : Nat)
    (expectedDirectives : List Directive) (expectedAlias expectedName : String) :
    Except String Unit := do
  let (typeCondition, directives, nested) ← inlineFragmentAt selections index
  let _ ← expect (typeCondition == some "Node")
    s!"the node inline fragment at index {index} had type condition {repr typeCondition}, expected some Node"
  let _ ← expect (directives == expectedDirectives)
    s!"the node inline fragment at index {index} carried directives {repr directives}, expected {repr expectedDirectives}"
  let directFields := directFieldPairs nested
  let _ ← expect directFields.isEmpty
    s!"the Node wrapper at index {index} had direct fields {repr directFields}, expected none"
  let nestedSpreads := spreadSelections nested
  let _ ← expect nestedSpreads.isEmpty
    s!"the Node wrapper at index {index} contained {nestedSpreads.length} fragment spreads, expected none"
  let innerInlineFragments := inlineFragmentTriples nested
  let _ ← expect (innerInlineFragments.length == 1)
    s!"the Node wrapper at index {index} contained {innerInlineFragments.length} inline fragments, expected exactly one"
  let (innerTypeCondition, innerDirectives, innerNested) ← inlineFragmentAt nested 0
  let _ ← expect (innerTypeCondition == some "AdminUser")
    s!"the nested inline fragment in Node wrapper {index} had type condition {repr innerTypeCondition}, expected some AdminUser"
  let _ ← expect innerDirectives.isEmpty
    s!"the nested AdminUser inline fragment in Node wrapper {index} carried directives {repr innerDirectives}, expected none"
  match innerNested with
  | [selection] =>
    match selection with
    | .field alias name _ directives children => do
      let _ ← expect (alias == some expectedAlias)
        s!"the nested AdminUser field alias in Node wrapper {index} was {repr alias}, expected some {expectedAlias}"
      let _ ← expect (name == expectedName)
        s!"the nested AdminUser field name in Node wrapper {index} was {repr name}, expected {expectedName}"
      let _ ← expect directives.isEmpty
        s!"the nested AdminUser field in Node wrapper {index} carried directives {repr directives}, expected none"
      expect children.isNone
        s!"the nested AdminUser field in Node wrapper {index} carried a selection set, expected none"
    | other =>
      throw s!"the nested AdminUser selection in Node wrapper {index} contained {repr other}, expected one field"
  | other =>
    throw s!"the nested AdminUser selection in Node wrapper {index} contained {other.length} selections, expected exactly one field"

/-- The unique directive with the given name carrying exactly one `if` argument bound to the
named variable. -/
private def directiveWithVariable (name variableName : String) : Directive :=
  { name := name, arguments := [{ name := "if", value := .variable variableName }] }

/-- The unique directive with the given name carrying exactly one string argument. -/
private def directiveWithStringArgument (name argument value : String) : Directive :=
  { name := name, arguments := [{ name := argument, value := .string value }] }

/-- Whether a selection tree contains any inline fragment or fragment spread. -/
private partial def selectionHasInlineOrSpread : Selection → Bool
  | .field _ _ _ _ children => (children.getD []).any selectionHasInlineOrSpread
  | .fragmentSpread _ => true
  | .inlineFragment .. => true

/-- Whether a selection tree contains any fragment spread. -/
private partial def selectionHasSpread : Selection → Bool
  | .field _ _ _ _ children => (children.getD []).any selectionHasSpread
  | .fragmentSpread _ => true
  | .inlineFragment _ _ nested => nested.any selectionHasSpread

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

/-- Generate the companion shared vocabulary module for a case schema and compile it before the
operation module. -/
private def generateAndCompileVocabulary (directory schema : System.FilePath) :
    IO (Except String Unit) := do
  let source := directory / "GeneratedVocabulary.lean"
  let run ← runVocabulary schema.toString source.toString
  if run.exitCode != 0 then
    return .error s!"the vocabulary generation exited {run.exitCode}, expected 0: {run.stderr}"
  let wroteSource ← source.pathExists
  if !wroteSource then
    return .error s!"the vocabulary CLI exited 0 but wrote no {source}"
  let olean := directory / "GeneratedVocabulary.olean"
  let compileRun ← compileModule directory source olean
  if compileRun.exitCode != 0 then
    return .error s!"the vocabulary module did not compile (exit {compileRun.exitCode}): {compileRun.stderr}"
  let oleanExists ← olean.pathExists
  if !oleanExists then
    return .error s!"the vocabulary module compiled with exit 0 but produced no {olean}"
  pure (.ok ())

/-! ## Embedded assertion program -/

private def assertionPreludeFor (moduleName namespaceName : String) : List String :=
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

private def assertionPrelude : List String :=
  assertionPreludeFor "GeneratedAbstractDirectives" "Generated_AbstractDirectives"

/-- Common lines of an embedded assertion program whose generated module has no `GqlPresence`
type: module import, namespaces, and helpers without the presence helpers. -/
private def plainAssertionPreludeFor (moduleName namespaceName : String) : List String :=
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

private def assertionProgram : String :=
  String.intercalate "\n" (assertionPrelude ++ [
    "",
    "private def decodedRoot (text : String) := do",
    "  let json ← parseJson text",
    "  match GqlDecode_AbstractDirectives json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def decodedNode (text : String) := do",
    "  let root ← decodedRoot text",
    "  expectSome root.gql_node \"node decoded to null, expected an object\"",
    "",
    "private def adminFullNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"label\\\":\\\"N\\\",\\\"id\\\":\\\"n1\\\",\\\"adminLevel\\\":7}}}\"",
    "private def adminEmptyNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\"}}}\"",
    "private def guestEmptyNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"GuestUser\\\"}}}\"",
    "private def guestNullNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"GuestUser\\\",\\\"guestSince\\\":null}}}\"",
    "",
    "private def checkAdminFullTypename : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» common _ =>",
    "    expect (common.gql___typename == \"AdminUser\") s!\"the AdminUser common typename was {common.gql___typename}, expected AdminUser\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminFullLabel : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» common _ => expectPresent common.gql_label (some \"N\") \"gql_label\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminFullId : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» common _ => expectPresent common.gql_id \"n1\" \"gql_id\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminFullAdminLevel : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectPresent specific.gql_adminLevel 7 \"gql_adminLevel\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminEmptyLabel : Except String Unit := do",
    "  let node ← adminEmptyNode",
    "  match node with",
    "  | .«AdminUser» common _ => expectOmitted common.gql_label \"gql_label\"",
    "  | other => throw s!\"the typename-only AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminEmptyId : Except String Unit := do",
    "  let node ← adminEmptyNode",
    "  match node with",
    "  | .«AdminUser» common _ => expectOmitted common.gql_id \"gql_id\"",
    "  | other => throw s!\"the typename-only AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminEmptyAdminLevel : Except String Unit := do",
    "  let node ← adminEmptyNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectOmitted specific.gql_adminLevel \"gql_adminLevel\"",
    "  | other => throw s!\"the typename-only AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkGuestEmptyLabel : Except String Unit := do",
    "  let node ← guestEmptyNode",
    "  match node with",
    "  | .«GuestUser» common _ => expectOmitted common.gql_label \"gql_label\"",
    "  | other => throw s!\"the typename-only GuestUser envelope decoded to {repr other}, expected the GuestUser variant\"",
    "",
    "private def checkGuestEmptyId : Except String Unit := do",
    "  let node ← guestEmptyNode",
    "  match node with",
    "  | .«GuestUser» common _ => expectOmitted common.gql_id \"gql_id\"",
    "  | other => throw s!\"the typename-only GuestUser envelope decoded to {repr other}, expected the GuestUser variant\"",
    "",
    "private def checkGuestEmptyGuestSince : Except String Unit := do",
    "  let node ← guestEmptyNode",
    "  match node with",
    "  | .«GuestUser» _ specific => expectOmitted specific.gql_guestSince \"gql_guestSince\"",
    "  | other => throw s!\"the typename-only GuestUser envelope decoded to {repr other}, expected the GuestUser variant\"",
    "",
    "private def checkGuestNullLabel : Except String Unit := do",
    "  let node ← guestNullNode",
    "  match node with",
    "  | .«GuestUser» common _ => expectOmitted common.gql_label \"gql_label\"",
    "  | other => throw s!\"the null guestSince GuestUser envelope decoded to {repr other}, expected the GuestUser variant\"",
    "",
    "private def checkGuestNullId : Except String Unit := do",
    "  let node ← guestNullNode",
    "  match node with",
    "  | .«GuestUser» common _ => expectOmitted common.gql_id \"gql_id\"",
    "  | other => throw s!\"the null guestSince GuestUser envelope decoded to {repr other}, expected the GuestUser variant\"",
    "",
    "private def checkGuestNullGuestSince : Except String Unit := do",
    "  let node ← guestNullNode",
    "  match node with",
    "  | .«GuestUser» _ specific => expectPresent specific.gql_guestSince (none : Option String) \"gql_guestSince\"",
    "  | other => throw s!\"the null guestSince GuestUser envelope decoded to {repr other}, expected the GuestUser variant\"",
    "",
    "def main : IO Unit := report [",
    "  (\"the full AdminUser envelope decodes common typename AdminUser\", checkAdminFullTypename),",
    "  (\"the full AdminUser envelope decodes gql_label to present some N\", checkAdminFullLabel),",
    "  (\"the full AdminUser envelope decodes gql_id to present n1\", checkAdminFullId),",
    "  (\"the full AdminUser envelope decodes gql_adminLevel to present 7\", checkAdminFullAdminLevel),",
    "  (\"the typename-only AdminUser envelope decodes gql_label to omitted\", checkAdminEmptyLabel),",
    "  (\"the typename-only AdminUser envelope decodes gql_id to omitted\", checkAdminEmptyId),",
    "  (\"the typename-only AdminUser envelope decodes gql_adminLevel to omitted\", checkAdminEmptyAdminLevel),",
    "  (\"the typename-only GuestUser envelope decodes gql_label to omitted\", checkGuestEmptyLabel),",
    "  (\"the typename-only GuestUser envelope decodes gql_id to omitted\", checkGuestEmptyId),",
    "  (\"the typename-only GuestUser envelope decodes gql_guestSince to omitted\", checkGuestEmptyGuestSince),",
    "  (\"the null guestSince GuestUser envelope decodes gql_label to omitted\", checkGuestNullLabel),",
    "  (\"the null guestSince GuestUser envelope decodes gql_id to omitted\", checkGuestNullId),",
    "  (\"the null guestSince GuestUser envelope decodes gql_guestSince to present none\", checkGuestNullGuestSince)",
    "]"
  ])

private def repeatedFieldsAssertionProgram : String :=
  String.intercalate "\n"
    (plainAssertionPreludeFor "GeneratedAbstractRepeatedFields" "Generated_AbstractRepeatedFields" ++ [
    "",
    "private def decodedRoot (text : String) := do",
    "  let json ← parseJson text",
    "  match GqlDecode_AbstractRepeatedFields json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def decodedNode (text : String) := do",
    "  let root ← decodedRoot text",
    "  expectSome root.gql_node \"node decoded to null, expected an object\"",
    "",
    "private def fullNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"id\\\":\\\"n1\\\",\\\"label\\\":\\\"Ada\\\"}}}\"",
    "private def nullLabelNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"id\\\":\\\"n1\\\",\\\"label\\\":null}}}\"",
    "",
    "private def checkFullTypename : Except String Unit := do",
    "  let node ← fullNode",
    "  match node with",
    "  | .other common =>",
    "    expect (common.gql___typename == \"AdminUser\") s!\"the common typename was {common.gql___typename}, expected AdminUser\"",
    "",
    "private def checkFullId : Except String Unit := do",
    "  let node ← fullNode",
    "  match node with",
    "  | .other common =>",
    "    expect (common.gql_id == \"n1\") s!\"the decoded id was {common.gql_id}, expected n1\"",
    "",
    "private def checkFullLabel : Except String Unit := do",
    "  let node ← fullNode",
    "  match node with",
    "  | .other common =>",
    "    expect (common.gql_label == some \"Ada\") s!\"the decoded label was {repr common.gql_label}, expected some Ada\"",
    "",
    "private def checkNullLabelLabel : Except String Unit := do",
    "  let node ← nullLabelNode",
    "  match node with",
    "  | .other common =>",
    "    expect (common.gql_label == none) s!\"the decoded label was {repr common.gql_label}, expected none\"",
    "",
    "private def checkNullLabelId : Except String Unit := do",
    "  let node ← nullLabelNode",
    "  match node with",
    "  | .other common =>",
    "    expect (common.gql_id == \"n1\") s!\"the decoded id was {common.gql_id}, expected n1\"",
    "",
    "private def checkMissingIdFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"label\\\":\\\"Ada\\\"}}}\"",
    "  match GqlDecode_AbstractRepeatedFields json with",
    "  | .ok _ => throw \"decoding a response without id succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "private def checkMissingLabelFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"id\\\":\\\"n1\\\"}}}\"",
    "  match GqlDecode_AbstractRepeatedFields json with",
    "  | .ok _ => throw \"decoding a response without label succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "def main : IO Unit := report [",
    "  (\"the full envelope decodes common typename AdminUser\", checkFullTypename),",
    "  (\"the full envelope decodes gql_id n1\", checkFullId),",
    "  (\"the full envelope decodes gql_label some Ada\", checkFullLabel),",
    "  (\"the null label envelope decodes gql_label none\", checkNullLabelLabel),",
    "  (\"the null label envelope decodes gql_id n1\", checkNullLabelId),",
    "  (\"a response missing the required id fails to decode\", checkMissingIdFails),",
    "  (\"a response missing the ordinary nullable label fails to decode\", checkMissingLabelFails)",
    "]"
  ])

private def coveringNestingAssertionProgram : String :=
  String.intercalate "\n"
    (assertionPreludeFor "GeneratedAbstractCoveringNesting" "Generated_AbstractCoveringNesting" ++ [
    "",
    "private def decodedRoot (text : String) := do",
    "  let json ← parseJson text",
    "  match GqlDecode_AbstractCoveringNesting json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def decodedNode (text : String) := do",
    "  let root ← decodedRoot text",
    "  expectSome root.gql_node \"node decoded to null, expected an object\"",
    "",
    "private def adminFullNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"adminLevel\\\":7,\\\"aliasLevel\\\":9}}}\"",
    "private def adminEmptyNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\"}}}\"",
    "private def guestPresentNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"GuestUser\\\",\\\"guestSince\\\":\\\"2024\\\"}}}\"",
    "private def guestNullNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"GuestUser\\\",\\\"guestSince\\\":null}}}\"",
    "",
    "private def checkAdminFullTypename : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» common _ =>",
    "    expect (common.gql___typename == \"AdminUser\") s!\"the AdminUser common typename was {common.gql___typename}, expected AdminUser\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminFullAdminLevel : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectPresent specific.gql_adminLevel 7 \"gql_adminLevel\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminFullAliasLevel : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectPresent specific.gql_aliasLevel 9 \"gql_aliasLevel\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminEmptyAdminLevel : Except String Unit := do",
    "  let node ← adminEmptyNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectOmitted specific.gql_adminLevel \"gql_adminLevel\"",
    "  | other => throw s!\"the typename-only AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminEmptyAliasLevel : Except String Unit := do",
    "  let node ← adminEmptyNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectOmitted specific.gql_aliasLevel \"gql_aliasLevel\"",
    "  | other => throw s!\"the typename-only AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkGuestPresentGuestSince : Except String Unit := do",
    "  let node ← guestPresentNode",
    "  match node with",
    "  | .«GuestUser» _ specific =>",
    "    expect (specific.gql_guestSince == some \"2024\") s!\"the decoded guestSince was {repr specific.gql_guestSince}, expected some 2024\"",
    "  | other => throw s!\"the present GuestUser envelope decoded to {repr other}, expected the GuestUser variant\"",
    "",
    "private def checkGuestNullGuestSince : Except String Unit := do",
    "  let node ← guestNullNode",
    "  match node with",
    "  | .«GuestUser» _ specific =>",
    "    expect (specific.gql_guestSince == none) s!\"the decoded guestSince was {repr specific.gql_guestSince}, expected none\"",
    "  | other => throw s!\"the null guestSince GuestUser envelope decoded to {repr other}, expected the GuestUser variant\"",
    "",
    "private def checkGuestMissingSinceFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"GuestUser\\\"}}}\"",
    "  match GqlDecode_AbstractCoveringNesting json with",
    "  | .ok _ => throw \"decoding a GuestUser response without guestSince succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "def main : IO Unit := report [",
    "  (\"the full AdminUser envelope decodes common typename AdminUser\", checkAdminFullTypename),",
    "  (\"the full AdminUser envelope decodes gql_adminLevel to present 7\", checkAdminFullAdminLevel),",
    "  (\"the full AdminUser envelope decodes gql_aliasLevel to present 9\", checkAdminFullAliasLevel),",
    "  (\"the typename-only AdminUser envelope decodes gql_adminLevel to omitted\", checkAdminEmptyAdminLevel),",
    "  (\"the typename-only AdminUser envelope decodes gql_aliasLevel to omitted\", checkAdminEmptyAliasLevel),",
    "  (\"the present GuestUser envelope decodes gql_guestSince to some 2024\", checkGuestPresentGuestSince),",
    "  (\"the null GuestUser envelope decodes gql_guestSince to none\", checkGuestNullGuestSince),",
    "  (\"a GuestUser response without the ordinary nullable guestSince fails to decode\", checkGuestMissingSinceFails)",
    "]"
  ])

private def partialSuppressionAssertionProgram : String :=
  String.intercalate "\n"
    (assertionPreludeFor "GeneratedAbstractPartialSuppression" "Generated_AbstractPartialSuppression" ++ [
    "",
    "private def decodedRoot (text : String) := do",
    "  let json ← parseJson text",
    "  match GqlDecode_AbstractPartialSuppression json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def decodedNode (text : String) := do",
    "  let root ← decodedRoot text",
    "  expectSome root.gql_node \"node decoded to null, expected an object\"",
    "",
    "private def adminFullNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"adminLevel\\\":7}}}\"",
    "private def adminEmptyNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\"}}}\"",
    "",
    "private def checkAdminFullAdminLevel : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectPresent specific.gql_adminLevel 7 \"gql_adminLevel\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminEmptyAdminLevel : Except String Unit := do",
    "  let node ← adminEmptyNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectOmitted specific.gql_adminLevel \"gql_adminLevel\"",
    "  | other => throw s!\"the typename-only AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "def main : IO Unit := report [",
    "  (\"the full AdminUser envelope decodes gql_adminLevel to present 7\", checkAdminFullAdminLevel),",
    "  (\"the typename-only AdminUser envelope decodes gql_adminLevel to omitted\", checkAdminEmptyAdminLevel)",
    "]"
  ])

private def partialSuppressionIncludedAssertionProgram : String :=
  String.intercalate "\n"
    (assertionPreludeFor "GeneratedAbstractPartialSuppressionIncluded" "Generated_AbstractPartialSuppressionIncluded" ++ [
    "",
    "private def decodedRoot (text : String) := do",
    "  let json ← parseJson text",
    "  match GqlDecode_AbstractPartialSuppressionIncluded json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def decodedNode (text : String) := do",
    "  let root ← decodedRoot text",
    "  expectSome root.gql_node \"node decoded to null, expected an object\"",
    "",
    "private def fullNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"adminLevel\\\":7,\\\"suppressedLevel\\\":9}}}\"",
    "private def withoutSuppressedNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"adminLevel\\\":7}}}\"",
    "",
    "private def checkFullAdminLevel : Except String Unit := do",
    "  let node ← fullNode",
    "  match node with",
    "  | .«AdminUser» _ specific =>",
    "    expect (specific.gql_adminLevel == 7) s!\"the decoded adminLevel was {specific.gql_adminLevel}, expected 7\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkFullSuppressedLevel : Except String Unit := do",
    "  let node ← fullNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectPresent specific.gql_suppressedLevel 9 \"gql_suppressedLevel\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkWithoutSuppressedAdminLevel : Except String Unit := do",
    "  let node ← withoutSuppressedNode",
    "  match node with",
    "  | .«AdminUser» _ specific =>",
    "    expect (specific.gql_adminLevel == 7) s!\"the decoded adminLevel was {specific.gql_adminLevel}, expected 7\"",
    "  | other => throw s!\"the AdminUser envelope without suppressedLevel decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkWithoutSuppressedLevel : Except String Unit := do",
    "  let node ← withoutSuppressedNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectOmitted specific.gql_suppressedLevel \"gql_suppressedLevel\"",
    "  | other => throw s!\"the AdminUser envelope without suppressedLevel decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkMissingAdminLevelFails : Except String Unit := do",
    "  let json ← parseJson \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"suppressedLevel\\\":9}}}\"",
    "  match GqlDecode_AbstractPartialSuppressionIncluded json with",
    "  | .ok _ => throw \"decoding a response without adminLevel succeeded, expected failure\"",
    "  | .error _ => pure ()",
    "",
    "def main : IO Unit := report [",
    "  (\"the full AdminUser envelope decodes required adminLevel 7\", checkFullAdminLevel),",
    "  (\"the full AdminUser envelope decodes gql_suppressedLevel to present 9\", checkFullSuppressedLevel),",
    "  (\"the envelope without suppressedLevel decodes required adminLevel 7\", checkWithoutSuppressedAdminLevel),",
    "  (\"the envelope without suppressedLevel decodes gql_suppressedLevel to omitted\", checkWithoutSuppressedLevel),",
    "  (\"a response missing the required adminLevel fails to decode\", checkMissingAdminLevelFails)",
    "]"
  ])

private def nestedAssertionProgram : String :=
  String.intercalate "\n"
    (assertionPreludeFor "GeneratedAbstractNestedDirectives" "Generated_AbstractNestedDirectives" ++ [
    "",
    "private def decodedRoot (text : String) := do",
    "  let json ← parseJson text",
    "  match GqlDecode_AbstractNestedDirectives json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def decodedNode (text : String) := do",
    "  let root ← decodedRoot text",
    "  expectSome root.gql_node \"node decoded to null, expected an object\"",
    "",
    "private def adminFullNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"adminLevel\\\":7,\\\"label\\\":\\\"A\\\"}}}\"",
    "private def adminEmptyNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\"}}}\"",
    "private def adminNullLabelNode := decodedNode \"{\\\"data\\\":{\\\"node\\\":{\\\"__typename\\\":\\\"AdminUser\\\",\\\"label\\\":null}}}\"",
    "",
    "private def checkAdminFullTypename : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» common _ =>",
    "    expect (common.gql___typename == \"AdminUser\") s!\"the AdminUser common typename was {common.gql___typename}, expected AdminUser\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminFullAdminLevel : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectPresent specific.gql_adminLevel 7 \"gql_adminLevel\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminFullLabel : Except String Unit := do",
    "  let node ← adminFullNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectPresent specific.gql_label (some \"A\") \"gql_label\"",
    "  | other => throw s!\"the full AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminEmptyAdminLevel : Except String Unit := do",
    "  let node ← adminEmptyNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectOmitted specific.gql_adminLevel \"gql_adminLevel\"",
    "  | other => throw s!\"the typename-only AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminEmptyLabel : Except String Unit := do",
    "  let node ← adminEmptyNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectOmitted specific.gql_label \"gql_label\"",
    "  | other => throw s!\"the typename-only AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminNullLabelLabel : Except String Unit := do",
    "  let node ← adminNullLabelNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectPresent specific.gql_label (none : Option String) \"gql_label\"",
    "  | other => throw s!\"the null label AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "private def checkAdminNullLabelAdminLevel : Except String Unit := do",
    "  let node ← adminNullLabelNode",
    "  match node with",
    "  | .«AdminUser» _ specific => expectOmitted specific.gql_adminLevel \"gql_adminLevel\"",
    "  | other => throw s!\"the null label AdminUser envelope decoded to {repr other}, expected the AdminUser variant\"",
    "",
    "def main : IO Unit := report [",
    "  (\"the full AdminUser envelope decodes common typename AdminUser\", checkAdminFullTypename),",
    "  (\"the full AdminUser envelope decodes gql_adminLevel to present 7\", checkAdminFullAdminLevel),",
    "  (\"the full AdminUser envelope decodes gql_label to present some A\", checkAdminFullLabel),",
    "  (\"the typename-only AdminUser envelope decodes gql_adminLevel to omitted\", checkAdminEmptyAdminLevel),",
    "  (\"the typename-only AdminUser envelope decodes gql_label to omitted\", checkAdminEmptyLabel),",
    "  (\"the null label AdminUser envelope decodes gql_label to present none\", checkAdminNullLabelLabel),",
    "  (\"the null label AdminUser envelope decodes gql_adminLevel to omitted\", checkAdminNullLabelAdminLevel)",
    "]"
  ])

/-- The namespace line assertion. -/
private def namespaceDeclared (moduleText namespaceLine : String) : Except String Unit := do
  let lines := moduleText.splitOn "\n"
  expect (lines.contains namespaceLine)
    s!"the emitted module does not declare the exact line {namespaceLine}"

/-- The parsed-document AST assertions for ABSTR1. -/
private def documentAssertions (moduleText : String) : Except String Unit := do
  let _ ← namespaceDeclared moduleText "namespace Generated_AbstractDirectives"
  let emittedDocument ← extractGqlDocument moduleText
  let document ← parseEmittedDocument emittedDocument
  let operation ← singleOperation document "AbstractDirectives"
  let nodeSelections ← uniqueFieldSelection operation.selectionSet "node"
  let variableNames := operation.variableDefinitions.map fun input => input.name
  let variablesOkay :=
    variableNames == ["showLabel", "showId", "showAdmin", "showGuest"] &&
      operation.variableDefinitions.all fun input =>
        decide (input.typeRef = .nonNull (.named "Boolean"))
  let fields := directFieldPairs nodeSelections
  let bareNames := ["id", "label", "adminLevel", "guestSince"]
  let noBareFields := !(fields.any fun field => bareNames.contains field.1)
  let inlineFragments := inlineFragmentTriples nodeSelections
  let spreads := spreadSelections nodeSelections
  let checks : List (Except String Unit) := [
    expect variablesOkay
      s!"the variable definitions were {repr (operation.variableDefinitions.map fun input => (input.name, input.typeRef))}, expected showLabel, showId, showAdmin, showGuest each non-null Boolean",
    expect (fields == [("__typename", [])])
      s!"the node selection's direct fields were {repr fields}, expected exactly __typename with no directives",
    expect noBareFields
      s!"the node selection carries a bare direct field among {repr bareNames}: {repr fields}",
    expect (inlineFragments.length == 3)
      s!"the node selection contained {inlineFragments.length} inline fragments, expected exactly three",
    expect (spreads.length == 2)
      s!"the node selection contained {spreads.length} fragment spreads, expected exactly two",
    (do
      let (directives, nested) ← inlineFragmentFor nodeSelections "Node"
      let _ ← expect (directives == [directiveWithVariable "include" "showLabel"])
        s!"the Node inline fragment directives were {repr directives}, expected include(if: $showLabel)"
      let nestedFields ← directFieldSelections nested
      expect (nestedFields == [("label", [])])
        s!"the Node inline fragment's direct fields were {repr nestedFields}, expected label with no directives"),
    (do
      let (directives, nested) ← inlineFragmentFor nodeSelections "AdminUser"
      let _ ← expect (directives == [directiveWithVariable "include" "showAdmin"])
        s!"the AdminUser inline fragment directives were {repr directives}, expected include(if: $showAdmin)"
      let nestedFields ← directFieldSelections nested
      expect (nestedFields == [("adminLevel", [])])
        s!"the AdminUser inline fragment's direct fields were {repr nestedFields}, expected adminLevel with no directives"),
    (do
      let (directives, nested) ← inlineFragmentFor nodeSelections "GuestUser"
      let _ ← expect (directives == [directiveWithVariable "include" "showGuest"])
        s!"the GuestUser inline fragment directives were {repr directives}, expected include(if: $showGuest)"
      let nestedFields ← directFieldSelections nested
      expect (nestedFields == [("guestSince", [])])
        s!"the GuestUser inline fragment's direct fields were {repr nestedFields}, expected guestSince with no directives"),
    (do
      let spread ← spreadNamed nodeSelections "NodeFields"
      let _ ← expect (spread.arguments.isEmpty)
        s!"the NodeFields spread carried arguments {repr spread.arguments}, expected none"
      expect (spread.directives == [directiveWithVariable "include" "showId"])
        s!"the NodeFields spread directives were {repr spread.directives}, expected include(if: $showId)"),
    (do
      let spread ← spreadNamed nodeSelections "AdminCard"
      let _ ← expect (spread.arguments.isEmpty)
        s!"the AdminCard spread carried arguments {repr spread.arguments}, expected none"
      expect (spread.directives == [directiveWithVariable "include" "showAdmin"])
        s!"the AdminCard spread directives were {repr spread.directives}, expected include(if: $showAdmin)"),
    (do
      let definitions := fragmentDefinitions document
      let names := definitions.map fun definition => definition.name
      let _ ← expect (names == ["NodeFields", "AdminCard"])
        s!"the fragment definitions were {repr names}, expected NodeFields then AdminCard"
      match definitions with
      | [nodeFields, adminCard] => do
        let nodeFieldsFields ← directFieldSelections nodeFields.selectionSet
        let _ ← expect (nodeFieldsFields == [("id", [])])
          s!"the NodeFields direct fields were {repr nodeFieldsFields}, expected id with no directives"
        let adminCardFields ← directFieldSelections adminCard.selectionSet
        expect (adminCardFields == [("adminLevel", [])])
          s!"the AdminCard direct fields were {repr adminCardFields}, expected adminLevel with no directives"
      | _ => throw s!"expected exactly two fragment definitions, found {definitions.length}")
  ]
  collect checks

/-- The parsed-document AST assertions for ABSTR2. -/
private def nestedDocumentAssertions (moduleText : String) : Except String Unit := do
  let _ ← namespaceDeclared moduleText "namespace Generated_AbstractNestedDirectives"
  let emittedDocument ← extractGqlDocument moduleText
  let document ← parseEmittedDocument emittedDocument
  let operation ← singleOperation document "AbstractNestedDirectives"
  let nodeSelections ← uniqueFieldSelection operation.selectionSet "node"
  let variableNames := operation.variableDefinitions.map fun input => input.name
  let variablesOkay :=
    variableNames == ["nested", "spread"] &&
      operation.variableDefinitions.all fun input =>
        decide (input.typeRef = .nonNull (.named "Boolean"))
  let nodeFields := directFieldPairs nodeSelections
  let nodeInlineFragments := inlineFragmentTriples nodeSelections
  let checks : List (Except String Unit) := [
    expect variablesOkay
      s!"the variable definitions were {repr (operation.variableDefinitions.map fun input => (input.name, input.typeRef))}, expected nested and spread each non-null Boolean",
    expect (nodeFields == [("__typename", [])])
      s!"the node selection's direct fields were {repr nodeFields}, expected exactly __typename with no directives",
    expect (nodeInlineFragments.length == 1)
      s!"the node selection contained {nodeInlineFragments.length} inline fragments, expected exactly one",
    (do
      let (directives, _) ← inlineFragmentFor nodeSelections "AdminUser"
      expect directives.isEmpty
        s!"the node AdminUser inline fragment carried directives {repr directives}, expected none"),
    (do
      let (_, nested) ← inlineFragmentFor nodeSelections "AdminUser"
      let nestedFields := directFieldPairs nested
      expect nestedFields.isEmpty
        s!"the AdminUser variant's direct fields were {repr nestedFields}, expected no bare direct fields"),
    (do
      let (_, nested) ← inlineFragmentFor nodeSelections "AdminUser"
      let nestedInlineFragments := inlineFragmentTriples nested
      let _ ← expect (nestedInlineFragments.length == 1)
        s!"the AdminUser variant contained {nestedInlineFragments.length} nested inline fragments, expected exactly one"
      let (directives, inner) ← inlineFragmentFor nested "AdminUser"
      let _ ← expect (directives == [directiveWithVariable "include" "nested"])
        s!"the nested AdminUser inline fragment directives were {repr directives}, expected include(if: $nested)"
      let innerFields ← directFieldSelections inner
      expect (innerFields == [("adminLevel", [])])
        s!"the nested AdminUser inline fragment's direct fields were {repr innerFields}, expected adminLevel with no directives"),
    (do
      let (_, nested) ← inlineFragmentFor nodeSelections "AdminUser"
      let nestedSpreads := spreadSelections nested
      let _ ← expect (nestedSpreads.length == 1)
        s!"the AdminUser variant contained {nestedSpreads.length} fragment spreads, expected exactly one"
      let spread ← spreadNamed nested "NestedLabel"
      let _ ← expect (spread.arguments.isEmpty)
        s!"the NestedLabel spread carried arguments {repr spread.arguments}, expected none"
      expect (spread.directives == [directiveWithVariable "include" "spread"])
        s!"the NestedLabel spread directives were {repr spread.directives}, expected include(if: $spread)"),
    (do
      let definitions := fragmentDefinitions document
      let names := definitions.map fun definition => definition.name
      let _ ← expect (names == ["NestedLabel"])
        s!"the fragment definitions were {repr names}, expected exactly NestedLabel"
      match definitions with
      | [definition] => do
        let fields ← directFieldSelections definition.selectionSet
        expect (fields == [("label", [])])
          s!"the NestedLabel direct fields were {repr fields}, expected label with no directives"
      | _ => throw s!"expected exactly one fragment definition, found {definitions.length}")
  ]
  collect checks

/-- The parsed-document AST assertions for ABSTR3. -/
private def repeatedFieldsDocumentAssertions (moduleText : String) : Except String Unit := do
  let _ ← namespaceDeclared moduleText "namespace Generated_AbstractRepeatedFields"
  let emittedDocument ← extractGqlDocument moduleText
  let document ← parseEmittedDocument emittedDocument
  let operation ← singleOperation document "AbstractRepeatedFields"
  let nodeSelections ← uniqueFieldSelection operation.selectionSet "node"
  let variableNames := operation.variableDefinitions.map fun input => input.name
  let variablesOkay :=
    variableNames == ["showLabel"] &&
      operation.variableDefinitions.all fun input =>
        decide (input.typeRef = .nonNull (.named "Boolean"))
  let fields := directFieldPairs nodeSelections
  let expectedFields : List (String × List Directive) := [
    ("__typename", []),
    ("label", [directiveWithVariable "include" "showLabel"]),
    ("label", []),
    ("id", [directiveWithStringArgument "trace" "label" "a"]),
    ("id", [directiveWithStringArgument "trace" "label" "b"])
  ]
  let definitions := fragmentDefinitions document
  let checks : List (Except String Unit) := [
    expect variablesOkay
      s!"the variable definitions were {repr (operation.variableDefinitions.map fun input => (input.name, input.typeRef))}, expected showLabel of non-null Boolean",
    expect (fields == expectedFields)
      s!"the node selection's direct fields were {repr fields}, expected {repr expectedFields} in emitted order",
    expect (!(operation.selectionSet.any selectionHasInlineOrSpread))
      "the emitted operation contains an inline fragment or fragment spread",
    expect definitions.isEmpty
      s!"the document declared fragment definitions {repr (definitions.map fun definition => definition.name)}, expected none"
  ]
  collect checks

/-- Assert the wrapper at `index` is a `Node` inline fragment carrying `expectedDirectives`, with
no direct fields or spreads and exactly one nested narrowing inline fragment whose fields are
`expectedFields`. -/
private def expectNodeWrapper (selections : List Selection) (index : Nat)
    (expectedDirectives : List Directive) (innerType : String)
    (expectedFields : List (String × List Directive)) : Except String Unit := do
  let (typeCondition, directives, nested) ← inlineFragmentAt selections index
  let _ ← expect (typeCondition == some "Node")
    s!"the node inline fragment at index {index} had type condition {repr typeCondition}, expected some Node"
  let _ ← expect (directives == expectedDirectives)
    s!"the node inline fragment at index {index} carried directives {repr directives}, expected {repr expectedDirectives}"
  let directFields := directFieldPairs nested
  let _ ← expect directFields.isEmpty
    s!"the Node wrapper at index {index} had direct fields {repr directFields}, expected none"
  let nestedSpreads := spreadSelections nested
  let _ ← expect nestedSpreads.isEmpty
    s!"the Node wrapper at index {index} contained {nestedSpreads.length} fragment spreads, expected none"
  let innerInlineFragments := inlineFragmentTriples nested
  let _ ← expect (innerInlineFragments.length == 1)
    s!"the Node wrapper at index {index} contained {innerInlineFragments.length} inline fragments, expected exactly one"
  let (innerTypeCondition, innerDirectives, innerNested) ← inlineFragmentAt nested 0
  let _ ← expect (innerTypeCondition == some innerType)
    s!"the nested inline fragment in Node wrapper {index} had type condition {repr innerTypeCondition}, expected some {innerType}"
  let _ ← expect innerDirectives.isEmpty
    s!"the nested {innerType} inline fragment in Node wrapper {index} carried directives {repr innerDirectives}, expected none"
  let innerFields ← directFieldSelections innerNested
  expect (innerFields == expectedFields)
    s!"the nested {innerType} inline fragment in Node wrapper {index} had direct fields {repr innerFields}, expected {repr expectedFields}"

/-- The parsed-document AST assertions for ABSTR4. -/
private def coveringNestingDocumentAssertions (moduleText : String) : Except String Unit := do
  let _ ← namespaceDeclared moduleText "namespace Generated_AbstractCoveringNesting"
  let emittedDocument ← extractGqlDocument moduleText
  let document ← parseEmittedDocument emittedDocument
  let operation ← singleOperation document "AbstractCoveringNesting"
  let nodeSelections ← uniqueFieldSelection operation.selectionSet "node"
  let variableNames := operation.variableDefinitions.map fun input => input.name
  let variablesOkay :=
    variableNames == ["wrapAdmin", "wrapSpread"] &&
      operation.variableDefinitions.all fun input =>
        decide (input.typeRef = .nonNull (.named "Boolean"))
  let nodeFields := directFieldPairs nodeSelections
  let bareNames := ["adminLevel", "aliasLevel", "guestSince"]
  let noBareFields := !(nodeFields.any fun field => bareNames.contains field.1)
  let nodeInlineFragments := inlineFragmentTriples nodeSelections
  let nodeSpreads := spreadSelections nodeSelections
  let checks : List (Except String Unit) := [
    expect variablesOkay
      s!"the variable definitions were {repr (operation.variableDefinitions.map fun input => (input.name, input.typeRef))}, expected wrapAdmin and wrapSpread each non-null Boolean",
    expect (nodeFields == [("__typename", [])])
      s!"the node selection's direct fields were {repr nodeFields}, expected exactly __typename with no directives",
    expect noBareFields
      s!"the node selection carries a bare direct field among {repr bareNames}: {repr nodeFields}",
    expect (nodeInlineFragments.length == 2)
      s!"the node selection contained {nodeInlineFragments.length} inline fragments, expected exactly two",
    expect (nodeInlineFragments.all fun entry => entry.1 == some "Node")
      s!"the top-level node inline fragments were {repr (nodeInlineFragments.map fun entry => entry.1)}, expected only Node wrappers",
    expect (nodeSpreads.length == 1)
      s!"the node selection contained {nodeSpreads.length} fragment spreads, expected exactly one",
    expectNodeWrapper nodeSelections 0 [directiveWithVariable "include" "wrapAdmin"]
      "AdminUser" [("adminLevel", [])],
    expectNodeWrapper nodeSelections 1 [directiveWithStringArgument "trace" "label" "wrap"]
      "GuestUser" [("guestSince", [])],
    (do
      let spread ← spreadNamed nodeSelections "NodeAdminSpread"
      let _ ← expect (spread.arguments.isEmpty)
        s!"the NodeAdminSpread spread carried arguments {repr spread.arguments}, expected none"
      expect (spread.directives == [directiveWithVariable "include" "wrapSpread"])
        s!"the NodeAdminSpread spread directives were {repr spread.directives}, expected include(if: $wrapSpread)"),
    (do
      let definitions := fragmentDefinitions document
      let names := definitions.map fun definition => definition.name
      let _ ← expect (names == ["NodeAdminSpread"])
        s!"the fragment definitions were {repr names}, expected exactly NodeAdminSpread"
      match definitions with
      | [definition] => do
        let definitionFields := directFieldPairs definition.selectionSet
        let _ ← expect definitionFields.isEmpty
          s!"the NodeAdminSpread direct fields were {repr definitionFields}, expected none"
        let definitionSpreads := spreadSelections definition.selectionSet
        let _ ← expect definitionSpreads.isEmpty
          s!"the NodeAdminSpread selection carried {definitionSpreads.length} fragment spreads, expected none"
        let definitionInlineFragments := inlineFragmentTriples definition.selectionSet
        let _ ← expect (definitionInlineFragments.length == 1)
          s!"the NodeAdminSpread selection contained {definitionInlineFragments.length} inline fragments, expected exactly one"
        let (innerType, innerDirectives, innerNested) ← inlineFragmentAt definition.selectionSet 0
        let _ ← expect (innerType == some "AdminUser")
          s!"the NodeAdminSpread inline fragment type condition was {repr innerType}, expected some AdminUser"
        let _ ← expect innerDirectives.isEmpty
          s!"the NodeAdminSpread AdminUser inline fragment carried directives {repr innerDirectives}, expected none"
        match innerNested with
        | [selection] =>
          match selection with
          | .field alias name _ directives children => do
            let _ ← expect (alias == some "aliasLevel")
              s!"the NodeAdminSpread field alias was {repr alias}, expected some aliasLevel"
            let _ ← expect (name == "adminLevel")
              s!"the NodeAdminSpread field name was {repr name}, expected adminLevel"
            let _ ← expect directives.isEmpty
              s!"the NodeAdminSpread field carried directives {repr directives}, expected none"
            expect children.isNone
              "the NodeAdminSpread field carried a selection set, expected none"
          | other =>
            throw s!"the NodeAdminSpread AdminUser selection contained {repr other}, expected one field"
        | other =>
          throw s!"the NodeAdminSpread AdminUser selection contained {other.length} selections, expected exactly one field"
      | _ => throw s!"expected exactly one fragment definition, found {definitions.length}")
  ]
  collect checks

/-- The parsed-document AST assertions for ABSTR5 sub-case A. -/
private def partialSuppressionDocumentAssertions (moduleText : String) : Except String Unit := do
  let _ ← namespaceDeclared moduleText "namespace Generated_AbstractPartialSuppression"
  let emittedDocument ← extractGqlDocument moduleText
  let document ← parseEmittedDocument emittedDocument
  let operation ← singleOperation document "AbstractPartialSuppression"
  let nodeSelections ← uniqueFieldSelection operation.selectionSet "node"
  let variableNames := operation.variableDefinitions.map fun input => input.name
  let variablesOkay :=
    variableNames == ["wrapAdmin"] &&
      operation.variableDefinitions.all fun input =>
        decide (input.typeRef = .nonNull (.named "Boolean"))
  let nodeFields := directFieldPairs nodeSelections
  let bareNames := ["adminLevel", "label"]
  let noBareFields := !(nodeFields.any fun field => bareNames.contains field.1)
  let nodeInlineFragments := inlineFragmentTriples nodeSelections
  let definitions := fragmentDefinitions document
  let checks : List (Except String Unit) := [
    expect variablesOkay
      s!"the variable definitions were {repr (operation.variableDefinitions.map fun input => (input.name, input.typeRef))}, expected wrapAdmin of non-null Boolean",
    expect (nodeFields == [("__typename", [])])
      s!"the node selection's direct fields were {repr nodeFields}, expected exactly __typename with no directives",
    expect noBareFields
      s!"the node selection carries a bare direct field among {repr bareNames}: {repr nodeFields}",
    expect (nodeInlineFragments.length == 1)
      s!"the node selection contained {nodeInlineFragments.length} inline fragments, expected exactly one Node wrapper",
    expect (!(operation.selectionSet.any selectionHasSpread))
      "the emitted operation contains a fragment spread",
    expect definitions.isEmpty
      s!"the document declared fragment definitions {repr (definitions.map fun definition => definition.name)}, expected none",
    expectNodeWrapper nodeSelections 0 [directiveWithVariable "include" "wrapAdmin"]
      "AdminUser" [("adminLevel", [])]
  ]
  collect checks

/-- The parsed-document AST assertions for ABSTR5 sub-case B. -/
private def partialSuppressionIncludedDocumentAssertions (moduleText : String) :
    Except String Unit := do
  let _ ← namespaceDeclared moduleText "namespace Generated_AbstractPartialSuppressionIncluded"
  let emittedDocument ← extractGqlDocument moduleText
  let document ← parseEmittedDocument emittedDocument
  let operation ← singleOperation document "AbstractPartialSuppressionIncluded"
  let nodeSelections ← uniqueFieldSelection operation.selectionSet "node"
  let variableNames := operation.variableDefinitions.map fun input => input.name
  let variablesOkay :=
    variableNames == ["wrapAdmin"] &&
      operation.variableDefinitions.all fun input =>
        decide (input.typeRef = .nonNull (.named "Boolean"))
  let nodeFields := directFieldPairs nodeSelections
  let bareNames := ["adminLevel", "suppressedLevel"]
  let noBareFields := !(nodeFields.any fun field => bareNames.contains field.1)
  let nodeInlineFragments := inlineFragmentTriples nodeSelections
  let definitions := fragmentDefinitions document
  let checks : List (Except String Unit) := [
    expect variablesOkay
      s!"the variable definitions were {repr (operation.variableDefinitions.map fun input => (input.name, input.typeRef))}, expected wrapAdmin of non-null Boolean",
    expect (nodeFields == [("__typename", [])])
      s!"the node selection's direct fields were {repr nodeFields}, expected exactly __typename with no directives",
    expect noBareFields
      s!"the node selection carries a bare direct field among {repr bareNames}: {repr nodeFields}",
    expect (nodeInlineFragments.length == 2)
      s!"the node selection contained {nodeInlineFragments.length} inline fragments, expected exactly two",
    expect (!(operation.selectionSet.any selectionHasSpread))
      "the emitted operation contains a fragment spread",
    expect definitions.isEmpty
      s!"the document declared fragment definitions {repr (definitions.map fun definition => definition.name)}, expected none",
    expectAliasedNodeWrapper nodeSelections 0 [directiveWithVariable "include" "wrapAdmin"]
      "suppressedLevel" "adminLevel",
    (do
      let (typeCondition, directives, nested) ← inlineFragmentAt nodeSelections 1
      let _ ← expect (typeCondition == some "AdminUser")
        s!"the second node inline fragment type condition was {repr typeCondition}, expected some AdminUser"
      let _ ← expect directives.isEmpty
        s!"the second node inline fragment carried directives {repr directives}, expected none"
      let nestedFields := directFieldPairs nested
      let _ ← expect (nestedFields == [("adminLevel", [])])
        s!"the synthetic AdminUser inline fragment's direct fields were {repr nestedFields}, expected adminLevel with no directives"
      let _ ← expect (inlineFragmentTriples nested).isEmpty
        s!"the synthetic AdminUser inline fragment contained nested inline fragments"
      expect (spreadSelections nested).isEmpty
        "the synthetic AdminUser inline fragment contained a fragment spread")
  ]
  collect checks

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractDirectives` module.
Boundary: the codegen CLI over the embedded interface schema and AbstractDirectives operation,
writing `GeneratedAbstractDirectives.lean`, and that module compiled and exercised by its
assertion program.
Outcome: ABSTR1 — directive-bearing covering and narrowing constructs on the abstract parent are
emitted conditionally without unconditional bare common copies, and the decoder keeps the
ordinary presence states for each selected field. -/
private def checkAbstractDirectives : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "operation.graphql"
    let output := directory / "GeneratedAbstractDirectives.lean"
    IO.FS.writeFile schema abstractDirectivesSchemaText
    IO.FS.writeFile operation abstractDirectivesOperationText
    match ← generateAndCompileVocabulary directory schema with
    | .error message => return .error message
    | .ok () => pure ()
    let run ← runCodegen schema.toString operation.toString "AbstractDirectives" output.toString
      vocabularyModule
    if run.exitCode != 0 then
      return .error s!"the AbstractDirectives operation exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let moduleText ← IO.FS.readFile output
    match documentAssertions moduleText with
    | .error message => return .error message
    | .ok () => pure ()
    let olean := directory / "GeneratedAbstractDirectives.olean"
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
      expect (okLines.length == 13)
        s!"the assertion program printed {okLines.length} ok results, expected one per assertion (13): {assertionRun.stdout}{assertionRun.stderr}"

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractNestedDirectives` module.
Boundary: the codegen CLI over the embedded interface schema and AbstractNestedDirectives
operation, writing `GeneratedAbstractNestedDirectives.lean`, and that module compiled and
exercised by its assertion program.
Outcome: ABSTR2 — directive-bearing constructs nested inside the narrowing AdminUser selection
are emitted inside the variant with their directives and reach the nested fragment definition,
and the decoder keeps the ordinary presence states for the variant projections. -/
private def checkAbstractNestedDirectives : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "operation.graphql"
    let output := directory / "GeneratedAbstractNestedDirectives.lean"
    IO.FS.writeFile schema abstractDirectivesSchemaText
    IO.FS.writeFile operation nestedAbstractDirectivesOperationText
    match ← generateAndCompileVocabulary directory schema with
    | .error message => return .error message
    | .ok () => pure ()
    let run ← runCodegen schema.toString operation.toString "AbstractNestedDirectives" output.toString
      vocabularyModule
    if run.exitCode != 0 then
      return .error s!"the AbstractNestedDirectives operation exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let moduleText ← IO.FS.readFile output
    match nestedDocumentAssertions moduleText with
    | .error message => return .error message
    | .ok () => pure ()
    let olean := directory / "GeneratedAbstractNestedDirectives.olean"
    let compileRun ← compileModule directory output olean
    if compileRun.exitCode != 0 then
      return .error s!"the generated module did not compile (exit {compileRun.exitCode}): {compileRun.stderr}"
    let oleanExists ← olean.pathExists
    if !oleanExists then
      return .error s!"the generated module compiled with exit 0 but produced no {olean}"
    let program := directory / "assertion.lean"
    IO.FS.writeFile program nestedAssertionProgram
    let assertionRun ← runAssertionProgram directory program
    let okLines := (assertionRun.stdout.splitOn "\n").filter fun line => line.startsWith "ok "
    pure do
      let _ ← expect (assertionRun.exitCode == 0)
        s!"the assertion program exited {assertionRun.exitCode}, expected 0: {assertionRun.stdout}{assertionRun.stderr}"
      expect (okLines.length == 7)
        s!"the assertion program printed {okLines.length} ok results, expected one per assertion (7): {assertionRun.stdout}{assertionRun.stderr}"

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractRepeatedFields` module.
Boundary: the codegen CLI over the embedded AdminUser/GuestUser interface schema with
`directive @trace(label: String!) on FIELD` and the AbstractRepeatedFields operation, writing
`GeneratedAbstractRepeatedFields.lean`, and that module compiled and exercised by its assertion
program.
Outcome: ABSTR3 — repeated response-key occurrences on abstract common fields preserve each
occurrence's own directives in emitted order, and the decoder keeps the ordinary required id and
nullable label shape. -/
private def checkAbstractRepeatedFields : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "operation.graphql"
    let output := directory / "GeneratedAbstractRepeatedFields.lean"
    IO.FS.writeFile schema abstractRepeatedFieldsSchemaText
    IO.FS.writeFile operation abstractRepeatedFieldsOperationText
    match ← generateAndCompileVocabulary directory schema with
    | .error message => return .error message
    | .ok () => pure ()
    let run ← runCodegen schema.toString operation.toString "AbstractRepeatedFields" output.toString
      vocabularyModule
    if run.exitCode != 0 then
      return .error s!"the AbstractRepeatedFields operation exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let moduleText ← IO.FS.readFile output
    match repeatedFieldsDocumentAssertions moduleText with
    | .error message => return .error message
    | .ok () => pure ()
    let olean := directory / "GeneratedAbstractRepeatedFields.olean"
    let compileRun ← compileModule directory output olean
    if compileRun.exitCode != 0 then
      return .error s!"the generated module did not compile (exit {compileRun.exitCode}): {compileRun.stderr}"
    let oleanExists ← olean.pathExists
    if !oleanExists then
      return .error s!"the generated module compiled with exit 0 but produced no {olean}"
    let program := directory / "assertion.lean"
    IO.FS.writeFile program repeatedFieldsAssertionProgram
    let assertionRun ← runAssertionProgram directory program
    let okLines := (assertionRun.stdout.splitOn "\n").filter fun line => line.startsWith "ok "
    pure do
      let _ ← expect (assertionRun.exitCode == 0)
        s!"the assertion program exited {assertionRun.exitCode}, expected 0: {assertionRun.stdout}{assertionRun.stderr}"
      expect (okLines.length == 7)
        s!"the assertion program printed {okLines.length} ok results, expected one per assertion (7): {assertionRun.stdout}{assertionRun.stderr}"

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractCoveringNesting` module.
Boundary: the codegen CLI over the embedded AdminUser/GuestUser interface schema with
`directive @trace(label: String!) on FIELD` and the AbstractCoveringNesting operation, writing
`GeneratedAbstractCoveringNesting.lean`, and that module compiled and exercised by its assertion
program.
Outcome: ABSTR4 — directive-bearing covering wrappers around narrowing abstract selections keep
their directives and suppress bare synthetic top-level variants, while the decoder keeps the
conditional presence of the AdminUser projections and the ordinary nullable GuestUser field. -/
private def checkAbstractCoveringNesting : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "operation.graphql"
    let output := directory / "GeneratedAbstractCoveringNesting.lean"
    IO.FS.writeFile schema abstractCoveringNestingSchemaText
    IO.FS.writeFile operation abstractCoveringNestingOperationText
    match ← generateAndCompileVocabulary directory schema with
    | .error message => return .error message
    | .ok () => pure ()
    let run ← runCodegen schema.toString operation.toString "AbstractCoveringNesting" output.toString
      vocabularyModule
    if run.exitCode != 0 then
      return .error s!"the AbstractCoveringNesting operation exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let moduleText ← IO.FS.readFile output
    match coveringNestingDocumentAssertions moduleText with
    | .error message => return .error message
    | .ok () => pure ()
    let olean := directory / "GeneratedAbstractCoveringNesting.olean"
    let compileRun ← compileModule directory output olean
    if compileRun.exitCode != 0 then
      return .error s!"the generated module did not compile (exit {compileRun.exitCode}): {compileRun.stderr}"
    let oleanExists ← olean.pathExists
    if !oleanExists then
      return .error s!"the generated module compiled with exit 0 but produced no {olean}"
    let program := directory / "assertion.lean"
    IO.FS.writeFile program coveringNestingAssertionProgram
    let assertionRun ← runAssertionProgram directory program
    let okLines := (assertionRun.stdout.splitOn "\n").filter fun line => line.startsWith "ok "
    pure do
      let _ ← expect (assertionRun.exitCode == 0)
        s!"the assertion program exited {assertionRun.exitCode}, expected 0: {assertionRun.stdout}{assertionRun.stderr}"
      expect (okLines.length == 8)
        s!"the assertion program printed {okLines.length} ok results, expected one per assertion (8): {assertionRun.stdout}{assertionRun.stderr}"

/-- Run one embedded sub-case: write its schema and operation to a temporary directory, invoke
the CLI, verify the module's parsed AST, compile it, and run its assertion program. -/
private def runAbstractSubcase (operationText operationName outputFileName _namespaceLine : String)
    (assertions : String → Except String Unit)
    (assertionProgram : String) (expectedOkLines : Nat) : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "operation.graphql"
    let output := directory / outputFileName
    IO.FS.writeFile schema abstractDirectivesSchemaText
    IO.FS.writeFile operation operationText
    match ← generateAndCompileVocabulary directory schema with
    | .error message => return .error message
    | .ok () => pure ()
    let run ← runCodegen schema.toString operation.toString operationName output.toString
      vocabularyModule
    if run.exitCode != 0 then
      return .error s!"the {operationName} operation exited {run.exitCode}, expected 0: {run.stderr}"
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the CLI exited 0 but wrote no {output}"
    let moduleText ← IO.FS.readFile output
    let _ ← match assertions moduleText with
      | .error message => return .error message
      | .ok () => pure ()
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
      let _ ← expect (okLines.length == expectedOkLines)
        s!"the assertion program printed {okLines.length} ok results, expected one per assertion ({expectedOkLines}): {assertionRun.stdout}{assertionRun.stderr}"
      pure ()

/-- Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractPartialSuppression` and
`GeneratedAbstractPartialSuppressionIncluded` modules.
Boundary: the codegen CLI over the embedded interface schema and both ABSTR5 operations, each
module compiled and exercised by its assertion program.
Outcome: ABSTR5 — an unsuppressed narrowing with no emitted entries does not leak suppressed
decode-only variant fields, and a suppressed wrapper with an aliased field coexists with an
unsuppressed literal-included narrowing whose required field stays ordinary. -/
private def checkAbstractPartialSuppression : IO (Except String Unit) := do
  let first ← runAbstractSubcase abstractPartialSuppressionOperationText
    "AbstractPartialSuppression" "GeneratedAbstractPartialSuppression.lean"
    "namespace Generated_AbstractPartialSuppression"
    partialSuppressionDocumentAssertions partialSuppressionAssertionProgram 2
  let second ← runAbstractSubcase abstractPartialSuppressionIncludedOperationText
    "AbstractPartialSuppressionIncluded" "GeneratedAbstractPartialSuppressionIncluded.lean"
    "namespace Generated_AbstractPartialSuppressionIncluded"
    partialSuppressionIncludedDocumentAssertions partialSuppressionIncludedAssertionProgram 5
  let combined : Except String Unit := match first, second with
    | .ok (), .ok () => .ok ()
    | .error message, .ok () => .error s!"sub-case A: {message}"
    | .ok (), .error message => .error s!"sub-case B: {message}"
    | .error firstMessage, .error secondMessage =>
      .error s!"sub-case A: {firstMessage}; sub-case B: {secondMessage}"
  pure combined

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("ABSTR1 directive-bearing covering and narrowing constructs on an abstract parent are emitted conditionally without unconditional copies",
      checkAbstractDirectives),
    ("ABSTR2 directive-bearing constructs nested inside a narrowing abstract selection are emitted inside the variant with their directives and reach nested fragment definitions",
      checkAbstractNestedDirectives),
    ("ABSTR3 repeated response-key occurrences on an abstract common field preserve each occurrence's directives without moving conditions onto a bare field",
      checkAbstractRepeatedFields),
    ("ABSTR4 directive-bearing covering constructs wrapping a narrowing abstract selection keep the covering directive and suppress bare synthetic variants",
      checkAbstractCoveringNesting),
    ("ABSTR5 partial suppression: an unsuppressed narrowing with no emitted entries does not leak suppressed decode-only variant fields",
      checkAbstractPartialSuppression)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all abstract-directive checks passed"
  else
    IO.println s!"{failures} abstract-directive check(s) failed"
    IO.Process.exit 1
