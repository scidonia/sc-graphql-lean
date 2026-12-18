import GraphQL.Language
import GraphQL.Response

/-!
# Subscription operation code generation checks

Actor: a package consumer invoking the built codegen executable, and a package consumer of the
generated `OnEventAdded` module.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root with its `vocabulary` and `operation` subcommands
over a subscription schema derived from the tracked `fixtures/codegen/schema.graphql` and a
scratch subscription operation written into a temporary directory, writing a companion
`GeneratedSubscriptionSchema` vocabulary module (generated with
`fixtures/codegen/scalar-mapping.json` and compiled before the operation module) and
`GeneratedOnEventAdded.lean` to fresh temporary output paths; the generated module's namespace
declaration line and its emitted `gqlDocument` text, parsed with
`GraphQL.Language.parseLocated`; and the generated module compiled with `lean -o` and exercised
by an embedded assertion program importing and opening `GeneratedSubscriptionSchema` and run
through `lean --run`.

Every case prints one result and the run exits nonzero when a case does not hold. Build the
executable before running the check. The check writes only into a temporary directory and
reaches no network, clock, or external service.
-/

open GraphQL.Language

private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def scalarMappingFixture : String := "fixtures/codegen/scalar-mapping.json"
private def vocabularyModule : String := "GeneratedSubscriptionSchema"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"
private def subscriptionOperationText : String :=
  "subscription OnEventAdded($status: EventStatus!) { eventAdded(status: $status) { id status title } }"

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
private def runVocabulary (schema output : String) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := codegenExecutable
    args := #["vocabulary", schema, output, vocabularyModule, "--mapping", scalarMappingFixture]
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

/-- The root response keys of an operation, taken from its direct field selections. -/
private def rootResponseKeys (operation : OperationDefinition) : List String :=
  operation.selectionSet.filterMap fun selection =>
    match selection with
    | .field alias name _ _ _ => some (alias.getD name)
    | _ => none

/-- Derive the subscription schema by inserting the `Subscription` root before `type Mutation {`,
refusing a derivation that changed nothing or did not produce the inserted root. -/
private def deriveSubscriptionSchema (source : String) : Except String String := do
  let needle := "type Mutation {"
  let replacement :=
    "type Subscription { eventAdded(status: EventStatus!): Event }\n\ntype Mutation {"
  let derived := source.replace needle replacement
  if derived == source then
    throw s!"deriving the subscription schema changed nothing; the tracked schema does not contain {repr needle}"
  if !derived.contains "type Subscription { eventAdded(status: EventStatus!): Event }" then
    throw "deriving the subscription schema did not produce the Subscription root"
  pure derived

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

/-- The spelling of one `GqlEnum_EventStatus` constructor, read from the emitted vocabulary
module's own inductive declaration. -/
private def enumConstructor (moduleText value : String) : Except String String := do
  let lines := moduleText.splitOn "\n"
  let header := "inductive GqlEnum_EventStatus where"
  let index ← match lines.findIdx? (fun line => line.trimAscii.toString == header) with
    | some index => pure index
    | none => throw "the emitted vocabulary module declares no GqlEnum_EventStatus inductive"
  let block := (lines.drop (index + 1)).takeWhile fun line =>
    line.trimAscii.toString.startsWith "| "
  let constructors := block.map fun line =>
    let trimmed := (line.trimAscii.toString.drop 2).trimAscii.toString
    ((trimmed.splitOn " ").head?).getD trimmed
  let unquote (token : String) : String :=
    if token.startsWith "«" && token.endsWith "»" then
      String.ofList ((token.toList.drop 1).reverse.drop 1).reverse
    else token
  match constructors.find? (fun token => unquote token == value) with
  | some token => pure token
  | none =>
    throw s!"the emitted GqlEnum_EventStatus declares no {value} constructor in {repr constructors}"

/-- The embedded assertion program compiled and run against the generated module. -/
private def assertionProgram (live scheduled : String) : String :=
  String.intercalate "\n" [
    "import GeneratedOnEventAdded",
    s!"import {vocabularyModule}",
    "open Lean (Json)",
    "open GraphQL.Response",
    "open Generated_OnEventAdded",
    s!"open {vocabularyModule}",
    "",
    "private def expect (condition : Bool) (message : String) : Except String Unit :=",
    "  if condition then .ok () else .error message",
    "",
    "private def expectSome {α : Type} (value : Option α) (message : String) : Except String α :=",
    "  match value with",
    "  | some value => .ok value",
    "  | none => .error message",
    "",
    "private def checkDecoder : Except String Unit := do",
    "  let responseText := \"{\\\"data\\\":{\\\"eventAdded\\\":{\\\"id\\\":\\\"e1\\\",\\\"title\\\":\\\"Launch\\\",\\\"status\\\":\\\"LIVE\\\"}}}\"",
    "  let json ← match Json.parse responseText with",
    "    | .ok json => pure json",
    "    | .error message => throw s!\"the response envelope is not valid JSON: {message}\"",
    "  match GqlDecode_OnEventAdded json with",
    "  | .error error => throw s!\"the generated decoder rejected the response: {repr error}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root =>",
    "      let eventAdded ← expectSome root.gql_eventAdded",
    "        \"the decoded eventAdded was null, expected an object\"",
    "      let _ ← expect (eventAdded.gql_id == \"e1\")",
    "        s!\"the decoded id was {eventAdded.gql_id}, expected e1\"",
    "      let _ ← expect (eventAdded.gql_title == \"Launch\")",
    "        s!\"the decoded title was {eventAdded.gql_title}, expected Launch\"",
    "      expect (eventAdded.gql_status == ." ++ live ++ ")",
    "        s!\"the decoded status was {repr eventAdded.gql_status}, expected LIVE\"",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def checkEncoder : Except String Unit := do",
    "  let variables : GqlVariables_OnEventAdded := { gql_status := ." ++ scheduled ++ " }",
    "  match GqlEncodeVariables_OnEventAdded variables with",
    "  | .error message => throw s!\"the generated variable encoder refused the variables: {message}\"",
    "  | .ok encoded =>",
    "    match Json.parse encoded.compress with",
    "    | .error message => throw s!\"the encoder emitted invalid JSON: {message}\"",
    "    | .ok json =>",
    "      match json.getObj? with",
    "      | .error message => throw s!\"the encoder emitted a non-object JSON value: {message}\"",
    "      | .ok members =>",
    "        let _ ← expect (members.size == 1)",
    "          s!\"the encoded variables had {members.size} members, expected exactly one\"",
    "        let statusValue ← expectSome (members.get? \"status\")",
    "          \"the encoded variables have no status member\"",
    "        expect (statusValue == Json.str \"SCHEDULED\")",
    "          s!\"the encoded status was {statusValue.compress}, expected SCHEDULED\"",
    "",
    "def main : IO Unit := do",
    "  let checks : List (String × Except String Unit) := [",
    "    (\"the decoder round-trips the response envelope\", checkDecoder),",
    "    (\"the variable encoder emits the exact wire JSON\", checkEncoder)",
    "  ]",
    "  let mut failures := 0",
    "  for (label, result) in checks do",
    "    match result with",
    "    | .ok () => IO.println s!\"ok   {label}\"",
    "    | .error message =>",
    "      failures := failures + 1",
    "      IO.println s!\"FAIL {label}: {message}\"",
    "  if failures == 0 then",
    "    IO.println \"all subscription assertions passed\"",
    "  else",
    "    IO.Process.exit 1"
  ]

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over a schema derived from the tracked schema by inserting a
`Subscription` root and a scratch subscription operation written to a temporary directory, with
requested name `OnEventAdded` and a fresh temporary output path.
Outcome: the CLI exits 0 and writes a module declaring the exact line
`namespace Generated_OnEventAdded`; the module's `gqlDocument` parses to exactly one operation
definition named `some OnEventAdded` whose operation type is `subscription`, with root response
key `eventAdded`. -/
private def checkSubscriptionGeneration : IO (Except String Unit) := do
  match deriveSubscriptionSchema (← IO.FS.readFile schemaFixture) with
  | .error message => pure (.error message)
  | .ok schemaText =>
    IO.FS.withTempDir fun directory => do
      let schema := directory / "schema.graphql"
      let operation := directory / "on_event_added.graphql"
      let output := directory / "GeneratedOnEventAdded.lean"
      IO.FS.writeFile schema schemaText
      IO.FS.writeFile operation subscriptionOperationText
      let run ← runCodegen schema.toString operation.toString "OnEventAdded" output.toString
        vocabularyModule
      let wroteOutput ← output.pathExists
      let moduleText ← if wroteOutput then IO.FS.readFile output else pure ""
      pure do
        let _ ← expect (run.exitCode == 0)
          s!"the subscription operation exited {run.exitCode}, expected 0: {run.stderr}"
        let _ ← expect wroteOutput
          s!"the CLI exited 0 but wrote no {output}"
        let lines := moduleText.splitOn "\n"
        let _ ← expect (lines.contains "namespace Generated_OnEventAdded")
          "the emitted module does not declare the exact line namespace Generated_OnEventAdded"
        let emittedDocument ← extractGqlDocument moduleText
        let document ← parseEmittedDocument emittedDocument
        let operation ← match operationDefinitions document with
          | [operation] => pure operation
          | operations =>
            throw s!"the emitted gqlDocument declared {operations.length} operation definitions, expected exactly one"
        let _ ← expect (operation.name == some "OnEventAdded")
          s!"the emitted operation name was {repr operation.name}, expected some OnEventAdded"
        let _ ← expect (operation.operationType == .subscription)
          s!"the emitted operation type was {repr operation.operationType}, expected subscription"
        let keys := rootResponseKeys operation
        expect (keys.contains "eventAdded")
          s!"the emitted operation's root response keys were {repr keys}, expected to contain eventAdded"

/-- Actor: a package consumer of the generated module.
Boundary: the codegen CLI producing `GeneratedOnEventAdded.lean` exactly as in the generation
scenario, the module compiled with a spawned `lean -o` into the temporary directory, and an
embedded assertion program spawned with `lean --run` over the generated decoder
`GqlDecode_OnEventAdded` and variable encoder `GqlEncodeVariables_OnEventAdded`.
Outcome: the assertion run exits 0 and prints one `ok` result per assertion; the decoder maps the
response envelope `{"data":{"eventAdded":{"id":"e1","title":"Launch","status":"LIVE"}}}` to a
present `eventAdded` with `id` `"e1"`, `title` `"Launch"`, and the emitted `LIVE` enum variant;
and the encoder maps the variables structure's `status` field set to the emitted `SCHEDULED`
variant to a JSON object whose exactly-one member is `status` carrying `"SCHEDULED"`. -/
private def checkSubscriptionRoundTrip : IO (Except String Unit) := do
  match deriveSubscriptionSchema (← IO.FS.readFile schemaFixture) with
  | .error message => pure (.error message)
  | .ok schemaText =>
    IO.FS.withTempDir fun directory => do
      let schema := directory / "schema.graphql"
      let operation := directory / "on_event_added.graphql"
      let output := directory / "GeneratedOnEventAdded.lean"
      IO.FS.writeFile schema schemaText
      IO.FS.writeFile operation subscriptionOperationText
      let vocabularyOutput := directory / "GeneratedSubscriptionSchema.lean"
      let vocabularyRun ← runVocabulary schema.toString vocabularyOutput.toString
      if vocabularyRun.exitCode != 0 then
        return .error s!"the vocabulary generation exited {vocabularyRun.exitCode}, expected 0: {vocabularyRun.stderr}"
      let wroteVocabulary ← vocabularyOutput.pathExists
      if !wroteVocabulary then
        return .error s!"the vocabulary CLI exited 0 but wrote no {vocabularyOutput}"
      let run ← runCodegen schema.toString operation.toString "OnEventAdded" output.toString
        vocabularyModule
      if run.exitCode != 0 then
        return .error s!"the subscription operation exited {run.exitCode}, expected 0: {run.stderr}"
      let wroteOutput ← output.pathExists
      if !wroteOutput then
        return .error s!"the CLI exited 0 but wrote no {output}"
      let moduleText ← IO.FS.readFile output
      let vocabularyText ← IO.FS.readFile vocabularyOutput
      let live ← match enumConstructor vocabularyText "LIVE" with
        | .error message => return .error message
        | .ok token => pure token
      let scheduled ← match enumConstructor vocabularyText "SCHEDULED" with
        | .error message => return .error message
        | .ok token => pure token
      let vocabularyOlean := directory / "GeneratedSubscriptionSchema.olean"
      let vocabularyCompile ← compileModule directory vocabularyOutput vocabularyOlean
      if vocabularyCompile.exitCode != 0 then
        return .error s!"the vocabulary module did not compile (exit {vocabularyCompile.exitCode}): {vocabularyCompile.stderr}"
      let vocabularyOleanExists ← vocabularyOlean.pathExists
      if !vocabularyOleanExists then
        return .error s!"the vocabulary module compiled with exit 0 but produced no {vocabularyOlean}"
      let olean := directory / "GeneratedOnEventAdded.olean"
      let compileRun ← compileModule directory output olean
      if compileRun.exitCode != 0 then
        return .error s!"the generated module did not compile (exit {compileRun.exitCode}): {compileRun.stderr}"
      let oleanExists ← olean.pathExists
      if !oleanExists then
        return .error s!"the generated module compiled with exit 0 but produced no {olean}"
      let program := directory / "assertion.lean"
      IO.FS.writeFile program (assertionProgram live scheduled)
      let assertionRun ← runAssertionProgram directory program
      let okLines := (assertionRun.stdout.splitOn "\n").filter fun line => line.startsWith "ok "
      pure do
        let _ ← expect (assertionRun.exitCode == 0)
          s!"the assertion program exited {assertionRun.exitCode}, expected 0: {assertionRun.stdout}{assertionRun.stderr}"
        expect (okLines.length == 2)
          s!"the assertion program printed {okLines.length} ok results, expected one per assertion (2): {assertionRun.stdout}{assertionRun.stderr}"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("SUB1 a subscription operation generates like a query through the CLI",
      checkSubscriptionGeneration),
    ("RT1 the generated subscription module's decoder and variable encoder round-trip",
      checkSubscriptionRoundTrip)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all subscription-operation checks passed"
  else
    IO.println s!"{failures} subscription-operation check(s) failed"
    IO.Process.exit 1
