import GraphQL.Language

/-!
# Operation selection code generation checks

Actor: a package consumer invoking the built codegen executable.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root with its `operation` subcommand and a vocabulary
module argument over the tracked schema `fixtures/codegen/schema.graphql` and a scratch operation
document written into a temporary directory, writing to a fresh temporary output path. The generated module's namespace
declaration line and its emitted `gqlDocument` text, parsed with
`GraphQL.Language.parseLocated`, are the observable output.

Every case prints one result and the run exits nonzero when a case does not hold. Build the
executable before running the check. The check writes only into a temporary directory and
reaches no network, clock, or external service.
-/

open GraphQL.Language

private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

/-! The tracked schema declares `Query.event(id: ID!, since: DateTime, until: DateTime!)`, so a
query selecting `event` supplies the required `until` argument in addition to `id`. -/
private def anonymousEventText : String :=
  "query { event(id: \"e1\", until: \"2024-01-01T00:00:00Z\") { id } }"

private def multiNamedText : String :=
  "query FirstEvent { event(id: \"e1\", until: \"2024-01-01T00:00:00Z\") { id } }\nquery SecondEvent { users { id } }"

private def twoAnonymousText : String :=
  "query { event(id: \"e1\", until: \"2024-01-01T00:00:00Z\") { id } }\nquery { users { id } }"

private def mixedAnonymousNamedText : String :=
  "query { event(id: \"e1\", until: \"2024-01-01T00:00:00Z\") { id } }\nquery FirstEvent { users { id } }"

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
private def parseEmittedDocument (emittedDocument : String) : Except String Document :=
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

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over the tracked schema and a scratch anonymous single-operation
document written to a temporary directory, with requested name `AnonymousEvent` and a fresh
temporary output path.
Outcome: the CLI exits 0 and writes an output module declaring the exact line
`namespace Generated_AnonymousEvent`; the module's `gqlDocument` parses to exactly one
operation definition whose name is `none` and whose operation type is `query`, with root
response key `event`. -/
private def checkAnonymousGeneration : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let operation := directory / "anonymous_event.graphql"
    let output := directory / "AnonymousEvent.lean"
    IO.FS.writeFile operation anonymousEventText
    let run ← runCodegen schemaFixture operation.toString "AnonymousEvent" output.toString "GeneratedSchema"
    let wroteOutput ← output.pathExists
    let moduleText ← if wroteOutput then IO.FS.readFile output else pure ""
    pure do
      let _ ← expect (run.exitCode == 0)
        s!"the anonymous document exited {run.exitCode}, expected 0: {run.stderr}"
      let _ ← expect wroteOutput
        s!"the CLI exited 0 but wrote no {output}"
      let lines := moduleText.splitOn "\n"
      let _ ← expect (lines.contains "namespace Generated_AnonymousEvent")
        "the emitted module does not declare the exact line namespace Generated_AnonymousEvent"
      let emittedDocument ← extractGqlDocument moduleText
      let document ← parseEmittedDocument emittedDocument
      let operation ← match operationDefinitions document with
        | [operation] => pure operation
        | operations =>
          throw s!"the emitted gqlDocument declared {operations.length} operation definitions, expected exactly one"
      let _ ← expect (operation.name.isNone)
        s!"the emitted operation name was {repr operation.name}, expected none"
      let _ ← expect (operation.operationType == .query)
        s!"the emitted operation type was {repr operation.operationType}, expected query"
      let keys := rootResponseKeys operation
      expect (keys.contains "event")
        s!"the emitted operation's root response keys were {repr keys}, expected to contain event"

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over the tracked schema and a scratch document declaring two named
queries, written to a temporary directory, with requested name `FirstEvent` and a fresh
temporary output path.
Outcome: the CLI exits 0 and writes an output module declaring the exact line
`namespace Generated_FirstEvent`; the module's `gqlDocument` parses to exactly one operation
definition named `some FirstEvent` whose selection's root response keys contain `event` and
do not contain `users`. -/
private def checkSelectedNamedOperation : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let operation := directory / "multi_named.graphql"
    let output := directory / "FirstEvent.lean"
    IO.FS.writeFile operation multiNamedText
    let run ← runCodegen schemaFixture operation.toString "FirstEvent" output.toString "GeneratedSchema"
    let wroteOutput ← output.pathExists
    let moduleText ← if wroteOutput then IO.FS.readFile output else pure ""
    pure do
      let _ ← expect (run.exitCode == 0)
        s!"the multi-operation document exited {run.exitCode}, expected 0: {run.stderr}"
      let _ ← expect wroteOutput
        s!"the CLI exited 0 but wrote no {output}"
      let lines := moduleText.splitOn "\n"
      let _ ← expect (lines.contains "namespace Generated_FirstEvent")
        "the emitted module does not declare the exact line namespace Generated_FirstEvent"
      let emittedDocument ← extractGqlDocument moduleText
      let document ← parseEmittedDocument emittedDocument
      let operation ← match operationDefinitions document with
        | [operation] => pure operation
        | operations =>
          throw s!"the emitted gqlDocument declared {operations.length} operation definitions, expected exactly one"
      let _ ← expect (operation.name == some "FirstEvent")
        s!"the emitted operation name was {repr operation.name}, expected some FirstEvent"
      let keys := rootResponseKeys operation
      let _ ← expect (keys.contains "event")
        s!"the emitted operation's root response keys were {repr keys}, expected to contain event"
      expect (!keys.contains "users")
        s!"the emitted operation's root response keys were {repr keys}, expected not to contain users"

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over the tracked schema and the same two-named-query scratch document,
with requested name `NoSuchOperation` and a fresh temporary output path; an affirmative control
invokes the CLI over the same document with the valid requested name `FirstEvent` and a distinct
fresh output path.
Outcome: the refusal invocation exits nonzero, writes no output file, and its stderr contains
`declares no operation named` and the requested name `NoSuchOperation`; the control invocation
exits 0 and creates its output file, proving the `pathExists` detector finds the boundary. -/
private def checkMissingOperationRefusal : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let operation := directory / "multi_named.graphql"
    let controlOutput := directory / "FirstEvent.lean"
    let refusedOutput := directory / "NoSuchOperation.lean"
    IO.FS.writeFile operation multiNamedText
    let controlRun ← runCodegen schemaFixture operation.toString "FirstEvent" controlOutput.toString "GeneratedSchema"
    let controlWrote ← controlOutput.pathExists
    let refusedRun ← runCodegen schemaFixture operation.toString "NoSuchOperation" refusedOutput.toString "GeneratedSchema"
    let refusedWrote ← refusedOutput.pathExists
    pure do
      let _ ← expect (refusedRun.exitCode != 0)
        "the CLI accepted a missing requested operation name with exit 0"
      let _ ← expect (!refusedWrote)
        s!"the CLI wrote {refusedOutput} for a missing requested operation name"
      let _ ← expect (refusedRun.stderr.contains "declares no operation named")
        s!"the diagnostic was not the missing-operation refusal: {refusedRun.stderr}"
      let _ ← expect (refusedRun.stderr.contains "NoSuchOperation")
        s!"the diagnostic did not name the requested operation: {refusedRun.stderr}"
      let _ ← expect (controlRun.exitCode == 0)
        s!"the affirmative control exited {controlRun.exitCode}, expected 0: {controlRun.stderr}"
      expect controlWrote
        s!"the affirmative control exited 0 but wrote no {controlOutput}"

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI twice on the tracked schema, each over its own scratch ambiguous
document written to a temporary directory and a fresh temporary output path: two anonymous
queries requested as `AnonymousEvent`, and one anonymous query alongside a named query requested
as `FirstEvent`; an affirmative control invokes the CLI over the anonymous single-operation
document with requested name `AnonymousEvent` and a distinct fresh output path.
Outcome: both refusal invocations exit nonzero, write no output file, and their stderr contains
`anonymous`; the control invocation exits 0 and creates its output file, proving the `pathExists`
detector finds the boundary. -/
private def checkAmbiguousRefusal : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let controlOperation := directory / "anonymous_control.graphql"
    let controlOutput := directory / "AnonymousEvent.lean"
    let anonymousOperation := directory / "two_anonymous.graphql"
    let anonymousOutput := directory / "TwoAnonymous.lean"
    let mixedOperation := directory / "mixed_anonymous_named.graphql"
    let mixedOutput := directory / "Mixed.lean"
    IO.FS.writeFile controlOperation anonymousEventText
    IO.FS.writeFile anonymousOperation twoAnonymousText
    IO.FS.writeFile mixedOperation mixedAnonymousNamedText
    let controlRun ← runCodegen schemaFixture controlOperation.toString "AnonymousEvent" controlOutput.toString "GeneratedSchema"
    let controlWrote ← controlOutput.pathExists
    let anonymousRun ← runCodegen schemaFixture anonymousOperation.toString "AnonymousEvent" anonymousOutput.toString "GeneratedSchema"
    let anonymousWrote ← anonymousOutput.pathExists
    let mixedRun ← runCodegen schemaFixture mixedOperation.toString "FirstEvent" mixedOutput.toString "GeneratedSchema"
    let mixedWrote ← mixedOutput.pathExists
    pure do
      let _ ← expect (anonymousRun.exitCode != 0)
        "the CLI accepted two anonymous operations with exit 0"
      let _ ← expect (!anonymousWrote)
        s!"the CLI wrote {anonymousOutput} for two anonymous operations"
      let _ ← expect (anonymousRun.stderr.contains "anonymous")
        s!"the diagnostic for two anonymous operations did not name the anonymous ambiguity: {anonymousRun.stderr}"
      let _ ← expect (mixedRun.exitCode != 0)
        "the CLI accepted an anonymous operation alongside a named operation with exit 0"
      let _ ← expect (!mixedWrote)
        s!"the CLI wrote {mixedOutput} for an anonymous operation alongside a named operation"
      let _ ← expect (mixedRun.stderr.contains "anonymous")
        s!"the diagnostic for an anonymous operation alongside a named operation did not name the anonymous ambiguity: {mixedRun.stderr}"
      let _ ← expect (controlRun.exitCode == 0)
        s!"the affirmative control exited {controlRun.exitCode}, expected 0: {controlRun.stderr}"
      expect controlWrote
        s!"the affirmative control exited 0 but wrote no {controlOutput}"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("ANON1 an anonymous single-operation document generates under the requested name",
      checkAnonymousGeneration),
    ("SELECT1 several named operations generate the selected one by name",
      checkSelectedNamedOperation),
    ("REFUSE1 a missing requested operation name is refused with no output",
      checkMissingOperationRefusal),
    ("AMBIG1 ambiguous anonymous documents are refused with a diagnostic",
      checkAmbiguousRefusal)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all operation-selection checks passed"
  else
    IO.println s!"{failures} operation-selection check(s) failed"
    IO.Process.exit 1
