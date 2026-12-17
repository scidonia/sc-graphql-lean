/-!
# Executable directive refusal code generation checks

Actor: a package consumer invoking the built codegen executable.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root with its `operation` subcommand and a vocabulary
module argument over schemas derived from the tracked `fixtures/codegen/schema.graphql` (and one
scratch schema reproducing the outside-spec experimental-directive document) and scratch
operation documents written into a temporary directory, writing to fresh temporary output paths. Each refusal invocation has an affirmative
control in the same run over the same schema with a valid operation that exits 0 and creates its
output file, proving the `pathExists` detector finds a written output when one should exist.

Every case prints one result and the run exits nonzero when a case does not hold. Build the
executable before running the check. The check writes only into temporary directories and reaches
no network, clock, or external service.
-/

private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"

private def skipDeclarationLine : String :=
  "directive @skip(if: Boolean!) on FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT"

private def includeDeclarationLine : String :=
  "directive @include(if: Boolean!) on FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT"

private def deferDeclaration : String :=
  "directive @defer(if: Boolean = true, label: String) on FRAGMENT_SPREAD | INLINE_FRAGMENT"

private def streamDeclaration : String :=
  "directive @stream(if: Boolean = true, label: String, initialCount: Int = 0) on FIELD"

private def deferStreamDeclarations : String :=
  deferDeclaration ++ "\n" ++ streamDeclaration

private def subscriptionRootDeclaration : String :=
  "type Subscription { eventAdded(status: EventStatus!): Event }"

private def placementIncludeDeclaration : String :=
  "directive @include(if: Boolean!) on QUERY | FRAGMENT_DEFINITION | FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT"

private def variableDirectiveDeclaration : String :=
  "directive @keep on VARIABLE_DEFINITION"

private def deferredSelectionOperationText : String :=
  String.intercalate "\n" [
    "query DeferredSelection {",
    "  user(id: \"u1\") {",
    "    ...FieldsWithDefer @defer(label: \"spread\")",
    "    ... on User @defer(label: \"inline\") {",
    "      name",
    "    }",
    "    nickname @stream(initialCount: 1)",
    "  }",
    "}",
    "",
    "fragment FieldsWithDefer on User {",
    "  id",
    "}"
  ]

private def deferredControlOperationText : String :=
  "query DeferredControl { user(id: \"u1\") { id } }"

private def streamedFieldOperationText : String :=
  String.intercalate "\n" [
    "query StreamedField {",
    "  user(id: \"u1\") {",
    "    id",
    "    friends @stream(initialCount: 1) {",
    "      id",
    "    }",
    "  }",
    "}"
  ]

private def streamedSelectedOperationText : String :=
  String.intercalate "\n" [
    "query StreamedSelected {",
    "  user(id: \"u1\") {",
    "    id",
    "  }",
    "}",
    "",
    "query OtherOperation {",
    "  user(id: \"u1\") {",
    "    ...StreamingFragment",
    "  }",
    "}",
    "",
    "fragment StreamingFragment on User {",
    "  friends @stream(initialCount: 1) {",
    "    id",
    "  }",
    "}"
  ]

private def streamedControlOperationText : String :=
  "query StreamedControl { user(id: \"u1\") { id } }"

private def subscribeWithDeferOperationText : String :=
  String.intercalate "\n" [
    "subscription SubscribeWithDefer($status: EventStatus!) {",
    "  eventAdded(status: $status) {",
    "    ... on Event @defer(label: \"sub\") {",
    "      id",
    "    }",
    "  }",
    "}"
  ]

private def subscribeControlOperationText : String :=
  String.intercalate "\n" [
    "subscription SubscribeControl($status: EventStatus!) {",
    "  eventAdded(status: $status) {",
    "    id",
    "  }",
    "}"
  ]

private def operationIncludeOperationText : String :=
  String.intercalate "\n" [
    "query OperationInclude @include(if: true) {",
    "  user(id: \"u1\") {",
    "    id",
    "  }",
    "}"
  ]

private def fragmentIncludeOperationText : String :=
  String.intercalate "\n" [
    "query FragmentInclude {",
    "  user(id: \"u1\") {",
    "    ...IncludedFragment",
    "  }",
    "}",
    "",
    "fragment IncludedFragment on User @include(if: true) {",
    "  id",
    "}"
  ]

private def variableDirectiveOperationText : String :=
  String.intercalate "\n" [
    "query VariableDirective($id: ID! @keep) {",
    "  user(id: $id) {",
    "    id",
    "  }",
    "}"
  ]

private def outsideSpecSchemaText : String :=
  String.intercalate "\n" [
    "type Query {",
    "  version: String!",
    "  user: User",
    "}",
    "",
    "type User {",
    "  id: ID!",
    "  bestFriend: User!",
    "}"
  ]

private def outsideSpecOperationText : String :=
  String.intercalate "\n" [
    "query @experimental_disableErrorPropagation {",
    "  version",
    "  user {",
    "    id",
    "    bestFriend {",
    "      id",
    "    }",
    "  }",
    "}"
  ]

private def placementControlOperationText : String :=
  "query PlacementControl { user(id: \"u1\") { id } }"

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

/-- Replace the tracked `@include` declaration line, refusing a derivation that changed nothing
or did not produce the replacement declaration. -/
private def replaceIncludeDeclaration (source replacement what : String) : Except String String := do
  let derived := source.replace includeDeclarationLine replacement
  if derived == source then
    throw s!"deriving the {what} schema changed nothing; the tracked schema does not contain the line {repr includeDeclarationLine}"
  if !derived.contains replacement then
    throw s!"deriving the {what} schema did not produce the replacement declaration {repr replacement}"
  pure derived

/-- Derive the subscription defer/stream schema by inserting the `Subscription` root before
`type Mutation {`, refusing a derivation that changed nothing or did not produce the inserted
root. -/
private def deriveSubscriptionSchema (source : String) : Except String String := do
  let needle := "type Mutation {"
  let derived := source.replace needle (subscriptionRootDeclaration ++ "\n\n" ++ needle)
  if derived == source then
    throw s!"deriving the subscription defer/stream schema changed nothing; the tracked schema does not contain {repr needle}"
  if !derived.contains subscriptionRootDeclaration then
    throw "deriving the subscription defer/stream schema did not produce the Subscription root"
  pure derived

/-- Check one refusal invocation: nonzero exit, no output file, exactly one nonempty diagnostic
line on stderr containing every required fragment. -/
private def expectDiagnostic (label : String) (output : System.FilePath)
    (run : IO.Process.Output) (wroteOutput : Bool) (required : List String) :
    Except String Unit := do
  let _ ← expect (run.exitCode != 0)
    s!"{label} exited {run.exitCode}, expected nonzero"
  let _ ← expect (!wroteOutput)
    s!"{label} wrote {output}"
  let lines := (run.stderr.splitOn "\n").filter fun line =>
    !line.trimAscii.toString.isEmpty
  let _ ← expect (lines.length == 1)
    s!"{label} printed {lines.length} nonempty diagnostic lines, expected exactly one: {run.stderr}"
  let diagnostic := (lines[0]?).getD ""
  let missing := required.filter fun part => !diagnostic.contains part
  match missing with
  | [] => pure ()
  | part :: _ =>
    throw s!"{label} diagnostic did not contain {repr part}: {run.stderr}"

/-- Check one refusal invocation whose stderr may span multiple lines: nonzero exit, no output
file, and stderr containing every required fragment. -/
private def expectRefusalMessage (label : String) (output : System.FilePath)
    (run : IO.Process.Output) (wroteOutput : Bool) (required : List String) :
    Except String Unit := do
  let _ ← expect (run.exitCode != 0)
    s!"{label} exited {run.exitCode}, expected nonzero"
  let _ ← expect (!wroteOutput)
    s!"{label} wrote {output}"
  let missing := required.filter fun part => !run.stderr.contains part
  match missing with
  | [] => pure ()
  | part :: _ =>
    throw s!"{label} stderr did not contain {repr part}: {run.stderr}"

/-- Actor: a package consumer invoking the built codegen executable.
Boundary: the codegen CLI over the defer/stream schema and the scratch DeferredSelection
operation, with a fresh temporary output path; an affirmative control invokes the same CLI over
the same schema with DeferredControl and a distinct fresh output path.
Outcome: DEFER1 — the refusal exits nonzero, writes no output, and prints exactly one diagnostic
line containing `@defer` and `shape-changing directive`; the control exits 0 and creates its
output file. -/
private def checkDeferredSelectionRefusal : IO (Except String Unit) := do
  match insertAfterSkipLine (← IO.FS.readFile schemaFixture) deferStreamDeclarations "defer/stream" with
  | .error message => pure (.error message)
  | .ok schemaText =>
    IO.FS.withTempDir fun directory => do
      let schema := directory / "schema.graphql"
      let operation := directory / "deferred_selection.graphql"
      let controlOperation := directory / "deferred_control.graphql"
      let refusedOutput := directory / "GeneratedDeferredSelection.lean"
      let controlOutput := directory / "GeneratedDeferredControl.lean"
      IO.FS.writeFile schema schemaText
      IO.FS.writeFile operation deferredSelectionOperationText
      IO.FS.writeFile controlOperation deferredControlOperationText
      let run ← runCodegen schema.toString operation.toString "DeferredSelection" refusedOutput.toString
        "GeneratedSchema"
      let wroteOutput ← refusedOutput.pathExists
      let controlRun ← runCodegen schema.toString controlOperation.toString "DeferredControl" controlOutput.toString
        "GeneratedSchema"
      let controlWrote ← controlOutput.pathExists
      pure (collect [
        expectDiagnostic "the DeferredSelection invocation" refusedOutput run wroteOutput
          ["@defer", "shape-changing directive"],
        expect (controlRun.exitCode == 0)
          s!"the DeferredControl affirmative control exited {controlRun.exitCode}, expected 0: {controlRun.stderr}",
        expect controlWrote
          s!"the affirmative control exited 0 but wrote no {controlOutput}"
      ])

/-- Actor: a package consumer invoking the built codegen executable.
Boundary: the codegen CLI over the defer/stream schema for two refusals with fresh temporary
output paths — StreamedField and the multi-operation document selecting StreamedSelected whose
unselected fragment carries `@stream` — plus an affirmative control over the same schema with
StreamedControl.
Outcome: STREAM1 — both refusals exit nonzero, write no output, and print exactly one diagnostic
line containing `@stream` and `shape-changing directive`; the control exits 0 and creates its
output file. -/
private def checkStreamedFieldRefusal : IO (Except String Unit) := do
  match insertAfterSkipLine (← IO.FS.readFile schemaFixture) deferStreamDeclarations "defer/stream" with
  | .error message => pure (.error message)
  | .ok schemaText =>
    IO.FS.withTempDir fun directory => do
      let schema := directory / "schema.graphql"
      let fieldOperation := directory / "streamed_field.graphql"
      let selectedOperation := directory / "streamed_selected.graphql"
      let controlOperation := directory / "streamed_control.graphql"
      let fieldOutput := directory / "GeneratedStreamedField.lean"
      let selectedOutput := directory / "GeneratedStreamedSelected.lean"
      let controlOutput := directory / "GeneratedStreamedControl.lean"
      IO.FS.writeFile schema schemaText
      IO.FS.writeFile fieldOperation streamedFieldOperationText
      IO.FS.writeFile selectedOperation streamedSelectedOperationText
      IO.FS.writeFile controlOperation streamedControlOperationText
      let fieldRun ← runCodegen schema.toString fieldOperation.toString "StreamedField" fieldOutput.toString
        "GeneratedSchema"
      let fieldWrote ← fieldOutput.pathExists
      let selectedRun ← runCodegen schema.toString selectedOperation.toString "StreamedSelected" selectedOutput.toString
        "GeneratedSchema"
      let selectedWrote ← selectedOutput.pathExists
      let controlRun ← runCodegen schema.toString controlOperation.toString "StreamedControl" controlOutput.toString
        "GeneratedSchema"
      let controlWrote ← controlOutput.pathExists
      pure (collect [
        expectDiagnostic "the StreamedField invocation" fieldOutput fieldRun fieldWrote
          ["@stream", "shape-changing directive"],
        expectDiagnostic "the StreamedSelected invocation with an unselected @stream fragment"
          selectedOutput selectedRun selectedWrote ["@stream", "shape-changing directive"],
        expect (controlRun.exitCode == 0)
          s!"the StreamedControl affirmative control exited {controlRun.exitCode}, expected 0: {controlRun.stderr}",
        expect controlWrote
          s!"the affirmative control exited 0 but wrote no {controlOutput}"
      ])

/-- Actor: a package consumer invoking the built codegen executable.
Boundary: the codegen CLI over the subscription defer/stream schema and the scratch
SubscribeWithDefer subscription operation, with a fresh temporary output path; an affirmative
control invokes the same CLI over the same schema with SubscribeControl and a distinct fresh
output path.
Outcome: SUBDF1 — the refusal exits nonzero, writes no output, and prints exactly one diagnostic
line containing `@defer` and `shape-changing directive`; the control exits 0, creates its output
file, and declares `namespace Generated_SubscribeControl`. -/
private def checkSubscriptionDeferRefusal : IO (Except String Unit) := do
  match insertAfterSkipLine (← IO.FS.readFile schemaFixture) deferStreamDeclarations "defer/stream" with
  | .error message => pure (.error message)
  | .ok deferStreamSchema =>
    match deriveSubscriptionSchema deferStreamSchema with
    | .error message => pure (.error message)
    | .ok schemaText =>
      IO.FS.withTempDir fun directory => do
        let schema := directory / "schema.graphql"
        let operation := directory / "subscribe_with_defer.graphql"
        let controlOperation := directory / "subscribe_control.graphql"
        let refusedOutput := directory / "GeneratedSubscribeWithDefer.lean"
        let controlOutput := directory / "GeneratedSubscribeControl.lean"
        IO.FS.writeFile schema schemaText
        IO.FS.writeFile operation subscribeWithDeferOperationText
        IO.FS.writeFile controlOperation subscribeControlOperationText
        let run ← runCodegen schema.toString operation.toString "SubscribeWithDefer" refusedOutput.toString
          "GeneratedSubscriptionSchema"
        let wroteOutput ← refusedOutput.pathExists
        let controlRun ← runCodegen schema.toString controlOperation.toString "SubscribeControl" controlOutput.toString
          "GeneratedSubscriptionSchema"
        let controlWrote ← controlOutput.pathExists
        let controlText ← if controlWrote then IO.FS.readFile controlOutput else pure ""
        let controlLines := controlText.splitOn "\n"
        pure (collect [
          expectDiagnostic "the SubscribeWithDefer invocation" refusedOutput run wroteOutput
            ["@defer", "shape-changing directive"],
          expect (controlRun.exitCode == 0)
            s!"the SubscribeControl affirmative control exited {controlRun.exitCode}, expected 0: {controlRun.stderr}",
          expect controlWrote
            s!"the affirmative control exited 0 but wrote no {controlOutput}",
          expect (controlLines.contains "namespace Generated_SubscribeControl")
            "the affirmative control output does not declare the exact line namespace Generated_SubscribeControl"
        ])

/-- Actor: a package consumer invoking the built codegen executable.
Boundary: the codegen CLI over the placement schema for OperationInclude and FragmentInclude, the
variable-directive schema for VariableDirective, and the outside-spec schema for ExperimentalDisable,
each writing to a fresh temporary output path; an affirmative control over the placement schema
with PlacementControl.
Outcome: PLACE1 — the operation and fragment-definition placements are refused with their
placement diagnostics, the variable-definition refusal and outside-spec validation refusal are
preserved, and the control exits 0 and creates its output file. -/
private def checkPlacementRefusals : IO (Except String Unit) := do
  let source ← IO.FS.readFile schemaFixture
  match replaceIncludeDeclaration source placementIncludeDeclaration "placement" with
  | .error message => pure (.error message)
  | .ok placementSchemaText =>
    match insertAfterSkipLine source variableDirectiveDeclaration "variable-directive" with
    | .error message => pure (.error message)
    | .ok variableDirectiveSchemaText =>
      IO.FS.withTempDir fun directory => do
        let placementSchema := directory / "placement_schema.graphql"
        let variableDirectiveSchema := directory / "variable_directive_schema.graphql"
        let outsideSpecSchema := directory / "outside_spec_schema.graphql"
        let operationIncludeOp := directory / "operation_include.graphql"
        let fragmentIncludeOp := directory / "fragment_include.graphql"
        let variableDirectiveOp := directory / "variable_directive.graphql"
        let outsideSpecOp := directory / "outside_spec.graphql"
        let controlOp := directory / "placement_control.graphql"
        let operationIncludeOutput := directory / "GeneratedOperationInclude.lean"
        let fragmentIncludeOutput := directory / "GeneratedFragmentInclude.lean"
        let variableDirectiveOutput := directory / "GeneratedVariableDirective.lean"
        let outsideSpecOutput := directory / "GeneratedExperimentalDisable.lean"
        let controlOutput := directory / "GeneratedPlacementControl.lean"
        IO.FS.writeFile placementSchema placementSchemaText
        IO.FS.writeFile variableDirectiveSchema variableDirectiveSchemaText
        IO.FS.writeFile outsideSpecSchema outsideSpecSchemaText
        IO.FS.writeFile operationIncludeOp operationIncludeOperationText
        IO.FS.writeFile fragmentIncludeOp fragmentIncludeOperationText
        IO.FS.writeFile variableDirectiveOp variableDirectiveOperationText
        IO.FS.writeFile outsideSpecOp outsideSpecOperationText
        IO.FS.writeFile controlOp placementControlOperationText
        let operationRun ← runCodegen placementSchema.toString operationIncludeOp.toString
          "OperationInclude" operationIncludeOutput.toString "GeneratedSchema"
        let operationWrote ← operationIncludeOutput.pathExists
        let fragmentRun ← runCodegen placementSchema.toString fragmentIncludeOp.toString
          "FragmentInclude" fragmentIncludeOutput.toString "GeneratedSchema"
        let fragmentWrote ← fragmentIncludeOutput.pathExists
        let variableRun ← runCodegen variableDirectiveSchema.toString variableDirectiveOp.toString
          "VariableDirective" variableDirectiveOutput.toString "GeneratedSchema"
        let variableWrote ← variableDirectiveOutput.pathExists
        let outsideRun ← runCodegen outsideSpecSchema.toString outsideSpecOp.toString
          "ExperimentalDisable" outsideSpecOutput.toString "ScratchSchema"
        let outsideWrote ← outsideSpecOutput.pathExists
        let controlRun ← runCodegen placementSchema.toString controlOp.toString
          "PlacementControl" controlOutput.toString "GeneratedSchema"
        let controlWrote ← controlOutput.pathExists
        pure (collect [
          expectDiagnostic "the OperationInclude invocation" operationIncludeOutput operationRun operationWrote
            ["@include is not supported at the operation placement"],
          expectDiagnostic "the FragmentInclude invocation" fragmentIncludeOutput fragmentRun fragmentWrote
            ["@include is not supported at the fragment definition placement"],
          expectDiagnostic "the VariableDirective invocation" variableDirectiveOutput variableRun variableWrote
            ["variable $id carries a directive; directives on variable definitions are not supported"],
          expectRefusalMessage "the ExperimentalDisable outside-spec invocation" outsideSpecOutput outsideRun outsideWrote
            ["operation validation failed", "experimental_disableErrorPropagation"],
          expect (controlRun.exitCode == 0)
            s!"the PlacementControl affirmative control exited {controlRun.exitCode}, expected 0: {controlRun.stderr}",
          expect controlWrote
            s!"the affirmative control exited 0 but wrote no {controlOutput}"
        ])

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("DEFER1 @defer on a spread and an inline fragment is refused with the shape-changing diagnostic",
      checkDeferredSelectionRefusal),
    ("STREAM1 @stream on a field, including in an unselected fragment, is refused with the shape-changing diagnostic",
      checkStreamedFieldRefusal),
    ("SUBDF1 @defer in a subscription operation is refused with the shape-changing diagnostic",
      checkSubscriptionDeferRefusal),
    ("PLACE1 unsupported operation/fragment-definition placements are refused with placement diagnostics; variable-definition and outside-spec validation refusals are preserved",
      checkPlacementRefusals)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all directive-refusal checks passed"
  else
    IO.println s!"{failures} directive-refusal check(s) failed"
    IO.Process.exit 1
