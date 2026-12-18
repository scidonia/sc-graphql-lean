/-!
# Tracked missing-operation refusal code generation checks

Actor: a package consumer invoking the built codegen executable.

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked through
`IO.Process.output` from the repository root with its `operation` subcommand and a vocabulary
module argument over the tracked schema `fixtures/codegen/schema.graphql` and the tracked
multi-operation fixture `fixtures/codegen/multi_operation.graphql`, writing to fresh temporary
output paths. An
affirmative control invokes the same executable over the same fixtures with the valid requested
name `SelectedOperation` in the same run.

Every case prints one result and the run exits nonzero when a case does not hold. Build the
executable before running the check. The check writes only into a temporary directory and
reaches no network, clock, or external service.
-/

private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def operationFixture : String := "fixtures/codegen/multi_operation.graphql"
private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"
private def missingRequestedName : String := "NoSuchOperation"
private def validRequestedName : String := "SelectedOperation"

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

/-- Actor: a package consumer invoking the built executable.
Boundary: the codegen CLI over the tracked multi-operation fixture with the missing requested
name `NoSuchOperation` and a fresh temporary output path; an affirmative control invokes the
same CLI over the same tracked fixture with the valid requested name `SelectedOperation` and a
distinct fresh output path.
Outcome: the refusal invocation exits nonzero, writes no output file, and prints exactly one
nonempty diagnostic line on stderr naming the requested name and the missing-operation refusal;
the control invocation exits 0, creates its output file declaring `namespace
Generated_SelectedOperation`, proving the `pathExists` detector finds a written output when one
should exist. -/
private def checkTrackedRefusal : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let controlOutput := directory / "GeneratedSelectedOperation.lean"
    let refusedOutput := directory / "GeneratedNoSuchOperation.lean"
    let controlRun ← runCodegen schemaFixture operationFixture validRequestedName
      controlOutput.toString "GeneratedSchema"
    let controlWrote ← controlOutput.pathExists
    let controlModuleText ← if controlWrote then IO.FS.readFile controlOutput else pure ""
    let refusedRun ← runCodegen schemaFixture operationFixture missingRequestedName
      refusedOutput.toString "GeneratedSchema"
    let refusedWrote ← refusedOutput.pathExists
    pure do
      let _ ← expect (refusedRun.exitCode != 0)
        "the CLI accepted a missing requested operation name with exit 0"
      let _ ← expect (!refusedWrote)
        s!"the CLI wrote {refusedOutput} for a missing requested operation name"
      let lines := (refusedRun.stderr.splitOn "\n").filter fun line =>
        !line.trimAscii.toString.isEmpty
      let _ ← expect (lines.length == 1)
        s!"expected exactly one nonempty diagnostic line, got {lines.length}: {refusedRun.stderr}"
      let diagnostic := (lines[0]?).getD ""
      let _ ← expect (diagnostic.contains "declares no operation named")
        s!"the diagnostic was not the missing-operation refusal: {refusedRun.stderr}"
      let _ ← expect (diagnostic.contains missingRequestedName)
        s!"the diagnostic did not name the requested operation {missingRequestedName}: {refusedRun.stderr}"
      let _ ← expect (controlRun.exitCode == 0)
        s!"the affirmative control exited {controlRun.exitCode}, expected 0: {controlRun.stderr}"
      let _ ← expect controlWrote
        s!"the affirmative control exited 0 but wrote no {controlOutput}"
      let controlLines := controlModuleText.splitOn "\n"
      expect (controlLines.contains "namespace Generated_SelectedOperation")
        "the affirmative control output does not declare the exact line namespace Generated_SelectedOperation"

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("REFUSE-TRACKED1 the tracked multi-operation fixture refuses a missing requested name with no output",
      checkTrackedRefusal)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all tracked refusal checks passed"
  else
    IO.println s!"{failures} tracked refusal check(s) failed"
    IO.Process.exit 1
