import CodegenCorpus.Corpus
import CodegenCorpus.Classify

/-!
# `CodegenCorpus.Compile`

The representative-sample compile stage: after the classification sweeps, a deterministic sample
of the render-success cases is compiled with the repository toolchain.

The render-success cases are taken in sorted case-id order. When there are at most
`compileSampleLimit` (8) successes, every success is sampled. When there are more, exactly 8 are
sampled, at indices `i * (count - 1) / 7` for `i = 0, ..., 7`, which spreads the sample across the
sorted list and always includes the first and last successes.

Each sampled case is written to its own subdirectory under the system temp directory: the
shared vocabulary module as `GeneratedVocabulary.lean` and the operation module as
`sample_<i>.lean`. The vocabulary module is compiled first with `LEAN_PATH` set to the built
library directories `.lake/build/lib/lean`, `.lake/packages/http/.lake/build/lib/lean`, and
`codegen/.lake/build/lib/lean`, then the operation module is compiled with the sample directory
prepended to that `LEAN_PATH`. Each compile is bounded
at 120 seconds; a timeout, a spawn failure, or a nonzero compiler exit is reported as a compile
failure rather than a crash. The temporary directory is removed after the stage on every failure
path the check controls, and nothing is written into the repository.
-/

namespace CodegenCorpus

/-- The maximum number of render-success modules compiled by the sample stage. -/
def compileSampleLimit : Nat := 8

/-- The per-compile timeout in milliseconds. -/
def compileTimeoutMs : Nat := 120000

/-- The maximum number of characters of a compiler diagnostic kept in the summary. -/
def compileDiagnosticLimit : Nat := 300

inductive CompileOutcome where
  | ok
  | failed (diagnostic : String)
deriving Repr, BEq

structure CompileCaseResult where
  caseId : String
  outcome : CompileOutcome
deriving Repr, BEq

structure CompileReport where
  reportText : String
  sampled : Nat
  ok : Nat
  failed : Nat
deriving Repr

private def stringLt (a b : String) : Bool :=
  match compare a b with
  | .lt => true
  | _ => false

private def isSuccess (result : CaseResult) : Bool :=
  match result.outcome with
  | .success => true
  | _ => false

/-- Select the deterministic compile sample from the case results: the render-success cases in
sorted case-id order, all of them when there are at most `compileSampleLimit`, otherwise exactly
`compileSampleLimit` evenly spread entries including the first and the last. -/
def selectCompileSample (results : Array CaseResult) : Array CaseResult :=
  let successes := (results.filter isSuccess).qsort (fun a b => stringLt a.caseId b.caseId)
  let count := successes.size
  let limit := compileSampleLimit
  if count <= limit then
    successes
  else if limit <= 1 then
    successes.extract 0 1
  else Id.run do
    let mut sample : Array CaseResult := #[]
    for i in [:limit] do
      let index := i * (count - 1) / (limit - 1)
      if let some result := successes[index]? then
        sample := sample.push result
    return sample

private def pathJoin (dir : System.FilePath) (name : String) : System.FilePath :=
  System.FilePath.mk (dir.toString ++ "/" ++ name)

private def sanitizeDiagnostic (workDir : System.FilePath) (text : String) : String :=
  let stripped := text.replace (workDir.toString ++ "/") ""
  let normalized := (stripped.replace "\r" "\\r").replace "\n" "\\n"
  let trimmed := (String.trimAscii normalized).toString
  if trimmed.length > compileDiagnosticLimit then
    (trimmed.take compileDiagnosticLimit).toString ++ "..."
  else
    trimmed

private partial def awaitPromise {α : Type} (promise : IO.Promise α) (deadline : Nat) :
    IO Bool := do
  if ← promise.isResolved then
    return true
  if (← IO.monoMsNow) >= deadline then
    return false
  IO.sleep 20
  awaitPromise promise deadline

private def leanPathEntries : List String :=
  [".lake/build/lib/lean", ".lake/packages/http/.lake/build/lib/lean",
    "codegen/.lake/build/lib/lean"]

private def leanBuildPrerequisite : IO (Except String String) := do
  let root ← IO.currentDir
  let mut entries : Array String := #[]
  for entry in leanPathEntries do
    let dir := pathJoin root entry
    if !(← dir.isDir) then
      return .error
        s!"compile prerequisites missing: Lean library directory {dir.toString} does not exist; run `lake build` and `lake -d codegen build` from the repository root"
    entries := entries.push dir.toString
  let responseOlean := pathJoin (pathJoin root ".lake/build/lib/lean") "GraphQL/Response.olean"
  if !(← responseOlean.pathExists) then
    return .error
      s!"compile prerequisites missing: {responseOlean.toString} does not exist; run `lake build` from the repository root"
  let httpValueOlean :=
    pathJoin (pathJoin root ".lake/packages/http/.lake/build/lib/lean") "Http/Value.olean"
  if !(← httpValueOlean.pathExists) then
    return .error
      s!"compile prerequisites missing: {httpValueOlean.toString} does not exist; run `lake build` from the repository root"
  pure (.ok (String.intercalate ":" entries.toList))

private def runLean (workDir : System.FilePath) (sourceName oleanName leanPath : String) :
    IO CompileOutcome := do
  let stdio : IO.Process.StdioConfig := {
    stdin := .null
    stdout := .piped
    stderr := .piped
  }
  let args : IO.Process.SpawnArgs := {
    toStdioConfig := stdio
    cmd := "lean"
    args := #[sourceName, "-o", oleanName]
    cwd := some workDir
    env := #[("LEAN_PATH", some leanPath)]
  }
  let child ← IO.Process.spawn args
  let stdoutTask ← IO.asTask child.stdout.readToEnd
  let stderrTask ← IO.asTask child.stderr.readToEnd
  let promise ← IO.Promise.new (α := Except String (UInt32 × String × String))
  let _ ← IO.asTask do
    try
      let code ← child.wait
      let out := match stdoutTask.get with
        | .ok text => text
        | .error _ => ""
      let err := match stderrTask.get with
        | .ok text => text
        | .error _ => ""
      promise.resolve (.ok (code, out, err))
    catch error =>
      promise.resolve (.error s!"lean process failed: {error}")
  let deadline := (← IO.monoMsNow) + compileTimeoutMs
  let resolved ← awaitPromise promise deadline
  if resolved then
    match (promise.result?).get with
    | some (.ok (code, out, err)) =>
      if code == 0 then
        pure .ok
      else
        let raw := (String.trimAscii (out ++ err)).toString
        let text := if raw.isEmpty then s!"lean exited with code {code}" else raw
        pure (.failed (sanitizeDiagnostic workDir text))
    | some (.error message) =>
      pure (.failed (sanitizeDiagnostic workDir message))
    | none =>
      pure (.failed "lean process produced no result")
  else
    match ← (try child.kill; pure (Except.ok ()) catch error => pure (.error error.toString)) with
    | .ok () =>
      let _ := (promise.result?).get
      pure (.failed s!"compile timed out after {compileTimeoutMs / 1000} s")
    | .error message =>
      pure (.failed
        s!"compile timed out after {compileTimeoutMs / 1000} s; could not kill compiler process: {message}")

private def compileOne (workDir : System.FilePath) (leanPath : String) (index : Nat)
    (result : CaseResult) : IO CompileCaseResult := do
  match result.rendered, result.renderedVocabulary with
  | none, _ =>
    pure { caseId := result.caseId,
           outcome := .failed "render success carries no rendered module source" }
  | some _, none =>
    pure { caseId := result.caseId,
           outcome := .failed "render success carries no rendered vocabulary module source" }
  | some source, some vocabulary =>
    let sampleDir := pathJoin workDir s!"sample_{index}"
    let vocabularySourceName := "GeneratedVocabulary.lean"
    let vocabularyOleanName := "GeneratedVocabulary.olean"
    let sourceName := s!"sample_{index}.lean"
    let oleanName := s!"sample_{index}.olean"
    let outcome ←
      try
        IO.FS.createDir sampleDir
        IO.FS.writeFile (pathJoin sampleDir vocabularySourceName) vocabulary
        IO.FS.writeFile (pathJoin sampleDir sourceName) source
        match ← runLean sampleDir vocabularySourceName vocabularyOleanName leanPath with
        | .ok =>
          let operationLeanPath := sampleDir.toString ++ ":" ++ leanPath
          runLean sampleDir sourceName oleanName operationLeanPath
        | .failed diagnostic =>
          pure (.failed diagnostic)
      catch error =>
        pure (.failed (sanitizeDiagnostic workDir s!"could not run compiler: {error}"))
    pure { caseId := result.caseId, outcome := outcome }

private def createTempDir : IO (Except String System.FilePath) := do
  try
    let (_, tempPath) ← IO.FS.createTempFile
    IO.FS.removeFile tempPath
    IO.FS.createDir tempPath
    pure (.ok tempPath)
  catch error =>
    pure (.error s!"could not create temporary compile directory: {error}")

private def removeTempDir (workDir : System.FilePath) : IO (Except String Unit) := do
  try
    IO.FS.removeDirAll workDir
    pure (.ok ())
  catch error =>
    pure (.error s!"could not remove temporary compile directory: {error}")

private def renderCompileSection (results : Array CompileCaseResult) (successCount : Nat) : String :=
  Id.run do
    let okCount := results.foldl (init := 0) fun count result =>
      match result.outcome with
      | .ok => count + 1
      | .failed _ => count
    let failedCount := results.size - okCount
    let mut lines : Array String := #[]
    lines := lines.push
      s!"Compile sample (selected {results.size} of {successCount} render successes):"
    for result in results do
      match result.outcome with
      | .ok =>
        lines := lines.push s!"  {result.caseId} | compile=ok"
      | .failed diagnostic =>
        lines := lines.push s!"  {result.caseId} | compile=failed | diagnostic={diagnostic}"
    lines := lines.push
      s!"Compile totals: sampled {results.size}, ok {okCount}, failed {failedCount}"
    return String.intercalate "\n" lines.toList

/-- Compile the deterministic sample of render-success modules and return the compile section
plus its counts. A missing Lean library prerequisite or an unremovable temporary directory is
returned as an error string; per-module compile failures are recorded in the report. -/
def runCompileSample (results : Array CaseResult) : IO (Except String CompileReport) := do
  let sample := selectCompileSample results
  let successCount := (results.filter isSuccess).size
  match ← leanBuildPrerequisite with
  | .error message =>
    pure (.error message)
  | .ok leanPath =>
    match ← createTempDir with
    | .error message =>
      pure (.error message)
    | .ok workDir =>
      try
        let mut compiled : Array CompileCaseResult := #[]
        let mut i := 0
        for result in sample do
          compiled := compiled.push (← compileOne workDir leanPath i result)
          i := i + 1
        let okCount := compiled.foldl (init := 0) fun count result =>
          match result.outcome with
          | .ok => count + 1
          | .failed _ => count
        let report := {
          reportText := renderCompileSection compiled successCount
          sampled := compiled.size
          ok := okCount
          failed := compiled.size - okCount
        }
        match ← removeTempDir workDir with
        | .error message => pure (.error message)
        | .ok () => pure (.ok report)
      catch error =>
        let _ ← removeTempDir workDir
        pure (.error s!"compile stage failed: {error}")

end CodegenCorpus
