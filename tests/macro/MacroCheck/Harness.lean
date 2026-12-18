import Lean

/-!
# `MacroCheck.Harness`

Shared helpers for the gql-macro check executable: case reporting and assertions, tracked-fixture
paths and reads, temporary-directory helpers, captured-output process spawning with a default
120-second timeout, `LEAN_PATH` assembly for spawned `lean` children, compilation of tracked
schema and vocabulary fixtures, codec module generation through `schema-module-gen`, and timing
measurement.

Each scenario module `MacroCheck.C<n>` exports `def cases : IO (Array CaseResult)`.
`Main` gathers those arrays and calls `reportCases`, which prints one result line per case and
returns the process exit code. The check runs from the repository root so every tracked fixture
is read by its relative path; scratch files go to an OS temporary directory and are removed on
every controlled path.

`runProcess` spawns an executable directly with captured stdout and stderr and a 120-second
timeout by default; a timeout, a spawn failure, or a missing build prerequisite is returned as an
error string rather than thrown. `runLeanFile` returns captured output for any exit code;
`compileLean` and `runLeanProgram` treat nonzero exits as error strings carrying a sanitized
diagnostic. `leanLibraryPath` requires the built root `GraphQL` library, the built `codegen`
library, the built `meta` library (including `SchemaModule.Facts` and `GqlMacro`), and the built
`http` dependency library, reporting the exact build command when a directory or `.olean` is
missing. Compiling and running Lean sources puts the scratch working directory and any extra
directories first on `LEAN_PATH`, followed by the built root, `codegen`, `meta`, and `http`
libraries. `compileTrackedModule` copies a tracked module into the scratch directory before
compiling it, and `generateCodecModule`/`generateGitHubSchemaModule` invoke
`meta/.lake/build/bin/schema-module-gen` and compile the generated module there.
-/

namespace MacroCheck

/-! ## Case reporting -/

/-- One scenario case: its printed label and its outcome. -/
structure CaseResult where
  /-- The one-line case label printed before the outcome. -/
  name : String
  /-- The case's outcome; `.error` carries the failed assertion or setup failure. -/
  outcome : Except String Unit
deriving Repr

/-- Run one case body, turning an IO exception into a failed case rather than aborting the run. -/
def runCase (name : String) (body : IO (Except String Unit)) : IO CaseResult := do
  try
    let outcome ← body
    pure { name := name, outcome := outcome }
  catch error =>
    pure { name := name, outcome := .error s!"check threw: {error}" }

/-- Wrap a pure case body in a `CaseResult`. -/
def pureCase (name : String) (body : Except String Unit) : CaseResult :=
  { name := name, outcome := body }

/-- Print one `ok` or `FAIL` line per case and return the process exit code: 0 when every case
succeeded, 1 otherwise. -/
def reportCases (cases : Array CaseResult) : IO UInt32 := do
  let mut failures := 0
  for case in cases do
    match case.outcome with
    | .ok () => IO.println s!"ok   {case.name}"
    | .error message =>
        failures := failures + 1
        IO.println s!"FAIL {case.name}: {message}"
  if failures == 0 then
    IO.println s!"all {cases.size} gql-macro check case(s) passed"
    pure 0
  else
    IO.println s!"{failures} of {cases.size} gql-macro check case(s) failed"
    pure 1

/-! ## Assertions -/

/-- Assert `condition`; a false condition fails with `what`. -/
def expectTrue (what : String) (condition : Bool) : Except String Unit :=
  if condition then
    .ok ()
  else
    .error s!"{what}: the condition was false"

/-- Assert `actual = expected` for a type with decidable equality. -/
def expectEq {α : Type} [DecidableEq α] [Repr α] (what : String) (actual expected : α) :
    Except String Unit :=
  if actual = expected then
    .ok ()
  else
    .error s!"{what}: observed {repr actual}, expected {repr expected}"

/-- Assert `actual == expected` for a type with boolean equality. -/
def expectBEq {α : Type} [BEq α] [Repr α] (what : String) (actual expected : α) :
    Except String Unit :=
  if actual == expected then
    .ok ()
  else
    .error s!"{what}: observed {repr actual}, expected {repr expected}"

/-- Whether `haystack` contains `needle` as a contiguous substring. -/
def containsSubstring (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-! ## Tracked fixture paths and reads -/

/-- The fixture SDL schema, relative to the repository root. -/
def fixtureSchemaPath : String := "fixtures/codegen/schema.graphql"

/-- The tracked fixture operation document, relative to the repository root. -/
def eventOperationPath : String := "fixtures/codegen/get_event.graphql"

/-- The tracked fixture scalar-mapping spec, relative to the repository root. -/
def scalarMappingPath : String := "fixtures/codegen/scalar-mapping.json"

/-- The published GitHub SDL schema fixture, relative to the repository root. -/
def githubSchemaPath : String := "fixtures/codegen/github-schema.graphql"

/-- The tracked GitHub repository-issues operation fixture, relative to the repository root. -/
def githubRepositoryIssuesPath : String := "fixtures/codegen/github_repository_issues.graphql"

/-- The tracked GitHub scalar-mapping spec, relative to the repository root. -/
def githubScalarsPath : String := "fixtures/codegen/github-scalars.json"

/-- The tracked generated fixture schema module, relative to the repository root. -/
def fixtureSchemaModulePath : String := "fixtures/schema-module/FixtureSchema.lean"

/-- The tracked fixture vocabulary module, relative to the repository root. -/
def vocabularyModulePath : String := "fixtures/codegen/GeneratedSchema.lean"

/-- The tracked GitHub fixture vocabulary module, relative to the repository root. -/
def githubVocabularyModulePath : String := "fixtures/codegen/GeneratedGitHubSchema.lean"

/-- The built generator executable, relative to the repository root. -/
def generatorBinaryPath : String := "meta/.lake/build/bin/schema-module-gen"

/-- Read a tracked fixture as UTF-8 text, reporting an unreadable file as an error. -/
def readFixture (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch error =>
    pure (.error s!"could not read fixture {path}: {error}")

/-- Read a tracked fixture as bytes, reporting an unreadable file as an error. -/
def readFixtureBytes (path : String) : IO (Except String ByteArray) := do
  try
    pure (.ok (← IO.FS.readBinFile path))
  catch error =>
    pure (.error s!"could not read fixture {path}: {error}")

/-! ## Temporary directories -/

/-- Join `name` onto `dir` with a forward slash. -/
def pathJoin (dir : System.FilePath) (name : String) : System.FilePath :=
  System.FilePath.mk (dir.toString ++ "/" ++ name)

/-- Create a fresh temporary directory under the OS temporary directory. -/
def createTempDir : IO (Except String System.FilePath) := do
  try
    let (_, tempPath) ← IO.FS.createTempFile
    IO.FS.removeFile tempPath
    IO.FS.createDir tempPath
    pure (.ok tempPath)
  catch error =>
    pure (.error s!"could not create temporary directory: {error}")

/-- Remove a temporary directory and everything under it. -/
def removeTempDir (dir : System.FilePath) : IO (Except String Unit) := do
  try
    IO.FS.removeDirAll dir
    pure (.ok ())
  catch error =>
    pure (.error s!"could not remove temporary directory {dir.toString}: {error}")

/-- Run `body` with a fresh temporary directory and remove it on both the success and exception
paths. A cleanup failure after a successful body is thrown so the scratch directory is never
silently left behind. -/
def withTempDir {α : Type} (body : System.FilePath → IO α) : IO α := do
  match ← createTempDir with
  | .error message => throw (IO.userError message)
  | .ok dir =>
      try
        let result ← body dir
        match ← removeTempDir dir with
        | .error message => throw (IO.userError message)
        | .ok () => pure result
      catch error =>
        let _ ← removeTempDir dir
        throw error

/-! ## Process helpers -/

/-- The default per-process timeout in milliseconds. -/
def processTimeoutMs : Nat := 120000

/-- Captured output of one finished process. -/
structure ProcessOutput where
  /-- The process exit code. -/
  exitCode : UInt32
  /-- Captured standard output. -/
  stdout : String
  /-- Captured standard error. -/
  stderr : String
deriving Repr, BEq

private partial def awaitPromise {α : Type} (promise : IO.Promise α) (deadline : Nat) :
    IO Bool := do
  if ← promise.isResolved then
    return true
  if (← IO.monoMsNow) >= deadline then
    return false
  IO.sleep 20
  awaitPromise promise deadline

private def diagnosticLimit : Nat := 500

/-- Collapse a child diagnostic to a bounded single line with the work directory stripped. -/
def sanitizeDiagnostic (workDir : System.FilePath) (text : String) : String :=
  let stripped := text.replace (workDir.toString ++ "/") ""
  let normalized := (stripped.replace "\r" "\\r").replace "\n" "\\n"
  let trimmed := (String.trimAscii normalized).toString
  if trimmed.length > diagnosticLimit then
    (trimmed.take diagnosticLimit).toString ++ "..."
  else
    trimmed

/-- Spawn `cmd` with `args`, captured stdout and stderr, an optional working directory and
environment, and a timeout that kills the child. A spawn failure or timeout is an error string; a
nonzero exit is returned in `ProcessOutput`. -/
def runProcess (what cmd : String) (args : Array String)
    (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[])
    (timeoutMs : Nat := processTimeoutMs) : IO (Except String ProcessOutput) := do
  let stdio : IO.Process.StdioConfig := {
    stdin := .null
    stdout := .piped
    stderr := .piped
  }
  let spawnArgs : IO.Process.SpawnArgs := {
    toStdioConfig := stdio
    cmd := cmd
    args := args
    cwd := cwd
    env := env
  }
  let spawned ← try
      pure (Except.ok (← IO.Process.spawn spawnArgs))
    catch error =>
      pure (Except.error s!"{what}: could not start `{cmd}`: {error}")
  match spawned with
  | .error message => pure (.error message)
  | .ok child => do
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
          promise.resolve (.error s!"{what}: process failed: {error}")
      let deadline := (← IO.monoMsNow) + timeoutMs
      if ← awaitPromise promise deadline then
        match (promise.result?).get with
        | some (.ok (code, out, err)) =>
            pure (.ok { exitCode := code, stdout := out, stderr := err })
        | some (.error message) => pure (.error message)
        | none => pure (.error s!"{what}: process produced no result")
      else
        let killResult : Except String Unit ← try
          child.kill
          pure (.ok ())
          catch error =>
            pure (.error error.toString)
        match killResult with
        | .ok () =>
            let _ := (promise.result?).get
            pure (.error s!"{what}: process timed out after {timeoutMs / 1000} s")
        | .error message =>
            pure (.error s!"{what}: process timed out after {timeoutMs / 1000} s; could not kill process: {message}")

/-! ## Lean library path and spawners -/

/-- The `LEAN_PATH` value for spawning `lean` from the repository root: the extra scratch
directories first, then the built root library, the built `codegen` library, the built `meta`
library, and the built `http` dependency library. Fails with a diagnostic naming the missing
build command when a required library or `.olean` is absent. -/
def leanLibraryPath (extra : List String := []) : IO (Except String String) := do
  let root ← IO.currentDir
  let rootLib := pathJoin root ".lake/build/lib/lean"
  let codegenLib := pathJoin root "codegen/.lake/build/lib/lean"
  let metaLib := pathJoin root "meta/.lake/build/lib/lean"
  let httpLib := pathJoin root ".lake/packages/http/.lake/build/lib/lean"
  if !(← rootLib.isDir) then
    return .error s!"compile prerequisites missing: Lean library directory {rootLib.toString} does not exist; run `lake build` from the repository root"
  let rootTypeOlean := pathJoin rootLib "GraphQL/Schema/Type.olean"
  if !(← rootTypeOlean.pathExists) then
    return .error s!"compile prerequisites missing: {rootTypeOlean.toString} does not exist; run `lake build` from the repository root"
  if !(← codegenLib.isDir) then
    return .error s!"compile prerequisites missing: Lean library directory {codegenLib.toString} does not exist; run `lake -d codegen build` from the repository root"
  let codegenModelOlean := pathJoin codegenLib "Codegen/Model.olean"
  if !(← codegenModelOlean.pathExists) then
    return .error s!"compile prerequisites missing: {codegenModelOlean.toString} does not exist; run `lake -d codegen build` from the repository root"
  if !(← metaLib.isDir) then
    return .error s!"compile prerequisites missing: Lean library directory {metaLib.toString} does not exist; run `lake -d meta build` from the repository root"
  let factsOlean := pathJoin metaLib "SchemaModule/Facts.olean"
  if !(← factsOlean.pathExists) then
    return .error s!"compile prerequisites missing: {factsOlean.toString} does not exist; run `lake -d meta build` from the repository root"
  let macroOlean := pathJoin metaLib "GqlMacro.olean"
  if !(← macroOlean.pathExists) then
    return .error s!"compile prerequisites missing: {macroOlean.toString} does not exist; run `lake -d meta build` from the repository root"
  if !(← httpLib.isDir) then
    return .error s!"compile prerequisites missing: Lean library directory {httpLib.toString} does not exist; run `lake build` from the repository root"
  let httpValueOlean := pathJoin httpLib "Http/Value.olean"
  if !(← httpValueOlean.pathExists) then
    return .error s!"compile prerequisites missing: {httpValueOlean.toString} does not exist; run `lake build` from the repository root"
  let entries :=
    (extra ++ [rootLib.toString, codegenLib.toString, metaLib.toString, httpLib.toString])
  pure (.ok (String.intercalate ":" entries))

/-- Spawn `lean sourceName` in `workDir`, returning the captured output for any exit code. A
spawn failure, timeout, or missing build prerequisite is an error string. -/
def runLeanFile (workDir : System.FilePath) (sourceName : String)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) := do
  match ← leanLibraryPath (workDir.toString :: extraLeanPath) with
  | .error message => pure (.error message)
  | .ok leanPath =>
      runProcess s!"lean {sourceName}" "lean" #[sourceName] (some workDir)
        #[("LEAN_PATH", some leanPath)] timeoutMs

/-- Compile `sourceName` with `lean` to `oleanName` in `workDir`, with the scratch directory and
`extraLeanPath` ahead of the built libraries on `LEAN_PATH`. A nonzero compiler exit or timeout is
an error string carrying the sanitized diagnostic. -/
def compileLean (workDir : System.FilePath) (sourceName oleanName : String)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) := do
  match ← leanLibraryPath (workDir.toString :: extraLeanPath) with
  | .error message => pure (.error message)
  | .ok leanPath =>
      match ← runProcess s!"compile {sourceName}" "lean" #[sourceName, "-o", oleanName]
          (some workDir) #[("LEAN_PATH", some leanPath)] timeoutMs with
      | .error message => pure (.error message)
      | .ok output =>
          if output.exitCode == 0 then
            pure (.ok output)
          else
            let raw := (String.trimAscii (output.stdout ++ output.stderr)).toString
            let text := if raw.isEmpty then s!"lean exited with code {output.exitCode}" else raw
            pure (.error (sanitizeDiagnostic workDir text))

/-- Run the Lean source `sourceName` with `lean --run` in `workDir`. A nonzero exit or timeout is
an error string; on success the captured stdout and stderr are returned. -/
def runLeanProgram (workDir : System.FilePath) (sourceName : String)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) := do
  match ← leanLibraryPath (workDir.toString :: extraLeanPath) with
  | .error message => pure (.error message)
  | .ok leanPath =>
      match ← runProcess s!"run {sourceName}" "lean" #["--run", sourceName]
          (some workDir) #[("LEAN_PATH", some leanPath)] timeoutMs with
      | .error message => pure (.error message)
      | .ok output =>
          if output.exitCode == 0 then
            pure (.ok output)
          else
            let raw := (String.trimAscii (output.stdout ++ output.stderr)).toString
            let text := if raw.isEmpty then s!"lean exited with code {output.exitCode}" else raw
            pure (.error (sanitizeDiagnostic workDir text))

/-! ## Fixture compilation and codec generation -/

/-- Copy a tracked fixture module into `workDir` under `moduleName`, then compile it to
`<moduleName>.olean` there. -/
def compileTrackedModule (workDir : System.FilePath) (fixturePath moduleName : String)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) := do
  let sourceName := moduleName ++ ".lean"
  let oleanName := moduleName ++ ".olean"
  let target := pathJoin workDir sourceName
  match ← readFixture fixturePath with
  | .error message => pure (.error message)
  | .ok source =>
      let writeResult : Except String Unit ← try
        IO.FS.writeFile target source
        pure (.ok ())
        catch error =>
          pure (.error s!"could not write scratch module {target.toString}: {error}")
      match writeResult with
      | .error message => pure (.error message)
      | .ok () => compileLean workDir sourceName oleanName extraLeanPath timeoutMs

/-- Compile the tracked fixture schema module into `workDir`. -/
def compileFixtureSchemaModule (workDir : System.FilePath)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) :=
  compileTrackedModule workDir fixtureSchemaModulePath "FixtureSchema" extraLeanPath timeoutMs

/-- Compile the tracked fixture vocabulary module into `workDir`. -/
def compileVocabularyModule (workDir : System.FilePath)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) :=
  compileTrackedModule workDir vocabularyModulePath "GeneratedSchema" extraLeanPath timeoutMs

/-- Compile the tracked GitHub vocabulary module into `workDir`. -/
def compileGitHubVocabularyModule (workDir : System.FilePath)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) :=
  compileTrackedModule workDir githubVocabularyModulePath "GeneratedGitHubSchema"
    extraLeanPath timeoutMs

/-- Run the built `schema-module-gen` executable with `args` from the repository root. A missing
binary is an error naming the build command; a nonzero exit is returned in `ProcessOutput`. -/
def runGenerator (args : Array String) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) := do
  let binary := System.FilePath.mk generatorBinaryPath
  if !(← binary.pathExists) then
    return .error s!"generator prerequisite missing: {generatorBinaryPath} does not exist; run `lake -d meta build` from the repository root"
  runProcess "schema-module-gen" generatorBinaryPath args none #[] timeoutMs

/-- Generate a codec module with `schema-module-gen` from `mode` (`sdl` or `introspection`) and
`inputPath`, writing `<workDir>/<moduleName>.lean` with namespace `moduleName`, then compile it
to `<moduleName>.olean` in `workDir`. -/
def generateCodecModule (workDir : System.FilePath) (mode inputPath moduleName : String)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String Unit) := do
  let outputPath := (pathJoin workDir (moduleName ++ ".lean")).toString
  match ← runGenerator #[mode, inputPath, outputPath, moduleName] timeoutMs with
  | .error message => pure (.error message)
  | .ok output =>
      if output.exitCode != 0 then
        let raw := (String.trimAscii (output.stdout ++ output.stderr)).toString
        let text := if raw.isEmpty then s!"schema-module-gen exited with code {output.exitCode}" else raw
        pure (.error (sanitizeDiagnostic workDir text))
      else
        match ← compileLean workDir (moduleName ++ ".lean") (moduleName ++ ".olean")
            extraLeanPath timeoutMs with
        | .error message => pure (.error message)
        | .ok _ => pure (.ok ())

/-- Generate and compile the GitHub codec module `GithubSchema` into `workDir` from the tracked
GitHub SDL fixture. -/
def generateGitHubSchemaModule (workDir : System.FilePath)
    (extraLeanPath : List String := []) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String Unit) :=
  generateCodecModule workDir "sdl" githubSchemaPath "GithubSchema" extraLeanPath timeoutMs

/-! ## Timing -/

/-- Run `action` and return its result with the elapsed milliseconds measured by
`IO.monoMsNow`. `IO.monoMsNow` bounds spawned processes and measures reported costs; cost
timing never affects assertions. -/
def timed {α : Type} (action : IO α) : IO (α × Nat) := do
  let start ← IO.monoMsNow
  let value ← action
  let finish ← IO.monoMsNow
  pure (value, finish - start)

end MacroCheck
