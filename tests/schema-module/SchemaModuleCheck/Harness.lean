import GraphQL.Schema.SDL
import GraphQL.Schema.Introspection
import GraphQL.Language.Located
import GraphQL.Validation
import SchemaModule.Facts
import Lean.Data.Json

/-!
# `SchemaModuleCheck.Harness`

Shared helpers for the schema-module check executable: case reporting, tracked-fixture reads,
schema and operation parsing, validation-agreement comparison, codec round-trip checks,
temporary-directory and process helpers, and the `lean` compile/run spawners used by the
generator and generated-module scenarios.

Each scenario module `SchemaModuleCheck.C<n>` exports `def cases : IO (Array CaseResult)`.
`SchemaModuleCheck.Main` gathers those arrays and calls `reportCases`, which prints one result
line per case and returns the process exit code. The check runs from the repository root so
every tracked fixture is read by its relative path; scratch files go to an OS temporary
directory and are removed on every controlled path.

The process helpers spawn executables directly with captured stdout and stderr and a 120-second
timeout by default, following the codegen-corpus compile stage: a timeout, a spawn failure, or a
missing build prerequisite is reported as an error string, not a crash. Compiling and running
Lean sources puts the built root and `meta` libraries on `LEAN_PATH`, followed by the working
directory and any extra directories the caller passes.
-/

namespace SchemaModuleCheck

open Lean (Json)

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
    IO.println s!"all {cases.size} schema-module check case(s) passed"
    pure 0
  else
    IO.println s!"{failures} of {cases.size} schema-module check case(s) failed"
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

/-! ## Tracked fixture paths and reads -/

/-- The fixture SDL schema, relative to the repository root. -/
def fixtureSchemaPath : String := "fixtures/codegen/schema.graphql"

/-- The tracked service-neutral introspection JSON fixture, relative to the repository root. -/
def serviceNeutralIntrospectionPath : String :=
  "fixtures/schema/introspection/service-neutral.json"

/-- The tracked service-neutral SDL twin fixture, relative to the repository root. -/
def serviceNeutralSDLPath : String :=
  "fixtures/schema/introspection/service-neutral.graphql"

/-- The published GitHub SDL schema fixture, relative to the repository root. -/
def githubSchemaPath : String := "fixtures/codegen/github-schema.graphql"

/-- The tracked GitHub repository-issues operation fixture, relative to the repository root. -/
def githubRepositoryIssuesPath : String :=
  "fixtures/codegen/github_repository_issues.graphql"

/-- The tracked GitHub create-issue operation fixture, relative to the repository root. -/
def githubCreateIssuePath : String := "fixtures/codegen/github_create_issue.graphql"

/-- The tracked generated fixture schema module, relative to the repository root. -/
def fixtureSchemaModulePath : String := "fixtures/schema-module/FixtureSchema.lean"

/-- The tracked generated service-neutral schema module, relative to the repository root. -/
def serviceNeutralSchemaModulePath : String :=
  "fixtures/schema-module/ServiceNeutralSchema.lean"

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

/-! ## Parsing and validation -/

/-- Parse SDL source into a schema, reporting the labelled parse position on failure. -/
def parseSDL (what source : String) : Except String GraphQL.Schema.Schema :=
  match GraphQL.Schema.SDL.parse source with
  | .ok schema => .ok schema
  | .error error =>
      .error s!"{what}: SDL parse failed at {error.position.line}:{error.position.column}: {error.message}"

/-- Parse an introspection JSON document and convert it into a schema, reporting the labelled
JSON or conversion error on failure. -/
def parseIntrospectionJSON (what source : String) : Except String GraphQL.Schema.Schema :=
  match Json.parse source with
  | .error message =>
      .error s!"{what}: introspection JSON parse failed: {message}"
  | .ok json =>
      match GraphQL.Schema.Introspection.fromIntrospection json with
      | .ok schema => .ok schema
      | .error error =>
          .error s!"{what}: introspection conversion failed: {error.message}"

/-- Parse an executable operation source into a located document, reporting the labelled parse
position on failure. -/
def parseOperation (what source : String) :
    Except String GraphQL.Language.LocatedDocument :=
  match GraphQL.Language.parseLocated source with
  | .ok located => .ok located
  | .error error =>
      .error s!"{what}: operation parse failed at {error.position.line}:{error.position.column}: {error.message}"

/-- Parse one operation source and validate it against `schema`. A parse failure is an outer
`.error`; a validation refusal is `.ok (.error validationError)`; acceptance is `.ok (.ok ())`. -/
def validateSource (schema : GraphQL.Schema.Schema) (what source : String) :
    Except String (Except GraphQL.Validation.ValidationError Unit) := do
  let located ← parseOperation what source
  pure (GraphQL.Validation.validate schema located)

/-- Assert that `reference` and `candidate` produce the same validation outcome for `source`:
both accept it, or both refuse it with the same `ValidationError`. -/
def expectSameValidation (what source : String)
    (reference candidate : GraphQL.Schema.Schema) : Except String Unit := do
  let referenceOutcome ← validateSource reference s!"{what} (reference schema)" source
  let candidateOutcome ← validateSource candidate s!"{what} (candidate schema)" source
  match referenceOutcome, candidateOutcome with
  | .ok (), .ok () => pure ()
  | .error referenceError, .error candidateError =>
      if referenceError = candidateError then
        pure ()
      else
        .error s!"{what}: refusals differ: reference {repr referenceError}, candidate {repr candidateError}"
  | .ok (), .error candidateError =>
      .error s!"{what}: accepted under the reference schema but refused under the candidate: {repr candidateError}"
  | .error referenceError, .ok () =>
      .error s!"{what}: refused under the reference schema ({repr referenceError}) but accepted under the candidate"

/-! ## Codec round trips -/

/-- Encode `schema` with `SchemaModule.Facts.encodeFacts` and decode the payload again. -/
def encodeAndDecode (schema : GraphQL.Schema.Schema) :
    Except String GraphQL.Schema.Schema := do
  let encoded := SchemaModule.Facts.encodeFacts schema
  SchemaModule.Facts.decodeFacts encoded

/-- Assert that encoding `schema`, decoding it, and encoding the decoded schema reproduces the
same facts payload. -/
def expectFactsIdempotence (schema : GraphQL.Schema.Schema) : Except String Unit := do
  let encoded := SchemaModule.Facts.encodeFacts schema
  let decoded ← SchemaModule.Facts.decodeFacts encoded
  let reencoded := SchemaModule.Facts.encodeFacts decoded
  if reencoded = encoded then
    pure ()
  else
    .error "re-encoding the decoded facts changed the validation-facts payload"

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

private def sanitizeDiagnostic (workDir : System.FilePath) (text : String) : String :=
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
        match ← (try child.kill; pure (Except.ok ()) catch error => pure (.error error.toString)) with
        | .ok () =>
            let _ := (promise.result?).get
            pure (.error s!"{what}: process timed out after {timeoutMs / 1000} s")
        | .error message =>
            pure (.error s!"{what}: process timed out after {timeoutMs / 1000} s; could not kill process: {message}")

/-- The `LEAN_PATH` value for spawning `lean` from the repository root: the built root library,
the built `meta` library, and `extra` directories appended. Fails with a diagnostic naming the
missing build command when a required library or `.olean` is absent. -/
def leanLibraryPath (extra : List String := []) : IO (Except String String) := do
  let root ← IO.currentDir
  let rootLib := pathJoin root ".lake/build/lib/lean"
  let metaLib := pathJoin root "meta/.lake/build/lib/lean"
  if !(← rootLib.isDir) then
    return .error s!"compile prerequisites missing: Lean library directory {rootLib.toString} does not exist; run `lake build` from the repository root"
  if !(← metaLib.isDir) then
    return .error s!"compile prerequisites missing: Lean library directory {metaLib.toString} does not exist; run `lake -d meta build` from the repository root"
  let typeOlean := pathJoin rootLib "GraphQL/Schema/Type.olean"
  if !(← typeOlean.pathExists) then
    return .error s!"compile prerequisites missing: {typeOlean.toString} does not exist; run `lake build` from the repository root"
  let factsOlean := pathJoin metaLib "SchemaModule/Facts.olean"
  if !(← factsOlean.pathExists) then
    return .error s!"compile prerequisites missing: {factsOlean.toString} does not exist; run `lake -d meta build` from the repository root"
  let entries := rootLib.toString :: metaLib.toString :: extra
  pure (.ok (String.intercalate ":" entries))

/-- Compile `sourceName` with `lean` to `oleanName` in `workDir`, with the root and `meta`
libraries, `workDir` itself, and `extraLeanPath` on `LEAN_PATH`. A nonzero compiler exit or
timeout is an error string carrying the sanitized diagnostic. -/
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

/-- Run the Lean source `sourceName` with `lean --run` in `workDir`, with the root and `meta`
libraries, `workDir` itself, and `extraLeanPath` on `LEAN_PATH`. A nonzero exit or timeout is an
error string; on success the captured stdout and stderr are returned. -/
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

/-- Run the built `schema-module-gen` executable with `args` from the repository root. A missing
binary is an error naming the build command; a nonzero exit is returned in `ProcessOutput`. -/
def runGenerator (args : Array String) (timeoutMs : Nat := processTimeoutMs) :
    IO (Except String ProcessOutput) := do
  let binary := System.FilePath.mk generatorBinaryPath
  if !(← binary.pathExists) then
    return .error s!"generator prerequisite missing: {generatorBinaryPath} does not exist; run `lake -d meta build` from the repository root"
  runProcess "schema-module-gen" generatorBinaryPath args none #[] timeoutMs

/-! ## Timing -/

/-- Run `action` and return its result with the elapsed milliseconds measured by
`IO.monoMsNow`. `IO.monoMsNow` bounds spawned processes and measures reported costs; cost
timing never affects assertions. -/
def timed {α : Type} (action : IO α) : IO (α × Nat) := do
  let start ← IO.monoMsNow
  let value ← action
  let finish ← IO.monoMsNow
  pure (value, finish - start)

end SchemaModuleCheck
