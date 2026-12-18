import Lean.Data.Json

/-!
# Shared schema vocabulary behavior checks

Actor: a package consumer of the built `codegen/.lake/build/bin/codegen` executable, its
generated shared vocabulary and operation modules, and a maintainer regenerating the tracked
fixtures.

Boundary: the built CLI's `vocabulary` and `operation` subcommands invoked through bounded
process runs from the repository root, the generated module sources, the compiled modules on a
temporary `LEAN_PATH` directory, and embedded Lean consumer programs run through `lean --run`.
Each case writes only into temporary directories, reads tracked fixture inputs relative to the
repository root, and reaches no network, clock, or external service.
-/

private def codegenExecutable : String := "./codegen/.lake/build/bin/codegen"
private def schemaFixture : String := "fixtures/codegen/schema.graphql"
private def scalarMappingFixture : String := "fixtures/codegen/scalar-mapping.json"
private def githubSchemaFixture : String := "fixtures/codegen/github-schema.graphql"
private def githubMappingFixture : String := "fixtures/codegen/github-scalars.json"
private def githubRepositoryOperationFixture : String :=
  "fixtures/codegen/github_repository_issues.graphql"
private def githubCreateOperationFixture : String :=
  "fixtures/codegen/github_create_issue.graphql"

private partial def awaitPromise {α : Type} (promise : IO.Promise α) (deadline : Nat) :
    IO Bool := do
  if ← promise.isResolved then
    return true
  if (← IO.monoMsNow) >= deadline then
    return false
  IO.sleep 20
  awaitPromise promise deadline

/-- Run a child process with a bounded wait, capturing its exit code, stdout, and stderr. -/
private def runBounded (cmd : String) (args : Array String) (cwd : Option String)
    (env : Array (String × Option String)) (timeoutMs : Nat) :
    IO (Except String (UInt32 × String × String)) := do
  try
    let stdio : IO.Process.StdioConfig := {
      stdin := .null
      stdout := .piped
      stderr := .piped
    }
    let child ← IO.Process.spawn {
      toStdioConfig := stdio
      cmd := cmd
      args := args
      cwd := cwd
      env := env
    }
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
        promise.resolve (.error s!"process failed: {error}")
    let deadline := (← IO.monoMsNow) + timeoutMs
    let resolved ← awaitPromise promise deadline
    if resolved then
      match (promise.result?).get with
      | some (.ok (code, out, err)) => pure (.ok (code, out, err))
      | some (.error message) => pure (.error message)
      | none => pure (.error "process produced no result")
    else
      let _ ← try child.kill; pure (Except.ok ()) catch error => pure (.error error.toString)
      pure (.error s!"process timed out after {timeoutMs / 1000} s")
  catch error =>
    pure (.error s!"could not spawn {cmd}: {error}")

/-- Run the built codegen executable from the repository root. -/
private def runCli (args : Array String) (timeoutMs : Nat := 120000) :
    IO (Except String (UInt32 × String × String)) :=
  runBounded codegenExecutable args (some ".") #[] timeoutMs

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

/-- Run the Lean compiler in `directory` with `directory` and the root build on `LEAN_PATH`. -/
private def runLean (directory : System.FilePath) (args : Array String)
    (timeoutMs : Nat := 120000) : IO (Except String (UInt32 × String × String)) := do
  let leanPath ← leanPathWith directory
  runBounded "lean" args (some directory.toString) #[("LEAN_PATH", some leanPath)] timeoutMs

/-- Compile one Lean source into an olean, failing on a nonzero exit or a missing olean. -/
private def compileSource (directory : System.FilePath) (source olean : System.FilePath) :
    IO (Except String Unit) := do
  match ← runLean directory #["-o", olean.toString, source.toString] with
  | .error message => pure (.error s!"could not run lean on {source}: {message}")
  | .ok (code, out, err) =>
    if code != 0 then
      pure (.error s!"{source} did not compile (exit {code}): {String.trimAscii (out ++ err)}")
    else
      if ← olean.pathExists then
        pure (.ok ())
      else
        pure (.error s!"{source} compiled with exit 0 but produced no {olean}")

/-- Compile a source whose root directory differs from the directory holding the oleans and the
other modules on `LEAN_PATH`. -/
private def compileSourceIn (sourceDir directory : System.FilePath)
    (source olean : System.FilePath) : IO (Except String Unit) := do
  let leanPath ← leanPathWith directory
  match ← runBounded "lean" #["-o", olean.toString, source.toString]
      (some sourceDir.toString) #[("LEAN_PATH", some leanPath)] 120000 with
  | .error message => pure (.error s!"could not run lean on {source}: {message}")
  | .ok (code, out, err) =>
    if code != 0 then
      pure (.error s!"{source} did not compile (exit {code}): {String.trimAscii (out ++ err)}")
    else
      if ← olean.pathExists then
        pure (.ok ())
      else
        pure (.error s!"{source} compiled with exit 0 but produced no {olean}")

private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

private def collect (checks : List (Except String Unit)) : Except String Unit :=
  let errors := checks.filterMap fun check =>
    match check with
    | .ok () => none
    | .error message => some message
  match errors with
  | [] => .ok ()
  | _ => .error (String.intercalate "; " errors)

private def expectZero (label : String) :
    Except String (UInt32 × String × String) → Except String Unit
  | .error message => .error s!"{label}: {message}"
  | .ok (code, out, err) =>
    if code == 0 then .ok ()
    else .error s!"{label} exited {code}: {err}{out}"

private def hasLine (source line : String) : Bool :=
  (source.splitOn "\n").contains line

private def hasPrefixLine (source marker : String) : Bool :=
  (source.splitOn "\n").any fun line => line.startsWith marker

private def countPrefixLines (source marker : String) : Nat :=
  ((source.splitOn "\n").filter fun line => line.startsWith marker).length

private def sharedDeclarationPrefixes : List String :=
  [ "inductive GqlPresence"
  , "def GqlDecodePresent"
  , "def GqlDecodeArray"
  , "def GqlEncodeArray"
  , "def GqlDecodeFloat"
  , "def GqlEncodeFloat"
  , "abbrev GqlScalar_"
  , "def GqlDecodeScalar_"
  , "def GqlEncodeScalar_"
  , "inductive GqlEnum_"
  , "def GqlDecodeEnum_"
  , "def GqlEncodeEnum_"
  , "structure GqlInput_"
  , "def GqlEncodeInput_" ]

private def sharedDeclarationLines (source : String) : List String :=
  (source.splitOn "\n").filter fun line =>
    sharedDeclarationPrefixes.any fun marker => line.startsWith marker

private def declarationKey (line : String) : String :=
  let parts := (line.splitOn " ").filter fun part => !part.isEmpty
  match parts with
  | kind :: name :: _ => kind ++ " " ++ name
  | _ => line

private def duplicateDeclarationKeys (source : String) : List String :=
  let keys := (sharedDeclarationLines source).map declarationKey
  let rec loop (seen : List String) : List String → List String
    | [] => []
    | key :: rest =>
      if seen.contains key then key :: loop seen rest else loop (key :: seen) rest
  let duplicates := loop [] keys
  duplicates.foldl (fun kept key => if kept.contains key then kept else kept ++ [key]) []

/-! ## SV1: shared vocabulary across two operations -/

private def sharedConsumerProgram : String :=
  String.intercalate "\n" [
    "import GeneratedVocabulary",
    "import GeneratedFilteredEvents",
    "import GeneratedAddEvent",
    "",
    "open Lean (Json)",
    "open GraphQL.Response",
    "open GeneratedVocabulary",
    "open Generated_GetFilteredEvents",
    "open Generated_AddEvent",
    "",
    "private def expect (condition : Bool) (message : String) : Except String Unit :=",
    "  if condition then .ok () else .error message",
    "",
    "private def expectSome {α : Type} (value : Option α) (message : String) : Except String α :=",
    "  match value with",
    "  | some value => .ok value",
    "  | none => .error message",
    "",
    "private def objectMember? (json : Json) (name : String) : Option Json :=",
    "  (json.getObjVal? name).toOption",
    "",
    "private def parseJson (label text : String) : Except String Json :=",
    "  match Json.parse text with",
    "  | .ok json => .ok json",
    "  | .error message => .error s!\"{label} is not valid JSON: {message}\"",
    "",
    "private def sharedWindow : GqlInput_EventWindow := {",
    "  gql_startsAt := \"2026-01-01T08:00:00Z\"",
    "  gql_endsAt := .present (some \"2026-01-01T10:00:00Z\")",
    "}",
    "",
    "private def sharedStatus : GqlEnum_EventStatus := .«LIVE»",
    "",
    "private def sharedFilter : GqlInput_EventFilter := {",
    "  gql_status := sharedStatus",
    "  gql_tags := .present (some #[\"general\"])",
    "  gql_windows := #[sharedWindow]",
    "  gql_statuses := .present (some #[sharedStatus])",
    "  gql_limit := .present 25",
    "  gql_note := .present none",
    "  gql_when := .present (some \"2026-03-01T10:00:00Z\")",
    "}",
    "",
    "private def filteredVariables : GqlVariables_GetFilteredEvents := {",
    "  gql_filter := sharedFilter",
    "  gql_alt := .present (some sharedWindow)",
    "}",
    "",
    "private def addVariables : GqlVariables_AddEvent := {",
    "  gql_input := sharedWindow",
    "  gql_title := \"Standup\"",
    "}",
    "",
    "private def encodedFiltered : Except String Json := do",
    "  let encoded ← GqlEncodeVariables_GetFilteredEvents filteredVariables",
    "  parseJson \"the encoded filtered variables\" encoded.compress",
    "",
    "private def encodedFilter : Except String Json := do",
    "  let json ← encodedFiltered",
    "  let filterValue ← expectSome (objectMember? json \"filter\")",
    "    \"the encoded variables omit filter\"",
    "  pure filterValue",
    "",
    "private def encodedAdd : Except String Json := do",
    "  let encoded ← GqlEncodeVariables_AddEvent addVariables",
    "  parseJson \"the encoded add variables\" encoded.compress",
    "",
    "private def checkFilteredStatus : Except String Unit := do",
    "  let filterValue ← encodedFilter",
    "  let statusValue ← expectSome (objectMember? filterValue \"status\")",
    "    \"the encoded filter omits status\"",
    "  let shared : GqlEnum_EventStatus := sharedStatus",
    "  expect (statusValue == Json.str \"LIVE\" && shared == .«LIVE»)",
    "    s!\"the encoded filter status was {statusValue.compress}, expected LIVE\"",
    "",
    "private def checkFilteredWindows : Except String Unit := do",
    "  let filterValue ← encodedFilter",
    "  let windowsValue ← expectSome (objectMember? filterValue \"windows\")",
    "    \"the encoded filter omits windows\"",
    "  let expectedWindows ← parseJson \"the expected windows\"",
    "    \"[{\\\"startsAt\\\":\\\"2026-01-01T08:00:00Z\\\",\\\"endsAt\\\":\\\"2026-01-01T10:00:00Z\\\"}]\"",
    "  expect (windowsValue == expectedWindows)",
    "    s!\"the encoded windows was {windowsValue.compress}, expected the nested shared window object\"",
    "",
    "private def checkFilteredAlt : Except String Unit := do",
    "  let json ← encodedFiltered",
    "  let altValue ← expectSome (objectMember? json \"alt\")",
    "    \"an explicitly supplied alt produced no alt member\"",
    "  let expectedAlt ← parseJson \"the expected alt\"",
    "    \"{\\\"startsAt\\\":\\\"2026-01-01T08:00:00Z\\\",\\\"endsAt\\\":\\\"2026-01-01T10:00:00Z\\\"}\"",
    "  expect (altValue == expectedAlt)",
    "    s!\"the encoded alt was {altValue.compress}, expected the nested shared window object\"",
    "",
    "private def checkFilteredPresence : Except String Unit := do",
    "  let filterValue ← encodedFilter",
    "  let statusesValue ← expectSome (objectMember? filterValue \"statuses\")",
    "    \"the encoded filter omits statuses\"",
    "  let expectedStatuses ← parseJson \"the expected statuses\" \"[\\\"LIVE\\\"]\"",
    "  let _ ← expect (statusesValue == expectedStatuses)",
    "    s!\"the encoded statuses was {statusesValue.compress}, expected [LIVE]\"",
    "  let noteValue ← expectSome (objectMember? filterValue \"note\")",
    "    \"an explicitly present null note produced no note member\"",
    "  let _ ← expect (noteValue == Json.null)",
    "    s!\"the encoded note was {noteValue.compress}, expected null\"",
    "  let whenValue ← expectSome (objectMember? filterValue \"when\")",
    "    \"a supplied when produced no when member\"",
    "  expect (whenValue == Json.str \"2026-03-01T10:00:00Z\")",
    "    s!\"the encoded when was {whenValue.compress}, expected 2026-03-01T10:00:00Z\"",
    "",
    "private def checkAddEncoding : Except String Unit := do",
    "  let json ← encodedAdd",
    "  let inputValue ← expectSome (objectMember? json \"input\")",
    "    \"the encoded variables omit input\"",
    "  let expectedInput ← parseJson \"the expected input\"",
    "    \"{\\\"startsAt\\\":\\\"2026-01-01T08:00:00Z\\\",\\\"endsAt\\\":\\\"2026-01-01T10:00:00Z\\\"}\"",
    "  let _ ← expect (inputValue == expectedInput)",
    "    s!\"the encoded input was {inputValue.compress}, expected the nested shared window object\"",
    "  let titleValue ← expectSome (objectMember? json \"title\")",
    "    \"the encoded variables omit title\"",
    "  expect (titleValue == Json.str \"Standup\")",
    "    s!\"the encoded title was {titleValue.compress}, expected Standup\"",
    "",
    "private def filteredResponse : Except String",
    "    (Response Generated_GetFilteredEvents.GqlObject_0) := do",
    "  let json ← parseJson \"the filtered response envelope\"",
    "    \"{\\\"data\\\":{\\\"filterEvents\\\":[{\\\"id\\\":\\\"event-1\\\",\\\"status\\\":\\\"LIVE\\\"}]}}\"",
    "  match GqlDecode_GetFilteredEvents json with",
    "  | .error error => throw s!\"decode failed at {repr error.path}: {error.message}\"",
    "  | .ok response => pure response",
    "",
    "private def checkFilteredDecode : Except String Unit := do",
    "  let response ← filteredResponse",
    "  let root ← match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "  let events ← expectSome root.gql_filterEvents",
    "    \"filterEvents decoded to null, expected an array\"",
    "  let first ← expectSome events[0]? \"filterEvents has no element 0\"",
    "  let _ ← expect (first.gql_id == \"event-1\")",
    "    s!\"the decoded id was {first.gql_id}, expected event-1\"",
    "  let decodedStatus : GqlEnum_EventStatus := first.gql_status",
    "  expect (decodedStatus == sharedStatus)",
    "    s!\"the decoded status was {repr decodedStatus}, expected shared LIVE\"",
    "",
    "private def addResponse : Except String",
    "    (Response Generated_AddEvent.GqlObject_0) := do",
    "  let json ← parseJson \"the add response envelope\"",
    "    \"{\\\"data\\\":{\\\"createEvent\\\":{\\\"id\\\":\\\"event-2\\\",\\\"title\\\":\\\"Standup\\\",\\\"startsAt\\\":\\\"2026-01-01T08:00:00Z\\\",\\\"status\\\":\\\"LIVE\\\",\\\"tags\\\":[\\\"LIVE\\\",\\\"SCHEDULED\\\"]}}}\"",
    "  match GqlDecode_AddEvent json with",
    "  | .error error => throw s!\"decode failed at {repr error.path}: {error.message}\"",
    "  | .ok response => pure response",
    "",
    "private def checkAddDecodeStatus : Except String Unit := do",
    "  let response ← addResponse",
    "  let root ← match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "  let event ← expectSome root.gql_createEvent",
    "    \"createEvent decoded to null, expected an object\"",
    "  let decodedStatus : GqlEnum_EventStatus := event.gql_status",
    "  expect (decodedStatus == sharedStatus)",
    "    s!\"the decoded status was {repr decodedStatus}, expected shared LIVE\"",
    "",
    "private def checkAddDecodeTags : Except String Unit := do",
    "  let response ← addResponse",
    "  let root ← match response.data with",
    "    | .value root => pure root",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "  let event ← expectSome root.gql_createEvent",
    "    \"createEvent decoded to null, expected an object\"",
    "  let tags ← expectSome event.gql_tags",
    "    \"createEvent tags decoded to null, expected an array\"",
    "  let expectedTags : Array GqlEnum_EventStatus := #[sharedStatus, .«SCHEDULED»]",
    "  expect (tags == expectedTags)",
    "    s!\"the decoded tags were {repr tags}, expected shared LIVE and SCHEDULED\"",
    "",
    "def main : IO Unit := do",
    "  let checks : List (String × Except String Unit) := [",
    "    (\"the shared enum and input values encode the GetFilteredEvents status\", checkFilteredStatus),",
    "    (\"the shared input value encodes the GetFilteredEvents nested windows\", checkFilteredWindows),",
    "    (\"the shared input value encodes the GetFilteredEvents alt window\", checkFilteredAlt),",
    "    (\"the shared filter fields encode presence and mapped scalar values\", checkFilteredPresence),",
    "    (\"the shared input value encodes the AddEvent input object\", checkAddEncoding),",
    "    (\"the GetFilteredEvents response decodes to the shared enum type\", checkFilteredDecode),",
    "    (\"the AddEvent response decodes its status to the shared enum type\", checkAddDecodeStatus),",
    "    (\"the AddEvent response decodes its enum list to shared enum values\", checkAddDecodeTags)",
    "  ]",
    "  let mut failures := 0",
    "  for (label, result) in checks do",
    "    match result with",
    "    | .ok () => IO.println s!\"ok   {label}\"",
    "    | .error message =>",
    "      failures := failures + 1",
    "      IO.println s!\"FAIL {label}: {message}\"",
    "  if failures == 0 then",
    "    IO.println \"all shared-vocabulary assertions passed\"",
    "  else",
    "    IO.Process.exit 1"
  ]

private def checkSharedVocabulary : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let vocabularyPath := directory / "GeneratedVocabulary.lean"
    let filteredPath := directory / "GeneratedFilteredEvents.lean"
    let addPath := directory / "GeneratedAddEvent.lean"
    let vocabularyResult ← runCli #[
      "vocabulary",
      schemaFixture,
      vocabularyPath.toString,
      "GeneratedVocabulary",
      "--mapping", scalarMappingFixture,
      "--operation", "fixtures/codegen/create_event_filter.graphql:GetFilteredEvents",
      "--operation", "fixtures/codegen/add_event.graphql:AddEvent"]
    match expectZero "the shared vocabulary generation" vocabularyResult with
    | .error message => return .error message
    | .ok () => pure ()
    let vocabularyWrote ← vocabularyPath.pathExists
    if !vocabularyWrote then
      return .error s!"the vocabulary CLI exited 0 but wrote no {vocabularyPath}"
    let filteredResult ← runCli #[
      "operation",
      schemaFixture,
      "fixtures/codegen/create_event_filter.graphql",
      "GetFilteredEvents",
      filteredPath.toString,
      "GeneratedVocabulary",
      scalarMappingFixture]
    match expectZero "the GetFilteredEvents generation" filteredResult with
    | .error message => return .error message
    | .ok () => pure ()
    let filteredWrote ← filteredPath.pathExists
    if !filteredWrote then
      return .error s!"the GetFilteredEvents CLI exited 0 but wrote no {filteredPath}"
    let addResult ← runCli #[
      "operation",
      schemaFixture,
      "fixtures/codegen/add_event.graphql",
      "AddEvent",
      addPath.toString,
      "GeneratedVocabulary",
      scalarMappingFixture]
    match expectZero "the AddEvent generation" addResult with
    | .error message => return .error message
    | .ok () => pure ()
    let addWrote ← addPath.pathExists
    if !addWrote then
      return .error s!"the AddEvent CLI exited 0 but wrote no {addPath}"
    let vocabularySource ← IO.FS.readFile vocabularyPath
    let filteredSource ← IO.FS.readFile filteredPath
    let addSource ← IO.FS.readFile addPath
    let expectedDeclarations : List (String × String) := [
      ("inductive GqlPresence", "GqlPresence"),
      ("def GqlDecodePresent", "GqlDecodePresent"),
      ("def GqlDecodeArray", "GqlDecodeArray"),
      ("def GqlEncodeArray", "GqlEncodeArray"),
      ("def GqlDecodeFloat", "GqlDecodeFloat"),
      ("def GqlEncodeFloat", "GqlEncodeFloat"),
      ("abbrev GqlScalar_DateTime", "GqlScalar_DateTime"),
      ("inductive GqlEnum_EventStatus", "GqlEnum_EventStatus"),
      ("def GqlDecodeEnum_EventStatus", "GqlDecodeEnum_EventStatus"),
      ("def GqlEncodeEnum_EventStatus", "GqlEncodeEnum_EventStatus"),
      ("structure GqlInput_EventWindow", "GqlInput_EventWindow"),
      ("def GqlEncodeInput_EventWindow", "GqlEncodeInput_EventWindow"),
      ("structure GqlInput_EventFilter", "GqlInput_EventFilter"),
      ("def GqlEncodeInput_EventFilter", "GqlEncodeInput_EventFilter")
    ]
    let sourceChecks : List (Except String Unit) :=
      [expect (hasLine filteredSource "import GeneratedVocabulary")
          "the GetFilteredEvents module does not import GeneratedVocabulary",
        expect (hasLine filteredSource "open GeneratedVocabulary")
          "the GetFilteredEvents module does not open GeneratedVocabulary",
        expect (hasLine addSource "import GeneratedVocabulary")
          "the AddEvent module does not import GeneratedVocabulary",
        expect (hasLine addSource "open GeneratedVocabulary")
          "the AddEvent module does not open GeneratedVocabulary",
        expect ((sharedDeclarationLines vocabularySource).length > 0)
          "the vocabulary module declares no shared definitions",
        expect ((sharedDeclarationLines filteredSource).isEmpty)
          s!"the GetFilteredEvents module declares shared definitions: {repr (sharedDeclarationLines filteredSource)}",
        expect ((sharedDeclarationLines addSource).isEmpty)
          s!"the AddEvent module declares shared definitions: {repr (sharedDeclarationLines addSource)}"] ++
      expectedDeclarations.map fun (marker, name) =>
        expect (countPrefixLines vocabularySource marker == 1)
          s!"the vocabulary module declares {name} {countPrefixLines vocabularySource marker} times, expected once"
    match collect sourceChecks with
    | .error message => return .error message
    | .ok () => pure ()
    let vocabularyOlean := directory / "GeneratedVocabulary.olean"
    match ← compileSource directory vocabularyPath vocabularyOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let filteredOlean := directory / "GeneratedFilteredEvents.olean"
    match ← compileSource directory filteredPath filteredOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let addOlean := directory / "GeneratedAddEvent.olean"
    match ← compileSource directory addPath addOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let consumer := directory / "UseShared.lean"
    IO.FS.writeFile consumer sharedConsumerProgram
    match ← runLean directory #["--run", consumer.toString] with
    | .error message => return .error s!"the shared-vocabulary consumer failed: {message}"
    | .ok (code, out, err) =>
      if code != 0 then
        return .error s!"the shared-vocabulary consumer exited {code}: {out}{err}"
      let okLines := (out.splitOn "\n").filter fun line => line.startsWith "ok "
      match expect (okLines.length == 8)
          s!"the shared-vocabulary consumer printed {okLines.length} ok results, expected 8: {out}{err}" with
      | .error message => return .error message
      | .ok () => pure (.ok ())

/-! ## SV2: GitHub reachability-limited vocabulary and cost line -/

private def checkGitHubReachabilityVocabulary : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let output := directory / "GeneratedGitHubVocab.lean"
    let generationStart ← IO.monoMsNow
    let genResult ← runCli #[
      "vocabulary",
      githubSchemaFixture,
      output.toString,
      "GeneratedGitHubVocab",
      "--mapping", githubMappingFixture,
      "--operation", s!"{githubRepositoryOperationFixture}:RepositoryIssues",
      "--operation", s!"{githubCreateOperationFixture}:CreateIssue"]
    let generationEnd ← IO.monoMsNow
    let generationMs := generationEnd - generationStart
    match expectZero "the GitHub vocabulary generation" genResult with
    | .error message => return .error message
    | .ok () => pure ()
    let wroteOutput ← output.pathExists
    if !wroteOutput then
      return .error s!"the GitHub vocabulary CLI exited 0 but wrote no {output}"
    let source ← IO.FS.readFile output
    let bytes ← IO.FS.readBinFile output
    let positiveTokens : List String := [
      "GqlEnum_IssueEventConfidenceLevel",
      "GqlEnum_IssueOrderField",
      "GqlEnum_OrderDirection",
      "GqlEnum_SearchType",
      "GqlInput_AgentAssignmentInput",
      "GqlInput_IssueFieldCreateOrUpdateInput",
      "GqlInput_CreateIssueInput",
      "GqlInput_IssueOrder",
      "abbrev GqlScalar_DateTime",
      "abbrev GqlScalar_URI"
    ]
    let negativeTokens : List String := [
      "GqlInput_IssueFilters",
      "GqlEnum_SponsorsCountryOrRegionCode",
      "GqlScalar_GitObjectID"
    ]
    let sourceChecks : List (Except String Unit) :=
      positiveTokens.map (fun token => expect (source.contains token)
          s!"the reachable definition {token} is absent from the generated vocabulary") ++
      negativeTokens.map (fun token => expect (!(source.contains token))
          s!"the unreachable definition {token} is present in the generated vocabulary")
    match collect sourceChecks with
    | .error message => return .error message
    | .ok () => pure ()
    let enumCount := countPrefixLines source "inductive GqlEnum_"
    let inputCount := countPrefixLines source "structure GqlInput_"
    let scalarCount := countPrefixLines source "abbrev GqlScalar_"
    let olean := directory / "GeneratedGitHubVocab.olean"
    let compileStart ← IO.monoMsNow
    let compileResult ← compileSource directory output olean
    let compileEnd ← IO.monoMsNow
    let compileMs := compileEnd - compileStart
    match compileResult with
    | .error message => return .error message
    | .ok () => pure ()
    IO.println s!"SV2 vocabulary cost: bytes={bytes.size} enums={enumCount} inputs={inputCount} scalars={scalarCount} generation_ms={generationMs} compile_ms={compileMs}"
    pure (.ok ())

/-! ## SV3: unmapped input-referenced scalar refusal and mapped control -/

private def checkRefusalDiagnostic (label : String) (output : System.FilePath)
    (run : Except String (UInt32 × String × String)) (wroteOutput : Bool) :
    Except String Unit := do
  match run with
  | .error message => throw s!"{label}: {message}"
  | .ok (code, _out, err) =>
    let _ ← expect (code != 0) s!"{label} exited 0, expected nonzero"
    let _ ← expect (!wroteOutput) s!"{label} wrote {output}"
    let lines := (err.splitOn "\n").filter fun line => !line.trimAscii.toString.isEmpty
    let _ ← expect (lines.length == 1)
      s!"{label} printed {lines.length} nonempty diagnostic lines, expected exactly one: {err}"
    let diagnostic := (lines[0]?).getD ""
    let _ ← expect (diagnostic.contains "error:")
      s!"{label} diagnostic was not an error line: {err}"
    let _ ← expect (diagnostic.contains "CustomScalar")
      s!"{label} diagnostic did not name CustomScalar: {err}"
    expect (diagnostic.contains "not mapped")
      s!"{label} diagnostic did not report the unmapped scalar: {err}"

private def checkUnmappedScalarRefusal : IO (Except String Unit) := do
  let schemaText :=
    "scalar CustomScalar\ninput ProbeInput { value: CustomScalar! }\ntype Query { probe(input: ProbeInput!): String }"
  let operationText := "query Probe($input: ProbeInput!) { probe(input: $input) }"
  let emptyMappingText := "[]"
  let mappedMappingText :=
    "[{\"name\":\"CustomScalar\",\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"fun gqlValue => .ok (Json.str gqlValue)\"}]"
  IO.FS.withTempDir fun directory => do
    let schema := directory / "schema.graphql"
    let operation := directory / "operation.graphql"
    let emptyMapping := directory / "empty-mapping.json"
    let mappedMapping := directory / "mapped-mapping.json"
    let wideOutput := directory / "RefusedSchemaWide.lean"
    let reachOutput := directory / "RefusedReachable.lean"
    let controlOutput := directory / "ProbeSchema.lean"
    IO.FS.writeFile schema schemaText
    IO.FS.writeFile operation operationText
    IO.FS.writeFile emptyMapping emptyMappingText
    IO.FS.writeFile mappedMapping mappedMappingText
    let wideResult ← runCli #[
      "vocabulary", schema.toString, wideOutput.toString, "ProbeSchema",
      "--mapping", emptyMapping.toString]
    let wideWrote ← wideOutput.pathExists
    match checkRefusalDiagnostic "the schema-wide refusal" wideOutput wideResult wideWrote with
    | .error message => return .error message
    | .ok () => pure ()
    let reachResult ← runCli #[
      "vocabulary", schema.toString, reachOutput.toString, "ProbeSchema",
      "--mapping", emptyMapping.toString,
      "--operation", s!"{operation.toString}:Probe"]
    let reachWrote ← reachOutput.pathExists
    match checkRefusalDiagnostic "the reachability refusal" reachOutput reachResult reachWrote with
    | .error message => return .error message
    | .ok () => pure ()
    let controlResult ← runCli #[
      "vocabulary", schema.toString, controlOutput.toString, "ProbeSchema",
      "--mapping", mappedMapping.toString]
    match expectZero "the mapped control generation" controlResult with
    | .error message => return .error message
    | .ok () => pure ()
    let controlWrote ← controlOutput.pathExists
    if !controlWrote then
      return .error s!"the mapped control exited 0 but wrote no {controlOutput}"
    let controlSource ← IO.FS.readFile controlOutput
    let sourceChecks : List (Except String Unit) := [
      expect (hasPrefixLine controlSource "abbrev GqlScalar_CustomScalar := String")
        "the mapped control vocabulary does not declare abbrev GqlScalar_CustomScalar := String",
      expect (hasPrefixLine controlSource "structure GqlInput_ProbeInput")
        "the mapped control vocabulary does not declare structure GqlInput_ProbeInput"
    ]
    match collect sourceChecks with
    | .error message => return .error message
    | .ok () => pure ()
    let controlOlean := directory / "ProbeSchema.olean"
    match ← compileSource directory controlOutput controlOlean with
    | .error message => return .error message
    | .ok () => pure (.ok ())

/-! ## SV4: tracked fixtures regenerate byte-identically and share the vocabulary -/

private def inlineAbstractSchemaText : String :=
  "interface Node {\n  id: ID!\n  label: String\n}\n\ntype AdminUser implements Node {\n  id: ID!\n  label: String\n  adminLevel: Int!\n}\n\ntype GuestUser implements Node {\n  id: ID!\n  label: String\n  guestSince: String\n}\n\ntype Event implements Node {\n  id: ID!\n  label: String\n  title: String!\n  score: Int\n}\n\nunion SearchResult = AdminUser | Event\n\ntype Query {\n  node(id: ID!): Node\n  search(query: String!): SearchResult\n}\n"

private def inlineAbstractOperationText : String :=
  "query GetAbstractTypes($id: ID!, $query: String!) {\n  node(id: $id) {\n    id\n    label\n    ...NodeFields\n    ... on AdminUser { adminLevel }\n    ... on GuestUser { guestSince }\n  }\n  search(query: $query) {\n    ...NodeFields\n    ... on Event { title }\n    ...AdminCard\n  }\n}\n\nfragment NodeFields on Node {\n  id\n}\n\nfragment AdminCard on AdminUser {\n  adminLevel\n}\n"

private def vocabularyFixtureNames : List String :=
  [ "GeneratedSchema.lean"
  , "GeneratedGitHubSchema.lean"
  , "GeneratedDirectivesSchema.lean"
  , "GeneratedSubscriptionSchema.lean"
  , "GeneratedAbstractSchema.lean" ]

private def operationFixtureNames : List String :=
  [ "Generated.lean"
  , "GeneratedEvent.lean"
  , "GeneratedTournament.lean"
  , "GeneratedListOps.lean"
  , "GeneratedFilteredEvents.lean"
  , "GeneratedAddEvent.lean"
  , "GeneratedUserCard.lean"
  , "GeneratedAnonymousEvent.lean"
  , "GeneratedSelectedOperation.lean"
  , "GeneratedRepositoryIssues.lean"
  , "GeneratedCreateIssue.lean"
  , "GeneratedDirectives.lean"
  , "GeneratedEventAdded.lean"
  , "GeneratedAbstractTypes.lean" ]

private structure RegenEntry where
  trackedName : String
  subcommand : String
  args : Array String

private def regenEntries (outDir workDir : System.FilePath) : List RegenEntry :=
  let out := fun (name : String) => (outDir / name).toString
  let abstractSchema := (workDir / "abstract_schema.graphql").toString
  let abstractOperation := (workDir / "get_abstract_types.graphql").toString
  [
    { trackedName := "GeneratedSchema.lean", subcommand := "vocabulary",
      args := #["fixtures/codegen/schema.graphql", out "GeneratedSchema.lean", "GeneratedSchema",
        "--mapping", "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedGitHubSchema.lean", subcommand := "vocabulary",
      args := #["fixtures/codegen/github-schema.graphql", out "GeneratedGitHubSchema.lean",
        "GeneratedGitHubSchema", "--mapping", "fixtures/codegen/github-scalars.json",
        "--operation", "fixtures/codegen/github_repository_issues.graphql:RepositoryIssues",
        "--operation", "fixtures/codegen/github_create_issue.graphql:CreateIssue"] },
    { trackedName := "GeneratedDirectivesSchema.lean", subcommand := "vocabulary",
      args := #["fixtures/codegen/directives_schema.graphql", out "GeneratedDirectivesSchema.lean",
        "GeneratedDirectivesSchema", "--mapping", "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedSubscriptionSchema.lean", subcommand := "vocabulary",
      args := #["fixtures/codegen/subscription_schema.graphql",
        out "GeneratedSubscriptionSchema.lean", "GeneratedSubscriptionSchema"] },
    { trackedName := "GeneratedAbstractSchema.lean", subcommand := "vocabulary",
      args := #[abstractSchema, out "GeneratedAbstractSchema.lean", "GeneratedAbstractSchema"] },
    { trackedName := "Generated.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/get_user.graphql",
        "GetUser", out "Generated.lean", "GeneratedSchema"] },
    { trackedName := "GeneratedEvent.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/get_event.graphql",
        "GetEvent", out "GeneratedEvent.lean", "GeneratedSchema",
        "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedTournament.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/get_tournament.graphql",
        "GetTournament", out "GeneratedTournament.lean", "GeneratedSchema",
        "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedListOps.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/get_events_by_list.graphql",
        "GetEventsByList", out "GeneratedListOps.lean", "GeneratedSchema",
        "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedFilteredEvents.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/create_event_filter.graphql",
        "GetFilteredEvents", out "GeneratedFilteredEvents.lean", "GeneratedSchema",
        "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedAddEvent.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/add_event.graphql",
        "AddEvent", out "GeneratedAddEvent.lean", "GeneratedSchema",
        "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedUserCard.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/get_user_card.graphql",
        "GetUserCard", out "GeneratedUserCard.lean", "GeneratedSchema",
        "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedAnonymousEvent.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/anonymous_event.graphql",
        "AnonymousEvent", out "GeneratedAnonymousEvent.lean", "GeneratedSchema",
        "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedSelectedOperation.lean", subcommand := "operation",
      args := #["fixtures/codegen/schema.graphql", "fixtures/codegen/multi_operation.graphql",
        "SelectedOperation", out "GeneratedSelectedOperation.lean", "GeneratedSchema",
        "fixtures/codegen/scalar-mapping.json"] },
    { trackedName := "GeneratedRepositoryIssues.lean", subcommand := "operation",
      args := #["fixtures/codegen/github-schema.graphql",
        "fixtures/codegen/github_repository_issues.graphql", "RepositoryIssues",
        out "GeneratedRepositoryIssues.lean", "GeneratedGitHubSchema",
        "fixtures/codegen/github-scalars.json"] },
    { trackedName := "GeneratedCreateIssue.lean", subcommand := "operation",
      args := #["fixtures/codegen/github-schema.graphql",
        "fixtures/codegen/github_create_issue.graphql", "CreateIssue",
        out "GeneratedCreateIssue.lean", "GeneratedGitHubSchema",
        "fixtures/codegen/github-scalars.json"] },
    { trackedName := "GeneratedDirectives.lean", subcommand := "operation",
      args := #["fixtures/codegen/directives_schema.graphql", "fixtures/codegen/directives.graphql",
        "Directives", out "GeneratedDirectives.lean", "GeneratedDirectivesSchema"] },
    { trackedName := "GeneratedEventAdded.lean", subcommand := "operation",
      args := #["fixtures/codegen/subscription_schema.graphql", "fixtures/codegen/event_added.graphql",
        "EventAdded", out "GeneratedEventAdded.lean", "GeneratedSubscriptionSchema"] },
    { trackedName := "GeneratedAbstractTypes.lean", subcommand := "operation",
      args := #[abstractSchema, abstractOperation, "GetAbstractTypes",
        out "GeneratedAbstractTypes.lean", "GeneratedAbstractSchema"] }
  ]

private def runRegenInto (outDir : System.FilePath) :
    IO (Except String (List (String × ByteArray))) := do
  IO.FS.writeFile (outDir / "abstract_schema.graphql") inlineAbstractSchemaText
  IO.FS.writeFile (outDir / "get_abstract_types.graphql") inlineAbstractOperationText
  let mut collected : List (String × ByteArray) := []
  for entry in regenEntries outDir outDir do
    let cliArgs := #[entry.subcommand] ++ entry.args
    let result ← runCli cliArgs
    match expectZero s!"regenerating {entry.trackedName}" result with
    | .error message => return .error message
    | .ok () => pure ()
    let outputPath := outDir / entry.trackedName
    let wrote ← outputPath.pathExists
    if !wrote then
      return .error s!"regenerating {entry.trackedName} exited 0 but wrote no {outputPath}"
    let bytes ← IO.FS.readBinFile outputPath
    collected := collected ++ [(entry.trackedName, bytes)]
  pure (.ok collected)

private def expectedVocabularyModule : String → String
  | name =>
    if name == "GeneratedRepositoryIssues.lean" || name == "GeneratedCreateIssue.lean" then
      "GeneratedGitHubSchema"
    else if name == "GeneratedDirectives.lean" then
      "GeneratedDirectivesSchema"
    else if name == "GeneratedEventAdded.lean" then
      "GeneratedSubscriptionSchema"
    else if name == "GeneratedAbstractTypes.lean" then
      "GeneratedAbstractSchema"
    else
      "GeneratedSchema"

private def checkTrackedRegeneration : IO (Except String Unit) := do
  let repoRoot ← IO.currentDir
  let fixtureDirectory := repoRoot / "fixtures/codegen"
  IO.FS.withTempDir fun firstDir => do
    IO.FS.withTempDir fun secondDir => do
      match ← runRegenInto firstDir with
      | .error message => return .error message
      | .ok first =>
        match ← runRegenInto secondDir with
        | .error message => return .error message
        | .ok second =>
          let mut checks : List (Except String Unit) := []
          if first.length != 19 || second.length != 19 then
            checks := checks ++ [.error s!"regeneration produced {first.length} and {second.length} modules, expected 19"]
          for (name, firstBytes) in first do
            match second.find? (fun entry => entry.1 == name) with
            | none =>
              checks := checks ++ [.error s!"the second regeneration wrote no {name}"]
            | some (_, secondBytes) =>
              checks := checks ++ [expect (firstBytes == secondBytes)
                s!"the two regenerations of {name} differ ({firstBytes.size} and {secondBytes.size} bytes)"]
            let trackedPath := fixtureDirectory / name
            if ← trackedPath.pathExists then
              let trackedBytes ← IO.FS.readBinFile trackedPath
              checks := checks ++ [expect (firstBytes == trackedBytes)
                s!"the regenerated {name} differs from the tracked {trackedPath} ({firstBytes.size} and {trackedBytes.size} bytes)"]
            else
              checks := checks ++ [.error s!"the tracked fixture {trackedPath} is absent"]
          match collect checks with
          | .error message => return .error message
          | .ok () => pure ()
          IO.FS.withTempDir fun oleanDir => do
            let mut compileChecks : List (Except String Unit) := []
            for name in vocabularyFixtureNames do
              let olean := oleanDir / (name.replace ".lean" ".olean")
              match ← compileSourceIn firstDir oleanDir (firstDir / name) olean with
              | .error message => compileChecks := compileChecks ++ [.error message]
              | .ok () => compileChecks := compileChecks ++ [.ok ()]
            for name in operationFixtureNames do
              let olean := oleanDir / (name.replace ".lean" ".olean")
              match ← compileSourceIn firstDir oleanDir (firstDir / name) olean with
              | .error message => compileChecks := compileChecks ++ [.error message]
              | .ok () => compileChecks := compileChecks ++ [.ok ()]
            match collect compileChecks with
            | .error message => return .error message
            | .ok () => pure ()
            let mut sourceChecks : List (Except String Unit) := []
            for name in vocabularyFixtureNames do
              let source ← IO.FS.readFile (fixtureDirectory / name)
              sourceChecks := sourceChecks ++ [
                expect (!(sharedDeclarationLines source).isEmpty)
                  s!"the vocabulary module {name} declares no shared definitions",
                expect (duplicateDeclarationKeys source).isEmpty
                  s!"the vocabulary module {name} duplicates shared definitions {repr (duplicateDeclarationKeys source)}",
                expect (countPrefixLines source "inductive GqlPresence" == 1)
                  s!"the vocabulary module {name} declares GqlPresence {countPrefixLines source "inductive GqlPresence"} times",
                expect (countPrefixLines source "def GqlDecodePresent" == 1)
                  s!"the vocabulary module {name} declares GqlDecodePresent {countPrefixLines source "def GqlDecodePresent"} times",
                expect (countPrefixLines source "def GqlDecodeArray" == 1)
                  s!"the vocabulary module {name} declares GqlDecodeArray {countPrefixLines source "def GqlDecodeArray"} times",
                expect (countPrefixLines source "def GqlEncodeArray" == 1)
                  s!"the vocabulary module {name} declares GqlEncodeArray {countPrefixLines source "def GqlEncodeArray"} times",
                expect (countPrefixLines source "def GqlDecodeFloat" == 1)
                  s!"the vocabulary module {name} declares GqlDecodeFloat {countPrefixLines source "def GqlDecodeFloat"} times",
                expect (countPrefixLines source "def GqlEncodeFloat" == 1)
                  s!"the vocabulary module {name} declares GqlEncodeFloat {countPrefixLines source "def GqlEncodeFloat"} times"]
            for name in operationFixtureNames do
              let source ← IO.FS.readFile (fixtureDirectory / name)
              let vocabularyModule := expectedVocabularyModule name
              sourceChecks := sourceChecks ++ [
                expect ((sharedDeclarationLines source).isEmpty)
                  s!"the operation module {name} declares shared definitions {repr (sharedDeclarationLines source)}",
                expect (hasLine source s!"import {vocabularyModule}")
                  s!"the operation module {name} does not import {vocabularyModule}",
                expect (hasLine source s!"open {vocabularyModule}")
                  s!"the operation module {name} does not open {vocabularyModule}"]
            let filteredSource ← IO.FS.readFile (fixtureDirectory / "GeneratedFilteredEvents.lean")
            let addSource ← IO.FS.readFile (fixtureDirectory / "GeneratedAddEvent.lean")
            let tournamentSource ← IO.FS.readFile (fixtureDirectory / "GeneratedTournament.lean")
            let eventSource ← IO.FS.readFile (fixtureDirectory / "GeneratedEvent.lean")
            let userCardSource ← IO.FS.readFile (fixtureDirectory / "GeneratedUserCard.lean")
            sourceChecks := sourceChecks ++ [
              expect (filteredSource.contains "GqlInput_EventFilter")
                "the tracked GetFilteredEvents module does not reference GqlInput_EventFilter",
              expect (filteredSource.contains "GqlInput_EventWindow")
                "the tracked GetFilteredEvents module does not reference GqlInput_EventWindow",
              expect (filteredSource.contains "GqlEnum_EventStatus")
                "the tracked GetFilteredEvents module does not reference GqlEnum_EventStatus",
              expect (addSource.contains "GqlInput_EventWindow")
                "the tracked AddEvent module does not reference GqlInput_EventWindow",
              expect (addSource.contains "GqlEnum_EventStatus")
                "the tracked AddEvent module does not reference GqlEnum_EventStatus",
              expect (tournamentSource.contains "GqlEnum_EventStatus")
                "the tracked GetTournament module does not reference GqlEnum_EventStatus",
              expect (eventSource.contains "GqlScalar_DateTime")
                "the tracked GetEvent module does not reference GqlScalar_DateTime",
              expect (userCardSource.contains "GqlPresence")
                "the tracked GetUserCard module does not reference GqlPresence"]
            let eventSchemaImports :=
              (operationFixtureNames.filter fun name =>
                expectedVocabularyModule name == "GeneratedSchema").length
            sourceChecks := sourceChecks ++ [
              expect (eventSchemaImports >= 2)
                s!"only {eventSchemaImports} operation modules use the shared GeneratedSchema vocabulary"]
            match collect sourceChecks with
            | .error message => return .error message
            | .ok () => pure (.ok ())

/-! ## SV5: enum above the constructor limit emits a string-wrapper -/

private def sv5EnumValues (stem : String) (count : Nat) : List String :=
  (List.range count).map fun index => s!"{stem}_{index + 1}"

private def sv5EnumDeclaration (name : String) (values : List String) : String :=
  "enum " ++ name ++ " {\n  " ++ String.intercalate "\n  " values ++ "\n}"

private def sv5SchemaText : String :=
  String.intercalate "\n\n" [
    sv5EnumDeclaration "BigEnum" (sv5EnumValues "V" 245),
    sv5EnumDeclaration "EdgeEnum" (sv5EnumValues "E" 243),
    "enum SmallEnum {\n  A\n  B\n  C\n}",
    "type Query {\n  probe(big: BigEnum!, edge: EdgeEnum!, small: SmallEnum!): BigEnum!\n}"
  ]

private def sv5OperationText : String :=
  "query EnumProbe($big: BigEnum!, $edge: EdgeEnum!, $small: SmallEnum!) {\n  probe(big: $big, edge: $edge, small: $small)\n}"

private def enumWrapperConsumerProgram : String :=
  String.intercalate "\n" [
    "import EnumVocab",
    "import GeneratedEnumProbe",
    "",
    "open Lean (Json)",
    "open GraphQL.Response",
    "open EnumVocab",
    "open Generated_EnumProbe",
    "",
    "private def expect (condition : Bool) (message : String) : Except String Unit :=",
    "  if condition then .ok () else .error message",
    "",
    "private def parseJson (label text : String) : Except String Json :=",
    "  match Json.parse text with",
    "  | .ok json => .ok json",
    "  | .error message => .error s!\"{label} is not valid JSON: {message}\"",
    "",
    "private def objectMember? (json : Json) (name : String) : Option Json :=",
    "  (json.getObjVal? name).toOption",
    "",
    "private def probeVariables : GqlVariables_EnumProbe := {",
    "  gql_big := GqlEnum_BigEnum.Values.«V_1»",
    "  gql_edge := .«E_1»",
    "  gql_small := .«A»",
    "}",
    "",
    "private def encodedProbeVariables : Except String Json := do",
    "  let encoded ← GqlEncodeVariables_EnumProbe probeVariables",
    "  parseJson \"the encoded EnumProbe variables\" encoded.compress",
    "",
    "private def encodedMember (name : String) : Except String Json := do",
    "  let json ← encodedProbeVariables",
    "  match objectMember? json name with",
    "  | some value => pure value",
    "  | none => throw s!\"the encoded EnumProbe variables omit {name}\"",
    "",
    "private def checkEncodedBig : Except String Unit := do",
    "  let value ← encodedMember \"big\"",
    "  expect (value == Json.str \"V_1\")",
    "    s!\"the encoded big was {value.compress}, expected V_1\"",
    "",
    "private def checkEncodedEdge : Except String Unit := do",
    "  let value ← encodedMember \"edge\"",
    "  expect (value == Json.str \"E_1\")",
    "    s!\"the encoded edge was {value.compress}, expected E_1\"",
    "",
    "private def checkEncodedSmall : Except String Unit := do",
    "  let value ← encodedMember \"small\"",
    "  expect (value == Json.str \"A\")",
    "    s!\"the encoded small was {value.compress}, expected A\"",
    "",
    "private def probeEnumResponse (text : String) : Except String GqlEnum_BigEnum := do",
    "  let json ← parseJson \"the EnumProbe response envelope\" text",
    "  match GqlDecode_EnumProbe json with",
    "  | .error error => throw s!\"decode failed at {repr error.path}: {error.message}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root => pure root.gql_probe",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def checkDecodeDeclared : Except String Unit := do",
    "  let decoded ← probeEnumResponse \"{\\\"data\\\":{\\\"probe\\\":\\\"V_245\\\"}}\"",
    "  let expected : GqlEnum_BigEnum := GqlEnum_BigEnum.Values.«V_245»",
    "  expect (decoded == expected)",
    "    s!\"the decoded probe was {repr decoded}, expected {repr expected}\"",
    "",
    "private def checkDecodeUnknown : Except String Unit := do",
    "  let decoded ← probeEnumResponse \"{\\\"data\\\":{\\\"probe\\\":\\\"BOGUS\\\"}}\"",
    "  let expected : GqlEnum_BigEnum := { raw := \"BOGUS\" }",
    "  expect (decoded == expected && decoded.raw == \"BOGUS\")",
    "    s!\"the decoded probe was {repr decoded}, expected raw BOGUS\"",
    "",
    "private def checkEncodeDeclared : Except String Unit := do",
    "  let constant : GqlEnum_BigEnum := GqlEnum_BigEnum.Values.«V_1»",
    "  match GqlEncodeEnum_BigEnum constant with",
    "  | .error message => throw s!\"encoding V_1 failed: {message}\"",
    "  | .ok json => do",
    "    let _ ← expect (json == Json.str \"V_1\")",
    "      s!\"the encoded V_1 was {json.compress}, expected V_1\"",
    "    match GqlDecodeEnum_BigEnum (Json.str \"V_1\") with",
    "    | .error error => throw s!\"decoding V_1 failed: {error.message}\"",
    "    | .ok decoded =>",
    "      expect (decoded == constant)",
    "        s!\"the decoded V_1 was {repr decoded}, expected the declared V_1 constant\"",
    "",
    "private def checkEncodeUnknownRefusal : Except String Unit := do",
    "  let unknown : GqlEnum_BigEnum := { raw := \"BOGUS\" }",
    "  let expectedMessage := \"enum type BigEnum has no declared value BOGUS; only declared values can be encoded\"",
    "  match GqlEncodeEnum_BigEnum unknown with",
    "  | .error message =>",
    "    expect (message == expectedMessage)",
    "      s!\"the refusal message was {repr message}, expected {repr expectedMessage}\"",
    "  | .ok json =>",
    "    throw s!\"encoding BOGUS succeeded with {json.compress}, expected refusal\"",
    "",
    "private def checkEdgeRoundTrip : Except String Unit := do",
    "  let value : GqlEnum_EdgeEnum := GqlEnum_EdgeEnum.«E_243»",
    "  match GqlEncodeEnum_EdgeEnum value with",
    "  | .error message => throw s!\"encoding E_243 failed: {message}\"",
    "  | .ok json => do",
    "    let _ ← expect (json == Json.str \"E_243\")",
    "      s!\"the encoded E_243 was {json.compress}, expected E_243\"",
    "    match GqlDecodeEnum_EdgeEnum (Json.str \"E_243\") with",
    "    | .error error => throw s!\"decoding E_243 failed: {error.message}\"",
    "    | .ok decoded =>",
    "      expect (decoded == value)",
    "        s!\"the decoded E_243 was {repr decoded}, expected E_243\"",
    "",
    "private def checkEdgeUnknown : Except String Unit := do",
    "  match GqlDecodeEnum_EdgeEnum (Json.str \"UNLISTED\") with",
    "  | .error error => throw s!\"decoding UNLISTED failed: {error.message}\"",
    "  | .ok decoded => do",
    "    let _ ← expect (decoded == GqlEnum_EdgeEnum.other \"UNLISTED\")",
    "      s!\"the decoded UNLISTED was {repr decoded}, expected other\"",
    "    match GqlEncodeEnum_EdgeEnum decoded with",
    "    | .ok json => throw s!\"encoding the undeclared EdgeEnum value succeeded with {json.compress}\"",
    "    | .error message =>",
    "      let expectedMessage := \"enum type EdgeEnum has no declared value UNLISTED; only declared values can be encoded\"",
    "      expect (message == expectedMessage)",
    "        s!\"the EdgeEnum refusal message was {repr message}, expected {repr expectedMessage}\"",
    "",
    "private def checkSmallValue (name : String) (value : GqlEnum_SmallEnum) : Except String Unit := do",
    "  match GqlEncodeEnum_SmallEnum value with",
    "  | .error message => throw s!\"encoding {name} failed: {message}\"",
    "  | .ok json => do",
    "    let _ ← expect (json == Json.str name)",
    "      s!\"the encoded {name} was {json.compress}, expected {name}\"",
    "    match GqlDecodeEnum_SmallEnum (Json.str name) with",
    "    | .error error => throw s!\"decoding {name} failed: {error.message}\"",
    "    | .ok decoded =>",
    "      expect (decoded == value)",
    "        s!\"the decoded {name} was {repr decoded}, expected {repr value}\"",
    "",
    "private def checkSmallRoundTrip : Except String Unit := do",
    "  let _ ← checkSmallValue \"A\" .«A»",
    "  let _ ← checkSmallValue \"B\" .«B»",
    "  checkSmallValue \"C\" .«C»",
    "",
    "def main : IO Unit := do",
    "  let checks : List (String × Except String Unit) := [",
    "    (\"the wrapper V_1 variable encodes to its declared GraphQL name\", checkEncodedBig),",
    "    (\"the inductive EdgeEnum E_1 variable encodes to its declared GraphQL name\", checkEncodedEdge),",
    "    (\"the inductive SmallEnum A variable encodes to its declared GraphQL name\", checkEncodedSmall),",
    "    (\"the wrapper encoder and decoder round-trip the declared V_1 constant\", checkEncodeDeclared),",
    "    (\"the wrapper decoder maps the declared V_245 response value to its constant\", checkDecodeDeclared),",
    "    (\"the wrapper decoder keeps an undeclared response value as its raw string\", checkDecodeUnknown),",
    "    (\"the wrapper encoder refuses an undeclared value with the enum diagnostic\", checkEncodeUnknownRefusal),",
    "    (\"the inductive EdgeEnum round-trips its declared constructor\", checkEdgeRoundTrip),",
    "    (\"the inductive EdgeEnum decodes an undeclared value to other\", checkEdgeUnknown),",
    "    (\"the inductive SmallEnum round-trips its declared constructors\", checkSmallRoundTrip)",
    "  ]",
    "  let mut failures := 0",
    "  for (label, result) in checks do",
    "    match result with",
    "    | .ok () => IO.println s!\"ok   {label}\"",
    "    | .error message =>",
    "      failures := failures + 1",
    "      IO.println s!\"FAIL {label}: {message}\"",
    "  if failures == 0 then",
    "    IO.println \"all enum-wrapper assertions passed\"",
    "  else",
    "    IO.Process.exit 1"
  ]

private def checkEnumConstructorWrapper : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schemaPath := directory / "schema.graphql"
    let operationPath := directory / "enum_probe.graphql"
    let vocabularyPath := directory / "EnumVocab.lean"
    let generatedOperationPath := directory / "GeneratedEnumProbe.lean"
    IO.FS.writeFile schemaPath sv5SchemaText
    IO.FS.writeFile operationPath sv5OperationText
    let vocabularyResult ← runCli #[
      "vocabulary", schemaPath.toString, vocabularyPath.toString, "EnumVocab"]
    match expectZero "the enum wrapper vocabulary generation" vocabularyResult with
    | .error message => return .error message
    | .ok () => pure ()
    if !(← vocabularyPath.pathExists) then
      return .error s!"the enum wrapper vocabulary CLI exited 0 but wrote no {vocabularyPath}"
    let operationResult ← runCli #[
      "operation", schemaPath.toString, operationPath.toString, "EnumProbe",
      generatedOperationPath.toString, "EnumVocab"]
    match expectZero "the enum wrapper operation generation" operationResult with
    | .error message => return .error message
    | .ok () => pure ()
    if !(← generatedOperationPath.pathExists) then
      return .error s!"the enum wrapper operation CLI exited 0 but wrote no {generatedOperationPath}"
    let vocabularySource ← IO.FS.readFile vocabularyPath
    let sourceChecks : List (Except String Unit) := [
      expect (vocabularySource.contains
          "structure GqlEnum_BigEnum where\n  raw : String\nderiving Repr, BEq")
        "the BigEnum wrapper is not declared as structure GqlEnum_BigEnum where raw : String deriving Repr, BEq",
      expect (countPrefixLines vocabularySource "namespace GqlEnum_BigEnum.Values" == 1)
        s!"the vocabulary module declares namespace GqlEnum_BigEnum.Values {countPrefixLines vocabularySource "namespace GqlEnum_BigEnum.Values"} times, expected once",
      expect (hasLine vocabularySource "def «V_1» : GqlEnum_BigEnum := { raw := \"V_1\" }")
        "the vocabulary module does not declare the BigEnum V_1 constant",
      expect (hasLine vocabularySource "def «V_245» : GqlEnum_BigEnum := { raw := \"V_245\" }")
        "the vocabulary module does not declare the BigEnum V_245 constant",
      expect (countPrefixLines vocabularySource "def «V_" == 245)
        s!"the vocabulary module declares {countPrefixLines vocabularySource "def «V_"} BigEnum value constants, expected 245",
      expect (countPrefixLines vocabularySource "inductive GqlEnum_BigEnum" == 0)
        "the vocabulary module declares BigEnum as an inductive instead of a wrapper structure",
      expect (countPrefixLines vocabularySource "def GqlDecodeEnum_BigEnum" == 1)
        "the vocabulary module does not declare one wrapper decoder for BigEnum",
      expect (countPrefixLines vocabularySource "def GqlEncodeEnum_BigEnum" == 1)
        "the vocabulary module does not declare one wrapper encoder for BigEnum",
      expect (hasLine vocabularySource "inductive GqlEnum_EdgeEnum where")
        "the vocabulary module does not declare the EdgeEnum inductive at the 244-constructor boundary",
      expect (!(hasLine vocabularySource "structure GqlEnum_EdgeEnum where"))
        "the vocabulary module declares EdgeEnum as a wrapper structure below the limit",
      expect (countPrefixLines vocabularySource "namespace GqlEnum_EdgeEnum.Values" == 0)
        "the vocabulary module declares a Values namespace for inductive EdgeEnum",
      expect (hasLine vocabularySource "inductive GqlEnum_SmallEnum where")
        "the vocabulary module does not declare the SmallEnum inductive",
      expect (countPrefixLines vocabularySource "structure GqlEnum_SmallEnum where" == 0)
        "the vocabulary module declares SmallEnum as a wrapper structure",
      expect (countPrefixLines vocabularySource "namespace GqlEnum_SmallEnum.Values" == 0)
        "the vocabulary module declares a Values namespace for inductive SmallEnum"
    ]
    match collect sourceChecks with
    | .error message => return .error message
    | .ok () => pure ()
    let vocabularyOlean := directory / "EnumVocab.olean"
    match ← compileSource directory vocabularyPath vocabularyOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let operationOlean := directory / "GeneratedEnumProbe.olean"
    match ← compileSource directory generatedOperationPath operationOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let consumer := directory / "UseEnumWrapper.lean"
    IO.FS.writeFile consumer enumWrapperConsumerProgram
    match ← runLean directory #["--run", consumer.toString] with
    | .error message => return .error s!"the enum-wrapper consumer failed: {message}"
    | .ok (code, out, err) =>
      if code != 0 then
        return .error s!"the enum-wrapper consumer exited {code}: {out}{err}"
      let okLines := (out.splitOn "\n").filter fun line => line.startsWith "ok "
      match expect (okLines.length == 10)
          s!"the enum-wrapper consumer printed {okLines.length} ok results, expected 10: {out}{err}" with
      | .error message => return .error message
      | .ok () => pure (.ok ())

/-! ## SV6: scalar mapping import/module compiles generated module -/

private def sv6SchemaText : String :=
  String.intercalate "\n" [
    "scalar DateTime",
    "input EventProbeInput {",
    "  at: DateTime!",
    "}",
    "type Event {",
    "  id: ID!",
    "  startsAt: DateTime!",
    "}",
    "type Query {",
    "  probe(input: EventProbeInput!, when: DateTime): Event!",
    "}"
  ]

private def sv6OperationText : String :=
  "query ProbeEvent($input: EventProbeInput!, $when: DateTime) {\n  probe(input: $input, when: $when) {\n    id\n    startsAt\n  }\n}"

private def sv6TestScalarsSource : String :=
  String.intercalate "\n" [
    "import Lean.Data.Json",
    "import GraphQL.Response",
    "",
    "namespace TestScalars",
    "",
    "open Lean (Json)",
    "open GraphQL.Response",
    "",
    "structure Timestamp where",
    "  millis : Int",
    "deriving Repr, BEq",
    "",
    "def decodeTimestamp (gqlJson : Json) : Except DecodeError Timestamp := do",
    "  let gqlMillis ← asInt gqlJson",
    "  pure { millis := gqlMillis }",
    "",
    "def encodeTimestamp (gqlValue : Timestamp) : Except String Json :=",
    "  .ok (Json.num gqlValue.millis)",
    "",
    "end TestScalars"
  ]

private def sv6MappingText : String :=
  "[{\"name\":\"DateTime\",\"leanType\":\"TestScalars.Timestamp\",\"decoder\":\"TestScalars.decodeTimestamp\",\"encoder\":\"TestScalars.encodeTimestamp\",\"import\":\"TestScalars\"}]"

private def sv6UnknownMemberMappingText : String :=
  "[{\"name\":\"DateTime\",\"leanType\":\"TestScalars.Timestamp\",\"decoder\":\"TestScalars.decodeTimestamp\",\"encoder\":\"TestScalars.encodeTimestamp\",\"import\":\"TestScalars\",\"bogus\":\"ignored\"}]"

private def sv6MalformedImportMappingText : String :=
  "[{\"name\":\"DateTime\",\"leanType\":\"TestScalars.Timestamp\",\"decoder\":\"TestScalars.decodeTimestamp\",\"encoder\":\"TestScalars.encodeTimestamp\",\"import\":\"9Bad.Module\"}]"

private def sv6NonStringImportMappingText : String :=
  "[{\"name\":\"DateTime\",\"leanType\":\"TestScalars.Timestamp\",\"decoder\":\"TestScalars.decodeTimestamp\",\"encoder\":\"TestScalars.encodeTimestamp\",\"import\":7}]"

private def importedScalarConsumerProgram : String :=
  String.intercalate "\n" [
    "import TestScalars",
    "import ImportedVocab",
    "import GeneratedProbeEvent",
    "",
    "open Lean (Json)",
    "open GraphQL.Response",
    "open ImportedVocab",
    "open Generated_ProbeEvent",
    "",
    "private def expect (condition : Bool) (message : String) : Except String Unit :=",
    "  if condition then .ok () else .error message",
    "",
    "private def parseJson (label text : String) : Except String Json :=",
    "  match Json.parse text with",
    "  | .ok json => .ok json",
    "  | .error message => .error s!\"{label} is not valid JSON: {message}\"",
    "",
    "private def objectMember? (json : Json) (name : String) : Option Json :=",
    "  (json.getObjVal? name).toOption",
    "",
    "private def expectMember (json : Json) (name : String) : Except String Json :=",
    "  match objectMember? json name with",
    "  | some value => pure value",
    "  | none => throw s!\"the encoded variables omit {name}\"",
    "",
    "private def timestampAt (millis : Int) : TestScalars.Timestamp :=",
    "  { millis := millis }",
    "",
    "private def probeVariables : GqlVariables_ProbeEvent := {",
    "  gql_input := { gql_at := timestampAt 1000 }",
    "  gql_when := .present (some (timestampAt 1000))",
    "}",
    "",
    "private def encodedProbeVariables : Except String Json := do",
    "  let encoded ← GqlEncodeVariables_ProbeEvent probeVariables",
    "  parseJson \"the encoded ProbeEvent variables\" encoded.compress",
    "",
    "private def checkEncodedInput : Except String Unit := do",
    "  let json ← encodedProbeVariables",
    "  let inputValue ← expectMember json \"input\"",
    "  let atValue ← expectMember inputValue \"at\"",
    "  expect (atValue == Json.num (1000 : Int))",
    "    s!\"the encoded input.at was {atValue.compress}, expected 1000\"",
    "",
    "private def checkEncodedWhen : Except String Unit := do",
    "  let json ← encodedProbeVariables",
    "  let whenValue ← expectMember json \"when\"",
    "  expect (whenValue == Json.num (1000 : Int))",
    "    s!\"the encoded when was {whenValue.compress}, expected 1000\"",
    "",
    "private def checkDecodedEvent : Except String Unit := do",
    "  let json ← parseJson \"the ProbeEvent response envelope\"",
    "    \"{\\\"data\\\":{\\\"probe\\\":{\\\"id\\\":\\\"e1\\\",\\\"startsAt\\\":2000}}}\"",
    "  match GqlDecode_ProbeEvent json with",
    "  | .error error => throw s!\"decode failed at {repr error.path}: {error.message}\"",
    "  | .ok response =>",
    "    match response.data with",
    "    | .value root =>",
    "      let event := root.gql_probe",
    "      let _ ← expect (event.gql_id == \"e1\")",
    "        s!\"the decoded id was {event.gql_id}, expected e1\"",
    "      let _ ← expect (event.gql_startsAt == timestampAt 2000)",
    "        s!\"the decoded startsAt was {event.gql_startsAt.millis}, expected 2000\"",
    "      match GqlEncodeScalar_DateTime event.gql_startsAt with",
    "      | .error message => throw s!\"re-encoding the decoded startsAt failed: {message}\"",
    "      | .ok reencoded =>",
    "        expect (reencoded == Json.num (2000 : Int))",
    "          s!\"the re-encoded startsAt was {reencoded.compress}, expected 2000\"",
    "    | .absent => throw \"response data is absent, expected a present value\"",
    "    | .null => throw \"response data is null, expected a present value\"",
    "",
    "private def checkScalarRoundTrip : Except String Unit := do",
    "  let original := timestampAt 2000",
    "  match GqlEncodeScalar_DateTime original with",
    "  | .error message => throw s!\"encoding the mapped timestamp failed: {message}\"",
    "  | .ok json =>",
    "    let _ ← expect (json == Json.num (2000 : Int))",
    "      s!\"the encoded timestamp was {json.compress}, expected 2000\"",
    "    match GqlDecodeScalar_DateTime json with",
    "    | .error error => throw s!\"decoding the mapped timestamp failed: {error.message}\"",
    "    | .ok decoded =>",
    "      expect (decoded == original)",
    "        s!\"the decoded timestamp was {decoded.millis}, expected 2000\"",
    "",
    "def main : IO Unit := do",
    "  let checks : List (String × Except String Unit) := [",
    "    (\"the mapped timestamp encodes the input object at member as a number\", checkEncodedInput),",
    "    (\"the mapped timestamp encodes the nullable when variable as a number\", checkEncodedWhen),",
    "    (\"the mapped timestamp decodes the response startsAt and re-encodes it\", checkDecodedEvent),",
    "    (\"the mapped scalar declarations round-trip a Timestamp value\", checkScalarRoundTrip)",
    "  ]",
    "  let mut failures := 0",
    "  for (label, result) in checks do",
    "    match result with",
    "    | .ok () => IO.println s!\"ok   {label}\"",
    "    | .error message =>",
    "      failures := failures + 1",
    "      IO.println s!\"FAIL {label}: {message}\"",
    "  if failures == 0 then",
    "    IO.println \"all imported-scalar assertions passed\"",
    "  else",
    "    IO.Process.exit 1"
  ]

private def checkImportRefusal (label : String) (output : System.FilePath)
    (run : Except String (UInt32 × String × String)) (wroteOutput : Bool)
    (tokens : List String) : Except String Unit := do
  match run with
  | .error message => throw s!"{label}: {message}"
  | .ok (code, _out, err) =>
    let _ ← expect (code != 0) s!"{label} exited 0, expected nonzero"
    let _ ← expect (!wroteOutput) s!"{label} wrote {output}"
    let lines := (err.splitOn "\n").filter fun line => !line.trimAscii.toString.isEmpty
    let _ ← expect (lines.length == 1)
      s!"{label} printed {lines.length} nonempty diagnostic lines, expected exactly one: {err}"
    let diagnostic := (lines[0]?).getD ""
    let _ ← expect (diagnostic.contains "error:")
      s!"{label} diagnostic was not an error line: {err}"
    let tokenChecks := tokens.map fun token =>
      expect (diagnostic.contains token)
        s!"{label} diagnostic {repr diagnostic} does not contain {repr token}"
    match collect tokenChecks with
    | .error message => throw message
    | .ok () => pure ()

private def checkImportedScalarMapping : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schemaPath := directory / "schema.graphql"
    let operationPath := directory / "probe_event.graphql"
    let testScalarsPath := directory / "TestScalars.lean"
    let mappingPath := directory / "mapping.json"
    let vocabularyPath := directory / "ImportedVocab.lean"
    let generatedOperationPath := directory / "GeneratedProbeEvent.lean"
    IO.FS.writeFile schemaPath sv6SchemaText
    IO.FS.writeFile operationPath sv6OperationText
    IO.FS.writeFile testScalarsPath sv6TestScalarsSource
    IO.FS.writeFile mappingPath sv6MappingText
    let testScalarsOlean := directory / "TestScalars.olean"
    match ← compileSource directory testScalarsPath testScalarsOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let vocabularyResult ← runCli #[
      "vocabulary", schemaPath.toString, vocabularyPath.toString, "ImportedVocab",
      "--mapping", mappingPath.toString]
    match expectZero "the imported-scalar vocabulary generation" vocabularyResult with
    | .error message => return .error message
    | .ok () => pure ()
    if !(← vocabularyPath.pathExists) then
      return .error s!"the imported-scalar vocabulary CLI exited 0 but wrote no {vocabularyPath}"
    let operationResult ← runCli #[
      "operation", schemaPath.toString, operationPath.toString, "ProbeEvent",
      generatedOperationPath.toString, "ImportedVocab", mappingPath.toString]
    match expectZero "the imported-scalar operation generation" operationResult with
    | .error message => return .error message
    | .ok () => pure ()
    if !(← generatedOperationPath.pathExists) then
      return .error s!"the imported-scalar operation CLI exited 0 but wrote no {generatedOperationPath}"
    let vocabularySource ← IO.FS.readFile vocabularyPath
    let operationSource ← IO.FS.readFile generatedOperationPath
    let importLines :=
      (vocabularySource.splitOn "\n").filter fun line => line.startsWith "import "
    let uniqueImports := importLines.foldl (fun kept line =>
      if kept.contains line then kept else kept ++ [line]) []
    let sourceChecks : List (Except String Unit) := [
      expect (importLines == ["import GraphQL.Response", "import TestScalars"])
        s!"the vocabulary header imports were {repr importLines}, expected GraphQL.Response then TestScalars",
      expect (uniqueImports.length == importLines.length)
        s!"the vocabulary header repeats an import line: {repr importLines}",
      expect (countPrefixLines vocabularySource "import TestScalars" == 1)
        s!"the vocabulary module declares import TestScalars {countPrefixLines vocabularySource "import TestScalars"} times, expected once",
      expect (hasLine vocabularySource
          "abbrev GqlScalar_DateTime := TestScalars.Timestamp")
        "the vocabulary module does not alias GqlScalar_DateTime to TestScalars.Timestamp",
      expect (hasLine vocabularySource
          "def GqlDecodeScalar_DateTime : Json → Except DecodeError GqlScalar_DateTime := TestScalars.decodeTimestamp")
        "the vocabulary module does not declare the mapped DateTime decoder",
      expect (hasLine vocabularySource
          "def GqlEncodeScalar_DateTime : GqlScalar_DateTime → Except String Json := TestScalars.encodeTimestamp")
        "the vocabulary module does not declare the mapped DateTime encoder",
      expect (vocabularySource.contains "TestScalars")
        "the vocabulary affirmative control does not find TestScalars",
      expect (!(operationSource.contains "TestScalars"))
        "the operation module contains a TestScalars token",
      expect (operationSource.contains "GqlScalar_DateTime")
        "the operation module does not reference GqlScalar_DateTime",
      expect (operationSource.contains "GqlDecodeScalar_DateTime")
        "the operation module does not reference GqlDecodeScalar_DateTime",
      expect (operationSource.contains "GqlEncodeScalar_DateTime")
        "the operation module does not reference GqlEncodeScalar_DateTime"
    ]
    match collect sourceChecks with
    | .error message => return .error message
    | .ok () => pure ()
    let vocabularyOlean := directory / "ImportedVocab.olean"
    match ← compileSource directory vocabularyPath vocabularyOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let operationOlean := directory / "GeneratedProbeEvent.olean"
    match ← compileSource directory generatedOperationPath operationOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let consumer := directory / "UseImportedScalar.lean"
    IO.FS.writeFile consumer importedScalarConsumerProgram
    match ← runLean directory #["--run", consumer.toString] with
    | .error message => return .error s!"the imported-scalar consumer failed: {message}"
    | .ok (code, out, err) =>
      if code != 0 then
        return .error s!"the imported-scalar consumer exited {code}: {out}{err}"
      let okLines := (out.splitOn "\n").filter fun line => line.startsWith "ok "
      match expect (okLines.length == 4)
          s!"the imported-scalar consumer printed {okLines.length} ok results, expected 4: {out}{err}" with
      | .error message => return .error message
      | .ok () => pure ()
    let unknownMappingPath := directory / "unknown-mapping.json"
    let malformedMappingPath := directory / "malformed-mapping.json"
    let nonStringMappingPath := directory / "non-string-mapping.json"
    IO.FS.writeFile unknownMappingPath sv6UnknownMemberMappingText
    IO.FS.writeFile malformedMappingPath sv6MalformedImportMappingText
    IO.FS.writeFile nonStringMappingPath sv6NonStringImportMappingText
    let unknownOutput := directory / "RefusedUnknown.lean"
    let unknownResult ← runCli #[
      "vocabulary", schemaPath.toString, unknownOutput.toString, "ImportedVocab",
      "--mapping", unknownMappingPath.toString]
    let unknownWrote ← unknownOutput.pathExists
    match checkImportRefusal "the unknown-member mapping refusal" unknownOutput
        unknownResult unknownWrote ["bogus", "unknown member"] with
    | .error message => return .error message
    | .ok () => pure ()
    let malformedOutput := directory / "RefusedMalformed.lean"
    let malformedResult ← runCli #[
      "vocabulary", schemaPath.toString, malformedOutput.toString, "ImportedVocab",
      "--mapping", malformedMappingPath.toString]
    let malformedWrote ← malformedOutput.pathExists
    match checkImportRefusal "the malformed-import mapping refusal" malformedOutput
        malformedResult malformedWrote ["import", "9Bad.Module", "dotted Lean module name"] with
    | .error message => return .error message
    | .ok () => pure ()
    let nonStringOutput := directory / "RefusedNonString.lean"
    let nonStringResult ← runCli #[
      "vocabulary", schemaPath.toString, nonStringOutput.toString, "ImportedVocab",
      "--mapping", nonStringMappingPath.toString]
    let nonStringWrote ← nonStringOutput.pathExists
    match checkImportRefusal "the non-string-import mapping refusal" nonStringOutput
        nonStringResult nonStringWrote ["import", "must be a string"] with
    | .error message => return .error message
    | .ok () => pure (.ok ())

/-! ## SV7: builder and Operation binding produce typed requests -/

private def sv7SchemaText : String :=
  String.intercalate "\n" [
    "input ProbeInput {",
    "  value: String!",
    "}",
    "enum Choice {",
    "  A",
    "  B",
    "}",
    "type Result {",
    "  id: ID!",
    "  choice: Choice",
    "  at: Int",
    "}",
    "type Query {",
    "  probe(required: String!, count: Int!, flag: Boolean, input: ProbeInput!, choice: Choice, after: String): Result",
    "}"
  ]

private def sv7BuilderOperationText : String :=
  String.intercalate "\n" [
    "query BuilderProbe($after: String, $required: String!, $count: Int! = 5, $flag: Boolean, $input: ProbeInput!, $choice: Choice) {",
    "  probe(required: $required, count: $count, flag: $flag, input: $input, choice: $choice, after: $after) {",
    "    id",
    "    choice",
    "    at",
    "  }",
    "}"
  ]

private def sv7ZeroOperationText : String :=
  String.intercalate "\n" [
    "query ZeroProbe {",
    "  probe(required: \"r\", count: 1, input: { value: \"v\" }) {",
    "    id",
    "  }",
    "}"
  ]

private def sv7ExpectedBuilderParameters : String :=
  "(gql_required : String) (gql_input : GqlInput_ProbeInput) (gql_after : GqlPresence (Option String) := .omitted) (gql_count : GqlPresence Int := .omitted) (gql_flag : GqlPresence (Option Bool) := .omitted) (gql_choice : GqlPresence (Option GqlEnum_Choice) := .omitted)"

private def builderProbeConsumerProgram : String :=
  String.intercalate "\n" [
    "import GraphQL.Language",
    "import BuilderVocab",
    "import GeneratedBuilderProbe",
    "import GeneratedZeroProbe",
    "",
    "open Lean (Json)",
    "open GraphQL.Response",
    "open BuilderVocab",
    "open Generated_BuilderProbe",
    "",
    "private def expect (condition : Bool) (message : String) : Except String Unit :=",
    "  if condition then .ok () else .error message",
    "",
    "private def parseJson (label text : String) : Except String Json :=",
    "  match Json.parse text with",
    "  | .ok json => .ok json",
    "  | .error message => .error s!\"{label} is not valid JSON: {message}\"",
    "",
    "private def objectMember? (json : Json) (name : String) : Option Json :=",
    "  (json.getObjVal? name).toOption",
    "",
    "private def expectMember (json : Json) (name : String) : Except String Json :=",
    "  match objectMember? json name with",
    "  | some value => pure value",
    "  | none => throw s!\"the encoded variables omit {name}\"",
    "",
    "private def expectAbsent (json : Json) (name : String) : Except String Unit :=",
    "  match objectMember? json name with",
    "  | none => pure ()",
    "  | some value => throw s!\"the encoded variables contain {name} = {value.compress}, expected omission\"",
    "",
    "private def inputValue : GqlInput_ProbeInput := { gql_value := \"v\" }",
    "",
    "private def requiredVariables : GqlVariables_BuilderProbe :=",
    "  GqlBuildVariables_BuilderProbe \"req\" inputValue",
    "",
    "private def explicitVariables : GqlVariables_BuilderProbe :=",
    "  GqlBuildVariables_BuilderProbe \"req\" inputValue",
    "    (.present (some \"cursor\")) (.present 7) (.present none) (.present (some .«A»))",
    "",
    "private def encodedRequired : Except String Json := do",
    "  let encoded ← GqlEncodeVariables_BuilderProbe requiredVariables",
    "  parseJson \"the encoded required-only variables\" encoded.compress",
    "",
    "private def encodedExplicit : Except String Json := do",
    "  let encoded ← GqlEncodeVariables_BuilderProbe explicitVariables",
    "  parseJson \"the encoded explicit variables\" encoded.compress",
    "",
    "private def parsedBuilderDocument : Except String GraphQL.Language.Document :=",
    "  match GraphQL.Language.parse gqlDocument with",
    "  | .ok document => .ok document",
    "  | .error error => .error s!\"gqlDocument did not parse: {error.message}\"",
    "",
    "private def expectRequest (label : String)",
    "    (result : Except GraphQL.Protocol.Operation.OperationError GraphQL.Protocol.Http.Request) :",
    "    Except String GraphQL.Protocol.Http.Request :=",
    "  match result with",
    "  | .error error => .error s!\"{label} failed: {repr error}\"",
    "  | .ok request => .ok request",
    "",
    "private def expectOperation (label : String)",
    "    (result : Except GraphQL.Protocol.Operation.OperationError",
    "      (GraphQL.Protocol.Operation.Operation GqlVariables_BuilderProbe)) :",
    "    Except String (GraphQL.Protocol.Operation.Operation GqlVariables_BuilderProbe) :=",
    "  match result with",
    "  | .error error => .error s!\"{label} failed: {repr error}\"",
    "  | .ok operation => .ok operation",
    "",
    "private def checkRequiredOnlyEncoding : Except String Unit := do",
    "  let json ← encodedRequired",
    "  let requiredValue ← expectMember json \"required\"",
    "  let inputJson ← expectMember json \"input\"",
    "  let inputMember ← expectMember inputJson \"value\"",
    "  let _ ← expect (requiredValue == Json.str \"req\")",
    "    s!\"the encoded required was {requiredValue.compress}, expected req\"",
    "  let _ ← expect (inputMember == Json.str \"v\")",
    "    s!\"the encoded input.value was {inputMember.compress}, expected v\"",
    "  let _ ← expectAbsent json \"after\"",
    "  let _ ← expectAbsent json \"count\"",
    "  let _ ← expectAbsent json \"flag\"",
    "  expectAbsent json \"choice\"",
    "",
    "private def checkExplicitEncoding : Except String Unit := do",
    "  let json ← encodedExplicit",
    "  let afterValue ← expectMember json \"after\"",
    "  let countValue ← expectMember json \"count\"",
    "  let flagValue ← expectMember json \"flag\"",
    "  let choiceValue ← expectMember json \"choice\"",
    "  let requiredValue ← expectMember json \"required\"",
    "  let inputJson ← expectMember json \"input\"",
    "  let inputMember ← expectMember inputJson \"value\"",
    "  let _ ← expect (afterValue == Json.str \"cursor\")",
    "    s!\"the encoded after was {afterValue.compress}, expected cursor\"",
    "  let _ ← expect (countValue == Json.num (7 : Int))",
    "    s!\"the encoded count was {countValue.compress}, expected 7\"",
    "  let _ ← expect (flagValue == Json.null)",
    "    s!\"the encoded flag was {flagValue.compress}, expected null\"",
    "  let _ ← expect (choiceValue == Json.str \"A\")",
    "    s!\"the encoded choice was {choiceValue.compress}, expected A\"",
    "  let _ ← expect (requiredValue == Json.str \"req\")",
    "    s!\"the encoded required was {requiredValue.compress}, expected req\"",
    "  expect (inputMember == Json.str \"v\")",
    "    s!\"the encoded input.value was {inputMember.compress}, expected v\"",
    "",
    "private def expectedRequiredJson : Except String Json :=",
    "  parseJson \"the expected required-only variables\"",
    "    \"{\\\"required\\\":\\\"req\\\",\\\"input\\\":{\\\"value\\\":\\\"v\\\"}}\"",
    "",
    "private def checkRequestDocumentAndName (label : String)",
    "    (request : GraphQL.Protocol.Http.Request) : Except String Unit := do",
    "  let expected ← parsedBuilderDocument",
    "  let _ ← expect (request.document == expected)",
    "    s!\"{label} carried a document different from the parsed gqlDocument\"",
    "  expect (request.operationName == some \"BuilderProbe\")",
    "    s!\"{label} carried operationName {repr request.operationName}, expected some BuilderProbe\"",
    "",
    "private def checkRequiredRequest : Except String Unit := do",
    "  let request ← expectRequest \"the required-only request\"",
    "    (GqlRequest_BuilderProbe \"req\" inputValue)",
    "  let _ ← checkRequestDocumentAndName \"the required-only request\" request",
    "  let variables ← match request.variables with",
    "    | some variables => pure variables",
    "    | none => throw \"the required-only request carried no variables\"",
    "  let expected ← expectedRequiredJson",
    "  let _ ← expect (variables == expected)",
    "    s!\"the required-only request variables were {variables.compress}, expected {expected.compress}\"",
    "  let _ ← expectAbsent variables \"after\"",
    "  let _ ← expectAbsent variables \"count\"",
    "  let _ ← expectAbsent variables \"flag\"",
    "  expectAbsent variables \"choice\"",
    "",
    "private def checkPresentNullRequest : Except String Unit := do",
    "  let request ← expectRequest \"the present-null request\"",
    "    (GqlRequest_BuilderProbe \"req\" inputValue .omitted .omitted (.present none) .omitted)",
    "  let _ ← checkRequestDocumentAndName \"the present-null request\" request",
    "  let variables ← match request.variables with",
    "    | some variables => pure variables",
    "    | none => throw \"the present-null request carried no variables\"",
    "  let flagValue ← expectMember variables \"flag\"",
    "  let _ ← expect (flagValue == Json.null)",
    "    s!\"the present-null request flag was {flagValue.compress}, expected null\"",
    "  let _ ← expectAbsent variables \"after\"",
    "  let _ ← expectAbsent variables \"count\"",
    "  expectAbsent variables \"choice\"",
    "",
    "private def checkOperationBinding : Except String Unit := do",
    "  let operation ← expectOperation \"the Operation binding\" GqlOperation_BuilderProbe",
    "  let expected ← parsedBuilderDocument",
    "  let _ ← expect (operation.document == expected)",
    "    \"the Operation binding carried a document different from the parsed gqlDocument\"",
    "  let _ ← expect (operation.operationName == some \"BuilderProbe\")",
    "    s!\"the Operation binding carried operationName {repr operation.operationName}, expected some BuilderProbe\"",
    "  match operation.encodeVariables requiredVariables with",
    "  | .error message => throw s!\"the Operation binding encoder refused the required variables: {message}\"",
    "  | .ok encoded => do",
    "    let json ← parseJson \"the Operation binding encoding\" encoded.compress",
    "    let expectedJson ← expectedRequiredJson",
    "    expect (json == expectedJson)",
    "      s!\"the Operation binding encoded {json.compress}, expected {expectedJson.compress}\"",
    "",
    "private def zeroVariables : Generated_ZeroProbe.GqlVariables_ZeroProbe :=",
    "  Generated_ZeroProbe.GqlBuildVariables_ZeroProbe",
    "",
    "private def checkZeroBuilderAndEncoding : Except String Unit := do",
    "  match Generated_ZeroProbe.GqlEncodeVariables_ZeroProbe zeroVariables with",
    "  | .error message => throw s!\"the zero-variable encoder refused its variables: {message}\"",
    "  | .ok encoded => do",
    "    let json ← parseJson \"the zero-variable encoding\" encoded.compress",
    "    let expected ← parseJson \"the expected empty variables\" \"{}\"",
    "    expect (json == expected)",
    "      s!\"the zero-variable encoding was {json.compress}, expected the empty object\"",
    "",
    "private def checkZeroOperationBinding : Except String Unit := do",
    "  match Generated_ZeroProbe.GqlOperation_ZeroProbe with",
    "  | .error error => throw s!\"the zero-variable Operation binding failed: {repr error}\"",
    "  | .ok operation => do",
    "    let expected ← match GraphQL.Language.parse Generated_ZeroProbe.gqlDocument with",
    "      | .ok document => pure document",
    "      | .error error => throw s!\"the zero-variable gqlDocument did not parse: {error.message}\"",
    "    let _ ← expect (operation.document == expected)",
    "      \"the zero-variable Operation binding carried a different document\"",
    "    expect (operation.operationName == some \"ZeroProbe\")",
    "      s!\"the zero-variable Operation binding carried operationName {repr operation.operationName}, expected some ZeroProbe\"",
    "",
    "private def checkZeroRequest : Except String Unit := do",
    "  match Generated_ZeroProbe.GqlRequest_ZeroProbe with",
    "  | .error error => throw s!\"the zero-variable request failed: {repr error}\"",
    "  | .ok request => do",
    "    let expected ← match GraphQL.Language.parse Generated_ZeroProbe.gqlDocument with",
    "      | .ok document => pure document",
    "      | .error error => throw s!\"the zero-variable gqlDocument did not parse: {error.message}\"",
    "    let _ ← expect (request.document == expected)",
    "      \"the zero-variable request carried a different document\"",
    "    let _ ← expect (request.operationName == some \"ZeroProbe\")",
    "      s!\"the zero-variable request carried operationName {repr request.operationName}, expected some ZeroProbe\"",
    "    let variables ← match request.variables with",
    "      | some variables => pure variables",
    "      | none => throw \"the zero-variable request carried no variables\"",
    "    let expectedJson ← parseJson \"the expected empty request variables\" \"{}\"",
    "    expect (variables == expectedJson)",
    "      s!\"the zero-variable request variables were {variables.compress}, expected the empty object\"",
    "",
    "def main : IO Unit := do",
    "  let checks : List (String × Except String Unit) := [",
    "    (\"the required-only builder encodes required members and omits optional ones\", checkRequiredOnlyEncoding),",
    "    (\"the explicit builder encodes optional values and present null\", checkExplicitEncoding),",
    "    (\"the required-only request carries document, operationName, and variables\", checkRequiredRequest),",
    "    (\"the request preserves a present null flag and omits omitted members\", checkPresentNullRequest),",
    "    (\"the Operation binding carries document, operationName, and encoder\", checkOperationBinding),",
    "    (\"the zero-variable builder encodes the empty variables object\", checkZeroBuilderAndEncoding),",
    "    (\"the zero-variable Operation binding carries its document and name\", checkZeroOperationBinding),",
    "    (\"the zero-variable request carries document, operationName, and empty variables\", checkZeroRequest)",
    "  ]",
    "  let mut failures := 0",
    "  for (label, result) in checks do",
    "    match result with",
    "    | .ok () => IO.println s!\"ok   {label}\"",
    "    | .error message =>",
    "      failures := failures + 1",
    "      IO.println s!\"FAIL {label}: {message}\"",
    "  if failures == 0 then",
    "    IO.println \"all builder-probe assertions passed\"",
    "  else",
    "    IO.Process.exit 1"
  ]

private def checkBuilderProbeRequests : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let schemaPath := directory / "schema.graphql"
    let builderOperationPath := directory / "builder_probe.graphql"
    let zeroOperationPath := directory / "zero_probe.graphql"
    let vocabularyPath := directory / "BuilderVocab.lean"
    let builderOperationOutput := directory / "GeneratedBuilderProbe.lean"
    let zeroOperationOutput := directory / "GeneratedZeroProbe.lean"
    IO.FS.writeFile schemaPath sv7SchemaText
    IO.FS.writeFile builderOperationPath sv7BuilderOperationText
    IO.FS.writeFile zeroOperationPath sv7ZeroOperationText
    let vocabularyResult ← runCli #[
      "vocabulary", schemaPath.toString, vocabularyPath.toString, "BuilderVocab"]
    match expectZero "the builder-probe vocabulary generation" vocabularyResult with
    | .error message => return .error message
    | .ok () => pure ()
    if !(← vocabularyPath.pathExists) then
      return .error s!"the builder-probe vocabulary CLI exited 0 but wrote no {vocabularyPath}"
    let builderResult ← runCli #[
      "operation", schemaPath.toString, builderOperationPath.toString, "BuilderProbe",
      builderOperationOutput.toString, "BuilderVocab"]
    match expectZero "the BuilderProbe operation generation" builderResult with
    | .error message => return .error message
    | .ok () => pure ()
    if !(← builderOperationOutput.pathExists) then
      return .error s!"the BuilderProbe operation CLI exited 0 but wrote no {builderOperationOutput}"
    let zeroResult ← runCli #[
      "operation", schemaPath.toString, zeroOperationPath.toString, "ZeroProbe",
      zeroOperationOutput.toString, "BuilderVocab"]
    match expectZero "the ZeroProbe operation generation" zeroResult with
    | .error message => return .error message
    | .ok () => pure ()
    if !(← zeroOperationOutput.pathExists) then
      return .error s!"the ZeroProbe operation CLI exited 0 but wrote no {zeroOperationOutput}"
    let builderSource ← IO.FS.readFile builderOperationOutput
    let zeroSource ← IO.FS.readFile zeroOperationOutput
    let expectedBuilderPrefix : String :=
      "def GqlBuildVariables_BuilderProbe " ++ sv7ExpectedBuilderParameters ++ " :"
    let expectedRequestPrefix : String :=
      "def GqlRequest_BuilderProbe " ++ sv7ExpectedBuilderParameters ++ " :"
    let sourceChecks : List (Except String Unit) := [
      expect (hasPrefixLine builderSource expectedBuilderPrefix)
        "the BuilderProbe builder parameter list does not place gql_required and gql_input first as plain parameters, then gql_after, gql_count, gql_flag, and gql_choice as defaulted GqlPresence parameters",
      expect (countPrefixLines builderSource "def GqlBuildVariables_BuilderProbe " == 1)
        s!"the BuilderProbe module declares def GqlBuildVariables_BuilderProbe {countPrefixLines builderSource "def GqlBuildVariables_BuilderProbe "} times, expected once",
      expect (hasPrefixLine builderSource expectedRequestPrefix)
        "the BuilderProbe request parameter list does not match the required-first builder parameter order and defaulted presence parameters",
      expect (countPrefixLines builderSource "def GqlRequest_BuilderProbe " == 1)
        s!"the BuilderProbe module declares def GqlRequest_BuilderProbe {countPrefixLines builderSource "def GqlRequest_BuilderProbe "} times, expected once",
      expect (hasLine zeroSource "def GqlBuildVariables_ZeroProbe : GqlVariables_ZeroProbe := {}")
        "the ZeroProbe module does not declare a no-argument builder returning the empty variables structure",
      expect (hasLine zeroSource "def GqlOperation_ZeroProbe :")
        "the ZeroProbe module does not declare a no-argument Operation binding",
      expect (hasLine zeroSource "def GqlRequest_ZeroProbe :")
        "the ZeroProbe module does not declare a no-argument request helper"
    ]
    match collect sourceChecks with
    | .error message => return .error message
    | .ok () => pure ()
    let vocabularyOlean := directory / "BuilderVocab.olean"
    match ← compileSource directory vocabularyPath vocabularyOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let builderOlean := directory / "GeneratedBuilderProbe.olean"
    match ← compileSource directory builderOperationOutput builderOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let zeroOlean := directory / "GeneratedZeroProbe.olean"
    match ← compileSource directory zeroOperationOutput zeroOlean with
    | .error message => return .error message
    | .ok () => pure ()
    let consumer := directory / "UseBuilderProbe.lean"
    IO.FS.writeFile consumer builderProbeConsumerProgram
    match ← runLean directory #["--run", consumer.toString] with
    | .error message => return .error s!"the builder-probe consumer failed: {message}"
    | .ok (code, out, err) =>
      if code != 0 then
        return .error s!"the builder-probe consumer exited {code}: {out}{err}"
      let okLines := (out.splitOn "\n").filter fun line => line.startsWith "ok "
      match expect (okLines.length == 8)
          s!"the builder-probe consumer printed {okLines.length} ok results, expected 8: {out}{err}" with
      | .error message => return .error message
      | .ok () => pure (.ok ())

/-! ## SV8: documented CLI refusal and validation branches -/

private def sv8UsageVocabularyLine : String :=
  "  codegen vocabulary <schema.graphql> <output.lean> <vocabulary-module> [--mapping <scalar-mapping.json>] [--operation <operation.graphql>:<operation-name>]..."

private def sv8UsageOperationLine : String :=
  "  codegen operation <schema.graphql> <operation.graphql> <operation-name> <output.lean> <vocabulary-module> [scalar-mapping.json]"

private def sv8NonemptyLines (text : String) : List String :=
  (text.splitOn "\n").filter fun line => !line.trimAscii.toString.isEmpty

/-- Run one usage-refusal case: nonzero exit, the usage text with both subcommand forms on
stderr, and no fresh output created. -/
private def sv8ExpectUsageRefusal (label : String) (args : Array String)
    (outputPath : System.FilePath) : IO (Except String Unit) := do
  let wroteBefore ← outputPath.pathExists
  match ← runCli args with
  | .error message => pure (.error s!"{label}: {message}")
  | .ok (code, out, err) =>
    let wroteAfter ← outputPath.pathExists
    pure do
      let _ ← expect (code != 0) s!"{label} exited 0, expected nonzero"
      let _ ← expect (hasLine err "usage:")
        s!"{label} did not print the usage line: out={out} err={err}"
      let _ ← expect (hasLine err sv8UsageVocabularyLine)
        s!"{label} did not print the vocabulary usage form: err={err}"
      let _ ← expect (hasLine err sv8UsageOperationLine)
        s!"{label} did not print the operation usage form: err={err}"
      expect (!wroteBefore && !wroteAfter)
        s!"{label} created {outputPath} on a usage refusal"

/-- Run one semantic-refusal case: nonzero exit, exactly one nonempty stderr line beginning
`error:` that carries every required diagnostic token, and no fresh output created. -/
private def sv8ExpectErrorRefusal (label : String) (args : Array String)
    (outputPath : System.FilePath) (tokens : List String) : IO (Except String Unit) := do
  let wroteBefore ← outputPath.pathExists
  match ← runCli args with
  | .error message => pure (.error s!"{label}: {message}")
  | .ok (code, out, err) =>
    let wroteAfter ← outputPath.pathExists
    let lines := sv8NonemptyLines err
    pure do
      let _ ← expect (code != 0) s!"{label} exited 0, expected nonzero"
      let _ ← expect (!wroteBefore && !wroteAfter)
        s!"{label} created {outputPath} on a refusal"
      let _ ← expect (lines.length == 1)
        s!"{label} printed {lines.length} nonempty stderr lines, expected exactly one: out={out} err={err}"
      let diagnostic := (lines[0]?).getD ""
      let _ ← expect (diagnostic.startsWith "error:")
        s!"{label} diagnostic did not start with error:: {diagnostic}"
      for token in tokens do
        let _ ← expect (diagnostic.contains token)
          s!"{label} diagnostic did not contain {token}: {diagnostic}"
      pure ()

private def checkDocumentedCliRefusals : IO (Except String Unit) := do
  IO.FS.withTempDir fun directory => do
    let recursiveSchema := directory / "recursive_schema.graphql"
    let recursiveOperation := directory / "recursive_operation.graphql"
    let unmappedOutputSchema := directory / "unmapped_output_schema.graphql"
    let unmappedOutputOperation := directory / "unmapped_output_operation.graphql"
    let unmappedVariableSchema := directory / "unmapped_variable_schema.graphql"
    let unmappedVariableOperation := directory / "unmapped_variable_operation.graphql"
    let simpleSchema := directory / "simple_schema.graphql"
    let simpleOperation := directory / "simple_operation.graphql"
    let multiOperation := directory / "multi_operation.graphql"
    let anonymousOperation := directory / "anonymous_operation.graphql"
    let twoAnonymousOperation := directory / "two_anonymous_operation.graphql"
    let mixedAnonymousOperation := directory / "mixed_anonymous_operation.graphql"
    let badFieldOperation := directory / "bad_field_operation.graphql"
    let badSchema := directory / "bad_schema.graphql"
    let badOperation := directory / "bad_operation.graphql"
    let mappingBadJson := directory / "mapping_bad_json.json"
    let mappingNonArray := directory / "mapping_non_array.json"
    let mappingNonObjectEntry := directory / "mapping_non_object_entry.json"
    let mappingMissingEncoder := directory / "mapping_missing_encoder.json"
    let mappingNonStringName := directory / "mapping_non_string_name.json"
    let mappingUnknownMember := directory / "mapping_unknown_member.json"
    let mappingBadImport := directory / "mapping_bad_import.json"
    let mappingNonStringImport := directory / "mapping_non_string_import.json"
    let missingSchema := directory / "missing_schema.graphql"
    let missingOperation := directory / "missing_operation.graphql"
    IO.FS.writeFile recursiveSchema (String.intercalate "\n" [
      "input A {",
      "  b: B",
      "}",
      "input B {",
      "  a: A",
      "}",
      "type Query {",
      "  probe(a: A): String",
      "}"
    ])
    IO.FS.writeFile recursiveOperation (String.intercalate "\n" [
      "query Probe($a: A) {",
      "  probe(a: $a)",
      "}"
    ])
    IO.FS.writeFile unmappedOutputSchema (String.intercalate "\n" [
      "scalar CustomScalar",
      "type Query {",
      "  probe: CustomScalar",
      "}"
    ])
    IO.FS.writeFile unmappedOutputOperation (String.intercalate "\n" [
      "query Probe {",
      "  probe",
      "}"
    ])
    IO.FS.writeFile unmappedVariableSchema (String.intercalate "\n" [
      "scalar CustomScalar",
      "type Query {",
      "  probe(value: CustomScalar): String",
      "}"
    ])
    IO.FS.writeFile unmappedVariableOperation (String.intercalate "\n" [
      "query Probe($value: CustomScalar) {",
      "  probe(value: $value)",
      "}"
    ])
    IO.FS.writeFile simpleSchema (String.intercalate "\n" [
      "type Query {",
      "  probe: String",
      "}"
    ])
    IO.FS.writeFile simpleOperation (String.intercalate "\n" [
      "query Probe {",
      "  probe",
      "}"
    ])
    IO.FS.writeFile multiOperation (String.intercalate "\n" [
      "query FirstProbe {",
      "  probe",
      "}",
      "query SecondProbe {",
      "  probe",
      "}"
    ])
    IO.FS.writeFile anonymousOperation "query { probe }"
    IO.FS.writeFile twoAnonymousOperation (String.intercalate "\n" [
      "query { probe }",
      "query { probe }"
    ])
    IO.FS.writeFile mixedAnonymousOperation (String.intercalate "\n" [
      "query { probe }",
      "query NamedProbe { probe }"
    ])
    IO.FS.writeFile badFieldOperation (String.intercalate "\n" [
      "query Probe {",
      "  bogusField",
      "}"
    ])
    IO.FS.writeFile badSchema "type Query {"
    IO.FS.writeFile badOperation "query Broken {"
    IO.FS.writeFile mappingBadJson "["
    IO.FS.writeFile mappingNonArray "{}"
    IO.FS.writeFile mappingNonObjectEntry "[1]"
    IO.FS.writeFile mappingMissingEncoder
      "[{\"name\":\"CustomScalar\",\"leanType\":\"String\",\"decoder\":\"asString\"}]"
    IO.FS.writeFile mappingNonStringName
      "[{\"name\":7,\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"e\"}]"
    IO.FS.writeFile mappingUnknownMember
      "[{\"name\":\"CustomScalar\",\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"e\",\"bogus\":\"x\"}]"
    IO.FS.writeFile mappingBadImport
      "[{\"name\":\"CustomScalar\",\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"e\",\"import\":\"9Bad.Module\"}]"
    IO.FS.writeFile mappingNonStringImport
      "[{\"name\":\"CustomScalar\",\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"e\",\"import\":7}]"
    let usageCases : List (String × IO (Except String Unit)) := [
      ("SV8 usage unknown subcommand", do
        let out := directory / "usage_unknown_subcommand.lean"
        sv8ExpectUsageRefusal "unknown subcommand"
          #["unknown", out.toString] out),
      ("SV8 usage vocabulary too few positional arguments", do
        let out := directory / "usage_vocabulary_too_few.lean"
        sv8ExpectUsageRefusal "vocabulary with too few positional arguments"
          #["vocabulary", schemaFixture, out.toString] out),
      ("SV8 usage operation too few arguments", do
        let out := directory / "usage_operation_too_few.lean"
        sv8ExpectUsageRefusal "operation with too few arguments"
          #["operation", schemaFixture, simpleOperation.toString, "Probe", out.toString] out),
      ("SV8 usage vocabulary unknown flag", do
        let out := directory / "usage_vocabulary_unknown_flag.lean"
        sv8ExpectUsageRefusal "vocabulary with unknown flag --bogus"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab", "--bogus"] out),
      ("SV8 usage vocabulary repeated --mapping", do
        let out := directory / "usage_vocabulary_repeated_mapping.lean"
        sv8ExpectUsageRefusal "vocabulary with repeated --mapping"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", scalarMappingFixture, "--mapping", scalarMappingFixture] out),
      ("SV8 usage malformed --operation without colon", do
        let out := directory / "usage_operation_spec_no_colon.lean"
        sv8ExpectUsageRefusal "--operation value without a colon"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--operation", "fixtures/codegen/get_event.graphql"] out),
      ("SV8 usage malformed --operation with empty path", do
        let out := directory / "usage_operation_spec_empty_path.lean"
        sv8ExpectUsageRefusal "--operation value with an empty path"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--operation", ":GetEvent"] out),
      ("SV8 usage malformed --operation with empty name", do
        let out := directory / "usage_operation_spec_empty_name.lean"
        sv8ExpectUsageRefusal "--operation value with an empty operation name"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--operation", "fixtures/codegen/get_event.graphql:"] out)
    ]
    let refusalCases : List (String × IO (Except String Unit)) := [
      ("SV8 missing schema file", do
        let out := directory / "refusal_missing_schema.lean"
        sv8ExpectErrorRefusal "missing schema file"
          #["vocabulary", missingSchema.toString, out.toString, "ProbeVocab"] out
          ["cannot read", missingSchema.toString]),
      ("SV8 missing operation file", do
        let out := directory / "refusal_missing_operation.lean"
        sv8ExpectErrorRefusal "missing operation file"
          #["operation", simpleSchema.toString, missingOperation.toString, "Probe",
            out.toString, "ProbeVocab"] out
          ["cannot read", missingOperation.toString]),
      ("SV8 vocabulary --operation missing operation file", do
        let out := directory / "refusal_vocabulary_operation_missing.lean"
        sv8ExpectErrorRefusal "missing operation file via vocabulary --operation"
          #["vocabulary", simpleSchema.toString, out.toString, "ProbeVocab",
            "--operation", missingOperation.toString ++ ":Probe"] out
          ["cannot read", missingOperation.toString]),
      ("SV8 schema parse error", do
        let out := directory / "refusal_schema_parse.lean"
        sv8ExpectErrorRefusal "schema parse error"
          #["vocabulary", badSchema.toString, out.toString, "ProbeVocab"] out
          ["schema parse error"]),
      ("SV8 operation parse error", do
        let out := directory / "refusal_operation_parse.lean"
        sv8ExpectErrorRefusal "operation parse error"
          #["operation", schemaFixture, badOperation.toString, "Probe",
            out.toString, "ProbeVocab"] out
          ["operation parse error"]),
      ("SV8 unknown operation name", do
        let out := directory / "refusal_unknown_operation.lean"
        sv8ExpectErrorRefusal "unknown operation name"
          #["operation", simpleSchema.toString, multiOperation.toString, "MissingProbe",
            out.toString, "ProbeVocab"] out
          ["declares no operation named", "MissingProbe"]),
      ("SV8 ambiguous operation two anonymous operations", do
        let out := directory / "refusal_two_anonymous_operations.lean"
        sv8ExpectErrorRefusal "two anonymous operations"
          #["operation", simpleSchema.toString, twoAnonymousOperation.toString, "Probe",
            out.toString, "ProbeVocab"] out
          ["more than one anonymous operation", "anonymous"]),
      ("SV8 ambiguous operation anonymous alongside named", do
        let out := directory / "refusal_anonymous_alongside_named.lean"
        sv8ExpectErrorRefusal "anonymous operation alongside named operations"
          #["operation", simpleSchema.toString, mixedAnonymousOperation.toString, "NamedProbe",
            out.toString, "ProbeVocab"] out
          ["anonymous operation alongside named operations", "anonymous"]),
      ("SV8 anonymous operation invalid requested name", do
        let out := directory / "refusal_anonymous_bad_name.lean"
        sv8ExpectErrorRefusal "invalid requested operation name for a sole anonymous operation"
          #["operation", simpleSchema.toString, anonymousOperation.toString, "bad-name",
            out.toString, "ProbeVocab"] out
          ["anonymous", "bad-name", "not a GraphQL name"]),
      ("SV8 validation unknown field", do
        let out := directory / "refusal_validation_field.lean"
        sv8ExpectErrorRefusal "validation failure for an unknown field"
          #["operation", schemaFixture, badFieldOperation.toString, "Probe",
            out.toString, "ProbeVocab"] out
          ["operation validation failed", "fieldExists", "bogusField"]),
      ("SV8 invalid vocabulary module 9Bad on vocabulary", do
        let out := directory / "refusal_vocab_module_9Bad.lean"
        sv8ExpectErrorRefusal "invalid vocabulary module name 9Bad on vocabulary"
          #["vocabulary", schemaFixture, out.toString, "9Bad"] out
          ["invalid vocabulary module name", "9Bad", "dotted Lean module name"]),
      ("SV8 invalid vocabulary module def on vocabulary", do
        let out := directory / "refusal_vocab_module_def.lean"
        sv8ExpectErrorRefusal "invalid vocabulary module name def on vocabulary"
          #["vocabulary", schemaFixture, out.toString, "def"] out
          ["invalid vocabulary module name", "def", "dotted Lean module name"]),
      ("SV8 invalid vocabulary module Bad..Name on vocabulary", do
        let out := directory / "refusal_vocab_module_double_dot.lean"
        sv8ExpectErrorRefusal "invalid vocabulary module name Bad..Name on vocabulary"
          #["vocabulary", schemaFixture, out.toString, "Bad..Name"] out
          ["invalid vocabulary module name", "Bad..Name", "dotted Lean module name"]),
      ("SV8 invalid vocabulary module 9Bad on operation", do
        let out := directory / "refusal_op_module_9Bad.lean"
        sv8ExpectErrorRefusal "invalid vocabulary module name 9Bad on operation"
          #["operation", schemaFixture, "fixtures/codegen/get_event.graphql", "GetEvent",
            out.toString, "9Bad"] out
          ["invalid vocabulary module name", "9Bad", "dotted Lean module name"]),
      ("SV8 invalid vocabulary module Bad..Name on operation", do
        let out := directory / "refusal_op_module_double_dot.lean"
        sv8ExpectErrorRefusal "invalid vocabulary module name Bad..Name on operation"
          #["operation", schemaFixture, "fixtures/codegen/get_event.graphql", "GetEvent",
            out.toString, "Bad..Name"] out
          ["invalid vocabulary module name", "Bad..Name", "dotted Lean module name"]),
      ("SV8 malformed mapping JSON", do
        let out := directory / "refusal_mapping_bad_json.lean"
        sv8ExpectErrorRefusal "malformed mapping JSON"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", mappingBadJson.toString] out
          ["scalar mapping spec parse error"]),
      ("SV8 non-array mapping spec", do
        let out := directory / "refusal_mapping_non_array.lean"
        sv8ExpectErrorRefusal "non-array mapping spec"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", mappingNonArray.toString] out
          ["scalar mapping spec", "JSON array"]),
      ("SV8 non-object mapping entry", do
        let out := directory / "refusal_mapping_non_object_entry.lean"
        sv8ExpectErrorRefusal "non-object mapping entry"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", mappingNonObjectEntry.toString] out
          ["scalar mapping entry 0", "must be a JSON object"]),
      ("SV8 mapping missing required member", do
        let out := directory / "refusal_mapping_missing_encoder.lean"
        sv8ExpectErrorRefusal "mapping missing required member encoder"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", mappingMissingEncoder.toString] out
          ["missing the member", "encoder"]),
      ("SV8 mapping non-string required member", do
        let out := directory / "refusal_mapping_non_string_name.lean"
        sv8ExpectErrorRefusal "mapping non-string name member"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", mappingNonStringName.toString] out
          ["must be a string", "name"]),
      ("SV8 mapping unknown member", do
        let out := directory / "refusal_mapping_unknown_member.lean"
        sv8ExpectErrorRefusal "mapping unknown member bogus"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", mappingUnknownMember.toString] out
          ["unknown member", "bogus"]),
      ("SV8 mapping malformed import", do
        let out := directory / "refusal_mapping_bad_import.lean"
        sv8ExpectErrorRefusal "mapping malformed import 9Bad.Module"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", mappingBadImport.toString] out
          ["9Bad.Module", "dotted Lean module name"]),
      ("SV8 mapping non-string import", do
        let out := directory / "refusal_mapping_non_string_import.lean"
        sv8ExpectErrorRefusal "mapping non-string import member"
          #["vocabulary", schemaFixture, out.toString, "ProbeVocab",
            "--mapping", mappingNonStringImport.toString] out
          ["must be a string", "import"]),
      ("SV8 recursive inputs schema-wide vocabulary", do
        let out := directory / "refusal_recursive_vocabulary.lean"
        sv8ExpectErrorRefusal "recursive input objects in schema-wide vocabulary"
          #["vocabulary", recursiveSchema.toString, out.toString, "RecursiveVocab"] out
          ["recursive", "not supported"]),
      ("SV8 recursive inputs vocabulary --operation", do
        let out := directory / "refusal_recursive_vocabulary_operation.lean"
        sv8ExpectErrorRefusal "recursive input objects in reachability-limited vocabulary"
          #["vocabulary", recursiveSchema.toString, out.toString, "RecursiveVocab",
            "--operation", recursiveOperation.toString ++ ":Probe"] out
          ["recursive", "not supported"]),
      ("SV8 recursive inputs operation", do
        let out := directory / "refusal_recursive_operation.lean"
        sv8ExpectErrorRefusal "recursive input objects in operation generation"
          #["operation", recursiveSchema.toString, recursiveOperation.toString, "Probe",
            out.toString, "RecursiveVocab"] out
          ["recursive", "not supported"]),
      ("SV8 unmapped custom scalar in operation output", do
        let out := directory / "refusal_unmapped_output_scalar.lean"
        sv8ExpectErrorRefusal "unmapped custom scalar in an operation output field"
          #["operation", unmappedOutputSchema.toString, unmappedOutputOperation.toString,
            "Probe", out.toString, "UnmappedVocab"] out
          ["CustomScalar", "not mapped"]),
      ("SV8 unmapped custom scalar in operation variable", do
        let out := directory / "refusal_unmapped_variable_scalar.lean"
        sv8ExpectErrorRefusal "unmapped custom scalar in an operation variable"
          #["operation", unmappedVariableSchema.toString, unmappedVariableOperation.toString,
            "Probe", out.toString, "UnmappedVocab"] out
          ["CustomScalar", "not mapped"])
    ]
    let mut failures : List String := []
    for (label, check) in usageCases ++ refusalCases do
      match ← check with
      | .ok () => pure ()
      | .error message => failures := failures ++ [s!"{label}: {message}"]
    match failures with
    | [] => pure (.ok ())
    | _ => pure (.error (String.intercalate "; " failures))

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("SV1 shared vocabulary across two operations", checkSharedVocabulary),
    ("SV2 GitHub reachability-limited vocabulary and cost line",
      checkGitHubReachabilityVocabulary),
    ("SV3 unmapped input-referenced scalar refusal and mapped control",
      checkUnmappedScalarRefusal),
    ("SV4 tracked fixtures regenerate byte-identically and share the vocabulary",
      checkTrackedRegeneration),
    ("SV5 enum above the constructor limit emits a string wrapper",
      checkEnumConstructorWrapper),
    ("SV6 scalar mapping import compiles the generated module",
      checkImportedScalarMapping),
    ("SV7 builder and Operation binding produce typed requests",
      checkBuilderProbeRequests),
    ("SV8 documented CLI refusal and validation branches",
      checkDocumentedCliRefusals)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all shared-vocabulary checks passed"
  else
    IO.println s!"{failures} shared-vocabulary check(s) failed"
    IO.Process.exit 1
