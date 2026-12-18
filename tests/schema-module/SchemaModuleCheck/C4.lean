import SchemaModuleCheck.Harness

/-!
# `SchemaModuleCheck.C4`

Behavior-contract scenarios SM19–SM20 for the GitHub-scale schema-module evidence: generating
`GithubSchema.lean` from `fixtures/codegen/github-schema.graphql` into a temporary directory,
compiling it, and running a consumer that decodes the generated `schema`/`decode`/`encoded`
surface, compares it with `GraphQL.Schema.SDL.parse` of the same tracked SDL, validates the two
tracked GitHub operations plus two inline bad operations under both schemas with exact
`ValidationError` equality on refusals, and reports the measured costs. SM20 observes the
`fixtures/schema-module/` directory listing.

Scratch files live under an OS temporary directory outside the repository and are removed on
every controlled path, with the directory observed absent after cleanup. No scenario calls
generator internals, a network, or an external service.
-/

open SchemaModuleCheck

namespace SchemaModuleCheck.C4

/-! ## Consumer program and inline operations -/

private def sm19BadFieldOperation : String :=
  "query { repository(owner: \"o\", name: \"n\") { nope } }"

private def sm19MissingRequiredOperation : String :=
  "query { repository(owner: \"o\") { id } }"

private def consumerSource (sdlSource repoIssuesSource createIssueSource : String) : String :=
  String.intercalate "\n" [
    "import GithubSchema",
    "import SchemaModule.Facts",
    "import GraphQL.Schema.SDL",
    "import GraphQL.Schema.Type",
    "import GraphQL.Language",
    "import GraphQL.Validation",
    "",
    "def githubSDL : String := " ++ reprStr sdlSource,
    "def repoIssuesOperation : String := " ++ reprStr repoIssuesSource,
    "def createIssueOperation : String := " ++ reprStr createIssueSource,
    "def badFieldOperation : String := " ++ reprStr sm19BadFieldOperation,
    "def missingRequiredOperation : String := " ++ reprStr sm19MissingRequiredOperation,
    "",
    "def yesNo (condition : Bool) : String :=",
    "  if condition then \"yes\" else \"no\"",
    "",
    "def parseOperation (label source : String) : IO (Option GraphQL.Language.LocatedDocument) := do",
    "  match GraphQL.Language.parseLocated source with",
    "  | .ok located => pure (some located)",
    "  | .error error =>",
    "      IO.eprintln s!\"{label}: operation parse failed at {error.position.line}:{error.position.column}: {error.message}\"",
    "      pure none",
    "",
    "def checkAccepted (label : String) (reference candidate : GraphQL.Schema.Schema)",
    "    (source : String) : IO Bool := do",
    "  match ← parseOperation label source with",
    "  | none => pure false",
    "  | some located =>",
    "      match GraphQL.Validation.validate reference located with",
    "      | .ok () =>",
    "          match GraphQL.Validation.validate candidate located with",
    "          | .ok () =>",
    "              IO.println s!\"result {label} reference=accept candidate=accept agree=yes\"",
    "              pure true",
    "          | .error candidateError =>",
    "              IO.eprintln s!\"{label}: refused under the candidate schema: {repr candidateError}\"",
    "              IO.println s!\"result {label} reference=accept candidate=refuse agree=no\"",
    "              pure false",
    "      | .error referenceError =>",
    "          match GraphQL.Validation.validate candidate located with",
    "          | .ok () =>",
    "              IO.eprintln s!\"{label}: refused under the reference schema: {repr referenceError}\"",
    "              IO.println s!\"result {label} reference=refuse candidate=accept agree=no\"",
    "              pure false",
    "          | .error candidateError =>",
    "              IO.eprintln s!\"{label}: refused under both schemas where acceptance was expected: reference {repr referenceError}, candidate {repr candidateError}\"",
    "              IO.println s!\"result {label} reference=refuse candidate=refuse agree=no\"",
    "              pure false",
    "",
    "def checkRefused (label : String) (reference candidate : GraphQL.Schema.Schema)",
    "    (source : String) : IO Bool := do",
    "  match ← parseOperation label source with",
    "  | none => pure false",
    "  | some located =>",
    "      match GraphQL.Validation.validate reference located with",
    "      | .error referenceError =>",
    "          match GraphQL.Validation.validate candidate located with",
    "          | .error candidateError =>",
    "              if referenceError == candidateError then",
    "                IO.println s!\"result {label} reference=refuse candidate=refuse error_equal=yes layer={repr (referenceError.layer)}\"",
    "                pure true",
    "              else",
    "                IO.eprintln s!\"{label}: refusals differ: reference {repr referenceError}, candidate {repr candidateError}\"",
    "                IO.println s!\"result {label} reference=refuse candidate=refuse error_equal=no layer={repr (referenceError.layer)}\"",
    "                pure false",
    "          | .ok () =>",
    "              IO.eprintln s!\"{label}: refused under the reference schema ({repr referenceError}) but accepted under the candidate\"",
    "              IO.println s!\"result {label} reference=refuse candidate=accept error_equal=no layer={repr (referenceError.layer)}\"",
    "              pure false",
    "      | .ok () =>",
    "          match GraphQL.Validation.validate candidate located with",
    "          | .error candidateError =>",
    "              IO.eprintln s!\"{label}: accepted under the reference schema but refused under the candidate ({repr candidateError})\"",
    "              IO.println s!\"result {label} reference=accept candidate=refuse error_equal=no\"",
    "              pure false",
    "          | .ok () =>",
    "              IO.eprintln s!\"{label}: expected a validation refusal under both schemas\"",
    "              IO.println s!\"result {label} reference=accept candidate=accept agree=no\"",
    "              pure false",
    "",
    "def main : IO UInt32 := do",
    "  let decodeStart ← IO.monoMsNow",
    "  let encoded : String := GithubSchema.encoded",
    "  let decodeResult : Except String GraphQL.Schema.Schema := GithubSchema.decode",
    "  let decodeFactsResult : Except String GraphQL.Schema.Schema := SchemaModule.Facts.decodeFacts encoded",
    "  let candidate : GraphQL.Schema.Schema := GithubSchema.schema",
    "  let decodeEnd ← IO.monoMsNow",
    "  let decodeMs := decodeEnd - decodeStart",
    "  match decodeResult with",
    "  | .error message =>",
    "      IO.eprintln s!\"decode refused: {message}\"",
    "      pure 1",
    "  | .ok decoded =>",
    "      match decodeFactsResult with",
    "      | .error message =>",
    "          IO.eprintln s!\"decodeFacts refused: {message}\"",
    "          pure 1",
    "      | .ok decodedFromFacts =>",
    "          if candidate != decoded then",
    "            IO.eprintln \"schema constant differs from decode result\"",
    "            pure 1",
    "          else if candidate != decodedFromFacts then",
    "            IO.eprintln \"schema constant differs from decodeFacts result\"",
    "            pure 1",
    "          else",
    "            let referenceStart ← IO.monoMsNow",
    "            let referenceResult := GraphQL.Schema.SDL.parse githubSDL",
    "            let referenceEnd ← IO.monoMsNow",
    "            let referenceParseMs := referenceEnd - referenceStart",
    "            match referenceResult with",
    "            | .error error =>",
    "                IO.eprintln s!\"reference GitHub SDL parse failed at {error.position.line}:{error.position.column}: {error.message}\"",
    "                pure 1",
    "            | .ok reference =>",
    "                let decodedCount := candidate.types.length",
    "                let referenceCount := reference.types.length",
    "                let typesAgree := decodedCount == referenceCount && referenceCount == 1870",
    "                IO.println s!\"types decoded={decodedCount} reference={referenceCount} agree={yesNo typesAgree}\"",
    "                let validationStart ← IO.monoMsNow",
    "                let repoOk ← checkAccepted \"repo_issues\" reference candidate repoIssuesOperation",
    "                let createOk ← checkAccepted \"create_issue\" reference candidate createIssueOperation",
    "                let badOk ← checkRefused \"bad_field\" reference candidate badFieldOperation",
    "                let missingOk ← checkRefused \"missing_required\" reference candidate missingRequiredOperation",
    "                let validationEnd ← IO.monoMsNow",
    "                let validationTotalMs := validationEnd - validationStart",
    "                IO.println s!\"costs decode_ms={decodeMs} reference_parse_ms={referenceParseMs} validation_total_ms={validationTotalMs}\"",
    "                if typesAgree && repoOk && createOk && badOk && missingOk then",
    "                  pure 0",
    "                else",
    "                  pure 1"
  ] ++ "\n"

/-! ## Structured output parsing and exact field-map checks -/

private structure ParsedConsumerOutput where
  typesFields : List (String × String)
  results : List (String × List (String × String))
  costsFields : List (String × String)

private def parseKeyValues (what : String) (tokens : List String) :
    Except String (List (String × String)) := do
  let rec go (acc : List (String × String)) (seen : List String) :
      List String → Except String (List (String × String))
    | [] => pure acc.reverse
    | token :: rest =>
        match token.splitOn "=" with
        | [key, value] =>
            if key.isEmpty then
              throw s!"{what}: empty field key in token {repr token}"
            else if seen.contains key then
              throw s!"{what}: duplicate field key {repr key}"
            else
              go ((key, value) :: acc) (key :: seen) rest
        | _ => throw s!"{what}: token {repr token} is not key=value"
  go [] [] tokens

private def parseConsumerOutput (stdout : String) : Except String ParsedConsumerOutput := do
  let lines := (stdout.splitOn "\n").map (fun line => line.trimAscii.toString)
    |>.filter (fun line => !line.isEmpty)
  let mut typesFields : Option (List (String × String)) := none
  let mut results : List (String × List (String × String)) := []
  let mut costsFields : Option (List (String × String)) := none
  for line in lines do
    if line.startsWith "types " then
      let fields ← parseKeyValues "types line" (((line.drop 6).toString).splitOn " ")
      match typesFields with
      | some _ => throw "duplicate types line in consumer output"
      | none => typesFields := some fields
    else if line.startsWith "result " then
      let rest := (line.drop 7).toString
      match rest.splitOn " " with
      | label :: fieldTokens =>
          if label.isEmpty then
            throw "empty result label in consumer output"
          let fields ← parseKeyValues s!"result {label} line" fieldTokens
          results := results ++ [(label, fields)]
      | [] => throw "result line without a label in consumer output"
    else if line.startsWith "costs " then
      let fields ← parseKeyValues "costs line" (((line.drop 6).toString).splitOn " ")
      match costsFields with
      | some _ => throw "duplicate costs line in consumer output"
      | none => costsFields := some fields
    else
      pure ()
  match typesFields, costsFields with
  | some typesFound, some costsFound =>
      pure ({ typesFields := typesFound, results := results, costsFields := costsFound } :
        ParsedConsumerOutput)
  | none, _ => throw "missing types line in consumer output"
  | some _, none => throw "missing costs line in consumer output"

private def findField (fields : List (String × String)) (key : String) : Option String :=
  match fields.find? (fun entry => entry.1 == key) with
  | some (_, value) => some value
  | none => none

private def expectExactFields (what : String) (fields : List (String × String))
    (expected : List (String × String)) : Except String Unit := do
  if fields.length != expected.length then
    throw s!"{what}: observed fields {repr fields}, expected {repr expected}"
  for (key, expectedValue) in expected do
    match findField fields key with
    | none => throw s!"{what}: missing field {repr key} in {repr fields}"
    | some value =>
        if value != expectedValue then
          throw s!"{what}: field {repr key} was {repr value}, expected {repr expectedValue}"
  let expectedKeys := expected.map (fun entry => entry.1)
  for (key, _) in fields do
    if !(expectedKeys.contains key) then
      throw s!"{what}: unexpected field {repr key} in {repr fields}"
  pure ()

private def requireNumericField (what : String) (fields : List (String × String))
    (key : String) : Except String String := do
  match findField fields key with
  | none => throw s!"{what}: missing field {repr key}"
  | some value =>
      if value.isEmpty || !(value.all fun c => c.isDigit) then
        throw s!"{what}: field {repr key} value {repr value} is not numeric"
      else
        pure value

private def expectRefusalLayer (what : String) (reference : GraphQL.Schema.Schema)
    (operation : String) : Except String String := do
  match validateSource reference what operation with
  | .error message => throw message
  | .ok (.ok ()) => throw s!"{what}: expected a refusal under the reference schema"
  | .ok (.error error) => pure (reprStr error.layer)

private def verifyConsumerOutput (output : ProcessOutput) (sdlSource : String) :
    Except String (String × String × String) := do
  let parsed ← parseConsumerOutput output.stdout
  let referenceSchema ← parseSDL "SM19 reference GitHub SDL" sdlSource
  let referenceCount := referenceSchema.types.length
  if referenceCount != 1870 then
    throw s!"SM19 reference SDL type count: observed {referenceCount}, expected 1870"
  expectExactFields "SM19 types line" parsed.typesFields
    [("decoded", toString referenceCount), ("reference", toString referenceCount),
      ("agree", "yes")]
  let labels := parsed.results.map (fun entry => entry.1)
  if labels.length != 4 then
    throw s!"SM19 result lines: observed {labels.length} ({repr labels}), expected 4"
  let expectedLabels := ["repo_issues", "create_issue", "bad_field", "missing_required"]
  for label in expectedLabels do
    if (labels.filter (fun actual => actual == label)).length != 1 then
      throw s!"SM19 result lines: expected exactly one {label} line, observed labels {repr labels}"
  for label in labels do
    if !(expectedLabels.contains label) then
      throw s!"SM19 result lines: unexpected result label {repr label}"
  let findResultFields (label : String) : List (String × String) :=
    match parsed.results.find? (fun entry => entry.1 == label) with
    | some (_, fields) => fields
    | none => []
  expectExactFields "SM19 result repo_issues" (findResultFields "repo_issues")
    [("reference", "accept"), ("candidate", "accept"), ("agree", "yes")]
  expectExactFields "SM19 result create_issue" (findResultFields "create_issue")
    [("reference", "accept"), ("candidate", "accept"), ("agree", "yes")]
  let badLayer ← expectRefusalLayer "SM19 bad_field reference validation" referenceSchema
    sm19BadFieldOperation
  expectExactFields "SM19 result bad_field" (findResultFields "bad_field")
    [("reference", "refuse"), ("candidate", "refuse"), ("error_equal", "yes"),
      ("layer", badLayer)]
  let missingLayer ← expectRefusalLayer "SM19 missing_required reference validation"
    referenceSchema sm19MissingRequiredOperation
  expectExactFields "SM19 result missing_required" (findResultFields "missing_required")
    [("reference", "refuse"), ("candidate", "refuse"), ("error_equal", "yes"),
      ("layer", missingLayer)]
  let costKeys := ["decode_ms", "reference_parse_ms", "validation_total_ms"]
  let actualCostKeys := parsed.costsFields.map (fun entry => entry.1)
  if actualCostKeys.length != costKeys.length ||
      !(actualCostKeys.all (fun key => costKeys.contains key)) then
    throw s!"SM19 costs line: observed fields {repr actualCostKeys}, expected exactly {repr costKeys}"
  let decodeMs ← requireNumericField "SM19 costs line" parsed.costsFields "decode_ms"
  let referenceParseMs ← requireNumericField "SM19 costs line" parsed.costsFields
    "reference_parse_ms"
  let validationTotalMs ← requireNumericField "SM19 costs line" parsed.costsFields
    "validation_total_ms"
  pure (decodeMs, referenceParseMs, validationTotalMs)

/-! ## Process and file helpers -/

private def readBytesPath (what path : String) : IO (Except String ByteArray) := do
  try
    pure (.ok (← IO.FS.readBinFile path))
  catch error =>
    pure (.error s!"{what}: could not read {path}: {error}")

private def writeConsumerSource (what : String) (dir : System.FilePath)
    (sourceName source : String) : IO (Except String Unit) := do
  try
    IO.FS.writeFile (pathJoin dir sourceName).toString source
    pure (.ok ())
  catch error =>
    pure (.error s!"{what}: could not write consumer source {sourceName}: {error}")

private def readGithubFixtureTexts :
    IO (Except String (String × String × String)) := do
  match ← readFixture githubSchemaPath with
  | .error message => pure (.error s!"SM19 github SDL fixture: {message}")
  | .ok sdlSource =>
      match ← readFixture githubRepositoryIssuesPath with
      | .error message => pure (.error s!"SM19 github repository-issues fixture: {message}")
      | .ok repoIssuesSource =>
          match ← readFixture githubCreateIssuePath with
          | .error message => pure (.error s!"SM19 github create-issue fixture: {message}")
          | .ok createIssueSource =>
              pure (.ok (sdlSource, repoIssuesSource, createIssueSource))

/-! ## SM19 — GitHub module generates, compiles, decodes, and validates operations identically to the SDL-parsed GitHub schema, with costs recorded -/

private def runSm19Consumer (dir : System.FilePath) (generationMs compileMs : Nat)
    (moduleBytes oleanBytes : ByteArray)
    (sdlSource repoIssuesSource createIssueSource : String) : IO (Except String Unit) := do
  let source := consumerSource sdlSource repoIssuesSource createIssueSource
  match ← writeConsumerSource "SM19 consumer" dir "GithubConsumer.lean" source with
  | .error message => pure (.error message)
  | .ok () =>
      match ← runLeanProgram dir "GithubConsumer.lean" with
      | .error message => pure (.error s!"SM19 consumer: {message}")
      | .ok consumerOutput =>
          match verifyConsumerOutput consumerOutput sdlSource with
          | .error message => pure (.error message)
          | .ok (decodeMs, referenceParseMs, validationTotalMs) =>
              let consumerText := (String.trimAscii consumerOutput.stdout).toString
              if !consumerText.isEmpty then
                IO.println consumerText
              IO.println s!"cost generation_ms={generationMs} compile_ms={compileMs} module_bytes={moduleBytes.size} olean_bytes={oleanBytes.size} decode_ms={decodeMs} reference_parse_ms={referenceParseMs} validation_total_ms={validationTotalMs}"
              pure (.ok ())

private def sm19AfterFixtures (dir : System.FilePath)
    (sdlSource repoIssuesSource createIssueSource : String) : IO (Except String Unit) := do
  let outputPath := pathJoin dir "GithubSchema.lean"
  let (genResult, generationMs) ← timed (runGenerator
    #["sdl", githubSchemaPath, outputPath.toString, "GithubSchema"])
  match genResult with
  | .error message => pure (.error s!"SM19 generation: {message}")
  | .ok genOutput =>
      if genOutput.exitCode != 0 then
        pure (.error s!"SM19 generation: generator exited with code {genOutput.exitCode}; stdout {repr genOutput.stdout}; stderr {repr genOutput.stderr}")
      else
        match ← readBytesPath "SM19 generated module" outputPath.toString with
        | .error message => pure (.error message)
        | .ok moduleBytes =>
            if moduleBytes.size == 0 then
              pure (.error s!"SM19 generation: generated module {outputPath.toString} is empty")
            else
              let (compileResult, compileMs) ← timed
                (compileLean dir "GithubSchema.lean" "GithubSchema.olean")
              match compileResult with
              | .error message => pure (.error s!"SM19 compile: {message}")
              | .ok _ =>
                  let oleanPath := pathJoin dir "GithubSchema.olean"
                  match ← readBytesPath "SM19 compiled olean" oleanPath.toString with
                  | .error message => pure (.error message)
                  | .ok oleanBytes =>
                      if oleanBytes.size == 0 then
                        pure (.error s!"SM19 compile: compiled olean {oleanPath.toString} is empty")
                      else
                        runSm19Consumer dir generationMs compileMs moduleBytes oleanBytes
                          sdlSource repoIssuesSource createIssueSource

private def sm19Body (dir : System.FilePath) : IO (Except String Unit) := do
  let root ← IO.currentDir
  let dirText := dir.toString
  let rootText := root.toString
  if dirText == rootText || dirText.startsWith (rootText ++ "/") then
    return .error s!"SM19 temp directory {repr dirText} is inside the repository {repr rootText}"
  match ← readGithubFixtureTexts with
  | .error message => pure (.error message)
  | .ok (sdlSource, repoIssuesSource, createIssueSource) =>
      sm19AfterFixtures dir sdlSource repoIssuesSource createIssueSource

private def checkSm19 : IO (Except String Unit) := do
  match ← createTempDir with
  | .error message => pure (.error s!"SM19 temporary directory creation: {message}")
  | .ok dir =>
      let bodyResult ← try
          sm19Body dir
        catch error =>
          pure (.error s!"SM19 check threw: {error}")
      let cleanupResult ← removeTempDir dir
      let leftover ← try
          dir.pathExists
        catch _ =>
          pure true
      match bodyResult with
      | .error message =>
          match cleanupResult with
          | .error cleanup => pure (.error s!"{message}; temp cleanup failed: {cleanup}")
          | .ok () =>
              if leftover then
                pure (.error s!"{message}; temp directory {dir.toString} still exists after cleanup")
              else
                pure (.error message)
      | .ok () =>
          match cleanupResult with
          | .error cleanup => pure (.error s!"SM19 temp cleanup: {cleanup}")
          | .ok () =>
              if leftover then
                pure (.error s!"SM19 temp directory {dir.toString} still exists after cleanup")
              else
                pure (.ok ())

/-! ## SM20 — no GitHub module is tracked and tracked fixture modules are unchanged -/

private def listSchemaModuleFixtures : IO (Except String (Array String)) := do
  try
    let entries ← System.FilePath.readDir (System.FilePath.mk "fixtures/schema-module")
    pure (.ok (entries.map fun entry => entry.fileName))
  catch error =>
    pure (.error s!"SM20 could not list fixtures/schema-module: {error}")

private def checkSm20 : IO (Except String Unit) := do
  match ← listSchemaModuleFixtures with
  | .error message => pure (.error message)
  | .ok names =>
      let checks : Except String Unit := do
        let _ ← expectTrue
          "SM20 positive control: fixtures/schema-module lists FixtureSchema.lean"
          (names.contains "FixtureSchema.lean")
        let _ ← expectTrue
          "SM20 positive control: fixtures/schema-module lists ServiceNeutralSchema.lean"
          (names.contains "ServiceNeutralSchema.lean")
        for name in names do
          let _ ← expectTrue s!"SM20 entry {repr name} does not start with Github"
            (!(name.startsWith "Github"))
          let _ ← expectTrue s!"SM20 entry {repr name} is not a compiled artifact"
            (!(name.endsWith ".olean") && !(name.endsWith ".ilean"))
          let _ ← expectTrue s!"SM20 entry {repr name} is not a scratch artifact"
            (!(name.startsWith ".") && !(name.endsWith ".tmp") && !(name.endsWith "~") &&
              !(name.endsWith ".bak"))
          let _ ← expectTrue s!"SM20 entry {repr name} is a Lean fixture module"
            (name.endsWith ".lean")
        pure ()
      pure checks

/-! ## Case list -/

/-- The C4 scenario cases, one per SM heading. -/
def cases : IO (Array CaseResult) := do
  let sm19 ← runCase
    "SM19 GitHub module generates, compiles, decodes, and validates identically with costs recorded"
    checkSm19
  let sm20 ← runCase
    "SM20 no GitHub schema module is tracked and tracked fixture modules are unchanged"
    checkSm20
  pure #[sm19, sm20]

end SchemaModuleCheck.C4
