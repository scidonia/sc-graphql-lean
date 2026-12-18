import MacroCheck.Harness

/-!
# `MacroCheck.C3`

Behavior-contract scenarios GM3a–GM3e for compile-failure diagnostics: GraphQL parse and
validation diagnostics mapped into the invoking Lean source inside a raw-string literal, and
schema diagnostics reported at the schema identifier.
-/

open MacroCheck

namespace MacroCheck.C3

/-! ## Source and position helpers -/

private def writeSource (dir : System.FilePath) (sourceName source : String) :
    IO (Except String Unit) := do
  try
    IO.FS.writeFile (pathJoin dir sourceName) source
    pure (.ok ())
  catch error =>
    pure (.error s!"could not write scratch source {sourceName}: {error}")

private def fixtureProbeSource (document : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "\n" ++
  "def probe : GraphQL.Language.Document :=\n" ++
  "  gql% FixtureSchema.schema r#\"" ++ document ++ "\"#\n"

private def schemaProbeSource (moduleName document : String) : String :=
  "import GqlMacro\n" ++
  "import " ++ moduleName ++ "\n" ++
  "\n" ++
  "def probe : GraphQL.Language.Document :=\n" ++
  "  gql% " ++ moduleName ++ ".schema r#\"" ++ document ++ "\"#\n"

private def prefixBefore? (haystack needle : String) : Option String :=
  match haystack.splitOn needle with
  | pre :: _ :: _ => some pre
  | _ => none

/-- The one-based line and zero-based character column of `offset` characters into `source`,
matching the compiler's `FileMap.toPosition` convention for a single file. -/
private def positionOfCharOffset (source : String) (offset : Nat) : Nat × Nat :=
  let rec go (chars : List Char) (line column : Nat) : Nat × Nat :=
    match chars with
    | [] => (line, column)
    | '\n' :: rest => go rest (line + 1) 0
    | _ :: rest => go rest line (column + 1)
  go (source.toList.take offset) 1 0

/-- The GraphQL one-based column of `target` in a single-line `document`, together with the
mapped Lean line and column of that content byte in `probeSource`. -/
private def expectedValidationPositions (probeSource document target : String) :
    Except String (Nat × Nat × Nat) := do
  let docPrefix ← match prefixBefore? document target with
    | some pre => pure pre
    | none => throw s!"probe document does not contain {repr target}"
  let probePrefix ← match prefixBefore? probeSource "r#\"" with
    | some pre => pure pre
    | none => throw "probe source does not contain a raw string literal"
  let gqlColumn := docPrefix.toList.length + 1
  let contentOffset := probePrefix.toList.length + 3
  let targetOffset := contentOffset + docPrefix.toList.length
  let (line, column) := positionOfCharOffset probeSource targetOffset
  pure (gqlColumn, line, column)

private def expectedIdentifierPosition (probeSource identifier : String) :
    Except String (Nat × Nat) := do
  match prefixBefore? probeSource identifier with
  | some pre =>
      let (line, column) := positionOfCharOffset probeSource pre.toList.length
      pure (line, column)
  | none => throw s!"probe source does not contain schema identifier {repr identifier}"

/-! ## Diagnostic output helpers -/

private def outputText (output : ProcessOutput) : String :=
  output.stdout ++ "\n" ++ output.stderr

private def diagnosticLine? (output : ProcessOutput) (marker : String) : Option String :=
  (outputText output).splitOn "\n" |>.find? fun line =>
    containsSubstring line ": error:" && containsSubstring line marker

private def errorLocation (sourceName line : String) :
    Except String (String × Nat × Nat) := do
  let locPart ← match prefixBefore? line ": error:" with
    | some part => pure part
    | none => throw s!"diagnostic line has no error location: {repr line}"
  match locPart.splitOn ":" with
  | [file, lineText, columnText] =>
      match lineText.toNat?, columnText.toNat? with
      | some lineNumber, some columnNumber => pure (file, lineNumber, columnNumber)
      | _, _ =>
          throw s!"{sourceName}: diagnostic location is not numeric in {repr line}"
  | _ => throw s!"{sourceName}: unexpected diagnostic location format in {repr line}"

private def expectAllSubstrings (what line : String) (substrings : List String) :
    Except String Unit := do
  for substring in substrings do
    let _ ← expectTrue s!"{what}: diagnostic line missing {repr substring}: {repr line}"
      (containsSubstring line substring)
  pure ()

private def expectDiagnosticLocation (what probeName line : String)
    (expectedLine expectedColumn : Nat) : Except String Unit := do
  let (file, lineNumber, columnNumber) ← errorLocation probeName line
  let _ ← expectEq s!"{what}: diagnostic file" file probeName
  let _ ← expectEq s!"{what}: diagnostic line" lineNumber expectedLine
  let _ ← expectEq s!"{what}: diagnostic column" columnNumber expectedColumn
  pure ()

private def checkProbeOutput (what probeName : String) (output : ProcessOutput)
    (marker : String) (substrings : List String) (expectedLine expectedColumn : Nat) :
    Except String String := do
  let _ ← expectTrue s!"{what}: probe must fail elaboration" (output.exitCode != 0)
  let text := outputText output
  let line ← match diagnosticLine? output marker with
    | some line => pure line
    | none =>
        throw s!"{what}: no diagnostic line containing {repr marker}; output: {repr text}"
  let _ ← expectAllSubstrings what text substrings
  let _ ← expectDiagnosticLocation what probeName line expectedLine expectedColumn
  pure line

private def checkFixtureProbe (what marker document target : String)
    (substrings : List String) : IO (Except String Unit) := do
  withTempDir fun dir => do
    match ← compileFixtureSchemaModule dir with
    | .error message => pure (.error s!"{what}: {message}")
    | .ok _ =>
        let probeName := "Gm3Probe.lean"
        let probe := fixtureProbeSource document
        match ← writeSource dir probeName probe with
        | .error message => pure (.error message)
        | .ok () =>
            match expectedValidationPositions probe document target with
            | .error message => pure (.error s!"{what}: {message}")
            | .ok (gqlColumn, expectedLine, expectedColumn) =>
                match ← runLeanFile dir probeName with
                | .error message => pure (.error s!"{what}: probe run failed: {message}")
                | .ok output =>
                    match checkProbeOutput what probeName output marker
                        (substrings ++ [s!"(GraphQL 1:{gqlColumn})"])
                        expectedLine expectedColumn with
                    | .error message => pure (.error message)
                    | .ok line =>
                        IO.println line
                        pure (.ok ())

/-! ## GM3a–GM3d — GraphQL parse and validation diagnostics -/

private def checkGm3a : IO (Except String Unit) :=
  checkFixtureProbe "GM3a"
    "GraphQL validation failed in the field rules (fieldExists)"
    "query { event(id: \"1\", until: \"2024-01-01T00:00:00Z\") { noSuchField } }"
    "noSuchField"
    ["GraphQL validation failed in the field rules (fieldExists)", "noSuchField"]

private def checkGm3b : IO (Except String Unit) :=
  checkFixtureProbe "GM3b"
    "GraphQL validation failed in the field rules (argumentType)"
    "query { users(first: \"ten\") { id } }"
    "first"
    ["GraphQL validation failed in the field rules (argumentType)", "first"]

private def checkGm3c : IO (Except String Unit) :=
  checkFixtureProbe "GM3c"
    "GraphQL validation failed in the field rules (argumentType)"
    "query { events(status: NOT_A_STATUS, requiredStatus: LIVE) { id } }"
    "status"
    ["GraphQL validation failed in the field rules (argumentType)", "status"]

private def checkGm3d : IO (Except String Unit) :=
  checkFixtureProbe "GM3d"
    "GraphQL parse error"
    "query { event(id: \"1\", until: \"2024-01-01T00:00:00Z\") { id ? } }"
    "?"
    ["GraphQL parse error", "unexpected character '?'"]

/-! ## GM3e — schema diagnostics at the schema identifier -/

private def badSchemaSource : String :=
  "import SchemaModule.Facts\n" ++
  "\n" ++
  "namespace BadSchema\n" ++
  "\n" ++
  "def encoded : String := \"NOT_A_FACTS_PAYLOAD\\n\"\n" ++
  "\n" ++
  "def schema : GraphQL.Schema.Schema := SchemaModule.Facts.decodeOrEmpty encoded\n" ++
  "\n" ++
  "end BadSchema\n"

private def incompleteSchemaSource : String :=
  "import SchemaModule.Facts\n" ++
  "\n" ++
  "namespace IncompleteSchema\n" ++
  "\n" ++
  "def schema : GraphQL.Schema.Schema := SchemaModule.Facts.decodeOrEmpty \"\"\n" ++
  "\n" ++
  "end IncompleteSchema\n"

private def checkSchemaProbeOutput (what probeName : String) (output : ProcessOutput)
    (marker expectedMessage : String) (expectedLine expectedColumn : Nat) :
    Except String String := do
  let _ ← expectTrue s!"{what}: probe must fail elaboration" (output.exitCode != 0)
  let text := outputText output
  let line ← match diagnosticLine? output marker with
    | some line => pure line
    | none =>
        throw s!"{what}: no diagnostic line containing {repr marker}; output: {repr text}"
  let _ ← expectTrue
    s!"{what}: diagnostic output must contain {repr expectedMessage}: {repr text}"
    (containsSubstring text expectedMessage)
  let _ ← expectTrue
    s!"{what}: schema diagnostic must carry no GraphQL parse or validation suffix: {repr text}"
    (!containsSubstring text "GraphQL parse error" && !containsSubstring text "GraphQL validation")
  let _ ← expectDiagnosticLocation what probeName line expectedLine expectedColumn
  pure line

private def checkGm3e : IO (Except String Unit) := do
  withTempDir fun dir => do
    match ← writeSource dir "BadSchema.lean" badSchemaSource with
    | .error message => pure (.error message)
    | .ok () =>
        match ← compileLean dir "BadSchema.lean" "BadSchema.olean" with
        | .error message =>
            pure (.error s!"GM3e: scratch BadSchema failed to compile: {message}")
        | .ok _ =>
            match ← writeSource dir "IncompleteSchema.lean" incompleteSchemaSource with
            | .error message => pure (.error message)
            | .ok () =>
                match ← compileLean dir "IncompleteSchema.lean" "IncompleteSchema.olean" with
                | .error message =>
                    pure (.error s!"GM3e: scratch IncompleteSchema failed to compile: {message}")
                | .ok _ =>
                    let badProbeName := "BadSchemaProbe.lean"
                    let badProbe := schemaProbeSource "BadSchema" "query { __typename }"
                    match ← writeSource dir badProbeName badProbe with
                    | .error message => pure (.error message)
                    | .ok () =>
                        match expectedIdentifierPosition badProbe "BadSchema.schema" with
                        | .error message => pure (.error s!"GM3e: {message}")
                        | .ok (badLine, badColumn) =>
                            match ← runLeanFile dir badProbeName with
                            | .error message =>
                                pure (.error s!"GM3e: BadSchema probe run failed: {message}")
                            | .ok badOutput =>
                                match checkSchemaProbeOutput "GM3e BadSchema" badProbeName
                                    badOutput "payload failed to decode"
                                    ("gql%: schema constant `BadSchema.schema` payload failed to decode: facts line 1: expected a roots record `R` with query, mutation, and subscription columns, got 1 tab-separated field(s)")
                                    badLine badColumn with
                                | .error message => pure (.error message)
                                | .ok badLineText =>
                                    IO.println badLineText
                                    let incompleteProbeName := "IncompleteSchemaProbe.lean"
                                    let incompleteProbe :=
                                      schemaProbeSource "IncompleteSchema" "query { __typename }"
                                    match ← writeSource dir incompleteProbeName incompleteProbe with
                                    | .error message => pure (.error message)
                                    | .ok () =>
                                        match expectedIdentifierPosition incompleteProbe
                                            "IncompleteSchema.schema" with
                                        | .error message => pure (.error s!"GM3e: {message}")
                                        | .ok (incompleteLine, incompleteColumn) =>
                                            match ← runLeanFile dir incompleteProbeName with
                                            | .error message =>
                                                pure (.error s!"GM3e: IncompleteSchema probe run failed: {message}")
                                            | .ok incompleteOutput =>
                                                match checkSchemaProbeOutput
                                                    "GM3e IncompleteSchema" incompleteProbeName
                                                    incompleteOutput
                                                    "has no sibling payload constant"
                                                    ("gql%: schema constant `IncompleteSchema.schema` has no sibling payload constant `IncompleteSchema.encoded`")
                                                    incompleteLine incompleteColumn with
                                                | .error message => pure (.error message)
                                                | .ok incompleteLineText =>
                                                    IO.println incompleteLineText
                                                    pure (.ok ())

/-! ## GM3f — command-form validation diagnostic -/

private def escapeChar (acc : String) (ch : Char) : String :=
  match ch with
  | '\\' => acc ++ "\\\\"
  | '"' => acc ++ "\\\""
  | '\n' => acc ++ "\\n"
  | '\r' => acc ++ "\\r"
  | '\t' => acc ++ "\\t"
  | _ => acc.push ch

private def leanStringLiteral (text : String) : String :=
  "\"" ++ text.toList.foldl escapeChar "" ++ "\""

private def commandFixtureProbeSource (mappingJson document : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "import GeneratedSchema\n" ++
  "\n" ++
  "gqlSchema FixtureSchema.schema \"GeneratedSchema\" " ++
    leanStringLiteral mappingJson ++ "\n" ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent r#\"" ++ document ++ "\"#\n"

private def checkGm3f : IO (Except String Unit) := do
  match ← readFixture scalarMappingPath with
  | .error message => pure (.error message)
  | .ok mappingJson =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM3f: {message}")
        | .ok _ =>
            match ← compileVocabularyModule dir with
            | .error message => pure (.error s!"GM3f: {message}")
            | .ok _ =>
                let probeName := "Gm3fProbe.lean"
                let document :=
                  "query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) { event(id: $id, since: $since, until: $until) { id noSuchField } }"
                let probe := commandFixtureProbeSource mappingJson document
                match ← writeSource dir probeName probe with
                | .error message => pure (.error message)
                | .ok () =>
                    match expectedValidationPositions probe document "noSuchField" with
                    | .error message => pure (.error s!"GM3f: {message}")
                    | .ok (gqlColumn, expectedLine, expectedColumn) =>
                        match ← runLeanFile dir probeName with
                        | .error message => pure (.error s!"GM3f: probe run failed: {message}")
                        | .ok output =>
                            match checkProbeOutput "GM3f" probeName output
                                "GraphQL validation failed in the field rules (fieldExists)"
                                ["GraphQL validation failed in the field rules (fieldExists)",
                                 "noSuchField",
                                 s!"(GraphQL 1:{gqlColumn})"]
                                expectedLine expectedColumn with
                            | .error message => pure (.error message)
                            | .ok line =>
                                let text := outputText output
                                let notGenerated :=
                                  !containsSubstring text "code generation failed" &&
                                  !containsSubstring text "generated command failed"
                                match expectTrue
                                    s!"GM3f: validation must fail before generation; diagnostic was {repr line}"
                                    notGenerated with
                                | .error message => pure (.error message)
                                | .ok () =>
                                    IO.println line
                                    pure (.ok ())

/-! ## Case list -/

def cases : IO (Array CaseResult) := do
  let gm3a ← runCase "GM3a unknown field diagnostic" checkGm3a
  let gm3b ← runCase "GM3b wrong argument type diagnostic" checkGm3b
  let gm3c ← runCase "GM3c bad enum value diagnostic" checkGm3c
  let gm3d ← runCase "GM3d parse error diagnostic" checkGm3d
  let gm3e ← runCase "GM3e schema error diagnostics at the schema identifier" checkGm3e
  let gm3f ← runCase
    "GM3f command-form validation diagnostic maps to Lean source before generation" checkGm3f
  pure #[gm3a, gm3b, gm3c, gm3d, gm3e, gm3f]

end MacroCheck.C3
