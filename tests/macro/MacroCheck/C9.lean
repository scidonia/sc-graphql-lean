import MacroCheck.Harness

/-!
# `MacroCheck.C9`

Behavior-contract scenarios GM8a–GM8h for the macro's advertised refusal diagnostics: duplicate
and missing `gqlSchema` registration, invalid vocabulary module names, malformed scalar-mapping
JSON shape and members, scalar-mapping `import` members, non-raw document literals in both
quotation forms, `Codegen.buildOperation` failure, and missing vocabulary imports during
generated-command elaboration, each reported at its documented Lean source position.
-/

open MacroCheck

namespace MacroCheck.C9

/-! ## Source and position helpers -/

private def rawStringLiteral (content : String) : String :=
  "r#\"" ++ content ++ "\"#"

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

private def writeSource (dir : System.FilePath) (sourceName source : String) :
    IO (Except String Unit) := do
  try
    IO.FS.writeFile (pathJoin dir sourceName) source
    pure (.ok ())
  catch error =>
    pure (.error s!"could not write scratch source {sourceName}: {error}")

/-- The one-based line and zero-based character column of `offset` characters into `source`,
matching the compiler's `FileMap.toPosition` convention for a single file. -/
private def positionOfCharOffset (source : String) (offset : Nat) : Nat × Nat :=
  let rec go (chars : List Char) (line column : Nat) : Nat × Nat :=
    match chars with
    | [] => (line, column)
    | '\n' :: rest => go rest (line + 1) 0
    | _ :: rest => go rest line (column + 1)
  go (source.toList.take offset) 1 0

/-- The character offset of the start of the `occurrence`-th (one-based) `needle` in `source`. -/
private def offsetOfOccurrence? (source needle : String) (occurrence : Nat) : Option Nat :=
  if occurrence == 0 || needle.isEmpty then
    none
  else
    let parts := source.splitOn needle
    if parts.length <= occurrence then
      none
    else
      some ((String.intercalate needle (parts.take occurrence)).toList.length)

/-! ## Probe sources -/

private def registrationLine (mappingJson : String) : String :=
  "gqlSchema FixtureSchema.schema " ++ leanStringLiteral "GeneratedSchema" ++ " " ++
    leanStringLiteral mappingJson

private def duplicateRegistrationProbe (mappingJson : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "import GeneratedSchema\n" ++
  "\n" ++
  registrationLine mappingJson ++ "\n" ++
  registrationLine mappingJson ++ "\n"

private def unregisteredCommandProbe (document : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n"

private def invalidVocabularyProbe : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "\n" ++
  "gqlSchema FixtureSchema.schema \"bad-module\" \"[]\"\n"

private def mappingProbe (mappingJson : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "\n" ++
  registrationLine mappingJson ++ "\n"

private def registeredCommandProbe (mappingJson operationName : String)
    (documentLiteral : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "import GeneratedSchema\n" ++
  "\n" ++
  registrationLine mappingJson ++ "\n" ++
  "\n" ++
  "gql% FixtureSchema.schema " ++ operationName ++ " " ++ documentLiteral ++ "\n"

private def nonRawTermProbe : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "\n" ++
  "def probe : GraphQL.Language.Document :=\n" ++
  "  gql% FixtureSchema.schema \"query { __typename }\"\n"

private def nonRawCommandProbe (mappingJson : String) : String :=
  registeredCommandProbe mappingJson "GetEvent" "\"query { __typename }\""

private def wrongOperationProbe (mappingJson document : String) : String :=
  registeredCommandProbe mappingJson "GetMissing" (rawStringLiteral document)

private def missingVocabularyImportProbe (mappingJson document : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "\n" ++
  registrationLine mappingJson ++ "\n" ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n"

/-! ## Diagnostic output helpers -/

private def outputText (output : ProcessOutput) : String :=
  output.stdout ++ "\n" ++ output.stderr

private def diagnosticLine? (output : ProcessOutput) (marker : String) : Option String :=
  (outputText output).splitOn "\n" |>.find? fun line =>
    containsSubstring line ": error:" && containsSubstring line marker

private def prefixBefore? (haystack needle : String) : Option String :=
  match haystack.splitOn needle with
  | pre :: _ :: _ => some pre
  | _ => none

private def errorLocation (sourceName line : String) :
    Except String (String × Nat × Nat) := do
  let locPart ← match prefixBefore? line ": error:" with
    | some part => pure part
    | none => throw s!"{sourceName}: diagnostic line has no error location: {repr line}"
  match locPart.splitOn ":" with
  | [file, lineText, columnText] =>
      match lineText.toNat?, columnText.toNat? with
      | some lineNumber, some columnNumber => pure (file, lineNumber, columnNumber)
      | _, _ =>
          throw s!"{sourceName}: diagnostic location is not numeric in {repr line}"
  | _ => throw s!"{sourceName}: unexpected diagnostic location format in {repr line}"

private def errorLocationAny (sourceName line : String) :
    Except String (String × Nat × Nat) := do
  let locPart ← match prefixBefore? line ": error" with
    | some part => pure part
    | none => throw s!"{sourceName}: diagnostic line has no error location: {repr line}"
  match locPart.splitOn ":" with
  | [file, lineText, columnText] =>
      match lineText.toNat?, columnText.toNat? with
      | some lineNumber, some columnNumber => pure (file, lineNumber, columnNumber)
      | _, _ =>
          throw s!"{sourceName}: diagnostic location is not numeric in {repr line}"
  | _ => throw s!"{sourceName}: unexpected diagnostic location format in {repr line}"

private def expectDiagnosticLocation (what probeName line : String)
    (expectedLine expectedColumn : Nat) : Except String Unit := do
  let (file, lineNumber, columnNumber) ← errorLocation probeName line
  let _ ← expectEq s!"{what}: diagnostic file" file probeName
  let _ ← expectEq s!"{what}: diagnostic line" lineNumber expectedLine
  let _ ← expectEq s!"{what}: diagnostic column" columnNumber expectedColumn
  pure ()

private def expectAllAbsent (what text : String) (forbidden : List String) :
    Except String Unit := do
  for substring in forbidden do
    let _ ← expectTrue
      s!"{what}: output must not contain {repr substring}: {repr text}"
      (!containsSubstring text substring)
  pure ()

private def checkProbeOutput (what probeName : String) (output : ProcessOutput)
    (marker : String) (required requiredAny forbidden : List String)
    (expectedLine expectedColumn : Nat) : Except String String := do
  let _ ← expectTrue s!"{what}: probe must fail elaboration (exit {output.exitCode})"
    (output.exitCode != 0)
  let text := outputText output
  let line ← match diagnosticLine? output marker with
    | some line => pure line
    | none =>
        throw s!"{what}: no diagnostic line containing {repr marker}; output: {repr text}"
  for substring in required do
    let _ ← expectTrue
      s!"{what}: diagnostic line missing {repr substring}: {repr line}"
      (containsSubstring line substring)
  if !requiredAny.isEmpty then
    let _ ← expectTrue
      s!"{what}: diagnostic line must name one of {repr requiredAny}: {repr line}"
      (requiredAny.any fun substring => containsSubstring line substring)
  expectAllAbsent what text forbidden
  expectDiagnosticLocation what probeName line expectedLine expectedColumn
  pure line

/-! ## Probe execution -/

private structure ProbeSpec where
  name : String
  source : String
  needle : String
  occurrence : Nat
  marker : String
  required : List String
  requiredAny : List String
  forbidden : List String

private def runProbeSpec (what : String) (dir : System.FilePath)
    (spec : ProbeSpec) : IO (Except String Unit) := do
  match offsetOfOccurrence? spec.source spec.needle spec.occurrence with
  | none =>
      pure (.error s!"{what}: probe source does not contain occurrence {spec.occurrence} of {repr spec.needle}")
  | some offset =>
      let (expectedLine, expectedColumn) := positionOfCharOffset spec.source offset
      match ← writeSource dir spec.name spec.source with
      | .error message => pure (.error message)
      | .ok () =>
          match ← runLeanFile dir spec.name with
          | .error message => pure (.error s!"{what}: probe run failed: {message}")
          | .ok output =>
              match checkProbeOutput what spec.name output spec.marker spec.required
                  spec.requiredAny spec.forbidden expectedLine expectedColumn with
              | .error message => pure (.error message)
              | .ok line =>
                  IO.println line
                  pure (.ok ())

private partial def runProbeSpecs (what : String) (dir : System.FilePath)
    (specs : List ProbeSpec) : IO (Except String Unit) := do
  match specs with
  | [] => pure (.ok ())
  | spec :: rest =>
      match ← runProbeSpec what dir spec with
      | .error message => pure (.error message)
      | .ok () => runProbeSpecs what dir rest

private def checkGm8hOutput (probeName : String) (output : ProcessOutput)
    (expectedLine expectedColumn : Nat) : Except String String := do
  let _ ← expectTrue s!"GM8h: probe must fail elaboration (exit {output.exitCode})"
    (output.exitCode != 0)
  let text := outputText output
  expectAllAbsent "GM8h" text
    ["gql%: generated command failed to elaborate:", "gql-generated", "code generation failed",
     "schema constant", "already has a registration", "has no gqlSchema registration",
     "GraphQL parse error", "GraphQL validation", "(GraphQL"]
  let lines := text.splitOn "\n"
  let allErrorLines := lines.filter fun line => containsSubstring line ": error"
  let probeErrorLines := allErrorLines.filter fun line =>
    line.startsWith (probeName ++ ":")
  let _ ← expectTrue
    s!"GM8h: no error diagnostic line located at {probeName}; output: {repr text}"
    (!probeErrorLines.isEmpty)
  let unknownLine ← match allErrorLines.find? fun line =>
      containsSubstring line "unknown namespace `GeneratedSchema`" with
    | some line => pure line
    | none =>
        throw s!"GM8h: no diagnostic line names the unknown vocabulary namespace; output: {repr text}"
  for required in
      ["Unknown identifier `GqlDecodeScalar_DateTime`",
       "Unknown identifier `GqlDecodeArray`",
       "Unknown identifier `GqlEncodeScalar_DateTime`",
       "GqlPresence",
       "typeclass instance problem is stuck"] do
    let _ ← expectTrue
      s!"GM8h: diagnostics missing {repr required}: {repr text}"
      (containsSubstring text required)
  let _ ← expectTrue
    s!"GM8h: further diagnostics do not report an unknown vocabulary identifier at a probe location: {repr probeErrorLines}"
    (probeErrorLines.any fun line =>
      containsSubstring line "Unknown identifier" &&
      (containsSubstring line "GqlDecodeScalar_DateTime" ||
       containsSubstring line "GqlEncodeScalar_DateTime" ||
       containsSubstring line "GqlDecodeArray"))
  let checks := probeErrorLines.mapM fun line => do
    let (file, lineNumber, columnNumber) ← errorLocationAny probeName line
    let _ ← expectEq "GM8h: diagnostic file" file probeName
    let _ ← expectEq "GM8h: diagnostic line" lineNumber expectedLine
    let _ ← expectEq "GM8h: diagnostic column" columnNumber expectedColumn
    pure ()
  let _ ← checks
  let (unknownFile, unknownLineNumber, unknownColumn) ← errorLocationAny probeName unknownLine
  let _ ← expectEq "GM8h: unknown-namespace diagnostic file" unknownFile probeName
  let _ ← expectEq "GM8h: unknown-namespace diagnostic line" unknownLineNumber expectedLine
  let _ ← expectEq "GM8h: unknown-namespace diagnostic column" unknownColumn expectedColumn
  pure unknownLine

private def checkGm8hProbe (dir : System.FilePath) (probeName probe : String) :
    IO (Except String Unit) := do
  match offsetOfOccurrence? probe "gql%" 1 with
  | none => pure (.error "GM8h: probe source does not contain `gql%`")
  | some offset =>
      let (expectedLine, expectedColumn) := positionOfCharOffset probe offset
      match ← writeSource dir probeName probe with
      | .error message => pure (.error message)
      | .ok () =>
          match ← runLeanFile dir probeName with
          | .error message => pure (.error s!"GM8h: probe run failed: {message}")
          | .ok output =>
              match checkGm8hOutput probeName output expectedLine expectedColumn with
              | .error message => pure (.error message)
              | .ok unknownLine =>
                  IO.println unknownLine
                  pure (.ok ())

/-! ## GM8a–GM8h cases -/

private def checkGm8a : IO (Except String Unit) := do
  match ← readFixture scalarMappingPath with
  | .error message => pure (.error message)
  | .ok mappingJson =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM8a: {message}")
        | .ok _ =>
            match ← compileVocabularyModule dir with
            | .error message => pure (.error s!"GM8a: {message}")
            | .ok _ =>
                runProbeSpecs "GM8a" dir [{
                  name := "Gm8aDuplicateRegistrationProbe.lean"
                  source := duplicateRegistrationProbe mappingJson
                  needle := "FixtureSchema.schema"
                  occurrence := 2
                  marker := "already has a registration"
                  required :=
                    ["gqlSchema: schema constant `FixtureSchema.schema` already has a registration"]
                  requiredAny := []
                  forbidden := ["GraphQL parse error", "GraphQL validation"] }]

private def checkGm8b : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM8b: {message}")
        | .ok _ =>
            runProbeSpecs "GM8b" dir [{
              name := "Gm8bUnregisteredCommandProbe.lean"
              source := unregisteredCommandProbe document
              needle := "FixtureSchema.schema"
              occurrence := 1
              marker := "has no gqlSchema registration"
              required :=
                ["gql%: schema constant `FixtureSchema.schema` has no gqlSchema registration"]
              requiredAny := []
              forbidden := ["code generation failed", "generated command failed"] }]

private def checkGm8c : IO (Except String Unit) := do
  withTempDir fun dir => do
    match ← compileFixtureSchemaModule dir with
    | .error message => pure (.error s!"GM8c: {message}")
    | .ok _ =>
        runProbeSpecs "GM8c" dir [{
          name := "Gm8cInvalidVocabularyProbe.lean"
          source := invalidVocabularyProbe
          needle := "\"bad-module\""
          occurrence := 1
          marker := "invalid vocabulary module name bad-module"
          required :=
            ["invalid vocabulary module name bad-module; expected a dotted Lean module name"]
          requiredAny := []
          forbidden :=
            ["GraphQL parse error", "GraphQL validation", "code generation failed"] }]

private def gm8dMappingSpecs : List (String × String × String) :=
  [ ("Gm8dMalformedJsonProbe.lean", "[", "scalar mapping spec parse error:")
  , ("Gm8dNonArrayProbe.lean", "{}", "scalar mapping spec must be a JSON array of mapping objects")
  , ("Gm8dNonObjectEntryProbe.lean", "[\"x\"]",
     "scalar mapping entry 0 must be a JSON object")
  , ("Gm8dUnknownMemberProbe.lean",
     "[{\"name\":\"DateTime\",\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"e\",\"extra\":\"x\"}]",
     "scalar mapping entry 0 has unknown member(s): extra")
  , ("Gm8dMissingMemberProbe.lean",
     "[{\"name\":\"DateTime\",\"leanType\":\"String\",\"encoder\":\"e\"}]",
     "scalar mapping entry 0 is missing the member decoder")
  , ("Gm8dNonStringMemberProbe.lean",
     "[{\"name\":1,\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"e\"}]",
     "scalar mapping entry 0 member name must be a string")
  ]

private def checkGm8d : IO (Except String Unit) := do
  withTempDir fun dir => do
    match ← compileFixtureSchemaModule dir with
    | .error message => pure (.error s!"GM8d: {message}")
    | .ok _ =>
        let specs := gm8dMappingSpecs.map fun (name, mappingJson, message) => {
          name := name
          source := mappingProbe mappingJson
          needle := leanStringLiteral mappingJson
          occurrence := 1
          marker := message
          required := [message]
          requiredAny := []
          forbidden :=
            ["GraphQL parse error", "GraphQL validation", "code generation failed"] : ProbeSpec }
        runProbeSpecs "GM8d" dir specs

private def gm8eMappingSpecs : List (String × String × String) :=
  [ ("Gm8eNonStringImportProbe.lean",
     "[{\"name\":\"DateTime\",\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"e\",\"import\":1}]",
     "scalar mapping entry 0 member import must be a string")
  , ("Gm8eInvalidImportNameProbe.lean",
     "[{\"name\":\"DateTime\",\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"e\",\"import\":\"bad-import\"}]",
     "scalar mapping entry 0: invalid import module name bad-import; expected a dotted Lean module name")
  ]

private def checkGm8e : IO (Except String Unit) := do
  withTempDir fun dir => do
    match ← compileFixtureSchemaModule dir with
    | .error message => pure (.error s!"GM8e: {message}")
    | .ok _ =>
        let specs := gm8eMappingSpecs.map fun (name, mappingJson, message) => {
          name := name
          source := mappingProbe mappingJson
          needle := leanStringLiteral mappingJson
          occurrence := 1
          marker := message
          required := [message]
          requiredAny := []
          forbidden :=
            ["GraphQL parse error", "GraphQL validation", "code generation failed"] : ProbeSpec }
        runProbeSpecs "GM8e" dir specs

private def rawLiteralMessage : String :=
  "gql% requires a raw string literal `r#\"...\"#` for the GraphQL document so GraphQL positions map into the Lean source"

private def checkGm8f : IO (Except String Unit) := do
  match ← readFixture scalarMappingPath with
  | .error message => pure (.error message)
  | .ok mappingJson =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM8f: {message}")
        | .ok _ =>
            match ← compileVocabularyModule dir with
            | .error message => pure (.error s!"GM8f: {message}")
            | .ok _ =>
                let forbidden :=
                  ["GraphQL parse error", "GraphQL validation", "generated command failed"]
                runProbeSpecs "GM8f" dir [
                  { name := "Gm8fNonRawTermProbe.lean"
                    source := nonRawTermProbe
                    needle := "\"query { __typename }\""
                    occurrence := 1
                    marker := "requires a raw string literal"
                    required := [rawLiteralMessage]
                    requiredAny := []
                    forbidden := forbidden },
                  { name := "Gm8fNonRawCommandProbe.lean"
                    source := nonRawCommandProbe mappingJson
                    needle := "\"query { __typename }\""
                    occurrence := 1
                    marker := "requires a raw string literal"
                    required := [rawLiteralMessage]
                    requiredAny := []
                    forbidden := forbidden }]

private def checkGm8g : IO (Except String Unit) := do
  match ← readFixture scalarMappingPath with
  | .error message => pure (.error message)
  | .ok mappingJson =>
      match ← readFixture eventOperationPath with
      | .error message => pure (.error message)
      | .ok document =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM8g: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM8g: {message}")
                | .ok _ =>
                    runProbeSpecs "GM8g" dir [{
                      name := "Gm8gBuildOperationProbe.lean"
                      source := wrongOperationProbe mappingJson document
                      needle := "gql%"
                      occurrence := 1
                      marker := "the operation is named GetEvent, not GetMissing"
                      required :=
                        ["gql%: code generation failed: the operation is named GetEvent, not GetMissing"]
                      requiredAny := []
                      forbidden :=
                        ["gql-generated", "GraphQL validation failed", "generated command failed"] }]

private def checkGm8h : IO (Except String Unit) := do
  match ← readFixture scalarMappingPath with
  | .error message => pure (.error message)
  | .ok mappingJson =>
      match ← readFixture eventOperationPath with
      | .error message => pure (.error message)
      | .ok document =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM8h: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM8h: {message}")
                | .ok _ =>
                    checkGm8hProbe dir "Gm8hMissingVocabularyImportProbe.lean"
                      (missingVocabularyImportProbe mappingJson document)

def cases : IO (Array CaseResult) := do
  let gm8a ← runCase
    "GM8a duplicate gqlSchema registration refused at the second schema identifier" checkGm8a
  let gm8b ← runCase
    "GM8b command quotation without registration refused at the schema identifier" checkGm8b
  let gm8c ← runCase
    "GM8c invalid vocabulary module name refused at the vocabulary literal" checkGm8c
  let gm8d ← runCase
    "GM8d malformed scalar-mapping JSON shape and members refused at the mapping literal" checkGm8d
  let gm8e ← runCase
    "GM8e scalar-mapping import member refused at the mapping literal" checkGm8e
  let gm8f ← runCase
    "GM8f non-raw document literal refused at the literal in both quotation forms" checkGm8f
  let gm8g ← runCase
    "GM8g Codegen.buildOperation failure reports at the invoking gql% command" checkGm8g
  let gm8h ← runCase
    "GM8h missing vocabulary import diagnostics report at the invoking gql% command" checkGm8h
  pure #[gm8a, gm8b, gm8c, gm8d, gm8e, gm8f, gm8g, gm8h]

end MacroCheck.C9
