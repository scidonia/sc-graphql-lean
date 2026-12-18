import MacroCheck.Harness

/-!
# `MacroCheck.C10`

Behavior-contract scenarios GM9a–GM11d for the inferred command quotation form:
an inferred `gql% <schemaConstant> r#"..."#` command elaborates a sole named operation into the
same generated declarations and runtime values as the explicit form, at file root and inside an
enclosing namespace with scope restoration and no leak; refuses zero, multiple, and
sole-anonymous operations at the invoking command while the explicit form keeps its behavior;
and preserves schema caching, timing records, mapped GraphQL diagnostics, generated-command
diagnostic remapping, and linter isolation.
-/

open MacroCheck

namespace MacroCheck.C10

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

private def secondCommandTokenOffset (source : String) : Except String Nat := do
  match source.splitOn "gql%" with
  | firstPrefix :: between :: _ =>
      pure ((firstPrefix ++ "gql%").toList.length + between.toList.length)
  | _ => throw "probe source does not contain two gql% command tokens"

/-- The mapped Lean line and zero-based character column of the first byte of the raw-string
content in `source`. -/
private def rawStringContentPosition (source : String) : Except String (Nat × Nat) := do
  match prefixBefore? source "r#\"" with
  | some pre =>
      pure (positionOfCharOffset source (pre.toList.length + 3))
  | none => throw "probe source does not contain a raw string literal"

/-- The GraphQL one-based column of `target` in a single-line `document`, together with the
mapped Lean line and column of that content byte in `probeSource`. -/
private def expectedMappedPosition (probeSource document target : String) :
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

private def expectedTokenPosition (source token : String) : Except String (Nat × Nat) := do
  match prefixBefore? source token with
  | some pre =>
      let (line, column) := positionOfCharOffset source pre.toList.length
      pure (line, column)
  | none => throw s!"control source does not contain token {repr token}"

private def multiOperationPath : String := "fixtures/codegen/multi_operation.graphql"
private def anonymousEventPath : String := "fixtures/codegen/anonymous_event.graphql"
private def generatedEventPath : String := "fixtures/codegen/GeneratedEvent.lean"

private def importsPreamble : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "import GeneratedSchema\n" ++
  "open Lean (Json)\n" ++
  "\n"

private def registrationLine (mappingJson : String) : String :=
  "gqlSchema FixtureSchema.schema " ++ leanStringLiteral "GeneratedSchema" ++ " " ++
    leanStringLiteral mappingJson ++ "\n"

private def commandProbeSource (mappingJson commandLine : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  commandLine ++ "\n"

private def inferredCommand (document : String) : String :=
  "gql% FixtureSchema.schema " ++ rawStringLiteral document

private def explicitCommand (operationName document : String) : String :=
  "gql% FixtureSchema.schema " ++ operationName ++ " " ++ rawStringLiteral document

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

private def errorMessageText? (output : ProcessOutput) : Option String :=
  match (outputText output).splitOn ": error: " with
  | _ :: rest =>
      if rest.isEmpty then none
      else some (String.trimAscii (String.intercalate ": error: " rest)).toString
  | [] => none

private def checkStructuredLine (what linePrefix : String) (output : ProcessOutput)
    (expected : String) : Except String String := do
  let text := output.stdout ++ "\n" ++ output.stderr
  let found := (text.splitOn "\n").filter fun line => line.startsWith linePrefix
  match found with
  | [] =>
      throw s!"{what}: consumer printed no structured result line; output: {repr output}"
  | [line] =>
      let _ ← expectEq s!"{what} structured result line" line expected
      pure line
  | _ =>
      throw s!"{what}: consumer printed multiple structured result lines: {repr found}"

private def checkCompileSucceeds (what sourceName : String) (output : ProcessOutput) :
    Except String Unit := do
  if output.exitCode == 0 then
    pure ()
  else
    throw s!"{what}: control {sourceName} failed to compile with exit {output.exitCode}: {repr (outputText output)}"

private def checkUnknownIdentifier (what sourceName identifier : String)
    (output : ProcessOutput) : Except String Unit := do
  let _ ← expectTrue
    s!"{what}: probe {sourceName} must fail compilation (exit {output.exitCode})"
    (output.exitCode != 0)
  let text := outputText output
  let errorLines := (text.splitOn "\n").filter fun line =>
    containsSubstring line ": error" &&
    (containsSubstring line "unknownIdentifier" ||
      containsSubstring line "Unknown identifier" ||
      containsSubstring line "unknown identifier")
  let matching := errorLines.filter fun line => containsSubstring line identifier
  match matching with
  | [] =>
      throw s!"{what}: no unknown-identifier diagnostic naming {identifier}; output: {repr text}"
  | _ => pure ()

private def checkRefusalProbe (what : String) (dir : System.FilePath)
    (probeName probe message : String) (forbidden : List String) :
    IO (Except String Unit) := do
  match offsetOfOccurrence? probe "gql%" 1 with
  | none => pure (.error s!"{what}: probe source does not contain a gql% command token")
  | some offset =>
      let (expectedLine, expectedColumn) := positionOfCharOffset probe offset
      match ← writeSource dir probeName probe with
      | .error errorMessage => pure (.error errorMessage)
      | .ok () =>
          match ← runLeanFile dir probeName with
          | .error errorMessage => pure (.error s!"{what}: probe run failed: {errorMessage}")
          | .ok output =>
              let check : Except String String := do
                let _ ← expectTrue s!"{what}: probe must fail elaboration (exit {output.exitCode})"
                  (output.exitCode != 0)
                let text := outputText output
                let line ← match diagnosticLine? output message with
                  | some line => pure line
                  | none =>
                      throw s!"{what}: no diagnostic line containing {repr message}; output: {repr text}"
                expectAllAbsent what text forbidden
                expectDiagnosticLocation what probeName line expectedLine expectedColumn
                pure line
              match check with
              | .error errorMessage => pure (.error errorMessage)
              | .ok line =>
                  IO.println line
                  pure (.ok ())

/-! ## Shared GetEvent consumer source for GM9a and GM9b -/

private def expectedCanonical : String :=
  "query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) {\n" ++
  "  event(id: $id, since: $since, until: $until) {\n" ++
  "    id\n" ++
  "    startsAt\n" ++
  "    recordedAt\n" ++
  "    milestones\n" ++
  "  }\n" ++
  "}"

private def eventEnvelope : String :=
  r#"{"data":{"event":{"id":"event-1","startsAt":"2026-01-01T08:00:00Z","recordedAt":"2026-01-05T10:00:00Z","milestones":["2026-02-02T09:00:00Z","2026-03-03T09:00:00Z"]}}}"#

private def memberCheck : String :=
  "def gqlMember? (gqlJson : Json) (gqlName : String) : Option Json :=\n" ++
  "  (gqlJson.getObjVal? gqlName).toOption\n"

private def consumerBody (qualifier : String) (scopeRestored : Bool) (caseName : String) :
    String :=
  let scopeBinding :=
    if scopeRestored then
      "  let scopeRestored : Bool := Demo.afterNested == 1 && afterRoot == 2\n"
    else ""
  let scopeField := if scopeRestored then " scopeRestored={scopeRestored}" else ""
  "  let documentEq : Bool := " ++ qualifier ++ "gqlDocument == expectedCanonical\n" ++
  "  let variables : " ++ qualifier ++ "GqlVariables_GetEvent := {\n" ++
  "    gql_id := \"event-1\"\n" ++
  "    gql_since := .omitted\n" ++
  "    gql_until := \"2026-01-01T00:00:00Z\" }\n" ++
  "  let gqlIdField : String := variables.gql_id\n" ++
  "  let gqlSinceField : GeneratedSchema.GqlPresence (Option GeneratedSchema.GqlScalar_DateTime) :=\n" ++
  "    variables.gql_since\n" ++
  "  let gqlUntilField : GeneratedSchema.GqlScalar_DateTime := variables.gql_until\n" ++
  "  let gqlEncoder : " ++ qualifier ++ "GqlVariables_GetEvent → Except String Json :=\n" ++
  "    " ++ qualifier ++ "GqlEncodeVariables_GetEvent\n" ++
  "  let gqlBuilder : (gql_id : String) → (gql_until : GeneratedSchema.GqlScalar_DateTime) →\n" ++
  "      (gql_since : GeneratedSchema.GqlPresence (Option GeneratedSchema.GqlScalar_DateTime)) →\n" ++
  "      " ++ qualifier ++ "GqlVariables_GetEvent :=\n" ++
  "    fun gql_id gql_until gql_since =>\n" ++
  "      " ++ qualifier ++ "GqlBuildVariables_GetEvent gql_id gql_until gql_since\n" ++
  "  let gqlBuiltPositional : " ++ qualifier ++ "GqlVariables_GetEvent :=\n" ++
  "    " ++ qualifier ++ "GqlBuildVariables_GetEvent \"event-1\" \"2026-01-01T00:00:00Z\"\n" ++
  "  let gqlBuiltNamed : " ++ qualifier ++ "GqlVariables_GetEvent :=\n" ++
  "    " ++ qualifier ++ "GqlBuildVariables_GetEvent (gql_id := \"event-1\") (gql_until := \"2026-01-01T00:00:00Z\") (gql_since := .omitted)\n" ++
  "  let builderEq : Bool :=\n" ++
  "    gqlBuiltPositional == variables && gqlBuiltNamed == variables\n" ++
  "  let gqlDecoder : Json → Except GraphQL.Response.DecodeError (GraphQL.Response.Response " ++ qualifier ++ "GqlObject_0) :=\n" ++
  "    " ++ qualifier ++ "GqlDecode_GetEvent\n" ++
  "  let gqlOperation : Except GraphQL.Protocol.Operation.OperationError (GraphQL.Protocol.Operation.Operation " ++ qualifier ++ "GqlVariables_GetEvent) :=\n" ++
  "    " ++ qualifier ++ "GqlOperation_GetEvent\n" ++
  "  let gqlRequest : (gql_id : String) → (gql_until : GeneratedSchema.GqlScalar_DateTime) →\n" ++
  "      (gql_since : GeneratedSchema.GqlPresence (Option GeneratedSchema.GqlScalar_DateTime)) →\n" ++
  "      Except GraphQL.Protocol.Operation.OperationError GraphQL.Protocol.Http.Request :=\n" ++
  "    fun gql_id gql_until gql_since =>\n" ++
  "      " ++ qualifier ++ "GqlRequest_GetEvent gql_id gql_until gql_since\n" ++
  "  let encodeEq : Bool := match gqlEncoder variables with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok encoded =>\n" ++
  "        gqlMember? encoded \"id\" == some (Json.str \"event-1\") &&\n" ++
  "        gqlMember? encoded \"until\" == some (Json.str \"2026-01-01T00:00:00Z\") &&\n" ++
  "        gqlMember? encoded \"since\" == none\n" ++
  "  let decodedEnvelope : Option (" ++ qualifier ++ "GqlObject_1) :=\n" ++
  "    match Json.parse " ++ rawStringLiteral eventEnvelope ++ " with\n" ++
  "    | .error _ => none\n" ++
  "    | .ok envelope =>\n" ++
  "        match gqlDecoder envelope with\n" ++
  "        | .error _ => none\n" ++
  "        | .ok response =>\n" ++
  "            match response.data with\n" ++
  "            | .value data =>\n" ++
  "                let eventOption : Option (" ++ qualifier ++ "GqlObject_1) := data.gql_event\n" ++
  "                eventOption\n" ++
  "            | _ => none\n" ++
  "  let decodeEq : Bool :=\n" ++
  "    match Json.parse " ++ rawStringLiteral eventEnvelope ++ " with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok envelope =>\n" ++
  "        match gqlDecoder envelope with\n" ++
  "        | .error _ => false\n" ++
  "        | .ok response =>\n" ++
  "            match response.data with\n" ++
  "            | .value data =>\n" ++
  "                match data.gql_event with\n" ++
  "                | some _ => true\n" ++
  "                | none => false\n" ++
  "            | _ => false\n" ++
  "  let fieldsEq : Bool :=\n" ++
  "    match decodedEnvelope with\n" ++
  "    | none => false\n" ++
  "    | some event =>\n" ++
  "        let gqlId : String := event.gql_id\n" ++
  "        let gqlStartsAt : GeneratedSchema.GqlScalar_DateTime := event.gql_startsAt\n" ++
  "        let gqlRecordedAt : Option GeneratedSchema.GqlScalar_DateTime := event.gql_recordedAt\n" ++
  "        let gqlMilestones : Option (Array GeneratedSchema.GqlScalar_DateTime) := event.gql_milestones\n" ++
  "        gqlId == \"event-1\" &&\n" ++
  "        gqlStartsAt == \"2026-01-01T08:00:00Z\" &&\n" ++
  "        gqlRecordedAt == some \"2026-01-05T10:00:00Z\" &&\n" ++
  "        gqlMilestones == some #[\"2026-02-02T09:00:00Z\", \"2026-03-03T09:00:00Z\"]\n" ++
  "  let operationOk : Bool := match gqlOperation with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n" ++
  "  let requestOk : Bool :=\n" ++
  "    match " ++ qualifier ++ "GqlRequest_GetEvent \"event-1\" \"2026-01-01T00:00:00Z\" with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n" ++
  scopeBinding ++
  "  IO.println s!\"" ++ caseName ++
    " documentEq={documentEq} fieldsEq={fieldsEq} builderEq={builderEq} encodeEq={encodeEq} decodeEq={decodeEq} operationOk={operationOk} requestOk={requestOk}" ++
    scopeField ++ "\"\n"

private def getEventConsumerSource (mappingJson commandBlock qualifier : String)
    (scopeRestored : Bool) (caseName : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  commandBlock ++
  "\n" ++
  "def expectedCanonical : String := " ++ rawStringLiteral expectedCanonical ++ "\n" ++
  "\n" ++
  memberCheck ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  consumerBody qualifier scopeRestored caseName

private def runConsumerLine (what : String) (dir : System.FilePath)
    (linePrefix sourceName source expected : String) : IO (Except String String) := do
  match ← writeSource dir sourceName source with
  | .error message => pure (.error message)
  | .ok () =>
      match ← runLeanProgram dir sourceName with
      | .error message => pure (.error s!"{what}: consumer failed: {message}")
      | .ok output =>
          pure (checkStructuredLine what linePrefix output expected)

/-! ## GM9a — inferred command quotation at file root -/

private def checkGm9a : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM9a: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM9a: {message}")
                | .ok _ =>
                    let expected :=
                      "GM9a documentEq=true fieldsEq=true builderEq=true encodeEq=true decodeEq=true operationOk=true requestOk=true"
                    let inferredName := "Gm9aInferredConsumer.lean"
                    let inferred := getEventConsumerSource mappingJson
                      (inferredCommand document) "Generated_GetEvent." false "GM9a"
                    match ← runConsumerLine "GM9a inferred" dir "GM9a " inferredName inferred expected with
                    | .error message => pure (.error message)
                    | .ok inferredLine =>
                        let explicitName := "Gm9aExplicitConsumer.lean"
                        let explicit := getEventConsumerSource mappingJson
                          (explicitCommand "GetEvent" document) "Generated_GetEvent." false "GM9a"
                        match ← runConsumerLine "GM9a explicit" dir "GM9a " explicitName explicit expected with
                        | .error message => pure (.error message)
                        | .ok explicitLine =>
                            match expectEq "GM9a: inferred and explicit result lines"
                                inferredLine explicitLine with
                            | .error message => pure (.error message)
                            | .ok () =>
                                IO.println inferredLine
                                pure (.ok ())

/-! ## GM9b — nested namespace, scope restoration, and no leak -/

private def nestedCommandBlock (commandLine : String) : String :=
  "namespace Demo\n" ++
  "\n" ++
  commandLine ++
  "\n" ++
  "\n" ++
  "def afterNested : Nat := 1\n" ++
  "\n" ++
  "end Demo\n" ++
  "\n" ++
  "def afterRoot : Nat := 2\n"

private def rootLeakProbeSource (mappingJson document : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "namespace Demo\n" ++
  "\n" ++
  inferredCommand document ++
  "\n" ++
  "\n" ++
  "end Demo\n" ++
  "\n" ++
  "def leak : String := Generated_GetEvent.gqlDocument\n"

private def rootControlSource (mappingJson document : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  inferredCommand document ++
  "\n" ++
  "\n" ++
  "def sink : String := Generated_GetEvent.gqlDocument\n"

private def openLeakProbeSource (mappingJson document : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "namespace Demo\n" ++
  "\n" ++
  inferredCommand document ++
  "\n" ++
  "\n" ++
  "def openLeak : Type := GqlScalar_DateTime\n" ++
  "\n" ++
  "end Demo\n"

private def openControlSource : String :=
  "import GeneratedSchema\n" ++
  "\n" ++
  "open GeneratedSchema\n" ++
  "\n" ++
  "def sink : Type := GqlScalar_DateTime\n"

private def runProbeCheck (what : String) (dir : System.FilePath)
    (sourceName source : String) (check : ProcessOutput → Except String Unit) :
    IO (Except String Unit) := do
  match ← writeSource dir sourceName source with
  | .error message => pure (.error message)
  | .ok () =>
      match ← runLeanFile dir sourceName with
      | .error message => pure (.error s!"{what}: probe run failed: {message}")
      | .ok output => pure (check output)

private def checkGm9b : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM9b: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM9b: {message}")
                | .ok _ =>
                    let expected :=
                      "GM9b documentEq=true fieldsEq=true builderEq=true encodeEq=true decodeEq=true operationOk=true requestOk=true scopeRestored=true"
                    let inferredName := "Gm9bInferredConsumer.lean"
                    let inferred := getEventConsumerSource mappingJson
                      (nestedCommandBlock (inferredCommand document))
                      "Demo.Generated_GetEvent." true "GM9b"
                    match ← runConsumerLine "GM9b inferred" dir "GM9b " inferredName inferred expected with
                    | .error message => pure (.error message)
                    | .ok inferredLine =>
                        let explicitName := "Gm9bExplicitConsumer.lean"
                        let explicit := getEventConsumerSource mappingJson
                          (nestedCommandBlock (explicitCommand "GetEvent" document))
                          "Demo.Generated_GetEvent." true "GM9b"
                        match ← runConsumerLine "GM9b explicit" dir "GM9b " explicitName explicit expected with
                        | .error message => pure (.error message)
                        | .ok explicitLine =>
                            match expectEq "GM9b: inferred and explicit result lines"
                                inferredLine explicitLine with
                            | .error message => pure (.error message)
                            | .ok () =>
                                IO.println inferredLine
                                let rootLeakName := "Gm9bRootLeakProbe.lean"
                                match ← runProbeCheck "GM9b root-leak probe" dir rootLeakName
                                    (rootLeakProbeSource mappingJson document) fun output =>
                                    checkUnknownIdentifier "GM9b root-leak probe" rootLeakName
                                      "Generated_GetEvent" output with
                                | .error message => pure (.error message)
                                | .ok () =>
                                    let rootControlName := "Gm9bRootControl.lean"
                                    match ← runProbeCheck "GM9b root control" dir rootControlName
                                        (rootControlSource mappingJson document) fun output =>
                                        checkCompileSucceeds "GM9b root control" rootControlName output with
                                    | .error message => pure (.error message)
                                    | .ok () =>
                                        let openLeakName := "Gm9bOpenLeakProbe.lean"
                                        match ← runProbeCheck "GM9b open-leak probe" dir openLeakName
                                            (openLeakProbeSource mappingJson document) fun output =>
                                            checkUnknownIdentifier "GM9b open-leak probe" openLeakName
                                              "GqlScalar_DateTime" output with
                                        | .error message => pure (.error message)
                                        | .ok () =>
                                            let openControlName := "Gm9bOpenControl.lean"
                                            match ← runProbeCheck "GM9b open control" dir openControlName
                                                openControlSource fun output =>
                                                checkCompileSucceeds "GM9b open control" openControlName output with
                                            | .error message => pure (.error message)
                                            | .ok () => pure (.ok ())

/-! ## GM10a — fragment-only refusal and explicit validation control -/

private def checkGm10a : IO (Except String Unit) := do
  match ← readFixture scalarMappingPath with
  | .error message => pure (.error message)
  | .ok mappingJson =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM10a: {message}")
        | .ok _ =>
            match ← compileVocabularyModule dir with
            | .error message => pure (.error s!"GM10a: {message}")
            | .ok _ =>
                let fragmentDocument := "fragment EventFields on Event { id }"
                let forbidden :=
                  ["GraphQL parse error", "GraphQL validation", "code generation failed",
                   "generated command failed", "gql-generated", "(GraphQL"]
                let inferredProbe := commandProbeSource mappingJson (inferredCommand fragmentDocument)
                match ← checkRefusalProbe "GM10a inferred" dir
                    "Gm10aInferredProbe.lean" inferredProbe
                    "gql%: the document declares no operation; the explicit operation-name form is required"
                    forbidden with
                | .error message => pure (.error message)
                | .ok () =>
                    let explicitName := "Gm10aExplicitProbe.lean"
                    let explicitProbe := commandProbeSource mappingJson
                      (explicitCommand "GetEvent" fragmentDocument)
                    match ← writeSource dir explicitName explicitProbe with
                    | .error message => pure (.error message)
                    | .ok () =>
                        match rawStringContentPosition explicitProbe with
                        | .error message => pure (.error s!"GM10a: {message}")
                        | .ok (expectedLine, expectedColumn) =>
                            match ← runLeanFile dir explicitName with
                            | .error message => pure (.error s!"GM10a explicit: probe run failed: {message}")
                            | .ok output =>
                                let check : Except String String := do
                                  let _ ← expectTrue
                                    s!"GM10a explicit: probe must fail elaboration (exit {output.exitCode})"
                                    (output.exitCode != 0)
                                  let text := outputText output
                                  let line ← match diagnosticLine?
                                      output "GraphQL validation failed in the fragment rules (fragmentUsed)" with
                                    | some line => pure line
                                    | none =>
                                        throw s!"GM10a explicit: no validation diagnostic line; output: {repr text}"
                                  for substring in
                                      ["GraphQL validation failed in the fragment rules (fragmentUsed)",
                                       "EventFields", "(GraphQL 1:1)"] do
                                    let _ ← expectTrue
                                      s!"GM10a explicit: diagnostic output missing {repr substring}: {repr text}"
                                      (containsSubstring text substring)
                                  expectAllAbsent "GM10a explicit" text
                                    ["code generation failed", "generated command failed",
                                     "gql-generated",
                                     "declares no operation; the explicit operation-name form is required"]
                                  expectDiagnosticLocation "GM10a explicit" explicitName line
                                    expectedLine expectedColumn
                                  pure line
                                match check with
                                | .error message => pure (.error message)
                                | .ok line =>
                                    IO.println line
                                    pure (.ok ())

/-! ## GM10b — multi-operation refusal and explicit selection control -/

private def selectedCanonical : String :=
  "query SelectedOperation {\n" ++
  "  event(id: \"e1\", until: \"2024-01-01T00:00:00Z\") {\n" ++
  "    id\n" ++
  "    title\n" ++
  "  }\n" ++
  "}"

private def selectedConsumerSource (mappingJson document : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  explicitCommand "SelectedOperation" document ++
  "\n" ++
  "\n" ++
  memberCheck ++
  "\n" ++
  "def expectedCanonical : String := " ++ rawStringLiteral selectedCanonical ++ "\n" ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let documentEq : Bool :=\n" ++
  "    Generated_SelectedOperation.gqlDocument == expectedCanonical\n" ++
  "  let decodeEq : Bool :=\n" ++
  "    match Json.parse " ++
    rawStringLiteral r#"{"data":{"event":{"id":"e1","title":"Milestone"}}}"# ++ " with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok envelope =>\n" ++
  "        match Generated_SelectedOperation.GqlDecode_SelectedOperation envelope with\n" ++
  "        | .error _ => false\n" ++
  "        | .ok response =>\n" ++
  "            match response.data with\n" ++
  "            | .value data =>\n" ++
  "                match data.gql_event with\n" ++
  "                | some event =>\n" ++
  "                    let eventId : String := event.gql_id\n" ++
  "                    let eventTitle : String := event.gql_title\n" ++
  "                    eventId == \"e1\" && eventTitle == \"Milestone\"\n" ++
  "                | none => false\n" ++
  "            | _ => false\n" ++
  "  let operationOk : Bool :=\n" ++
  "    match Generated_SelectedOperation.GqlOperation_SelectedOperation with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n" ++
  "  let requestOk : Bool :=\n" ++
  "    match Generated_SelectedOperation.GqlRequest_SelectedOperation with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n" ++
  "  IO.println s!\"GM10b documentEq={documentEq} decodeEq={decodeEq} operationOk={operationOk} requestOk={requestOk}\"\n"

private def checkGm10b : IO (Except String Unit) := do
  match ← readFixture multiOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM10b: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM10b: {message}")
                | .ok _ =>
                    let inferredProbe := commandProbeSource mappingJson (inferredCommand document)
                    match ← checkRefusalProbe "GM10b inferred" dir
                        "Gm10bInferredProbe.lean" inferredProbe
                        "gql%: the document declares more than one operation; the explicit operation-name form is required"
                        ["GraphQL parse error", "GraphQL validation", "code generation failed",
                         "generated command failed", "gql-generated", "(GraphQL"] with
                    | .error message => pure (.error message)
                    | .ok () =>
                        let consumerName := "Gm10bExplicitConsumer.lean"
                        let expected := "GM10b documentEq=true decodeEq=true operationOk=true requestOk=true"
                        match ← runConsumerLine "GM10b explicit" dir "GM10b " consumerName
                            (selectedConsumerSource mappingJson document) expected with
                        | .error message => pure (.error message)
                        | .ok line =>
                            IO.println line
                            pure (.ok ())

/-! ## GM10c — sole anonymous refusal and explicit naming control -/

private def anonymousCanonical : String :=
  "query {\n" ++
  "  event(id: \"e1\", until: \"2024-01-01T00:00:00Z\") {\n" ++
  "    id\n" ++
  "    title\n" ++
  "    status\n" ++
  "  }\n" ++
  "}"

private def anonymousConsumerSource (mappingJson document : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  explicitCommand "AnonymousEvent" document ++
  "\n" ++
  "\n" ++
  memberCheck ++
  "\n" ++
  "def expectedCanonical : String := " ++ rawStringLiteral anonymousCanonical ++ "\n" ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let documentEq : Bool :=\n" ++
  "    Generated_AnonymousEvent.gqlDocument == expectedCanonical\n" ++
  "  let decodeEq : Bool :=\n" ++
  "    match Json.parse " ++
    rawStringLiteral r#"{"data":{"event":{"id":"e1","title":"Opening","status":"LIVE"}}}"# ++ " with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok envelope =>\n" ++
  "        match Generated_AnonymousEvent.GqlDecode_AnonymousEvent envelope with\n" ++
  "        | .error _ => false\n" ++
  "        | .ok response =>\n" ++
  "            match response.data with\n" ++
  "            | .value data =>\n" ++
  "                match data.gql_event with\n" ++
  "                | some event =>\n" ++
  "                    let eventId : String := event.gql_id\n" ++
  "                    let eventTitle : String := event.gql_title\n" ++
  "                    let eventStatus : GeneratedSchema.GqlEnum_EventStatus := event.gql_status\n" ++
  "                    eventId == \"e1\" && eventTitle == \"Opening\" && eventStatus == .«LIVE»\n" ++
  "                | none => false\n" ++
  "            | _ => false\n" ++
  "  let operationOk : Bool :=\n" ++
  "    match Generated_AnonymousEvent.GqlOperation_AnonymousEvent with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n" ++
  "  let requestOk : Bool :=\n" ++
  "    match Generated_AnonymousEvent.GqlRequest_AnonymousEvent with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n" ++
  "  IO.println s!\"GM10c documentEq={documentEq} decodeEq={decodeEq} operationOk={operationOk} requestOk={requestOk}\"\n"

private def checkGm10c : IO (Except String Unit) := do
  match ← readFixture anonymousEventPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM10c: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM10c: {message}")
                | .ok _ =>
                    let inferredProbe := commandProbeSource mappingJson (inferredCommand document)
                    match ← checkRefusalProbe "GM10c inferred" dir
                        "Gm10cInferredProbe.lean" inferredProbe
                        "gql%: the sole operation is anonymous; the explicit operation-name form is required"
                        ["GraphQL parse error", "GraphQL validation", "code generation failed",
                         "generated command failed", "gql-generated", "(GraphQL"] with
                    | .error message => pure (.error message)
                    | .ok () =>
                        let consumerName := "Gm10cExplicitConsumer.lean"
                        let expected := "GM10c documentEq=true decodeEq=true operationOk=true requestOk=true"
                        match ← runConsumerLine "GM10c explicit" dir "GM10c " consumerName
                            (anonymousConsumerSource mappingJson document) expected with
                        | .error message => pure (.error message)
                        | .ok line =>
                            IO.println line
                            pure (.ok ())

/-! ## GM11a — schema cache and timing records -/

private def commandTimingProgram (inferred : Bool) (mappingJson document : String) : String :=
  let command :=
    if inferred then inferredCommand document else explicitCommand "GetEvent" document
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  command ++
  "\n" ++
  "\n" ++
  "namespace Demo\n" ++
  "\n" ++
  command ++
  "\n" ++
  "\n" ++
  "end Demo\n" ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let timings ← GqlMacro.expansionTimings\n" ++
  "  for timing in timings do\n" ++
  "    IO.println s!\"timing form={timing.form} schemaConstant={timing.schemaConstant} schemaCacheHit={timing.schemaCacheHit} schemaAccessMs={timing.schemaAccessMs} validationMs={timing.validationMs} generationMs={timing.generationMs} elaborationMs={timing.elaborationMs} totalMs={timing.totalMs}\"\n"

private def timingLines (output : ProcessOutput) : List String :=
  (output.stdout.splitOn "\n").filter fun line => line.startsWith "timing "

private def expectedTimingKeys : List String :=
  ["form", "schemaConstant", "schemaCacheHit", "schemaAccessMs", "validationMs",
   "generationMs", "elaborationMs", "totalMs"]

private def parseTimingLine (line : String) : Except String (List (String × String)) := do
  if !(line.startsWith "timing ") then
    throw s!"timing line does not start with `timing `: {repr line}"
  let body := (line.drop 7).toString
  (body.splitOn " ").mapM fun field => do
    match field.splitOn "=" with
    | [key, value] => pure (key, value)
    | _ => throw s!"malformed timing field {repr field} in {repr line}"

private def lookupTiming (pairs : List (String × String)) (key : String) :
    Except String String :=
  match pairs.find? (fun pair => pair.1 == key) with
  | some (_, value) => pure value
  | none => throw s!"missing timing field `{key}`"

private def checkCommandTimingRecord (what : String) (pairs : List (String × String))
    (expectedCacheHit : Bool) : Except String (String × String × String) := do
  let _ ← expectEq s!"{what}: timing field order and names"
    (pairs.map (fun pair => pair.1)) expectedTimingKeys
  let form ← lookupTiming pairs "form"
  let schemaConstant ← lookupTiming pairs "schemaConstant"
  let schemaCacheHit ← lookupTiming pairs "schemaCacheHit"
  let _ ← expectEq s!"{what}: timing form" form "command"
  let _ ← expectEq s!"{what}: timing schema constant" schemaConstant "FixtureSchema.schema"
  let _ ← expectEq s!"{what}: timing schema cache hit"
    schemaCacheHit (if expectedCacheHit then "true" else "false")
  for key in ["schemaAccessMs", "validationMs", "generationMs", "elaborationMs", "totalMs"] do
    let value ← lookupTiming pairs key
    match String.toNat? value with
    | some _ => pure ()
    | none => throw s!"{what}: timing field {key}={repr value} is not a Nat"
  pure (form, schemaConstant, schemaCacheHit)

private def checkCommandTimings (what : String) (output : ProcessOutput) :
    Except String (List (String × String × String)) := do
  let lines := timingLines output
  let _ ← expectEq s!"{what}: number of expansion timing records" lines.length 2
  let parsed ← lines.mapM parseTimingLine
  match parsed with
  | [first, second] => do
      let firstTuple ← checkCommandTimingRecord s!"{what} first expansion" first false
      let secondTuple ← checkCommandTimingRecord s!"{what} second expansion" second true
      pure [firstTuple, secondTuple]
  | _ => throw s!"{what}: expected exactly two parsed timing records, got {parsed.length}"

private def runTimingConsumer (what : String) (dir : System.FilePath)
    (sourceName source : String) :
    IO (Except String (List (String × String × String))) := do
  match ← writeSource dir sourceName source with
  | .error message => pure (.error message)
  | .ok () =>
      match ← runLeanProgram dir sourceName with
      | .error message => pure (.error s!"{what}: consumer failed: {message}")
      | .ok output =>
          match checkCommandTimings what output with
          | .error message => pure (.error message)
          | .ok tuples => do
              for line in timingLines output do
                IO.println line
              pure (.ok tuples)

private def checkGm11a : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM11a: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM11a: {message}")
                | .ok _ =>
                    match ← runTimingConsumer "GM11a inferred" dir "Gm11aInferredTiming.lean"
                        (commandTimingProgram true mappingJson document) with
                    | .error message => pure (.error message)
                    | .ok inferredTuples =>
                        match ← runTimingConsumer "GM11a explicit" dir "Gm11aExplicitTiming.lean"
                            (commandTimingProgram false mappingJson document) with
                        | .error message => pure (.error message)
                        | .ok explicitTuples =>
                            match expectEq "GM11a: inferred and explicit timing tuples"
                                inferredTuples explicitTuples with
                            | .error message => pure (.error message)
                            | .ok () =>
                                match expectEq "GM11a: timing tuples"
                                    inferredTuples
                                    [("command", "FixtureSchema.schema", "false"),
                                     ("command", "FixtureSchema.schema", "true")] with
                                | .error message => pure (.error message)
                                | .ok () => pure (.ok ())

/-! ## GM11b — mapped GraphQL validation diagnostic -/

private def validationDocument : String :=
  "query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) { event(id: $id, since: $since, until: $until) { id noSuchField } }"

private def checkValidationProbe (what : String) (dir : System.FilePath)
    (probeName documented probe : String) (forbidden : List String) :
    IO (Except String (String × String)) := do
  match prefixBefore? documented "noSuchField" with
  | none => pure (.error s!"{what}: document does not contain noSuchField")
  | some docPrefix =>
      let gqlColumn := docPrefix.toList.length + 1
      match expectedMappedPosition probe documented "noSuchField" with
      | .error message => pure (.error s!"{what}: {message}")
      | .ok (_, expectedLine, expectedColumn) =>
          match ← writeSource dir probeName probe with
          | .error message => pure (.error message)
          | .ok () =>
              match ← runLeanFile dir probeName with
              | .error message => pure (.error s!"{what}: probe run failed: {message}")
              | .ok output =>
                  let check : Except String (String × String) := do
                    let _ ← expectTrue s!"{what}: probe must fail elaboration (exit {output.exitCode})"
                      (output.exitCode != 0)
                    let text := outputText output
                    let line ← match diagnosticLine?
                        output "GraphQL validation failed in the field rules (fieldExists)" with
                      | some line => pure line
                      | none =>
                          throw s!"{what}: no validation diagnostic line; output: {repr text}"
                    for substring in
                        ["GraphQL validation failed in the field rules (fieldExists)",
                         "noSuchField", s!"(GraphQL 1:{gqlColumn})"] do
                      let _ ← expectTrue
                        s!"{what}: diagnostic output missing {repr substring}: {repr text}"
                        (containsSubstring text substring)
                    expectAllAbsent what text forbidden
                    expectDiagnosticLocation what probeName line expectedLine expectedColumn
                    let messageText ← match errorMessageText? output with
                      | some messageText => pure messageText
                      | none => throw s!"{what}: diagnostic output lacks `: error: `: {repr text}"
                    pure (line, messageText)
                  pure check

private def checkGm11b : IO (Except String Unit) := do
  match ← readFixture scalarMappingPath with
  | .error message => pure (.error message)
  | .ok mappingJson =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM11b: {message}")
        | .ok _ =>
            match ← compileVocabularyModule dir with
            | .error message => pure (.error s!"GM11b: {message}")
            | .ok _ =>
                let inferredName := "Gm11bInferredProbe.lean"
                let inferredProbe := commandProbeSource mappingJson
                  (inferredCommand validationDocument)
                match ← checkValidationProbe "GM11b inferred" dir inferredName
                    validationDocument inferredProbe
                    ["code generation failed", "generated command failed", "gql-generated"] with
                | .error message => pure (.error message)
                | .ok (inferredLine, inferredMessage) =>
                    let explicitName := "Gm11bExplicitProbe.lean"
                    let explicitProbe := commandProbeSource mappingJson
                      (explicitCommand "GetEvent" validationDocument)
                    match ← checkValidationProbe "GM11b explicit" dir explicitName
                        validationDocument explicitProbe [] with
                    | .error message => pure (.error message)
                    | .ok (explicitLine, explicitMessage) =>
                        match expectEq "GM11b: diagnostic message text"
                            inferredMessage explicitMessage with
                        | .error message => pure (.error message)
                        | .ok () =>
                            IO.println inferredLine
                            IO.println explicitLine
                            pure (.ok ())

/-! ## GM11c — generated-command duplicate-declaration remapping -/

private def duplicateCommandProbeSource (mappingJson namespaceName commandText : String)
    (secondExpansion : Bool) (secondIndent : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "namespace " ++ namespaceName ++ "\n" ++
  "\n" ++
  commandText ++ "\n" ++
  (if secondExpansion then secondIndent ++ commandText ++ "\n" else "") ++
  "\n" ++
  "end " ++ namespaceName ++ "\n"

private def duplicateDiagnosticLines (output : ProcessOutput) : List String :=
  (outputText output).splitOn "\n" |>.filter fun line =>
    containsSubstring line ": error:" && containsSubstring line "has already been declared"

private def checkDuplicateProbe (what : String) (dir : System.FilePath)
    (probeName namespaceName source : String) (expectedColumn : Nat) :
    IO (Except String Unit) := do
  match secondCommandTokenOffset source with
  | .error message => pure (.error s!"{what}: {message}")
  | .ok offset =>
      let (expectedLine, computedColumn) := positionOfCharOffset source offset
      match expectEq s!"{what}: expected second-token column" computedColumn expectedColumn with
      | .error message => pure (.error message)
      | .ok () =>
          match ← writeSource dir probeName source with
          | .error message => pure (.error message)
          | .ok () =>
              match ← runLeanFile dir probeName with
              | .error message => pure (.error s!"{what}: probe run failed: {message}")
              | .ok output =>
                  let check : Except String Unit := do
                    let _ ← expectTrue s!"{what}: probe must fail compilation (exit {output.exitCode})"
                      (output.exitCode != 0)
                    let text := outputText output
                    let lines := duplicateDiagnosticLines output
                    match lines with
                    | [] =>
                        throw s!"{what}: no duplicate-declaration diagnostic line; output: {repr text}"
                    | _ => pure ()
                    let _ ← expectTrue
                      s!"{what}: no duplicate diagnostic names {namespaceName}.Generated_GetEvent: {repr lines}"
                      (lines.any fun line => containsSubstring line (namespaceName ++ ".Generated_GetEvent"))
                    let _ ← expectTrue
                      s!"{what}: output contains `gql-generated`: {repr text}"
                      (!containsSubstring text "gql-generated")
                    for line in lines do
                      let (file, lineNumber, columnNumber) ← errorLocation probeName line
                      let _ ← expectEq s!"{what}: diagnostic file" file probeName
                      let _ ← expectEq s!"{what}: diagnostic line" lineNumber expectedLine
                      let _ ← expectEq s!"{what}: diagnostic column" columnNumber expectedColumn
                    pure ()
                  match check with
                  | .error message => pure (.error message)
                  | .ok () =>
                      for line in duplicateDiagnosticLines output do
                        IO.println line
                      pure (.ok ())

private def checkGm11c : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM11c: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM11c: {message}")
                | .ok _ =>
                    let inferredCommandText := inferredCommand document
                    let inferredProbe := duplicateCommandProbeSource mappingJson
                      "DuplicateInferredNs" inferredCommandText true ""
                    match ← checkDuplicateProbe "GM11c inferred duplicate" dir
                        "Gm11cInferredDuplicateProbe.lean" "DuplicateInferredNs"
                        inferredProbe 0 with
                    | .error message => pure (.error message)
                    | .ok () =>
                        let indentedProbe := duplicateCommandProbeSource mappingJson
                          "DuplicateInferredNs" inferredCommandText true "  "
                        match ← checkDuplicateProbe "GM11c inferred indented duplicate" dir
                            "Gm11cInferredIndentedProbe.lean" "DuplicateInferredNs"
                            indentedProbe 2 with
                        | .error message => pure (.error message)
                        | .ok () =>
                            let explicitProbe := duplicateCommandProbeSource mappingJson
                              "DuplicateExplicitNs" (explicitCommand "GetEvent" document) true ""
                            match ← checkDuplicateProbe "GM11c explicit duplicate" dir
                                "Gm11cExplicitDuplicateProbe.lean" "DuplicateExplicitNs"
                                explicitProbe 0 with
                            | .error message => pure (.error message)
                            | .ok () =>
                                let controlName := "Gm11cSingleInferredControl.lean"
                                let control := duplicateCommandProbeSource mappingJson
                                  "DuplicateInferredNs" inferredCommandText false ""
                                match ← runProbeCheck "GM11c single-expansion control" dir
                                    controlName control fun output =>
                                    let check : Except String Unit := do
                                      let _ ← checkCompileSucceeds "GM11c single-expansion control"
                                        controlName output
                                      let lines := duplicateDiagnosticLines output
                                      let _ ← expectTrue
                                        s!"GM11c single-expansion control: output contains duplicate-declaration diagnostic lines: {repr lines}"
                                        lines.isEmpty
                                      pure ()
                                    check with
                                | .error message => pure (.error message)
                                | .ok () =>
                                    IO.println "GM11c single-inferred-expansion control compiled with exit 0"
                                    pure (.ok ())

/-! ## GM11d — linter isolation with same-run warning controls -/

private def warningLines (output : ProcessOutput) : List String :=
  (outputText output).splitOn "\n" |>.filter fun line => containsSubstring line ": warning:"

private def warningLocation (what line : String) :
    Except String (String × Nat × Nat × String) := do
  let locPart ← match prefixBefore? line ": warning:" with
    | some part => pure part
    | none => throw s!"{what}: warning line lacks a `: warning:` prefix: {repr line}"
  let message :=
    (line.drop (locPart.toList.length + ": warning:".toList.length)).toString
  match locPart.splitOn ":" with
  | [file, lineText, columnText] =>
      match lineText.toNat?, columnText.toNat? with
      | some lineNumber, some columnNumber =>
          pure (file, lineNumber, columnNumber, message)
      | _, _ => throw s!"{what}: warning location is not numeric in {repr line}"
  | _ => throw s!"{what}: unexpected warning location format in {repr line}"

private def cleanInferredSource (mappingJson document : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "set_option linter.missingDocs true in\n" ++
  inferredCommand document ++
  "\n" ++
  "\n" ++
  "def gqlGeneratedDoc : String := Generated_GetEvent.gqlDocument\n"

private def combinedWarningControlSource (mappingJson document : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "set_option linter.missingDocs true in\n" ++
  inferredCommand document ++
  "\n" ++
  "\n" ++
  "def gqlUnusedControl (gqlUnusedArg : Nat) : Nat := 1\n"

private def generatedControlSource (fixture : String) : Except String String := do
  let needle := "namespace Generated_GetEvent"
  match fixture.splitOn needle with
  | pre :: rest =>
      if rest.isEmpty then
        throw "tracked generated module has no Generated_GetEvent namespace"
      let rebuilt := String.intercalate needle rest
      pure (pre ++ "set_option linter.missingDocs true\n\n" ++ needle ++ rebuilt)
  | [] => throw "tracked generated module has no Generated_GetEvent namespace"

private def checkGm11d : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          match ← readFixture generatedEventPath with
          | .error message => pure (.error message)
          | .ok generatedFixture =>
              match generatedControlSource generatedFixture with
              | .error message => pure (.error s!"GM11d: {message}")
              | .ok generatedControl =>
                  withTempDir fun dir => do
                    match ← compileFixtureSchemaModule dir with
                    | .error message => pure (.error s!"GM11d: {message}")
                    | .ok _ =>
                        match ← compileVocabularyModule dir with
                        | .error message => pure (.error s!"GM11d: {message}")
                        | .ok _ =>
                            let cleanName := "Gm11dCleanConsumer.lean"
                            let cleanSource := cleanInferredSource mappingJson document
                            match ← runProbeCheck "GM11d clean consumer" dir cleanName cleanSource
                                fun output =>
                                if output.exitCode != 0 then
                                  .error s!"GM11d clean consumer must compile exit 0, got exit {output.exitCode}: {repr (outputText output)}"
                                else
                                  let warnings := warningLines output
                                  expectTrue
                                    s!"GM11d clean consumer emitted warning lines: {repr warnings}"
                                    warnings.isEmpty with
                            | .error message => pure (.error message)
                            | .ok () =>
                                let generatedName := "Gm11dGeneratedControl.lean"
                                match ← runProbeCheck "GM11d generated control" dir generatedName
                                    generatedControl fun output =>
                                    if output.exitCode != 0 then
                                      .error s!"GM11d generated control must compile exit 0, got exit {output.exitCode}: {repr (outputText output)}"
                                    else
                                      let warnings := warningLines output
                                      let matching := warnings.filter fun line =>
                                        containsSubstring line "missing doc string" &&
                                        containsSubstring line "GqlObject_1"
                                      if matching.isEmpty then
                                        .error s!"GM11d generated control found no missing-doc warning naming GqlObject_1; warnings: {repr warnings}"
                                      else .ok () with
                                | .error message => pure (.error message)
                                | .ok () =>
                                    IO.println "GM11d clean consumer warnings=0"
                                    let combinedName := "Gm11dCombinedControl.lean"
                                    let combinedSource := combinedWarningControlSource mappingJson document
                                    match expectedTokenPosition combinedSource "gqlUnusedArg" with
                                    | .error message => pure (.error s!"GM11d: {message}")
                                    | .ok (expectedLine, expectedColumn) =>
                                        match ← writeSource dir combinedName combinedSource with
                                        | .error message => pure (.error message)
                                        | .ok () =>
                                            match ← runLeanFile dir combinedName with
                                            | .error message =>
                                                pure (.error s!"GM11d combined control run failed: {message}")
                                            | .ok output =>
                                                let check : Except String String := do
                                                  if output.exitCode != 0 then
                                                    throw s!"GM11d combined control must compile exit 0, got exit {output.exitCode}: {repr (outputText output)}"
                                                  let warnings := warningLines output
                                                  match warnings with
                                                  | [line] => do
                                                      let (file, lineNumber, columnNumber, message) ←
                                                        warningLocation "GM11d combined control" line
                                                      let _ ← expectEq "GM11d combined control: warning file"
                                                        file combinedName
                                                      let _ ← expectEq "GM11d combined control: warning line"
                                                        lineNumber expectedLine
                                                      let _ ← expectEq "GM11d combined control: warning column"
                                                        columnNumber expectedColumn
                                                      let _ ← expectTrue
                                                        s!"GM11d combined control: warning text does not name gqlUnusedArg: {repr line}"
                                                        (containsSubstring message "gqlUnusedArg")
                                                      pure line
                                                  | [] =>
                                                      throw s!"GM11d combined control emitted no warning; output: {repr (outputText output)}"
                                                  | _ =>
                                                      throw s!"GM11d combined control must emit exactly one warning, got {warnings.length}: {repr warnings}"
                                                match check with
                                                | .error message => pure (.error message)
                                                | .ok line =>
                                                    IO.println line
                                                    pure (.ok ())

/-! ## Case list -/

def cases : IO (Array CaseResult) := do
  let gm9a ← runCase
    "GM9a inferred command quotation matches explicit GetEvent declarations at file root" checkGm9a
  let gm9b ← runCase
    "GM9b inferred command quotation matches explicit form in a nested namespace with scope restoration and no leak"
    checkGm9b
  let gm10a ← runCase
    "GM10a inferred command refuses a fragment-only document at the invoking command with explicit validation control"
    checkGm10a
  let gm10b ← runCase
    "GM10b inferred command refuses a multi-operation document at the invoking command with explicit selection control"
    checkGm10b
  let gm10c ← runCase
    "GM10c inferred command refuses a sole anonymous operation at the invoking command with explicit naming control"
    checkGm10c
  let gm11a ← runCase
    "GM11a inferred command preserves schema cache and timing records" checkGm11a
  let gm11b ← runCase
    "GM11b inferred command maps GraphQL validation diagnostics into the raw-string content position"
    checkGm11b
  let gm11c ← runCase
    "GM11c inferred command remaps generated-command duplicate-declaration diagnostics to the invoking command"
    checkGm11c
  let gm11d ← runCase
    "GM11d inferred command suppresses generated-declaration linter warnings with same-run affirmative controls"
    checkGm11d
  pure #[gm9a, gm9b, gm10a, gm10b, gm10c, gm11a, gm11b, gm11c, gm11d]

end MacroCheck.C10
