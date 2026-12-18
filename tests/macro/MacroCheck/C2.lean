import MacroCheck.Harness

/-!
# `MacroCheck.C2`

Behavior-contract scenarios GM2a and GM2b for command quotation: a registered schema constant
expands a named operation into usable generated declarations under `Generated_<operation>` in
the invoking namespace, both at file root and inside an enclosing namespace, with the enclosing
scope restored and no root-level or open leak.
-/

open MacroCheck

namespace MacroCheck.C2

/-! ## Source helpers -/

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

private def importsPreamble : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "import GeneratedSchema\n" ++
  "open Lean (Json)\n" ++
  "\n"

private def registrationLine (mappingJson : String) : String :=
  "gqlSchema FixtureSchema.schema " ++ leanStringLiteral "GeneratedSchema" ++ " " ++
    leanStringLiteral mappingJson ++ "\n"

private def memberCheck : String :=
  "def gqlMember? (gqlJson : Json) (gqlName : String) : Option Json :=\n" ++
  "  (gqlJson.getObjVal? gqlName).toOption\n"

private def encodeCheck (qualifier : String) : String :=
  let variablesType := qualifier ++ "GqlVariables_GetEvent"
  let encoder := qualifier ++ "GqlEncodeVariables_GetEvent"
  "  let variables : " ++ variablesType ++ " := {\n" ++
  "    gql_id := \"event-1\"\n" ++
  "    gql_since := .omitted\n" ++
  "    gql_until := \"2026-01-01T00:00:00Z\" }\n" ++
  "  let encodeEq : Bool := match " ++ encoder ++ " variables with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok encoded =>\n" ++
  "        gqlMember? encoded \"id\" == some (Json.str \"event-1\") &&\n" ++
  "        gqlMember? encoded \"until\" == some (Json.str \"2026-01-01T00:00:00Z\") &&\n" ++
  "        gqlMember? encoded \"since\" == none\n"

private def decodeCheck (qualifier : String) : String :=
  let decoder := qualifier ++ "GqlDecode_GetEvent"
  "  let decodeEq : Bool := match Json.parse " ++ rawStringLiteral eventEnvelope ++ " with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok envelope =>\n" ++
  "        match " ++ decoder ++ " envelope with\n" ++
  "        | .error _ => false\n" ++
  "        | .ok response =>\n" ++
  "            match response.data with\n" ++
  "            | .value data =>\n" ++
  "                match data.gql_event with\n" ++
  "                | none => false\n" ++
  "                | some event =>\n" ++
  "                    event.gql_id == \"event-1\" &&\n" ++
  "                    event.gql_startsAt == \"2026-01-01T08:00:00Z\" &&\n" ++
  "                    event.gql_recordedAt == some \"2026-01-05T10:00:00Z\" &&\n" ++
  "                    event.gql_milestones == some #[\"2026-02-02T09:00:00Z\", \"2026-03-03T09:00:00Z\"]\n" ++
  "            | _ => false\n"

private def operationCheck (qualifier : String) : String :=
  "  let operationOk : Bool := match " ++ qualifier ++ "GqlOperation_GetEvent with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n"

private def writeSource (dir : System.FilePath) (sourceName source : String) :
    IO (Except String Unit) := do
  try
    IO.FS.writeFile (pathJoin dir sourceName) source
    pure (.ok ())
  catch error =>
    pure (.error s!"could not write scratch source {sourceName}: {error}")

private def checkStructuredLine (what linePrefix : String) (output : ProcessOutput)
    (expected : String) : Except String Unit := do
  let text := output.stdout ++ "\n" ++ output.stderr
  let found := (text.splitOn "\n").filter fun line => line.startsWith linePrefix
  match found with
  | [] =>
      throw s!"{what}: consumer printed no structured result line; output: {repr output}"
  | [line] =>
      expectEq s!"{what} structured result line" line expected
  | _ =>
      throw s!"{what}: consumer printed multiple structured result lines: {repr found}"

private def checkCompileSucceeds (what sourceName : String) (output : ProcessOutput) :
    Except String Unit := do
  if output.exitCode == 0 then
    pure ()
  else
    throw s!"{what}: control {sourceName} failed to compile with exit {output.exitCode}: {repr (output.stdout ++ output.stderr)}"

private def checkUnknownIdentifier (what sourceName identifier : String)
    (output : ProcessOutput) : Except String Unit := do
  let _ ← expectTrue
    s!"{what}: probe {sourceName} must fail compilation (exit {output.exitCode})"
    (output.exitCode != 0)
  let text := output.stdout ++ "\n" ++ output.stderr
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

/-! ## GM2a — top-level command quotation -/

private def topLevelConsumerSource (document mappingJson : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def expectedCanonical : String := " ++ rawStringLiteral expectedCanonical ++ "\n" ++
  "\n" ++
  memberCheck ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let documentEq : Bool := Generated_GetEvent.gqlDocument == expectedCanonical\n" ++
  encodeCheck "Generated_GetEvent." ++
  decodeCheck "Generated_GetEvent." ++
  operationCheck "Generated_GetEvent." ++
  "  let requestOk : Bool := match Generated_GetEvent.GqlRequest_GetEvent \"event-1\" \"2026-01-01T00:00:00Z\" with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n" ++
  "  IO.println s!\"GM2a documentEq={documentEq} encodeEq={encodeEq} decodeEq={decodeEq} operationOk={operationOk} requestOk={requestOk}\"\n"

private def checkGM2a (document mappingJson : String) : IO (Except String Unit) :=
  withTempDir fun dir => do
    match ← compileFixtureSchemaModule dir with
    | .error message => pure (.error s!"GM2a: {message}")
    | .ok _ =>
        match ← compileVocabularyModule dir with
        | .error message => pure (.error s!"GM2a: {message}")
        | .ok _ =>
            let sourceName := "Gm2aConsumer.lean"
            match ← writeSource dir sourceName (topLevelConsumerSource document mappingJson) with
            | .error message => pure (.error message)
            | .ok () =>
                match ← runLeanProgram dir sourceName with
                | .error message => pure (.error s!"GM2a consumer failed: {message}")
                | .ok output =>
                    pure (checkStructuredLine "GM2a"
                      "GM2a documentEq=" output
                      "GM2a documentEq=true encodeEq=true decodeEq=true operationOk=true requestOk=true")

/-! ## GM2b — nested-namespace command quotation and leak probes -/

private def nestedConsumerSource (document mappingJson : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "namespace Demo\n" ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def afterNested : Nat := 1\n" ++
  "\n" ++
  "end Demo\n" ++
  "\n" ++
  "def afterRoot : Nat := 2\n" ++
  "\n" ++
  "def expectedCanonical : String := " ++ rawStringLiteral expectedCanonical ++ "\n" ++
  "\n" ++
  memberCheck ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let documentEq : Bool := Demo.Generated_GetEvent.gqlDocument == expectedCanonical\n" ++
  encodeCheck "Demo.Generated_GetEvent." ++
  decodeCheck "Demo.Generated_GetEvent." ++
  operationCheck "Demo.Generated_GetEvent." ++
  "  let scopeRestored : Bool := Demo.afterNested == 1 && afterRoot == 2\n" ++
  "  IO.println s!\"GM2b documentEq={documentEq} encodeEq={encodeEq} decodeEq={decodeEq} operationOk={operationOk} scopeRestored={scopeRestored}\"\n"

private def rootLeakProbeSource (document mappingJson : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "namespace Demo\n" ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "end Demo\n" ++
  "\n" ++
  "def leak : String := Generated_GetEvent.gqlDocument\n"

private def rootControlSource (document mappingJson : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def sink : String := Generated_GetEvent.gqlDocument\n"

private def openLeakProbeSource (document mappingJson : String) : String :=
  importsPreamble ++
  registrationLine mappingJson ++
  "\n" ++
  "namespace Demo\n" ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n" ++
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

private def checkGM2b (document mappingJson : String) : IO (Except String Unit) :=
  withTempDir fun dir => do
    match ← compileFixtureSchemaModule dir with
    | .error message => pure (.error s!"GM2b: {message}")
    | .ok _ =>
        match ← compileVocabularyModule dir with
        | .error message => pure (.error s!"GM2b: {message}")
        | .ok _ =>
            let consumerName := "Gm2bNestedConsumer.lean"
            match ← writeSource dir consumerName (nestedConsumerSource document mappingJson) with
            | .error message => pure (.error message)
            | .ok () =>
                match ← runLeanProgram dir consumerName with
                | .error message => pure (.error s!"GM2b nested consumer failed: {message}")
                | .ok output =>
                    match checkStructuredLine "GM2b" "GM2b documentEq=" output
                        "GM2b documentEq=true encodeEq=true decodeEq=true operationOk=true scopeRestored=true" with
                    | .error message => pure (.error message)
                    | .ok () =>
                        let rootLeakName := "Gm2bRootLeakProbe.lean"
                        match ← writeSource dir rootLeakName (rootLeakProbeSource document mappingJson) with
                        | .error message => pure (.error message)
                        | .ok () =>
                            match ← runLeanFile dir rootLeakName with
                            | .error message => pure (.error s!"GM2b root-leak probe failed: {message}")
                            | .ok rootLeakOutput =>
                                match checkUnknownIdentifier "GM2b root-leak probe" rootLeakName
                                    "Generated_GetEvent" rootLeakOutput with
                                | .error message => pure (.error message)
                                | .ok () =>
                                    let rootControlName := "Gm2bRootControl.lean"
                                    match ← writeSource dir rootControlName
                                        (rootControlSource document mappingJson) with
                                    | .error message => pure (.error message)
                                    | .ok () =>
                                        match ← runLeanFile dir rootControlName with
                                        | .error message =>
                                            pure (.error s!"GM2b root control failed: {message}")
                                        | .ok rootControlOutput =>
                                            match checkCompileSucceeds "GM2b root control"
                                                rootControlName rootControlOutput with
                                            | .error message => pure (.error message)
                                            | .ok () =>
                                                let openLeakName := "Gm2bOpenLeakProbe.lean"
                                                match ← writeSource dir openLeakName
                                                    (openLeakProbeSource document mappingJson) with
                                                | .error message => pure (.error message)
                                                | .ok () =>
                                                    match ← runLeanFile dir openLeakName with
                                                    | .error message =>
                                                        pure (.error s!"GM2b open-leak probe failed: {message}")
                                                    | .ok openLeakOutput =>
                                                        match checkUnknownIdentifier
                                                            "GM2b open-leak probe" openLeakName
                                                            "GqlScalar_DateTime" openLeakOutput with
                                                        | .error message => pure (.error message)
                                                        | .ok () =>
                                                            let openControlName := "Gm2bOpenControl.lean"
                                                            match ← writeSource dir openControlName
                                                                openControlSource with
                                                            | .error message => pure (.error message)
                                                            | .ok () =>
                                                                match ← runLeanFile dir openControlName with
                                                                | .error message =>
                                                                    pure (.error s!"GM2b open control failed: {message}")
                                                                | .ok openControlOutput =>
                                                                    pure (checkCompileSucceeds
                                                                        "GM2b open control"
                                                                        openControlName
                                                                        openControlOutput)

/-! ## Case list -/

private def readOperationAndMapping : IO (Except String (String × String)) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson => pure (.ok (document, mappingJson))

private def checkGm2a : IO (Except String Unit) := do
  match ← readOperationAndMapping with
  | .error message => pure (.error message)
  | .ok (document, mappingJson) => checkGM2a document mappingJson

private def checkGm2b : IO (Except String Unit) := do
  match ← readOperationAndMapping with
  | .error message => pure (.error message)
  | .ok (document, mappingJson) => checkGM2b document mappingJson

def cases : IO (Array CaseResult) := do
  let gm2a ← runCase
    "GM2a top-level command quotation elaborates usable generated declarations" checkGm2a
  let gm2b ← runCase
    "GM2b nested-namespace command quotation restores scope without leaks" checkGm2b
  pure #[gm2a, gm2b]

end MacroCheck.C2
