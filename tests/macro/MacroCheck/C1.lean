import MacroCheck.Harness

/-!
# `MacroCheck.C1`

Behavior-contract scenario GM1 for the term quotation: a fixture operation using
`gql% <schemaConstant> r#"..."#` elaborates at elaboration time to the validated
`GraphQL.Language.Document`, equal to the independently parsed fixture, with canonical
`GraphQL.Language.printDocument` text.
-/

open MacroCheck

namespace MacroCheck.C1

private def rawStringLiteral (content : String) : String :=
  "r#\"" ++ content ++ "\"#"

private def expectedCanonical : String :=
  "query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) {\n" ++
  "  event(id: $id, since: $since, until: $until) {\n" ++
  "    id\n" ++
  "    startsAt\n" ++
  "    recordedAt\n" ++
  "    milestones\n" ++
  "  }\n" ++
  "}"

private def consumerSource (document : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "\n" ++
  "def gqlSource : String := " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def elaborated : GraphQL.Language.Document :=\n" ++
  "  gql% FixtureSchema.schema " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def expectedCanonical : String := " ++ rawStringLiteral expectedCanonical ++ "\n" ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  match GraphQL.Language.parse gqlSource with\n" ++
  "  | .error error =>\n" ++
  "      IO.println s!\"GM1 parseError={error.message}\"\n" ++
  "  | .ok parsed =>\n" ++
  "      let printed := GraphQL.Language.printDocument elaborated\n" ++
  "      let documentEq : Bool := elaborated == parsed\n" ++
  "      let printerEq : Bool := printed == GraphQL.Language.printDocument parsed\n" ++
  "      let canonicalEq : Bool := printed == expectedCanonical\n" ++
  "      IO.println s!\"GM1 documentEq={documentEq} printerEq={printerEq} canonicalEq={canonicalEq}\"\n" ++
  "      IO.println \"GM1-PRINTED-BEGIN\"\n" ++
  "      IO.println printed\n" ++
  "      IO.println \"GM1-PRINTED-END\"\n"

private def writeSource (dir : System.FilePath) (sourceName source : String) :
    IO (Except String Unit) := do
  try
    IO.FS.writeFile (pathJoin dir sourceName) source
    pure (.ok ())
  catch error =>
    pure (.error s!"could not write scratch source {sourceName}: {error}")

private def checkStructuredLine (output : ProcessOutput) : Except String Unit := do
  let text := output.stdout ++ "\n" ++ output.stderr
  let found := (text.splitOn "\n").filter fun line => line.startsWith "GM1 documentEq="
  match found with
  | [] =>
      throw s!"GM1 consumer printed no structured result line; output: {repr output}"
  | [line] =>
      expectEq "GM1 document and printer booleans" line
        "GM1 documentEq=true printerEq=true canonicalEq=true"
  | _ =>
      throw s!"GM1 consumer printed multiple structured result lines: {repr found}"

private def printedDocument (output : ProcessOutput) : Except String String := do
  let beginMarker := "GM1-PRINTED-BEGIN\n"
  let endMarker := "\nGM1-PRINTED-END"
  match (output.stdout.splitOn beginMarker) with
  | _ :: afterBegin :: _ =>
      match (afterBegin.splitOn endMarker) with
      | block :: _ :: _ => pure block
      | _ => throw s!"GM1 consumer output has no printed-document end marker; output: {repr output}"
  | _ => throw s!"GM1 consumer output has no printed-document begin marker; output: {repr output}"

private def checkGm1 : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM1: {message}")
        | .ok _ =>
            let sourceName := "Gm1Consumer.lean"
            match ← writeSource dir sourceName (consumerSource document) with
            | .error message => pure (.error message)
            | .ok () =>
                match ← runLeanProgram dir sourceName with
                | .error message => pure (.error s!"GM1 consumer failed: {message}")
                | .ok output =>
                    match checkStructuredLine output with
                    | .error message => pure (.error message)
                    | .ok () =>
                        match printedDocument output with
                        | .error message => pure (.error message)
                        | .ok printed =>
                            pure (expectEq "GM1 printed document equals canonical text"
                              printed expectedCanonical)

def cases : IO (Array CaseResult) := do
  let gm1 ← runCase
    "GM1 term quotation elaborates to the parsed document with canonical printed text" checkGm1
  pure #[gm1]

end MacroCheck.C1
