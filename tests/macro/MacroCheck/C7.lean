import MacroCheck.Harness

/-!
# `MacroCheck.C7`

Behavior-contract scenario GM7 for linter isolation: a GitHub `RepositoryIssues` command
quotation elaborated under `linter.missingDocs` compiles with exit 0 and no warning, a direct
compile of the tracked generated module under the same linter produces missing-documentation
warnings naming `GqlAbstract_5`, and a combined expansion-plus-user-declaration control emits
exactly one warning at the user binder.
-/

open MacroCheck

namespace MacroCheck.C7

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

private def expectedTokenPosition (source token : String) : Except String (Nat × Nat) := do
  match prefixBefore? source token with
  | some pre =>
      let (line, column) := positionOfCharOffset source pre.toList.length
      pure (line, column)
  | none => throw s!"control source does not contain token {repr token}"

private def consumerPreamble (mappingJson : String) : String :=
  "import GqlMacro\n" ++
  "import GithubSchema\n" ++
  "import GeneratedGitHubSchema\n" ++
  "\n" ++
  "gqlSchema GithubSchema.schema " ++ leanStringLiteral "GeneratedGitHubSchema" ++ " " ++
    leanStringLiteral mappingJson ++ "\n" ++
  "\n"

private def cleanConsumerSource (document mappingJson : String) : String :=
  consumerPreamble mappingJson ++
  "set_option linter.missingDocs true in\n" ++
  "gql% GithubSchema.schema RepositoryIssues " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def gqlGeneratedDoc : String := Generated_RepositoryIssues.gqlDocument\n"

private def combinedControlSource (document mappingJson : String) : String :=
  consumerPreamble mappingJson ++
  "set_option linter.missingDocs true in\n" ++
  "gql% GithubSchema.schema RepositoryIssues " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def gqlUnusedControl (gqlUnusedArg : Nat) : Nat := 1\n"

/-- Insert `set_option linter.missingDocs true` after the module docstring and immediately
before `namespace Generated_RepositoryIssues` in the tracked generated module copy. -/
private def generatedControlSource (fixture : String) : Except String String := do
  let needle := "namespace Generated_RepositoryIssues"
  match fixture.splitOn needle with
  | pre :: rest =>
      if rest.isEmpty then
        throw "tracked generated module has no Generated_RepositoryIssues namespace"
      let rebuilt := String.intercalate needle rest
      pure (pre ++ "set_option linter.missingDocs true\n\n" ++ needle ++ rebuilt)
  | [] => throw "tracked generated module has no Generated_RepositoryIssues namespace"

/-! ## Shared warning scanner and output checks -/

private def outputText (output : ProcessOutput) : String :=
  output.stdout ++ "\n" ++ output.stderr

/-- The shared warning scanner: every combined stdout/stderr warning diagnostic line, identified
by its `: warning:` header marker; hint lines that merely mention "warning:" are not diagnostics. -/
private def warningLines (output : ProcessOutput) : List String :=
  (outputText output).splitOn "\n" |>.filter fun line => containsSubstring line ": warning:"

private def checkCleanOutput (output : ProcessOutput) : Except String Unit := do
  if output.exitCode != 0 then
    throw s!"GM7 clean consumer must compile exit 0, got exit {output.exitCode}: {repr (outputText output)}"
  let warnings := warningLines output
  let _ ← expectTrue
    s!"GM7 clean consumer emitted warning lines: {repr warnings}"
    warnings.isEmpty
  pure ()

private def checkGeneratedControlOutput (output : ProcessOutput) :
    Except String (List String) := do
  if output.exitCode != 0 then
    throw s!"GM7 generated control must compile exit 0, got exit {output.exitCode}: {repr (outputText output)}"
  let warnings := warningLines output
  let matching := warnings.filter fun line =>
    containsSubstring line "missing doc string" && containsSubstring line "GqlAbstract_5"
  let _ ← expectTrue
    s!"GM7 generated control found no missing-doc warning naming GqlAbstract_5; warnings: {repr warnings}"
    (!matching.isEmpty)
  pure warnings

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

private def checkCombinedOutput (what sourceName : String) (output : ProcessOutput)
    (expectedLine expectedColumn : Nat) : Except String String := do
  if output.exitCode != 0 then
    throw s!"{what}: combined control must compile exit 0, got exit {output.exitCode}: {repr (outputText output)}"
  let warnings := warningLines output
  match warnings with
  | [line] => do
      let (file, lineNumber, columnNumber, message) ← warningLocation what line
      let _ ← expectEq s!"{what}: warning file" file sourceName
      let _ ← expectEq s!"{what}: warning line" lineNumber expectedLine
      let _ ← expectEq s!"{what}: warning column" columnNumber expectedColumn
      let _ ← expectTrue
        s!"{what}: warning text does not name gqlUnusedArg: {repr line}"
        (containsSubstring message "gqlUnusedArg")
      pure line
  | [] =>
      throw s!"{what}: combined control emitted no warning; output: {repr (outputText output)}"
  | _ =>
      throw s!"{what}: combined control must emit exactly one warning, got {warnings.length}: {repr warnings}"

/-! ## GM7 check -/

private def generatedOperationPath : String := "fixtures/codegen/GeneratedRepositoryIssues.lean"

private def checkGm7 : IO (Except String Unit) := do
  match ← readFixture githubRepositoryIssuesPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture githubScalarsPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          match ← readFixture generatedOperationPath with
          | .error message => pure (.error message)
          | .ok generatedFixture =>
              match generatedControlSource generatedFixture with
              | .error message => pure (.error s!"GM7: {message}")
              | .ok generatedControl =>
                  withTempDir fun dir => do
                    match ← generateGitHubSchemaModule dir with
                    | .error message => pure (.error s!"GM7: {message}")
                    | .ok () =>
                        match ← compileGitHubVocabularyModule dir with
                        | .error message => pure (.error s!"GM7: {message}")
                        | .ok _ =>
                            let cleanName := "Gm7CleanConsumer.lean"
                            let cleanSource := cleanConsumerSource document mappingJson
                            match ← writeSource dir cleanName cleanSource with
                            | .error message => pure (.error message)
                            | .ok () =>
                                match ← runLeanFile dir cleanName with
                                | .error message =>
                                    pure (.error s!"GM7: clean consumer run failed: {message}")
                                | .ok cleanOutput =>
                                    match checkCleanOutput cleanOutput with
                                    | .error message => pure (.error message)
                                    | .ok () =>
                                        let generatedName := "Gm7GeneratedControl.lean"
                                        match ← writeSource dir generatedName generatedControl with
                                        | .error message => pure (.error message)
                                        | .ok () =>
                                            match ← runLeanFile dir generatedName with
                                            | .error message =>
                                                pure (.error s!"GM7: generated control run failed: {message}")
                                            | .ok generatedOutput =>
                                                match checkGeneratedControlOutput generatedOutput with
                                                | .error message => pure (.error message)
                                                | .ok generatedWarnings => do
                                                    IO.println s!"GM7 clean consumer warnings=0"
                                                    IO.println s!"GM7 generated control warnings={generatedWarnings.length}"
                                                    for line in generatedWarnings.filter fun line =>
                                                        containsSubstring line "GqlAbstract_5" do
                                                      IO.println line
                                                    let combinedName := "Gm7CombinedControl.lean"
                                                    let combinedSource := combinedControlSource document mappingJson
                                                    match expectedTokenPosition combinedSource "gqlUnusedArg" with
                                                    | .error message => pure (.error s!"GM7: {message}")
                                                    | .ok (expectedLine, expectedColumn) =>
                                                        match ← writeSource dir combinedName combinedSource with
                                                        | .error message => pure (.error message)
                                                        | .ok () =>
                                                            match ← runLeanFile dir combinedName with
                                                            | .error message =>
                                                                pure (.error s!"GM7: combined control run failed: {message}")
                                                            | .ok combinedOutput =>
                                                                match checkCombinedOutput "GM7" combinedName
                                                                    combinedOutput expectedLine expectedColumn with
                                                                | .error message => pure (.error message)
                                                                | .ok warningLine => do
                                                                    IO.println "GM7 combined control warnings=1"
                                                                    IO.println warningLine
                                                                    pure (.ok ())

def cases : IO (Array CaseResult) := do
  let gm7 ← runCase
    "GM7 generated command declarations emit no linter warnings with same-run warning controls"
    checkGm7
  pure #[gm7]

end MacroCheck.C7
