import MacroCheck.Harness

/-!
# `MacroCheck.C4`

Behavior-contract scenario GM4 for duplicate-expansion diagnostics: expanding the same command
quotation twice in one namespace fails with duplicate-declaration diagnostics located at the
second `gql%` command token in the invoking probe source, with an indented variant and a
single-expansion control.
-/

open MacroCheck

namespace MacroCheck.C4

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

/-- The character offset of the second `gql%` token in `source`. -/
private def secondCommandTokenOffset (source : String) : Except String Nat := do
  match source.splitOn "gql%" with
  | firstPrefix :: between :: _ =>
      pure ((firstPrefix ++ "gql%").toList.length + between.toList.length)
  | _ => throw "probe source does not contain two gql% command tokens"

private def probeSource (mappingJson document : String) (secondExpansion : Bool)
    (secondIndent : String) : String :=
  "import GqlMacro\n" ++
  "import FixtureSchema\n" ++
  "import GeneratedSchema\n" ++
  "\n" ++
  "gqlSchema FixtureSchema.schema " ++ leanStringLiteral "GeneratedSchema" ++ " " ++
    leanStringLiteral mappingJson ++ "\n" ++
  "\n" ++
  "namespace DuplicateNs\n" ++
  "\n" ++
  "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n" ++
  (if secondExpansion then
    secondIndent ++ "gql% FixtureSchema.schema GetEvent " ++ rawStringLiteral document ++ "\n"
   else "") ++
  "\n" ++
  "end DuplicateNs\n"

/-! ## Diagnostic output helpers -/

private def outputText (output : ProcessOutput) : String :=
  output.stdout ++ "\n" ++ output.stderr

private def duplicateDiagnosticLines (output : ProcessOutput) : List String :=
  (outputText output).splitOn "\n" |>.filter fun line =>
    containsSubstring line ": error:" && containsSubstring line "has already been declared"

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

private def checkDuplicateOutput (what probeName : String) (output : ProcessOutput)
    (expectedLine expectedColumn : Nat) : Except String (List String) := do
  let _ ← expectTrue s!"{what}: probe must fail compilation (exit {output.exitCode})"
    (output.exitCode != 0)
  let text := outputText output
  let lines := duplicateDiagnosticLines output
  if lines.isEmpty then
    throw s!"{what}: no duplicate-declaration diagnostic line; output: {repr text}"
  let _ ← expectTrue
    s!"{what}: no duplicate diagnostic names DuplicateNs.Generated_GetEvent: {repr lines}"
    (lines.any fun line => containsSubstring line "DuplicateNs.Generated_GetEvent")
  let _ ← expectTrue
    s!"{what}: no duplicate diagnostic contains `has already been declared`: {repr lines}"
    (lines.any fun line => containsSubstring line "has already been declared")
  let _ ← expectTrue
    s!"{what}: output contains `gql-generated`: {repr text}"
    (!containsSubstring text "gql-generated")
  let checks := lines.mapM fun line => do
    let (file, lineNumber, columnNumber) ← errorLocation probeName line
    let _ ← expectEq s!"{what}: diagnostic file" file probeName
    let _ ← expectEq s!"{what}: diagnostic line" lineNumber expectedLine
    let _ ← expectEq s!"{what}: diagnostic column" columnNumber expectedColumn
    pure ()
  let _ ← checks
  pure lines

private def checkDuplicateProbe (what : String) (dir : System.FilePath)
    (probeName source : String) : IO (Except String Unit) := do
  match secondCommandTokenOffset source with
  | .error message => pure (.error s!"{what}: {message}")
  | .ok offset =>
      let (expectedLine, expectedColumn) := positionOfCharOffset source offset
      match ← writeSource dir probeName source with
      | .error message => pure (.error message)
      | .ok () =>
          match ← runLeanFile dir probeName with
          | .error message => pure (.error s!"{what}: probe run failed: {message}")
          | .ok output =>
              match checkDuplicateOutput what probeName output expectedLine expectedColumn with
              | .error message => pure (.error message)
              | .ok lines => do
                  for line in lines do
                    IO.println line
                  pure (.ok ())

private def checkControlOutput (what sourceName : String) (output : ProcessOutput) :
    Except String Unit := do
  if output.exitCode != 0 then
    throw s!"{what}: control {sourceName} failed to compile with exit {output.exitCode}: {repr (outputText output)}"
  let text := outputText output
  let lines := duplicateDiagnosticLines output
  let _ ← expectTrue
    s!"{what}: single-expansion control reported duplicate declarations: {repr lines}"
    (lines.isEmpty)
  let _ ← expectTrue
    s!"{what}: single-expansion control output contains `has already been declared`: {repr text}"
    (!containsSubstring text "has already been declared")
  pure ()

private def checkGm4 : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM4: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM4: {message}")
                | .ok _ =>
                    match ← checkDuplicateProbe "GM4 duplicate probe" dir
                        "Gm4DuplicateProbe.lean"
                        (probeSource mappingJson document true "") with
                    | .error message => pure (.error message)
                    | .ok () =>
                        match ← checkDuplicateProbe "GM4 indented duplicate probe" dir
                            "Gm4IndentedProbe.lean"
                            (probeSource mappingJson document true "  ") with
                        | .error message => pure (.error message)
                        | .ok () =>
                            let controlName := "Gm4SingleControl.lean"
                            let control := probeSource mappingJson document false ""
                            match ← writeSource dir controlName control with
                            | .error message => pure (.error message)
                            | .ok () =>
                                match ← runLeanFile dir controlName with
                                | .error message =>
                                    pure (.error s!"GM4: single-expansion control run failed: {message}")
                                | .ok output =>
                                    match checkControlOutput "GM4" controlName output with
                                    | .error message => pure (.error message)
                                    | .ok () =>
                                        IO.println s!"GM4 single-expansion control compiled with exit {output.exitCode}"
                                        pure (.ok ())

def cases : IO (Array CaseResult) := do
  let gm4 ← runCase
    "GM4 duplicate expansion diagnostics remap to the invoking gql% command position"
    checkGm4
  pure #[gm4]

end MacroCheck.C4
