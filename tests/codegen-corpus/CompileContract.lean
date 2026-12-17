import Lean

/-!
# Codegen corpus representative-sample compile contract

Actor: a developer running the corpus-compile contract from the repository root.

Boundary: the built `codegen-corpus-check` executable, run as a subprocess against the tracked
corpus under `fixtures/codegen-corpus/`.

Outcome: the executable prints a compile section after its classification summary that samples
the render successes deterministically, binds each sampled case id to its compile outcome, reports
totals consistent with the sampled lines, and compiles every sampled module so the run exits 0
with byte-identical stdout across two runs. Every case prints one result and the run exits
nonzero when a case does not hold. No case reaches a network, clock, or external service.

The sample rule is the one implemented by `selectCompileSample`: the render-success cases are
taken in sorted case-id order; when there are at most `compileSampleLimit` (8) successes every
success is sampled, and when there are more exactly 8 are sampled, at indices
`i * (count - 1) / 7` for `i = 0, ..., 7`, which spreads the sample across the sorted list and
always includes the first and last successes.
-/

private def checkBinary : String :=
  "./tests/codegen-corpus/.lake/build/bin/codegen-corpus-check"

private def compileSampleLimit : Nat := 8
private def expectedSampleSize : Nat := 8

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- A filesystem path from a string. -/
private def filePath (path : String) : System.FilePath := System.FilePath.mk path

/-- Trim leading and trailing whitespace from a string. -/
private def trimString (s : String) : String := (String.trimAscii s).toString

/-- Parse a natural number string, or fail with `context`. -/
private def parseNat (text context : String) : Except String Nat :=
  match text.toNat? with
  | some value => .ok value
  | none => .error s!"{context} is not a natural number: {repr text}"

private structure RunResult where
  exitCode : UInt32
  stdout : String
  stderr : String

private structure ClassificationTotals where
  casesRun : Nat
  classified : Nat
  unhandled : Nat
  successes : Nat
  deriving Repr, Inhabited

private structure CompileHeader where
  selected : Nat
  successes : Nat
  deriving Repr, Inhabited

private structure CompileTotals where
  sampled : Nat
  ok : Nat
  failed : Nat
  deriving Repr, Inhabited

private inductive CompileOutcome where
  | ok
  | failed (diagnostic : String)
  deriving Repr, BEq

private structure CompileCaseLine where
  caseId : String
  outcome : CompileOutcome
  deriving Repr

private structure ParsedCompileSection where
  header : CompileHeader
  cases : Array CompileCaseLine
  totals : CompileTotals
  deriving Repr, Inhabited

private structure ParsedReport where
  totals : ClassificationTotals
  refusalCaseIds : Array String
  compile : ParsedCompileSection
  deriving Repr, Inhabited

/-- Run the built classification-and-compile check executable from the repository root. -/
private def runCheck : IO RunResult := do
  try
    let output ← IO.Process.output {
      cmd := checkBinary
      cwd := some (filePath ".")
    }
    pure {
      exitCode := output.exitCode
      stdout := output.stdout
      stderr := output.stderr
    }
  catch error =>
    pure {
      exitCode := 1
      stdout := ""
      stderr := s!"could not run {checkBinary}: {error.toString}"
    }

/-- The trimmed lines of a section following the header at `start`, stopping at a blank line. -/
private def sectionAfter (lines : Array String) (start : Nat) : Array String := Id.run do
  let mut entries : Array String := #[]
  let mut done := false
  for i in [:lines.size] do
    if i > start && !done then
      let line := lines[i]!
      if trimString line == "" then
        done := true
      else
        entries := entries.push line
  return entries

/-- Locate the single line equal to `target`, failing when absent or repeated. -/
private def findLine (lines : Array String) (target : String) : Except String Nat := do
  let mut found : Option Nat := none
  let mut count := 0
  for i in [:lines.size] do
    if lines[i]! == target then
      count := count + 1
      if found.isNone then
        found := some i
  if count != 1 then
    throw s!"expected exactly one line {repr target}, found {count}"
  match found with
  | some index => pure index
  | none => throw s!"missing section header {repr target}"

/-- Locate the single line starting with `head`, failing when absent or repeated. -/
private def findPrefixed (lines : Array String) (head : String) : Except String String := do
  let mut found : Option String := none
  let mut count := 0
  for line in lines do
    if line.startsWith head then
      count := count + 1
      if found.isNone then
        found := some line
  if count != 1 then
    throw s!"expected exactly one line starting with {repr head}, found {count}"
  match found with
  | some line => pure line
  | none => throw s!"missing line starting with {repr head}"

/-- Locate the single line starting with `head`, returning its index and text. -/
private def findPrefixedIndex (lines : Array String) (head : String) :
    Except String (Nat × String) := do
  let mut found : Option (Nat × String) := none
  let mut count := 0
  for i in [:lines.size] do
    let line := lines[i]!
    if line.startsWith head then
      count := count + 1
      if found.isNone then
        found := some (i, line)
  if count != 1 then
    throw s!"expected exactly one line starting with {repr head}, found {count}"
  match found with
  | some result => pure result
  | none => throw s!"missing line starting with {repr head}"

/-- Drop the first `n` characters of a string. -/
private def dropChars (text : String) (n : Nat) : String :=
  String.ofList (text.toList.drop n)

/-- Strip an exact leading field marker from `text`, failing when absent. -/
private def stripFieldPrefix (text head : String) : Except String String :=
  if text.startsWith head then
    pure (dropChars text head.length)
  else
    .error s!"field {repr text} does not start with {repr head}"

/-- Strip an exact trailing marker from `text`, failing when absent. -/
private def stripSuffix (text suffix : String) : Except String String :=
  if text.endsWith suffix then
    let chars := text.toList
    let suffixChars := suffix.toList
    pure (String.ofList (chars.take (chars.length - suffixChars.length)))
  else
    .error s!"line {repr text} does not end with {repr suffix}"

/-- Whether an array holds a repeated string. -/
private def hasDuplicate (values : Array String) : Bool := Id.run do
  let mut seen : Array String := #[]
  let mut duplicate := false
  for value in values do
    if seen.contains value then
      duplicate := true
    else
      seen := seen.push value
  return duplicate

/-- Parse one `<key> <n>` field of a totals line. -/
private def parseTotalField (field key : String) : Except String Nat := do
  match field.splitOn " " with
  | [name, value] =>
    if name != key then
      throw s!"totals field was {repr field}, expected {repr key}"
    parseNat value s!"totals {key}"
  | _ => throw s!"totals field has unexpected shape: {repr field}"

/-- Parse the classification totals line of the form
`Totals: cases run <n>, classified <n>, unhandled <n>, successes <n>`. -/
private def parseClassificationTotals (line : String) : Except String ClassificationTotals := do
  let rest := dropChars line "Totals: cases run ".length
  let parts := rest.splitOn ", " |>.toArray
  if parts.size != 4 then
    throw s!"totals line has unexpected shape: {repr line}"
  let casesRun ← parseNat parts[0]! "totals cases run"
  let classified ← parseTotalField parts[1]! "classified"
  let unhandled ← parseTotalField parts[2]! "unhandled"
  let successes ← parseTotalField parts[3]! "successes"
  pure { casesRun := casesRun, classified := classified, unhandled := unhandled,
         successes := successes }

/-- Parse a classification detail line and return its case id. -/
private def parseDetailCaseId (line : String) : Except String String := do
  let trimmed := trimString line
  let parts := trimmed.splitOn " | " |>.toArray
  if parts.size < 4 then
    throw s!"details line does not have case, stage, category, and diagnostic fields: {repr line}"
  let caseId := trimString parts[0]!
  let _ ← expect (!caseId.isEmpty)
    s!"details line has an empty case id: {repr line}"
  let _ ← stripFieldPrefix parts[1]! "stage="
  let _ ← stripFieldPrefix parts[2]! "category="
  let rest := String.intercalate " | " (parts.toList.drop 3)
  let diagnostic ← stripFieldPrefix rest "diagnostic="
  let _ ← expect (!(trimString diagnostic).isEmpty)
    s!"details line for {caseId} has an empty diagnostic"
  pure caseId

/-- Parse the compile sample header of the form
`Compile sample (selected <n> of <m> render successes):`. -/
private def parseCompileHeader (line : String) : Except String CompileHeader := do
  let headerPrefix := "Compile sample (selected "
  let headerSuffix := " render successes):"
  let afterPrefix ← stripFieldPrefix line headerPrefix
  let middle ← stripSuffix afterPrefix headerSuffix
  match middle.splitOn " of " with
  | [selectedText, successesText] =>
    let selected ← parseNat selectedText "compile sample selected count"
    let successes ← parseNat successesText "compile sample render success count"
    pure { selected := selected, successes := successes }
  | _ => .error s!"compile sample header is not `Compile sample (selected <n> of <m> render successes):`: {repr line}"

/-- Parse the compile totals line of the form
`Compile totals: sampled <n>, ok <n>, failed <k>`. -/
private def parseCompileTotals (line : String) : Except String CompileTotals := do
  let trimmed := trimString line
  let rest ← stripFieldPrefix trimmed "Compile totals: sampled "
  match rest.splitOn ", ok " with
  | [sampledText, afterOk] =>
    match afterOk.splitOn ", failed " with
    | [okText, failedText] =>
      let sampled ← parseNat sampledText "compile totals sampled"
      let ok ← parseNat okText "compile totals ok"
      let failed ← parseNat failedText "compile totals failed"
      pure { sampled := sampled, ok := ok, failed := failed }
    | _ => .error s!"compile totals line is not `Compile totals: sampled <n>, ok <n>, failed <k>`: {repr line}"
  | _ => .error s!"compile totals line is not `Compile totals: sampled <n>, ok <n>, failed <k>`: {repr line}"

/-- Parse one sampled compile result line of the form
`<caseId> | compile=ok` or `<caseId> | compile=failed | diagnostic=<non-empty>`. -/
private def parseCompileCaseLine (line : String) : Except String CompileCaseLine := do
  let trimmed := trimString line
  let parts := trimmed.splitOn " | " |>.toArray
  if parts.size < 2 then
    throw s!"compile case line does not bind a case id to a compile outcome: {repr line}"
  let caseId := trimString parts[0]!
  let _ ← expect (!caseId.isEmpty)
    s!"compile case line has an empty case id: {repr line}"
  let outcomeText := parts[1]!
  if outcomeText == "compile=ok" then
    let _ ← expect (parts.size == 2)
      s!"compile=ok line carries unexpected trailing fields: {repr line}"
    pure { caseId := caseId, outcome := .ok }
  else if outcomeText == "compile=failed" then
    let _ ← expect (parts.size >= 3)
      s!"compile=failed line has no diagnostic field: {repr line}"
    let rest := String.intercalate " | " (parts.toList.drop 2)
    let diagnostic ← stripFieldPrefix rest "diagnostic="
    let _ ← expect (!(trimString diagnostic).isEmpty)
      s!"compile=failed line for {caseId} has an empty diagnostic"
    pure { caseId := caseId, outcome := .failed diagnostic }
  else
    .error s!"compile case line for {caseId} has outcome {repr outcomeText}, expected compile=ok or compile=failed"

/-- Parse the compile section appended to the classification summary. -/
private def parseCompileSection (lines : Array String) : Except String ParsedCompileSection := do
  let (headerIndex, headerLine) ← findPrefixedIndex lines "Compile sample"
  let header ← parseCompileHeader headerLine
  let (totalsIndex, totalsLine) ← findPrefixedIndex lines "Compile totals: "
  let _ ← expect (headerIndex < totalsIndex)
    s!"compile sample header at line {headerIndex} does not precede compile totals at line {totalsIndex}"
  let caseLines := lines.extract (headerIndex + 1) totalsIndex
  let parsedCases ← caseLines.toList.mapM parseCompileCaseLine
  for i in [:lines.size] do
    if i > totalsIndex then
      let _ ← expect ((trimString lines[i]!).isEmpty)
        s!"unexpected line after compile totals: {repr lines[i]!}"
  let totals ← parseCompileTotals totalsLine
  pure { header := header, cases := parsedCases.toArray, totals := totals }

/-- Parse the classification summary and compile section from the check's stdout. -/
private def parseReport (text : String) : Except String ParsedReport := do
  let lines := (text.splitOn "\n").toArray
  let _ ← expect (!lines.isEmpty) "classification check produced no output"
  let totalsLine ← findPrefixed lines "Totals: "
  let totals ← parseClassificationTotals totalsLine
  let detailsIndex ← findLine lines "Details (non-success cases):"
  let detailsSection := sectionAfter lines detailsIndex
  let refusalCaseIds ←
    if detailsSection.size == 1 && trimString detailsSection[0]! == "(none)" then
      pure #[]
    else
      let parsed ← detailsSection.toList.mapM parseDetailCaseId
      pure parsed.toArray
  let compile ← parseCompileSection lines
  pure { totals := totals, refusalCaseIds := refusalCaseIds, compile := compile }

/-- C3a: one compile sample header binding the selected count and render-success total from the
classification totals, one well-formed outcome line per sampled case with distinct case ids, and
one compile totals line whose sampled/ok/failed counts agree with the header and lines. -/
private def checkC3a (parsed : Except String ParsedReport) : Except String Unit :=
  match parsed with
  | .error message => .error message
  | .ok report => do
    let compile := report.compile
    let _ ← expect (compile.header.successes == report.totals.successes)
      s!"compile sample header names {compile.header.successes} render successes, classification totals report {report.totals.successes}"
    let _ ← expect (compile.header.selected == compile.totals.sampled)
      s!"compile sample header selected {compile.header.selected}, compile totals report sampled {compile.totals.sampled}"
    let _ ← expect (compile.cases.size == compile.totals.sampled)
      s!"compile section carries {compile.cases.size} case line(s), compile totals report sampled {compile.totals.sampled}"
    let _ ← expect (compile.totals.ok + compile.totals.failed == compile.totals.sampled)
      s!"compile totals ok {compile.totals.ok} + failed {compile.totals.failed} does not equal sampled {compile.totals.sampled}"
    let okLines := compile.cases.foldl (init := 0) fun count entry =>
      match entry.outcome with
      | .ok => count + 1
      | .failed _ => count
    let failedLines := compile.cases.size - okLines
    let _ ← expect (okLines == compile.totals.ok && failedLines == compile.totals.failed)
      s!"compile case lines report {okLines} ok and {failedLines} failed, compile totals report ok {compile.totals.ok} and failed {compile.totals.failed}"
    let ids := compile.cases.map (fun entry => entry.caseId)
    expect (!hasDuplicate ids)
      s!"compile sample repeats a case id: {repr ids}"

/-- C3b: the sample holds min(render successes, compileSampleLimit) distinct case ids — all
render successes when at most the limit, otherwise exactly the limit spread across the sorted
render successes — every sampled case id is a classification success, none appears among the
refusal detail lines, and the refusal totals are consistent. -/
private def checkC3b (parsed : Except String ParsedReport) : Except String Unit :=
  match parsed with
  | .error message => .error message
  | .ok report => do
    let compile := report.compile
    let selected := compile.header.selected
    let successes := compile.header.successes
    let ids := compile.cases.map (fun entry => entry.caseId)
    let expectedSelected := min successes compileSampleLimit
    let _ ← expect (!hasDuplicate ids)
      s!"compile sample repeats a case id: {repr ids}"
    let _ ← expect (selected == expectedSelected)
      s!"compile sample selected {selected} of {successes} render successes, expected min(successes, {compileSampleLimit}) = {expectedSelected}"
    let _ ← expect (ids.size == expectedSelected)
      s!"compile sample carries {ids.size} distinct case id(s), expected min({successes}, {compileSampleLimit}) = {expectedSelected}"
    for caseId in ids do
      let _ ← expect (!report.refusalCaseIds.contains caseId)
        s!"sampled case {caseId} appears among the refusal detail lines"
    let _ ← expect (!hasDuplicate report.refusalCaseIds)
      "refusal detail lines repeat a case id"
    let _ ← expect (report.totals.successes <= report.totals.casesRun)
      s!"classification totals report successes {report.totals.successes} exceeding cases run {report.totals.casesRun}"
    expect (report.refusalCaseIds.size == report.totals.casesRun - report.totals.successes)
      s!"details lines count {report.refusalCaseIds.size}, expected cases run minus successes {report.totals.casesRun - report.totals.successes}"

/-- C3c: the compile totals report sampled 8, ok 8, failed 0. -/
private def checkC3c (parsed : Except String ParsedReport) : Except String Unit :=
  match parsed with
  | .error message => .error message
  | .ok report => do
    let totals := report.compile.totals
    let _ ← expect (totals.sampled == expectedSampleSize)
      s!"compile totals sampled {totals.sampled}, expected {expectedSampleSize}"
    let _ ← expect (totals.ok == expectedSampleSize)
      s!"compile totals ok {totals.ok}, expected {expectedSampleSize}"
    expect (totals.failed == 0)
      s!"compile totals failed {totals.failed}, expected 0"

/-- C3d: the check exits 0 with the compile section present and no failed compile. -/
private def checkC3d (first : RunResult) (parsed : Except String ParsedReport) :
    Except String Unit :=
  match parsed with
  | .error message => .error s!"compile section not present: {message}"
  | .ok report => do
    let _ ← expect (first.exitCode == 0)
      s!"check executable exited {first.exitCode}: {first.stderr}"
    expect (report.compile.totals.failed == 0)
      s!"compile totals failed {report.compile.totals.failed}, expected 0"

/-- C3e: two subprocess runs print byte-identical stdout. -/
private def checkC3e (first second : RunResult) : Except String Unit :=
  expect (first.stdout == second.stdout)
    "the two subprocess runs printed different stdout"

def main : IO Unit := do
  let first ← runCheck
  let second ← runCheck
  let parsed := parseReport first.stdout
  let checks : List (String × IO (Except String Unit)) := [
    ("C3a compile sample header, per-case outcomes, distinct case ids and consistent totals",
      pure (checkC3a parsed)),
    ("C3b sample holds min(render successes, 8) distinct success ids (all when at most 8; otherwise 8 at spread indices i*(count-1)/7 including first and last), refusal-disjoint and totals-consistent",
      pure (checkC3b parsed)),
    ("C3c compile totals report sampled 8, ok 8, failed 0",
      pure (checkC3c parsed)),
    ("C3d check exits 0 with the compile section present and no failed compile",
      pure (checkC3d first parsed)),
    ("C3e two subprocess runs print byte-identical stdout",
      pure (checkC3e first second))
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all codegen-corpus compile checks passed"
  else
    IO.println s!"{failures} codegen-corpus compile check(s) failed"
    IO.Process.exit 1
