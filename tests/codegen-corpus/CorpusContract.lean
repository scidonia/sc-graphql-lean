import Lean

/-!
# Codegen corpus classification contract

Actor: a developer running the corpus-classification contract from the repository root.

Boundary: the built `codegen-corpus-check` executable, run as a subprocess against the tracked
corpus under `fixtures/codegen-corpus/`, together with the tracked `tests/codegen-corpus/README.md`
whose sweep record is compared against the executable's live output.

Outcome: the executable prints the classification summary over every tracked corpus case, with
consistent per-stage and per-category counts, every non-success case classified into a reported
category with a non-empty diagnostic, the unsupported-features list restricted to the nonzero
categories, and byte-identical output across two runs; the tracked README's classification tables,
totals, compile-sample observation, and remaining-refusals breakdown match that live output. Every
case prints one result and the run exits nonzero when a case does not hold. No case reaches a
network, clock, or external service.
-/

open Lean (Json)

private def checkBinary : String :=
  "./tests/codegen-corpus/.lake/build/bin/codegen-corpus-check"
private def manifestPath : String := "fixtures/codegen-corpus/manifest.json"

private def expectedStageLabels : List String :=
  ["schemaParse", "opParse", "validation", "modelBuild", "render"]
private def detailStageLabels : List String :=
  ["opParse", "validation", "modelBuild", "render"]
-- The swept corpus (251 conformance queries + 27 graphql-tla fixtures) yields 128 render
-- successes at the codegen generator.
private def expectedSuccesses : Nat := 128

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Chain two checks, reporting the first failure. -/
private def combine (first second : Except String Unit) : Except String Unit :=
  match first with
  | .error message => .error message
  | .ok () => second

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

private structure StageLine where
  label : String
  ok : Nat
  refused : Nat
  deriving Repr, Inhabited

private structure CategoryCount where
  label : String
  count : Nat
  deriving Repr, BEq, Inhabited

private structure DetailLine where
  caseId : String
  stage : String
  category : String
  diagnostic : String
  deriving Repr, Inhabited

private structure Totals where
  casesRun : Nat
  classified : Nat
  unhandled : Nat
  successes : Nat
  deriving Repr, Inhabited

private structure ParsedSummary where
  header : String
  stages : Array StageLine
  categories : Array CategoryCount
  unsupported : Array CategoryCount
  details : Array DetailLine
  totals : Totals
  deriving Repr, Inhabited

/-- Run the built classification check executable from the repository root. -/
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

/-- Drop the first `n` characters of a string. -/
private def dropChars (text : String) (n : Nat) : String :=
  String.ofList (text.toList.drop n)

/-- Locate the single line with the given leading text and return it. -/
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

/-- Parse a stage line of the form `  <label>: ok <n> / refused <m>`. -/
private def parseStageLine (line : String) : Except String StageLine := do
  let trimmed := trimString line
  match trimmed.splitOn ": ok " with
  | [label, rest] =>
    match rest.splitOn " / refused " with
    | [okText, refusedText] =>
      let ok ← parseNat okText s!"stage {label} ok count"
      let refused ← parseNat refusedText s!"stage {label} refused count"
      pure { label := label, ok := ok, refused := refused }
    | _ => throw s!"stage line is not `<label>: ok <n> / refused <m>`: {repr line}"
  | _ => throw s!"stage line is not `<label>: ok <n> / refused <m>`: {repr line}"

/-- Parse a category count line of the form `  <label>: <n>`. -/
private def parseCategoryLine (line : String) : Except String CategoryCount := do
  let trimmed := trimString line
  match trimmed.splitOn ": " with
  | [label, countText] =>
    let count ← parseNat countText s!"category {label} count"
    pure { label := label, count := count }
  | _ => throw s!"category line is not `<label>: <n>`: {repr line}"

/-- Parse a category section, where `  (none)` denotes an empty list. -/
private def parseCategorySection (entries : Array String) : Except String (Array CategoryCount) := do
  if entries.size == 1 && trimString entries[0]! == "(none)" then
    pure #[]
  else
    let parsed ← entries.toList.mapM parseCategoryLine
    pure parsed.toArray

/-- Strip an exact leading field marker from `text`, failing when absent. -/
private def stripFieldPrefix (text head : String) : Except String String :=
  if text.startsWith head then
    pure (dropChars text head.length)
  else
    .error s!"field {repr text} does not start with {repr head}"

/-- Parse a detail line of the form
`  <caseId> | stage=<stage> | category=<label> | diagnostic=<text>`. -/
private def parseDetailLine (line : String) : Except String DetailLine := do
  let trimmed := trimString line
  let parts := trimmed.splitOn " | " |>.toArray
  if parts.size < 4 then
    throw s!"details line does not have case, stage, category, and diagnostic fields: {repr line}"
  let caseId := parts[0]!
  let stage ← stripFieldPrefix parts[1]! "stage="
  let category ← stripFieldPrefix parts[2]! "category="
  let rest := String.intercalate " | " (parts.toList.drop 3)
  let diagnostic ← stripFieldPrefix rest "diagnostic="
  pure { caseId := caseId, stage := stage, category := category, diagnostic := diagnostic }

/-- Parse one `<key> <n>` field of the totals line. -/
private def parseTotalField (field key : String) : Except String Nat := do
  match field.splitOn " " with
  | [name, value] =>
    if name != key then
      throw s!"totals field was {repr field}, expected {repr key}"
    parseNat value s!"totals {key}"
  | _ => throw s!"totals field has unexpected shape: {repr field}"

/-- Parse the totals line of the form
`Totals: cases run <n>, classified <n>, unhandled <n>, successes <n>`. -/
private def parseTotalsLine (line : String) : Except String Totals := do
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

/-- Parse the full summary text emitted by the classification check executable. -/
private def parseSummary (text : String) : Except String ParsedSummary := do
  let lines := (text.splitOn "\n").toArray
  let header ← match lines[0]? with
    | some line => pure line
    | none => throw "classification check produced no output"
  let stagesIndex ← findLine lines "Stages:"
  let categoriesIndex ← findLine lines "Refusals by category:"
  let unsupportedIndex ← findLine lines "Remaining unsupported features:"
  let detailsIndex ← findLine lines "Details (non-success cases):"
  let stageSection := sectionAfter lines stagesIndex
  let categorySection := sectionAfter lines categoriesIndex
  let unsupportedSection := sectionAfter lines unsupportedIndex
  let detailsSection := sectionAfter lines detailsIndex
  let stageList ← stageSection.toList.mapM parseStageLine
  let categories ← parseCategorySection categorySection
  let unsupported ← parseCategorySection unsupportedSection
  let details ←
    if detailsSection.size == 1 && trimString detailsSection[0]! == "(none)" then
      pure #[]
    else
      let parsed ← detailsSection.toList.mapM parseDetailLine
      pure parsed.toArray
  let totalsLine ← findPrefixed lines "Totals: "
  let totals ← parseTotalsLine totalsLine
  pure {
    header := header
    stages := stageList.toArray
    categories := categories
    unsupported := unsupported
    details := details
    totals := totals
  }

private structure LiveCompile where
  selected : Nat
  successes : Nat
  sampled : Nat
  ok : Nat
  failed : Nat
  deriving Repr, Inhabited

/-- Strip an exact trailing marker from `text`, failing when absent. -/
private def stripSuffix (text suffix : String) : Except String String :=
  if text.endsWith suffix then
    let chars := text.toList
    let suffixChars := suffix.toList
    pure (String.ofList (chars.take (chars.length - suffixChars.length)))
  else
    .error s!"line {repr text} does not end with {repr suffix}"

/-- Parse the compile sample header of the form
`Compile sample (selected <n> of <m> render successes):`. -/
private def parseCompileHeader (line : String) : Except String (Nat × Nat) := do
  let headerPrefix := "Compile sample (selected "
  let headerSuffix := " render successes):"
  let afterPrefix ← stripFieldPrefix line headerPrefix
  let middle ← stripSuffix afterPrefix headerSuffix
  match middle.splitOn " of " with
  | [selectedText, successesText] =>
    let selected ← parseNat selectedText "compile sample selected count"
    let successes ← parseNat successesText "compile sample render success count"
    pure (selected, successes)
  | _ => .error s!"compile sample header is not `Compile sample (selected <n> of <m> render successes):`: {repr line}"

/-- Parse the compile totals line of the form
`Compile totals: sampled <n>, ok <n>, failed <k>`. -/
private def parseCompileTotals (line : String) : Except String (Nat × Nat × Nat) := do
  let trimmed := trimString line
  let rest ← stripFieldPrefix trimmed "Compile totals: sampled "
  match rest.splitOn ", ok " with
  | [sampledText, afterOk] =>
    match afterOk.splitOn ", failed " with
    | [okText, failedText] =>
      let sampled ← parseNat sampledText "compile totals sampled"
      let ok ← parseNat okText "compile totals ok"
      let failed ← parseNat failedText "compile totals failed"
      pure (sampled, ok, failed)
    | _ => .error s!"compile totals line is not `Compile totals: sampled <n>, ok <n>, failed <k>`: {repr line}"
  | _ => .error s!"compile totals line is not `Compile totals: sampled <n>, ok <n>, failed <k>`: {repr line}"

/-- Parse the compile header and compile totals from the executable's live stdout. -/
private def parseLiveCompile (text : String) : Except String LiveCompile := do
  let lines := (text.splitOn "\n").toArray
  let headerLine ← findPrefixed lines "Compile sample (selected "
  let (selected, successes) ← parseCompileHeader headerLine
  let totalsLine ← findPrefixed lines "Compile totals: "
  let (sampled, ok, failed) ← parseCompileTotals totalsLine
  pure {
    selected := selected
    successes := successes
    sampled := sampled
    ok := ok
    failed := failed
  }

private def readmePath : String := "tests/codegen-corpus/README.md"

/-- Read the tracked sweep README from the repository root. -/
private def readReadmeText : IO (Except String String) := do
  try
    let text ← IO.FS.readFile (filePath readmePath)
    pure (.ok text)
  catch error =>
    pure (.error s!"could not read {readmePath}: {error.toString}")

/-- The trimmed cells of a markdown table row `| a | b |`, or `none` for a non-table line. -/
private def tableCells (line : String) : Option (List String) :=
  let trimmed := trimString line
  if trimmed.startsWith "|" && trimmed.endsWith "|" then
    let parts := (trimmed.splitOn "|").toArray
    if parts.size >= 2 then
      some ((parts.extract 1 (parts.size - 1)).toList.map trimString)
    else
      none
  else
    none

/-- Whether a markdown table row is a separator row of dashes and colons. -/
private def isSeparatorRow (cells : List String) : Bool :=
  !cells.isEmpty && cells.all (fun cell =>
    !cell.isEmpty && cell.toList.all (fun ch => ch == '-' || ch == ':'))

/-- Locate the single markdown table whose header cells equal `header` and return its data rows,
failing when the header is absent, repeated, or followed by no separator or data rows. -/
private def findMarkdownTable (lines : Array String) (header : List String) :
    Except String (Array (List String)) := do
  let mut headers : Array Nat := #[]
  for i in [:lines.size] do
    match tableCells lines[i]! with
    | some cells => if cells == header then headers := headers.push i
    | none => pure ()
  if headers.size != 1 then
    throw s!"expected exactly one README table with header {repr header}, found {headers.size}"
  let start := headers[0]! + 1
  if start >= lines.size then
    throw s!"README table with header {repr header} has no separator row"
  match tableCells lines[start]! with
  | some cells =>
    if !isSeparatorRow cells then
      throw s!"README table with header {repr header} is not followed by a separator row"
  | none => throw s!"README table with header {repr header} is not followed by a separator row"
  let mut rows : Array (List String) := #[]
  let mut i := start + 1
  let mut done := false
  while i < lines.size && !done do
    match tableCells lines[i]! with
    | some cells =>
      rows := rows.push cells
      i := i + 1
    | none => done := true
  if rows.isEmpty then
    throw s!"README table with header {repr header} has no data rows"
  pure rows

/-- Slice the lines after the single `heading` line up to the next `## ` heading or EOF. -/
private def sectionLinesBetween (lines : Array String) (heading : String) :
    Except String (Array String) := do
  let startIndex ← findLine lines heading
  let mut i := startIndex + 1
  let mut endIndex := lines.size
  let mut done := false
  while i < lines.size && !done do
    if lines[i]!.startsWith "## " then
      endIndex := i
      done := true
    i := i + 1
  pure (lines.extract (startIndex + 1) endIndex)

/-- Parse one README stage-table row `| <label> | <ok> | <refused> |`. -/
private def parseReadmeStageRow (cells : List String) : Except String StageLine := do
  match cells with
  | [label, okText, refusedText] =>
    let ok ← parseNat (trimString okText) s!"README stage row {label} ok"
    let refused ← parseNat (trimString refusedText) s!"README stage row {label} refused"
    pure { label := trimString label, ok := ok, refused := refused }
  | _ => throw s!"README stage table row is not `| <label> | <ok> | <refused> |`: {repr cells}"

/-- Parse one README category-table row `| <label> | <count> |`. -/
private def parseReadmeCategoryRow (cells : List String) : Except String CategoryCount := do
  match cells with
  | [label, countText] =>
    let count ← parseNat (trimString countText) s!"README category row {label} count"
    pure { label := trimString label, count := count }
  | _ => throw s!"README category table row is not `| <label> | <count> |`: {repr cells}"

/-- Parse one `<number> <words…>` field of the README totals sentence. -/
private def parseTotalsWords (field : String) (expectedWords : List String) (context : String) :
    Except String Nat := do
  match field.splitOn " " with
  | numberText :: words =>
    if words != expectedWords then
      throw s!"README totals field {repr field} has words {repr words}, expected {repr expectedWords}"
    parseNat numberText context
  | [] => throw "README totals field is empty"

/-- Parse the single README totals line of the form
`Totals: <n> cases run, <n> classified, <n> unhandled, <n> render successes.`. -/
private def parseReadmeTotals (lines : Array String) : Except String Totals := do
  let mut found : Option String := none
  let mut count := 0
  for line in lines do
    let trimmed := trimString line
    if trimmed.startsWith "Totals: " then
      count := count + 1
      if found.isNone then
        found := some trimmed
  if count != 1 then
    throw s!"expected exactly one README totals line, found {count}"
  let line ← match found with
    | some line => pure line
    | none => throw "missing README totals line"
  let rest ← stripFieldPrefix line "Totals: "
  match rest.splitOn ", " with
  | [casesField, classifiedField, unhandledField, successesField] =>
    let casesRun ← parseTotalsWords casesField ["cases", "run"] "README totals cases run"
    let classified ← parseTotalsWords classifiedField ["classified"] "README totals classified"
    let unhandled ← parseTotalsWords unhandledField ["unhandled"] "README totals unhandled"
    let successes ← parseTotalsWords successesField ["render", "successes."] "README totals successes"
    pure {
      casesRun := casesRun
      classified := classified
      unhandled := unhandled
      successes := successes
    }
  | _ => throw s!"README totals line is not `Totals: <n> cases run, <n> classified, <n> unhandled, <n> render successes.`: {repr line}"

/-- Locate the single README compile-sample observation line starting
`Observed at this corpus: `. -/
private def findObservedSentence (sectionLines : Array String) : Except String String := do
  let mut found : Option String := none
  let mut count := 0
  for line in sectionLines do
    let trimmed := trimString line
    if trimmed.startsWith "Observed at this corpus: " then
      count := count + 1
      if found.isNone then
        found := some trimmed
  if count != 1 then
    throw s!"expected exactly one README compile-sample observation line, found {count}"
  match found with
  | some line => pure line
  | none => throw "missing README compile-sample observation line"

/-- Normalize a prose section by trimming each line, dropping blank lines, and joining
continuation lines with single spaces. -/
private def normalizeProse (lines : Array String) : String :=
  let trimmed := lines.toList.map trimString |>.filter (fun line => !line.isEmpty)
  String.intercalate " " trimmed

/-- The single live summary stage line labelled `label`. -/
private def stageByLabel (summary : ParsedSummary) (label : String) :
    Except String StageLine := do
  let matching := summary.stages.filter (fun stage => stage.label == label)
  if matching.size != 1 then
    throw s!"live summary has {matching.size} stage line(s) labelled {repr label}, expected one"
  pure matching[0]!

/-- The single live summary category count labelled `label`. -/
private def categoryCountByLabel (summary : ParsedSummary) (label : String) :
    Except String Nat := do
  let matching := summary.categories.filter (fun entry => entry.label == label)
  if matching.size != 1 then
    throw s!"live summary has {matching.size} category line(s) labelled {repr label}, expected one"
  pure matching[0]!.count

/-- Require the normalized README prose section to state `phrase`. -/
private def expectProse (prose phrase description : String) : Except String Unit :=
  expect (prose.contains phrase)
    s!"README remaining-refusals section missing {description}: {repr phrase}"

/-- Compare the tracked sweep README against the executable's live summary and compile section. -/
private def checkReadmeText (readme : String) (summary : ParsedSummary)
    (live : LiveCompile) : Except String Unit := do
  let lines := (readme.splitOn "\n").toArray
  -- 1. Stage table.
  let stageRowList ←
    (← findMarkdownTable lines ["Stage", "ok", "refused"]).toList.mapM parseReadmeStageRow
  let stageRows := stageRowList.toArray
  let stageLabels := stageRowList.map (fun row => row.label)
  let _ ← expect (stageLabels == expectedStageLabels)
    s!"README stage table labels were {repr stageLabels}, expected {repr expectedStageLabels}"
  for row in stageRows do
    let liveStage ← stageByLabel summary row.label
    let _ ← expect (row.ok == liveStage.ok && row.refused == liveStage.refused)
      s!"README stage table row {row.label} has ok {row.ok} / refused {row.refused}, live summary has ok {liveStage.ok} / refused {liveStage.refused}"
  -- 2. Classification totals line.
  let readmeTotals ← parseReadmeTotals lines
  let _ ← expect (readmeTotals.casesRun == summary.totals.casesRun)
    s!"README totals cases run {readmeTotals.casesRun}, live summary has {summary.totals.casesRun}"
  let _ ← expect (readmeTotals.classified == summary.totals.classified)
    s!"README totals classified {readmeTotals.classified}, live summary has {summary.totals.classified}"
  let _ ← expect (readmeTotals.unhandled == summary.totals.unhandled)
    s!"README totals unhandled {readmeTotals.unhandled}, live summary has {summary.totals.unhandled}"
  let _ ← expect (readmeTotals.successes == summary.totals.successes)
    s!"README totals render successes {readmeTotals.successes}, live summary has {summary.totals.successes}"
  -- 3. Refusals-by-category table.
  let categoryRowList ←
    (← findMarkdownTable lines ["Category", "Count"]).toList.mapM parseReadmeCategoryRow
  let categoryRows := categoryRowList.toArray
  let liveCategoryLabels := summary.categories.toList.map (fun entry => entry.label)
  for entry in summary.categories do
    let matching := categoryRows.filter (fun row => row.label == entry.label)
    if matching.size != 1 then
      throw s!"README category table has {matching.size} row(s) for live category {repr entry.label}, expected one"
    let row := matching[0]!
    let _ ← expect (row.count == entry.count)
      s!"README category row {entry.label} count {row.count}, live summary has {entry.count}"
  for row in categoryRows do
    if !liveCategoryLabels.contains row.label then
      throw s!"README category table row {repr row.label} names no live summary category"
  -- 4. Compile-sample observed sentence.
  let compileSection ← sectionLinesBetween lines "## Compile sample"
  let observed ← findObservedSentence compileSection
  let expectedObserved :=
    s!"Observed at this corpus: the sample selects {live.selected} of the {live.successes} render successes, and all {live.ok} compile (sampled {live.sampled}, ok {live.ok}, failed {live.failed})."
  let _ ← expect (observed == expectedObserved)
    s!"README compile-sample observation was {repr observed}, live compile section implies {repr expectedObserved}"
  -- 5. Remaining unsupported features.
  let remainingLines ← sectionLinesBetween lines "## Remaining unsupported features"
  let prose := normalizeProse remainingLines
  let modelBuildRefused := (← stageByLabel summary "modelBuild").refused
  let validationRefused := (← stageByLabel summary "validation").refused
  let opParseRefused := (← stageByLabel summary "opParse").refused
  let anonymousMultiple ← categoryCountByLabel summary "anonymous/multiple operations"
  let anonymousDetails := summary.details.filter (fun detail =>
    detail.category == "anonymous/multiple operations")
  let _ ← expect (anonymousMultiple == anonymousDetails.size)
    s!"live summary category anonymous/multiple operations reports {anonymousMultiple}, but {anonymousDetails.size} details line(s) carry it"
  let otherTotal ← categoryCountByLabel summary "other"
  let modelBuildOtherDetails := summary.details.filter (fun detail =>
    detail.stage == "modelBuild" && detail.category == "other")
  let modelBuildOther := modelBuildOtherDetails.size
  let deferRefusals := (modelBuildOtherDetails.filter (fun detail =>
    detail.diagnostic.startsWith "@defer is a shape-changing directive")).size
  let emptyAbstractRefusals := (modelBuildOtherDetails.filter (fun detail =>
    detail.diagnostic.contains "is selected with an empty selection set")).size
  let _ ← expect (modelBuildOther == deferRefusals + emptyAbstractRefusals)
    s!"live modelBuild other refusals {modelBuildOther} do not split into {deferRefusals} @defer and {emptyAbstractRefusals} empty abstract-selection refusals"
  let validationOther := (summary.details.filter (fun detail =>
    detail.stage == "validation" && detail.category == "other")).size
  let noPropagationMatches := summary.details.filter (fun detail =>
    detail.caseId == "tla/noPropagation.graphql" &&
    detail.stage == "validation" &&
    detail.category == "other" &&
    detail.diagnostic.contains "experimental_disableErrorPropagation" &&
    detail.diagnostic.contains "GraphQL.Schema.DirectiveLocation.query")
  let _ ← expect (noPropagationMatches.size == 1)
    s!"live summary has {noPropagationMatches.size} validation other detail line(s) for tla/noPropagation.graphql naming experimental_disableErrorPropagation and GraphQL.Schema.DirectiveLocation.query, expected one"
  let fixturePath := s!"fixtures/codegen-corpus/{noPropagationMatches[0]!.caseId}"
  let _ ← expect (opParseRefused == 0)
    s!"expected zero operation-parse refusals for this corpus, live summary reported {opParseRefused}"
  let _ ← expectProse prose s!"{modelBuildRefused} model-build refusals" "model-build refusal count"
  let _ ← expectProse prose s!"{validationRefused} validation failure" "validation failure count"
  let _ ← expectProse prose "no operation-parse failures" "operation-parse failure statement"
  let _ ← expectProse prose s!"**Anonymous or multiple operations — {anonymousMultiple} cases.**" "anonymous/multiple operations bullet"
  let _ ← expectProse prose s!"**Other — {modelBuildOther} model-build cases.**" "model-build other bullet"
  let _ ← expectProse prose s!"{deferRefusals} are `@defer` shape-changing directive refusals" "@defer refusal split"
  let _ ← expectProse prose s!"and {emptyAbstractRefusals} are empty abstract-selection refusals" "empty abstract-selection split"
  let _ ← expectProse prose s!"The {otherTotal} `other` category total is these {modelBuildOther} model-build cases plus the {validationOther} validation case above." "other category total sentence"
  let _ ← expectProse prose fixturePath "outside-spec fixture path"
  let _ ← expectProse prose "experimental_disableErrorPropagation" "outside-spec directive token"
  let _ ← expectProse prose "outside-spec" "outside-spec wording"
  let _ ← expectProse prose "rejected during field validation at the query location" "validation rejection wording"
  let _ ← expectProse prose "because the schema does not declare it" "undeclared directive reason"
  let _ ← expectProse prose "is selected with an empty selection set" "empty abstract-selection diagnostic"
  let _ ← expectProse prose "@defer is a shape-changing directive and is not supported" "@defer diagnostic"
  pure ()

/-- C2g: the tracked sweep README's classification tables, totals line, compile-sample
observation, and remaining-refusals breakdown match the executable's live output. -/
private def checkReadme (first : RunResult) (parsed : Except String ParsedSummary) :
    IO (Except String Unit) := do
  match parsed with
  | .error message => pure (.error message)
  | .ok summary =>
    match parseLiveCompile first.stdout with
    | .error message => pure (.error message)
    | .ok live =>
      match ← readReadmeText with
      | .error message => pure (.error message)
      | .ok readme => pure (checkReadmeText readme summary live)

private def withSummary (parsed : Except String ParsedSummary)
    (body : ParsedSummary → Except String Unit) : Except String Unit :=
  match parsed with
  | .error message => .error message
  | .ok summary => body summary

/-- C2a: header, one line per stage in order, schema parse input equals cases run, each stage
input equals the previous stage's ok count, monotone non-increasing ok counts, no schema parse
refusals, and render ok equals successes. -/
private def checkStages (parsed : Except String ParsedSummary) : Except String Unit :=
  withSummary parsed fun summary => do
    let _ ← expect (summary.header == "Codegen corpus classification summary")
      s!"summary header was {repr summary.header}"
    let labels := summary.stages.toList.map (fun stage => stage.label)
    let _ ← expect (labels == expectedStageLabels)
      s!"stage lines were {repr labels}, expected {repr expectedStageLabels}"
    let schemaParse := summary.stages.filter (fun stage => stage.label == "schemaParse")
    let _ ← expect (schemaParse.size == 1)
      s!"expected one schemaParse stage line, found {schemaParse.size}"
    let _ ← expect (schemaParse[0]!.ok + schemaParse[0]!.refused == summary.totals.casesRun)
      s!"schemaParse ok {schemaParse[0]!.ok} + refused {schemaParse[0]!.refused} = {schemaParse[0]!.ok + schemaParse[0]!.refused}, expected cases run {summary.totals.casesRun}"
    let _ ← expect (schemaParse[0]!.refused == 0)
      s!"schemaParse refused was {schemaParse[0]!.refused}, expected 0"
    for i in [:summary.stages.size - 1] do
      let current := summary.stages[i]!
      let next := summary.stages[i + 1]!
      let _ ← expect (current.ok == next.ok + next.refused)
        s!"stage {current.label} ok {current.ok} does not equal {next.label} input {next.ok} + {next.refused} = {next.ok + next.refused}"
      let _ ← expect (current.ok >= next.ok)
        s!"stage ok counts are not monotonically non-increasing: {current.label} ok {current.ok} < {next.label} ok {next.ok}"
    let render := summary.stages.filter (fun stage => stage.label == "render")
    let _ ← expect (render.size == 1 && render[0]!.ok == summary.totals.successes)
      s!"render ok was {repr (render.map (fun s => s.ok))}, expected successes {summary.totals.successes}"

/-- C2b: totals report no unhandled case, every case classified, and no unhandled detail line. -/
private def checkTotalsInternal (parsed : Except String ParsedSummary) : Except String Unit :=
  withSummary parsed fun summary => do
    let _ ← expect (summary.totals.unhandled == 0)
      s!"totals reported unhandled {summary.totals.unhandled}, expected 0"
    let _ ← expect (summary.totals.classified == summary.totals.casesRun)
      s!"totals classified {summary.totals.classified} of {summary.totals.casesRun} cases run"
    let unhandledDetails := summary.details.filter (fun detail => detail.stage == "unhandled")
    let _ ← expect (unhandledDetails.isEmpty)
      s!"details contain {unhandledDetails.size} line(s) with stage=unhandled"

/-- Read the manifest's corpus counts. -/
private def readManifestCounts : IO (Except String Nat) := do
  try
    let text ← IO.FS.readFile (filePath manifestPath)
    match Json.parse text with
    | .error message => pure (.error s!"{manifestPath} is not valid JSON: {message}")
    | .ok manifest =>
      match manifest.getObjVal? "counts" with
      | .error _ => pure (.error s!"{manifestPath} has no counts object")
      | .ok counts =>
        match counts.getObjVal? "conformanceQueries", counts.getObjVal? "tlaFixtures" with
        | .ok queriesJson, .ok tlaJson =>
          match queriesJson.getNat?, tlaJson.getNat? with
          | .ok queries, .ok tla =>
            pure (.ok (queries + tla))
          | _, _ => pure (.error s!"{manifestPath} counts.conformanceQueries or counts.tlaFixtures is not a natural number")
        | _, _ => pure (.error s!"{manifestPath} counts lacks conformanceQueries or tlaFixtures")
  catch error =>
    pure (.error s!"could not read {manifestPath}: {error.toString}")

/-- C2c: cases run equals the manifest's conformance query count plus TLA fixture count, and
successes equals the pinned render-success count. -/
private def checkCasesAgainstManifest (parsed : Except String ParsedSummary) :
    IO (Except String Unit) := do
  match parsed with
  | .error message => pure (.error message)
  | .ok summary =>
    match ← readManifestCounts with
    | .error message => pure (.error message)
    | .ok expectedCases =>
      pure do
        let _ ← expect (summary.totals.casesRun == expectedCases)
          s!"cases run was {summary.totals.casesRun}, expected {expectedCases} from manifest counts.conformanceQueries + counts.tlaFixtures"
        expect (summary.totals.successes == expectedSuccesses)
          s!"successes was {summary.totals.successes}, expected {expectedSuccesses}"

/-- C2d: every details line binds a case id, an allowed stage, a reported category label, and a
non-empty diagnostic; category counts sum to cases run minus successes. -/
private def checkDetails (parsed : Except String ParsedSummary) : Except String Unit :=
  withSummary parsed fun summary => do
    let categoryLabels := summary.categories.toList.map (fun entry => entry.label)
    for detail in summary.details do
      let _ ← expect (!(trimString detail.caseId).isEmpty)
        "details line has an empty case id"
      let _ ← expect (detailStageLabels.contains detail.stage)
        s!"details line for {detail.caseId} has stage {repr detail.stage}, expected one of {repr detailStageLabels}"
      let _ ← expect (categoryLabels.contains detail.category)
        s!"details line for {detail.caseId} has category {repr detail.category}, not among reported categories {repr categoryLabels}"
      let _ ← expect (!(trimString detail.diagnostic).isEmpty)
        s!"details line for {detail.caseId} has an empty diagnostic"
    let categorySum := summary.categories.foldl (init := 0) fun total entry => total + entry.count
    let _ ← expect (summary.totals.successes <= summary.totals.casesRun)
      s!"successes {summary.totals.successes} exceed cases run {summary.totals.casesRun}"
    let expectedRefused := summary.totals.casesRun - summary.totals.successes
    let _ ← expect (categorySum == expectedRefused)
      s!"category counts sum to {categorySum}, expected cases run minus successes {expectedRefused}"
    let _ ← expect (summary.details.size == expectedRefused)
      s!"details lines count {summary.details.size}, expected cases run minus successes {expectedRefused}"
    for entry in summary.categories do
      let detailCount :=
        (summary.details.filter (fun detail => detail.category == entry.label)).size
      let _ ← expect (detailCount == entry.count)
        s!"category {entry.label} reported count {entry.count}, but {detailCount} details line(s) carry it"

/-- C2e: the unsupported-features section lists exactly the nonzero categories in order. -/
private def checkUnsupported (parsed : Except String ParsedSummary) : Except String Unit :=
  withSummary parsed fun summary => do
    let expected := summary.categories.filter (fun entry => entry.count > 0)
    let actual := summary.unsupported
    let expectedPairs := expected.toList.map (fun entry => (entry.label, entry.count))
    let actualPairs := actual.toList.map (fun entry => (entry.label, entry.count))
    expect (actualPairs == expectedPairs)
      s!"unsupported features listed {repr actualPairs}, expected the nonzero categories {repr expectedPairs}"

/-- C2f: both subprocess runs exit 0 and print byte-identical stdout. -/
private def checkTwoRuns (first second : RunResult) : Except String Unit := do
  let _ ← expect (first.exitCode == 0)
    s!"first run exited {first.exitCode}: {first.stderr}"
  let _ ← expect (second.exitCode == 0)
    s!"second run exited {second.exitCode}: {second.stderr}"
  expect (first.stdout == second.stdout)
    "the two runs printed different stdout"

def main : IO Unit := do
  let first ← runCheck
  let second ← runCheck
  let parsed := parseSummary first.stdout
  let checks : List (String × IO (Except String Unit)) := [
    ("C2a summary header, per-stage lines and totals, schemaParse refusal, monotone ok counts, render successes",
      pure (checkStages parsed)),
    ("C2b totals report zero unhandled and every case classified, with no unhandled detail line",
      pure (checkTotalsInternal parsed)),
    ("C2c cases run matches manifest conformanceQueries + tlaFixtures and successes equals the pinned count",
      checkCasesAgainstManifest parsed),
    ("C2d details bind case id, allowed stage, reported category, and non-empty diagnostic, with category counts summing to cases run minus successes",
      pure (checkDetails parsed)),
    ("C2e unsupported-features section equals the nonzero categories",
      pure (checkUnsupported parsed)),
    ("C2f two subprocess runs both exit 0 with byte-identical stdout",
      pure (checkTwoRuns first second)),
    ("C2g README classification tables, compile sample, and remaining-refusals match live sweep output",
      checkReadme first parsed)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all codegen-corpus classification checks passed"
  else
    IO.println s!"{failures} codegen-corpus classification check(s) failed"
    IO.Process.exit 1
