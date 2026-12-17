import CodegenCorpus.Corpus
import CodegenCorpus.Classify

/-!
# `CodegenCorpus.Check`

The full sweep: scan the corpus, run every case in-process, and render a deterministic summary
with per-stage counts, per-category refusal counts, the remaining unsupported features (the
nonzero refusal categories), and one details line per non-success case naming its diagnostic.
`runSweep` is pure with respect to the corpus inputs; the executable calls it twice to reject
non-deterministic output.
-/

namespace CodegenCorpus

structure SweepReport where
  summary : String
  casesRun : Nat
  classified : Nat
  unhandled : Nat
  successes : Nat
deriving Repr

/-- One complete sweep: the rendered summary plus the case results the compile stage samples. -/
structure SweepRun where
  report : SweepReport
  results : Array CaseResult
deriving Repr

private def sanitizeDiagnostic (text : String) : String :=
  ((text.replace "\r" "\\r").replace "\n" "\\n")

private def stageOkCount (results : Array CaseResult) (stage : Stage) : Nat :=
  results.foldl (init := 0) fun count result =>
    match result.outcome with
    | .success => count + 1
    | .refused failed _ _ => if Stage.rank failed > Stage.rank stage then count + 1 else count
    | .unhandled _ => count

private def stageRefusedCount (results : Array CaseResult) (stage : Stage) : Nat :=
  results.foldl (init := 0) fun count result =>
    match result.outcome with
    | .refused failed _ _ => if failed == stage then count + 1 else count
    | _ => count

private def categoryCount (results : Array CaseResult) (category : Category) : Nat :=
  results.foldl (init := 0) fun count result =>
    match result.outcome with
    | .refused _ actual _ => if actual == category then count + 1 else count
    | _ => count

private def successCount (results : Array CaseResult) : Nat :=
  results.foldl (init := 0) fun count result =>
    match result.outcome with
    | .success => count + 1
    | _ => count

private def unhandledCount (results : Array CaseResult) : Nat :=
  results.foldl (init := 0) fun count result =>
    match result.outcome with
    | .unhandled _ => count + 1
    | _ => count

private def refusedCount (results : Array CaseResult) : Nat :=
  results.foldl (init := 0) fun count result =>
    match result.outcome with
    | .refused _ _ _ => count + 1
    | _ => count

private def detailsLines (results : Array CaseResult) : Array String := Id.run do
  let mut lines : Array String := #[]
  for result in results do
    match result.outcome with
    | .success => pure ()
    | .refused stage category diagnostic =>
      lines := lines.push
        s!"  {result.caseId} | stage={stage.label} | category={category.label} | diagnostic={sanitizeDiagnostic diagnostic}"
    | .unhandled diagnostic =>
      lines := lines.push
        s!"  {result.caseId} | stage=unhandled | category=unhandled | diagnostic={sanitizeDiagnostic diagnostic}"
  return lines

/-- Render the deterministic summary and its totals from the ordered case results. -/
def renderSummary (results : Array CaseResult) : SweepReport := Id.run do
  let casesRun := results.size
  let successes := successCount results
  let refused := refusedCount results
  let classified := successes + refused
  let unhandled := unhandledCount results
  let mut lines : Array String := #[]
  lines := lines.push "Codegen corpus classification summary"
  lines := lines.push ""
  lines := lines.push "Stages:"
  for stage in Stage.all do
    lines := lines.push
      s!"  {stage.label}: ok {stageOkCount results stage} / refused {stageRefusedCount results stage}"
  lines := lines.push ""
  lines := lines.push "Refusals by category:"
  for category in Category.all do
    lines := lines.push s!"  {category.label}: {categoryCount results category}"
  lines := lines.push ""
  lines := lines.push "Remaining unsupported features:"
  let nonzero := (Category.all.filter (fun category => categoryCount results category > 0))
  if nonzero.isEmpty then
    lines := lines.push "  (none)"
  else
    for category in nonzero do
      lines := lines.push s!"  {category.label}: {categoryCount results category}"
  lines := lines.push ""
  lines := lines.push "Details (non-success cases):"
  let details := detailsLines results
  if details.isEmpty then
    lines := lines.push "  (none)"
  else
    for line in details do
      lines := lines.push line
  lines := lines.push ""
  lines := lines.push
    s!"Totals: cases run {casesRun}, classified {classified}, unhandled {unhandled}, successes {successes}"
  return {
    summary := String.intercalate "\n" lines.toList
    casesRun := casesRun
    classified := classified
    unhandled := unhandled
    successes := successes
  }

/-- Run the complete corpus sweep once: scan the corpus, run every case in-process, render the
summary, and keep the case results for the compile stage. A corpus or manifest problem is
returned as an error. -/
def runSweep : IO (Except String SweepRun) := do
  try
    let cases ← scanCorpus
    let results ← cases.mapM runCase
    pure (.ok { report := renderSummary results, results := results })
  catch error =>
    pure (.error s!"corpus sweep failed: {error}")

end CodegenCorpus
