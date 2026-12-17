import CodegenCorpus.Check
import CodegenCorpus.Compile

/-!
# Codegen corpus check executable

Runs the full corpus sweep twice in one process and compares the rendered classification
summaries. Both sweeps must agree. After the two sweeps, the deterministic sample of
render-success modules is compiled once with the repository toolchain; its results are appended
to the classification summary as a separate compile section, so the sweep comparison covers the
classification text only and the printed output stays deterministic.

The check exits 0 only when both sweeps agree, at least one case ran, every case is classified,
no case is `unhandled`, and every sampled render-success module compiles. Otherwise it reports
the failure on stderr and exits nonzero. The summary is printed to stdout with the same bytes on
every run.
-/

open CodegenCorpus

def main : IO UInt32 := do
  match ← runSweep with
  | .error message =>
    IO.eprintln s!"error: {message}"
    return 1
  | .ok first =>
    match ← runSweep with
    | .error message =>
      IO.eprintln s!"error: {message}"
      return 1
    | .ok second =>
      if first.report.summary != second.report.summary then
        IO.eprintln
          "error: corpus sweep is not deterministic: two in-process sweeps produced different summaries"
        return 1
      match ← runCompileSample first.results with
      | .error message =>
        IO.eprintln s!"error: {message}"
        return 1
      | .ok compiled =>
        IO.println s!"{first.report.summary}\n\n{compiled.reportText}"
        if first.report.casesRun == 0 then
          IO.eprintln "error: corpus contains no cases"
          return 1
        if first.report.unhandled != 0 then
          IO.eprintln s!"error: {first.report.unhandled} case(s) escaped classification"
          return 1
        if first.report.classified != first.report.casesRun then
          IO.eprintln s!"error: classified {first.report.classified} of {first.report.casesRun} cases"
          return 1
        if compiled.failed != 0 then
          IO.eprintln
            s!"error: {compiled.failed} of {compiled.sampled} sampled render-success module(s) failed to compile"
          return 1
        return 0
