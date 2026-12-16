import CodegenCorpus.Check

/-!
# Codegen corpus check executable

Runs the full corpus sweep twice in one process and compares the rendered summaries. The check
exits 0 only when both sweeps agree, at least one case ran, every case is classified, and no case
is `unhandled`. Otherwise it reports the failure on stderr and exits nonzero. The summary is
printed to stdout with the same bytes on every run.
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
      if first.summary != second.summary then
        IO.eprintln
          "error: corpus sweep is not deterministic: two in-process sweeps produced different summaries"
        return 1
      IO.println first.summary
      if first.casesRun == 0 then
        IO.eprintln "error: corpus contains no cases"
        return 1
      if first.unhandled != 0 then
        IO.eprintln s!"error: {first.unhandled} case(s) escaped classification"
        return 1
      if first.classified != first.casesRun then
        IO.eprintln s!"error: classified {first.classified} of {first.casesRun} cases"
        return 1
      return 0
