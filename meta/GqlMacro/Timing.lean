import Lean

/-!
# `GqlMacro.Timing`

Process-global expansion timing reports for the elaboration-time quotation macro. One report is
recorded for each successful expansion; the recorded times are costs, not assertions.
-/

namespace GqlMacro

open Lean

/-- One successful expansion's recorded cost breakdown. `schemaCacheHit` is true when the
schema was served from the per-constant decode cache; `form` names the quotation form. -/
structure ExpansionTiming where
  /-- The quotation form that produced the expansion. -/
  form : String
  /-- The resolved schema constant name. -/
  schemaConstant : String
  /-- Whether the schema came from the per-constant decode cache. -/
  schemaCacheHit : Bool
  /-- Milliseconds spent accessing the schema: cache lookup plus payload read and decode on a miss. -/
  schemaAccessMs : Nat
  /-- Milliseconds spent parsing and validating the GraphQL document. -/
  validationMs : Nat
  /-- Milliseconds spent generating Lean source (zero for a term quotation). -/
  generationMs : Nat
  /-- Milliseconds spent elaborating the expansion: AST construction or command elaboration. -/
  elaborationMs : Nat
  /-- Total wall milliseconds for the expansion. -/
  totalMs : Nat
deriving Repr, BEq, DecidableEq

private meta initialize expansionTimingsRef : IO.Ref (List ExpansionTiming) ← IO.mkRef []

/-- Record one successful expansion's timing report. -/
def recordExpansionTiming (timing : ExpansionTiming) : IO Unit := do
  expansionTimingsRef.modify fun timings => timing :: timings

/-- The timing reports of every successful expansion in this process, in expansion order. -/
def expansionTimings : IO (List ExpansionTiming) := do
  pure (← expansionTimingsRef.get).reverse

/-- Clear the recorded expansion timing reports. -/
def clearExpansionTimings : IO Unit := do
  expansionTimingsRef.set []

end GqlMacro
