import MacroCheck.Harness
import MacroCheck.C1
import MacroCheck.C2
import MacroCheck.C3
import MacroCheck.C4
import MacroCheck.C5
import MacroCheck.C6
import MacroCheck.C7

/-!
# The gql-macro check executable

Gathers the case arrays exported by the scenario modules `MacroCheck.C1`, `MacroCheck.C2`,
`MacroCheck.C3`, `MacroCheck.C4`, `MacroCheck.C5`, `MacroCheck.C6`, and `MacroCheck.C7`, prints one
result line per case, and exits nonzero when any case failed. Each scenario module defines
`namespace MacroCheck.C<n>` and exports `def cases : IO (Array CaseResult)`.

Run from the repository root after building the root `graphql` library, the `codegen` package,
the `meta` package, and this check package:

```
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d codegen build
nix develop "path:$PWD" -c lake -d meta build
nix develop "path:$PWD" -c lake -d tests/macro build
nix develop "path:$PWD" -c ./tests/macro/.lake/build/bin/macro-check
```
-/

open MacroCheck

def main : IO UInt32 := do
  let c1 ← MacroCheck.C1.cases
  let c2 ← MacroCheck.C2.cases
  let c3 ← MacroCheck.C3.cases
  let c4 ← MacroCheck.C4.cases
  let c5 ← MacroCheck.C5.cases
  let c6 ← MacroCheck.C6.cases
  let c7 ← MacroCheck.C7.cases
  reportCases (c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)
