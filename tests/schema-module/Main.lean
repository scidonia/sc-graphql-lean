import SchemaModuleCheck.Harness
import SchemaModuleCheck.C1
import SchemaModuleCheck.C2
import SchemaModuleCheck.C3
import SchemaModuleCheck.C4

/-!
# The schema-module check executable

Gathers the case arrays exported by the contract scenario modules (`SchemaModuleCheck.C1` and,
as later slices land, `C2`–`C4`), prints one result line per case, and exits nonzero when any
case failed. Each scenario module `SchemaModuleCheck.C<n>` defines `namespace SchemaModuleCheck.C<n>`
and exports `def cases : IO (Array CaseResult)`.

Run from the repository root after building the root `graphql` library, the `meta` package, and
this check package:

```
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d meta build
nix develop "path:$PWD" -c lake -d tests/schema-module build
nix develop "path:$PWD" -c ./tests/schema-module/.lake/build/bin/schema-module-check
```
-/

open SchemaModuleCheck

def main : IO UInt32 := do
  let c1 ← SchemaModuleCheck.C1.cases
  let c2 ← SchemaModuleCheck.C2.cases
  let c3 ← SchemaModuleCheck.C3.cases
  let c4 ← SchemaModuleCheck.C4.cases
  reportCases (c1 ++ c2 ++ c3 ++ c4)
