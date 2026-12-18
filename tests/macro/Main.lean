import MacroCheck.Harness
import MacroCheck.C1
import MacroCheck.C2
import MacroCheck.C3
import MacroCheck.C4
import MacroCheck.C5
import MacroCheck.C6
import MacroCheck.C7
import MacroCheck.C9
import MacroCheck.C10

/-!
# The gql-macro check executable

`tests/macro/` checks the elaboration-time GraphQL quotation macro (`GqlMacro`) at check level:
it drives temporary consumer and compile-failure probes over the tracked fixture schema,
vocabulary modules, and codegen fixtures, exercising the `gql%` term and command quotations
(including the inferred command syntax), `gqlSchema` registration, schema caching and timing,
generated diagnostics, and linter isolation.

The executable gathers the case arrays exported by the nine scenario modules and calls
`reportCases`, which prints one result line per case and exits nonzero when any case failed. Each
scenario module defines `namespace MacroCheck.C<n>` and exports `def cases : IO (Array CaseResult)`:

- `MacroCheck.C1` - term quotation elaborates to the parsed document with canonical printed text
  (GM1).
- `MacroCheck.C2` - registered command quotation elaborates usable generated declarations at
  file root and inside an enclosing namespace, with scope restoration and no leak (GM2a, GM2b).
- `MacroCheck.C3` - compile-failure probes for an unknown field, wrong argument type, bad enum
  value, parse error, schema errors at the schema identifier, and command validation failure
  (GM3a-GM3f).
- `MacroCheck.C4` - duplicate expansion diagnostics remapped to the invoking command, with an
  indented variant and a single-expansion control (GM4).
- `MacroCheck.C5` - fixture and GitHub codec schema cache-hit sequences, phase timing records,
  clearing recorded reports with `GqlMacro.clearExpansionTimings`, and the macro closure's
  no-SDL-parse source census (GM5.1-GM5.6).
- `MacroCheck.C6` - GitHub-scale `RepositoryIssues` command expansion at root and in a nested
  namespace, with generated declaration use and recorded costs (GM6).
- `MacroCheck.C7` - no generated-code linter warning leakage under `linter.missingDocs`, with
  generated-declaration and user-declaration warning controls (GM7).
- `MacroCheck.C9` - refusal probes for duplicate and missing `gqlSchema` registration, invalid
  vocabulary module names, malformed scalar-mapping JSON shape and members, scalar-mapping
  `import` member and module-name errors, non-raw document literals in both quotation forms,
  `Codegen.buildOperation` failure, and a missing vocabulary import during generated-command
  elaboration, all reported at documented Lean source positions (GM8a-GM8h).
- `MacroCheck.C10` - inferred command quotation matching the explicit form at file root and in a
  nested namespace with scope restoration and no leak; refusals for zero-operation,
  multi-operation, and sole-anonymous documents at the invoking command with explicit-form
  controls; and preserved schema cache and timing records, mapped GraphQL validation diagnostics,
  generated-command duplicate remapping, and generated-declaration linter isolation
  (GM9a-GM11d).

`MacroCheck.Harness` compiles the tracked schema and vocabulary fixtures into a temporary
directory, generates and compiles the GitHub codec module with the `meta` package's
`schema-module-gen`, and spawns child `lean` processes with a 120-second bound and a `LEAN_PATH`
carrying the built root, `codegen`, `meta`, and `http` libraries plus the scratch module
directories.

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
  let c9 ← MacroCheck.C9.cases
  let c10 ← MacroCheck.C10.cases
  reportCases (c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c9 ++ c10)
