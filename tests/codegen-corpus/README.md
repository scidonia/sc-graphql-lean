# Codegen corpus sweep

The `codegen-corpus-check` executable sweeps the tracked corpus under
`fixtures/codegen-corpus/` — 251 conformance queries and 27 graphql-tla fixture queries, 278
cases in total, retrieved 2026-12-16 — through the codegen generator and reports a
classification summary plus a representative compile sample. See
`fixtures/codegen-corpus/README.md` for the corpus provenance and tracked counts.

## Classification summary

Every tracked case is classified at each stage in order; a refusal records a stage, a
category, and a non-empty diagnostic.

| Stage | ok | refused |
| --- | --- | --- |
| schemaParse | 278 | 0 |
| opParse | 274 | 4 |
| validation | 267 | 7 |
| modelBuild | 75 | 192 |
| render | 75 | 0 |

Totals: 278 cases run, 278 classified, 0 unhandled, 75 render successes.

Refusals by category:

| Category | Count |
| --- | --- |
| anonymous/multiple operations | 121 |
| other | 73 |
| inline fragments | 7 |
| mutations | 2 |
| enums | 0 |
| custom scalars | 0 |
| interfaces/unions | 0 |
| input objects | 0 |
| list/nested variables | 0 |

## Compile sample

The compile stage samples the render-success cases deterministically, in sorted case-id order.
When there are at most 8 successes, every success is sampled. When there are more, exactly 8 are
sampled at indices `i * (count - 1) / 7` for `i = 0, ..., 7`, which spreads the sample across the
sorted list and always includes the first and last successes. Each sampled module is compiled
with the repository toolchain.

Observed at this corpus: the sample selects 8 of the 75 render successes, and all 8 compile
(`sampled 8, ok 8, failed 0`).

## Remaining unsupported features

These counts are follow-up scope. The 4 operation-parse failures and the 7 validation failures
are GraphQL-core gaps; the model-build refusals are codegen-generator boundary refusals.

GraphQL-core gaps:

- **Operation parsing — 4 cases.** The graphql-tla fragment-arguments syntax
  (`...Frag(arg: 1)`) is rejected during operation parsing.
- **Validation — 7 cases.** Built-in `@skip` and `@include` are not implicitly accepted when the
  schema does not declare them (5 cases on field locations and 1 case on an inline fragment
  location), plus one operation-level custom directive location case
  (`experimental_disableErrorPropagation` at query location).

Generator-boundary refusals:

- **Subscriptions — 2 cases** (reported under the `mutations` category).
- **Anonymous or multiple operations — 121 cases.**
- **Directives on fragments and literal directives — inside the `other` (63 model-build cases)
  and `inline fragments` (6 model-build cases) refusals:** a directive on an inline fragment or
  on a fragment spread, a directive on a fragment definition (8 cases), an operation-level
  directive (12 cases), a literal non-variable-controlled `@include`/`@skip`, unsupported or
  custom directives, and multiple directives on one response key.

## Building and running

The eighth exception in the repository `AGENTS.md` gives the build and run recipe: the corpus
package builds as its own Lake package, the check executable runs from the repository root, and
the three standalone contracts (`ProvenanceContract.lean`, `CorpusContract.lean`,
`CompileContract.lean`) run with `lake env lean --run`. The sweep's sample compilation needs the
built root `graphql` and `codegen` libraries, as noted there.
