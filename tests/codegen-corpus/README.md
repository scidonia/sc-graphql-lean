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
| opParse | 278 | 0 |
| validation | 277 | 1 |
| modelBuild | 128 | 149 |
| render | 128 | 0 |

Totals: 278 cases run, 278 classified, 0 unhandled, 128 render successes.

Refusals by category:

| Category | Count |
| --- | --- |
| anonymous/multiple operations | 133 |
| other | 17 |
| inline fragments | 0 |
| mutations | 0 |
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

Observed at this corpus: the sample selects 8 of the 128 render successes, and all 8 compile (sampled 8, ok 8, failed 0).

## Remaining unsupported features

These counts are follow-up scope. The 149 model-build refusals are codegen-generator boundary
refusals and the 1 validation failure is a GraphQL-core gap; there are no operation-parse
failures.

GraphQL-core gap:

- **Validation — 1 case.** The outside-spec `experimental_disableErrorPropagation` operation
  directive in `fixtures/codegen-corpus/tla/noPropagation.graphql` is rejected during field
  validation at the query location because the schema does not declare it.

Generator-boundary refusals (149 model-build cases):

- **Anonymous or multiple operations — 133 cases.**
- **Other — 16 model-build cases.** 11 are `@defer` shape-changing directive refusals
  (`@defer is a shape-changing directive and is not supported`), and 5 are empty
  abstract-selection refusals (`<Type> is selected with an empty selection set`). The 17 `other`
  category total is these 16 model-build cases plus the 1 validation case above.

## Building and running

The eighth exception in the repository `AGENTS.md` gives the build and run recipe: the corpus
package builds as its own Lake package, the check executable runs from the repository root, and
the three standalone contracts (`ProvenanceContract.lean`, `CorpusContract.lean`,
`CompileContract.lean`) run with `lake env lean --run`. The sweep's sample compilation needs the
built root `graphql` and `codegen` libraries, as noted there.
