# Vendored GraphQL codegen corpus

This directory contains a byte-identical vendored subset of two upstream MIT-licensed
repositories, used as input to the codegen corpus checks.

## Upstream sources

| Corpus | Repository | Commit | License |
| --- | --- | --- | --- |
| Conformance | https://github.com/jbellenger/graphql-conformance | `24312f011178669d27e41dc2aa2b645c9febb45c` | MIT (`LICENSE-conformance`) |
| TLA | https://github.com/JoviDeCroock/graphql-tla | `71cca4b6e91c8a1d28fe78119f54fe10cdc6cbb2` | MIT (`LICENSE-tla`) |

Retrieved: 2026-12-16.

Both upstream repositories are MIT-licensed. Their license texts are copied verbatim
from `LICENSE` at the pinned commits into `LICENSE-conformance` and `LICENSE-tla`
alongside this file.

## Selection rule

- **conformance**: every `corpus/<id>/schema.graphqls` (all 251) as
  `fixtures/codegen-corpus/conformance/<id>/schema.graphqls`; plus, per schema, ONLY the
  lexicographically-smallest `<qid>` directory under `corpus/<id>/` — copy its
  `query.graphql` as `fixtures/codegen-corpus/conformance/<id>/<qid>/query.graphql` and
  its `variables.json` (if present) as
  `fixtures/codegen-corpus/conformance/<id>/<qid>/variables.json`.
- **tla**: every `fixtures/*.graphql` (all 27) as
  `fixtures/codegen-corpus/tla/<name>.graphql`.

graphql-conformance stores variables per variant at `<qid>/<hash>/variables.json`; the
tracked subset flattens the lexicographically smallest variant of the selected query to
`<qid>/variables.json` (250 of 251 selected queries have variables; 1 has none).

`manifest.json` records the upstream URLs, both commit ids, the retrieval date, the
selection rule, the counts below, and every conformance selection as `{id, qid,
variablesVariant}` (with `variablesVariant: null` for the one selected query that has no
variables files).

## Tracked counts

| Category | Count |
| --- | --- |
| Conformance schemas (`conformance/<id>/schema.graphqls`) | 251 |
| Conformance selected queries (`conformance/<id>/<qid>/query.graphql`) | 251 |
| Conformance variables files (`conformance/<id>/<qid>/variables.json`) | 250 |
| TLA fixtures (`tla/<name>.graphql`) | 27 |
| Vendor README, manifest, and license texts | 4 |
| **Total files** | **783** |

The one selected query without variables is `conformance/0/0/query.graphql` (schema
`0`, query `0`), which has no `variables.json` upstream and none is vendored for it.

All vendored corpus files are byte-identical copies of their upstream sources at the
pinned commits.
