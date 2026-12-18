# GitHub GraphQL schema snapshot

Published schema snapshot tracked for the GitHub codegen fixtures in this directory.

## Provenance

- Source URL: <https://docs.github.com/public/fpt/schema.docs.graphql>
- Retrieval date: 2026-12-16
- Size: 1,599,982 bytes, 76,707 lines
- SHA-256:
  `2ac035457a29da13138c5172e38f66d8ab23b24170de7d8584dc7cb9af88d831`

The SHA-256, byte count, and line count above were taken from the tracked
`github-schema.graphql` in this directory (`sha256sum`, `wc -c -l`) and match the
fetched snapshot byte-for-byte.

## Schema shape

As observed by parsing the snapshot with `GraphQL.Schema.SDL.parse`:

- Roots: `Query` and `Mutation`; there is no `Subscription` root.
- 13 custom scalar types are declared: `Base64String`, `BigInt`, `CustomPropertyValue`,
  `Date`, `DateTime`, `GitObjectID`, `GitRefname`, `GitSSHRemote`, `GitTimestamp`,
  `HTML`, `PreciseDateTime`, `URI`, `X509Certificate`.
- The custom scalars the tracked operations use are `DateTime` and `URI`. These are the
  only two mapped in `github-scalars.json` (both to `String`, decoder `asString`, encoder
  `fun gqlValue => .ok (Json.str gqlValue)` — the same mapping the tracked
  `scalar-mapping.json` uses for `DateTime`). The other 11 custom scalars are declared in
  the schema but used by no tracked operation, so they stay unmapped. The
  reachability-limited vocabulary for the two tracked operations emits only the mapped
  scalars those operations reach; a future operation that reaches one of these scalars
  requires extending the mapping spec. Schema-wide generation over this snapshot is
  refused on the first unmapped scalar reached through a schema input object
  (`error: custom scalar type GitObjectID is not mapped; supply a mapping for it`).

The operations this snapshot serves are the `RepositoryIssues` query and the `CreateIssue`
mutation, tracked in this directory as `github_repository_issues.graphql` and
`github_create_issue.graphql`. The shared schema vocabulary `GeneratedGitHubSchema.lean` is
generated once for the schema limited to the types reachable from these two operations and
holds the public presence, array, and Float helpers, the mapped `DateTime` and `URI` scalar
aliases and codecs, the four reachable enums, and the four reachable input objects with their
shared encoders. `GeneratedRepositoryIssues.lean` and `GeneratedCreateIssue.lean` import and
open `GeneratedGitHubSchema` and declare only operation-specific response shapes, variables,
builders, bindings, request helpers, decoders, and documents.

## Codegen commands and wall-clock times

Measured on 2026-12-18 against the full tracked schema with the Lean 4.35.0 toolchain
(`nix develop "path:$PWD" -c`). Run from the repository root:

```
$ codegen/.lake/build/bin/codegen vocabulary \
    fixtures/codegen/github-schema.graphql \
    fixtures/codegen/GeneratedGitHubSchema.lean GeneratedGitHubSchema \
    --mapping fixtures/codegen/github-scalars.json \
    --operation fixtures/codegen/github_repository_issues.graphql:RepositoryIssues \
    --operation fixtures/codegen/github_create_issue.graphql:CreateIssue

$ codegen/.lake/build/bin/codegen operation \
    fixtures/codegen/github-schema.graphql \
    fixtures/codegen/github_repository_issues.graphql RepositoryIssues \
    fixtures/codegen/GeneratedRepositoryIssues.lean GeneratedGitHubSchema \
    fixtures/codegen/github-scalars.json

$ codegen/.lake/build/bin/codegen operation \
    fixtures/codegen/github-schema.graphql \
    fixtures/codegen/github_create_issue.graphql CreateIssue \
    fixtures/codegen/GeneratedCreateIssue.lean GeneratedGitHubSchema \
    fixtures/codegen/github-scalars.json
```

In a single local measurement, the reachability-limited vocabulary generation for
`GeneratedGitHubSchema` took about 11.5 s including parsing the full schema and produced
17,562 bytes in 353 lines; compiling that module with `lean` took about 0.78 s. These are a
single local measurement, not a threshold; `tests/codegen/CheckSharedVocabulary.lean` records
its own vocabulary cost line (source bytes, enum/input/scalar counts, generation
milliseconds, and compile milliseconds) on each run.

Compiling the generated modules requires the root library built and the `http` dependency
build lib on `LEAN_PATH` (`GraphQL.Protocol.Operation` and `GraphQL.Protocol.Http` reference
the `http` dependency package). Compile the shared vocabulary module first, then the operation
modules with the vocabulary olean directory, the root build, and the `http` dependency build
lib on `LEAN_PATH`:

```sh
mkdir -p <dir>
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedGitHubSchema.olean \
  fixtures/codegen/GeneratedGitHubSchema.lean
LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedRepositoryIssues.olean \
  fixtures/codegen/GeneratedRepositoryIssues.lean
LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedCreateIssue.olean \
  fixtures/codegen/GeneratedCreateIssue.lean
```

## Well-formedness diagnostics

`Schema.errors` on this snapshot reports 8 diagnostics, all
`interfaceIncompatibility` with reason `missingDeprecation`:

1. `Project` / `Node` — field `id`
2. `ProjectCard` / `Node` — field `id`
3. `ProjectColumn` / `Node` — field `id`
4. `PullRequest` / `Reactable` — field `databaseId`
5. `PullRequestReview` / `Reactable` — field `databaseId`
6. `PullRequestReviewComment` / `Reactable` — field `databaseId`
7. `Team` / `Subscribable` — field `viewerCanSubscribe`
8. `Team` / `Subscribable` — field `viewerSubscription`

`Schema.wellFormed` returns `false` on this snapshot because of these 8 diagnostics. This
is **not a codegen gate**: neither `GraphQL.Validation` nor the codegen executable calls
`Schema.wellFormed`, and `Schema.wellFormed` itself is unchanged — an object type field that
is deprecated while the same-named interface field is not deprecated is recorded as a
`missingDeprecation` diagnostic; interface-only deprecation is permitted. Codegen proceeds on
the schema regardless.
