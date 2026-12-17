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
  the schema but used by no tracked operation, so they stay unmapped: they reach the
  generated Lean only if a future operation selects a field of that scalar, at which
  point the mapping spec must be extended.

The operations this snapshot serves are the `RepositoryIssues` query and the `CreateIssue`
mutation, tracked in this directory as `github_repository_issues.graphql` and
`github_create_issue.graphql`; the generated modules
`GeneratedRepositoryIssues.lean` and `GeneratedCreateIssue.lean` come from running the
codegen commands below against these fixtures.

## Codegen commands and wall-clock times

Measured on 2026-12-16 against the full tracked schema with the Lean 4.35.0 toolchain
(`nix develop "path:$PWD" -c`), timing only the codegen process:

```
$ time codegen/.lake/build/bin/codegen \
    fixtures/codegen/github-schema.graphql \
    <repository-issues-operation> RepositoryIssues \
    <output>.lean fixtures/codegen/github-scalars.json
real	0m13.376s
user	0m13.218s
sys	0m0.051s

$ time codegen/.lake/build/bin/codegen \
    fixtures/codegen/github-schema.graphql \
    <create-issue-operation> CreateIssue \
    <output>.lean fixtures/codegen/github-scalars.json
real	0m13.541s
user	0m13.381s
sys	0m0.036s
```

The `<repository-issues-operation>` and `<create-issue-operation>` inputs are the
`RepositoryIssues` and `CreateIssue` operation documents in
`github_repository_issues.graphql` and `github_create_issue.graphql`; the measured runs
used run-state copies of those two documents, and re-running the commands with the tracked
operation fixtures is the supported re-measurement path.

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
`Schema.wellFormed`, and `Schema.wellFormed` itself is unchanged — an object type
implementing an interface whose deprecation the object does not reproduce is recorded as a
diagnostic, and codegen proceeds on the schema regardless.
