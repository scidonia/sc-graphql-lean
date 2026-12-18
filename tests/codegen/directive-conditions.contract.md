# Conditional directive code generation checks

Boundary: the built `codegen/.lake/build/bin/codegen` executable invoked through
`IO.Process.output` from the repository root over the tracked schema
`fixtures/codegen/schema.graphql` and a scratch operation document written into a temporary
directory, writing a generated module to a fresh temporary output path; a companion
`GeneratedVocabulary` vocabulary module generated from the tracked schema with
`fixtures/codegen/scalar-mapping.json` and compiled before the operation module; the emitted
module's `gqlDocument` constant parsed with `GraphQL.Language.parseLocated`; and the generated
module compiled with `lean -o` and exercised by an embedded assertion program importing and
opening `GeneratedVocabulary` and run through `lean --run`. The actor for generation and document
assertions is a package consumer invoking the built
codegen executable; the actor for decoder assertions is a package consumer of the generated
module. No scenario reaches a network, clock, or external system; mocks and fakes are not needed
because the boundary is the built executable, the Lean compiler, and temporary directories only.

All four scenarios are `red` at base revision `acfc0833a9c5a586880d667d7099dcb23e555b9f`:
the base generator refuses direct literal condition arguments on fields and every directive on
inline fragments and fragment spreads, and refuses more than one directive on one response key.
The scenarios are drafted against the worktree and still run against that base revision in an
isolated `git archive` copy to record the assertion red, then run green on the worktree.

## Focused commands

From the repository root of the worktree, after the root and codegen builds
(`nix develop "path:$PWD" -c lake build` and
`nix develop "path:$PWD" -c lake -d codegen build`):

- Scenario check: `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckDirectiveConditions.lean`

The check writes the scratch operations, schemas derived from the tracked schema, the companion
`GeneratedVocabulary` module, generated modules, oleans, and assertion programs only into
temporary directories; the vocabulary module is generated with
`fixtures/codegen/scalar-mapping.json` and compiled before each generated operation module.
Repository: the worktree root (repository root). Scenario and fixture paths:

- Check file (drafted from this record): `tests/codegen/CheckDirectiveConditions.lean`
- Tracked schema input: `fixtures/codegen/schema.graphql`
- Generated-module outputs: `GeneratedLiteralFields.lean`, `GeneratedLiteralFragments.lean`,
  `GeneratedVariableConditions.lean`, and `GeneratedCombinedPresence.lean` in each case's
  temporary directory, compiled to matching `Generated*.olean` files there
- Assertion programs: `<tempdir>/assertion.lean` written per case and run with `lean --run` from
  that directory with `LEAN_PATH` containing the temp directory, the repository root build, the
  http dependency build, and inherited entries (the `CheckSubscriptionOperation.lean`
  compile-and-run mechanics)

## Scenarios

### LITF1 — literal `@include`/`@skip` conditions resolve to included and omitted fields (C1)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedLiteralFields` module.

Boundary: the codegen CLI over `fixtures/codegen/schema.graphql` and a scratch operation written
to a temporary directory:

```graphql
query LiteralFields {
  user(id: "u1") {
    id @include(if: true)
    name @skip(if: false)
    nickname @include(if: false)
    friends @skip(if: true) {
      id
    }
  }
}
```

requested name `LiteralFields`, output `GeneratedLiteralFields.lean` in a fresh temporary
directory; then the generated module compiled with `lean -o` and an embedded `lean --run`
assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_LiteralFields`.
- Parsing the module's `gqlDocument` with `GraphQL.Language.parseLocated` yields exactly one
  operation definition named `some "LiteralFields"` whose root field `user` has a selection set
  whose direct field selections are exactly the field names `id` and `name` in that order, each
  carrying no directives; no field named `nickname` or `friends` occurs anywhere in the
  operation selection; the document declares no fragment definitions.
- The assertion program's decode results, over response envelopes parsed from JSON: decoding
  `{"data":{"user":{"id":"u1","name":"Ada","nickname":"extra","friends":[{"id":"f1"}]}}}`
  yields `Some` user with `gql_id = "u1"` and `gql_name = "Ada"`; decoding
  `{"data":{"user":{"id":"u1"}}}` fails to decode (the included `name` field is required and
  non-presence); decoding `{"data":{"user":{"name":"Ada"}}}` fails to decode (the included `id`
  field is required and non-presence).
- Every assertion holds and the assertion program exits 0 printing one `ok` line per assertion;
  the check exits 0.

Relation binding: the parsed operation's `user` selection field-name list binds the resolved
shape to the directive decisions (`id`/`name` present without directives, `nickname`/`friends`
absent); the decoder's success/failure on the named response members binds `id` and `name` to
non-presence required fields while absent excluded members are ignored.

Reachability: `red`.

Base observation: at `acfc083` the same invocation exits nonzero because
`resolvePresenceCondition` (`codegen/Codegen/Model.lean:656-684`, literal argument branch at
`:682`) rejects `@include(if: true)` with the diagnostic
`directive @include on id must be controlled by a variable`. The CLI writes no output, so the
scenario's exit-0 assertion fails at its own assertion.

Expected failure: the CLI exit-status assertion (`run.exitCode == 0`).

### LITFR1 — literal conditions resolve to included and omitted inline fragments and fragment spreads (C1)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedLiteralFragments` module.

Boundary: the codegen CLI over `fixtures/codegen/schema.graphql` and a scratch operation written
to a temporary directory:

```graphql
query LiteralFragments {
  user(id: "u1") {
    ... on User @include(if: true) {
      id
    }
    ... on User @skip(if: true) {
      nickname
    }
    ...IncludedFields @include(if: true)
    ...ExcludedFields @skip(if: true)
  }
}

fragment IncludedFields on User {
  name
}

fragment ExcludedFields on User {
  bestFriend {
    id
  }
}
```

requested name `LiteralFragments`, output `GeneratedLiteralFragments.lean` in a fresh temporary
directory; then the generated module compiled and exercised by an embedded `lean --run`
assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_LiteralFragments`.
- Parsing the module's `gqlDocument` yields exactly one operation definition named
  `some "LiteralFragments"`; its `user` selection contains exactly one inline fragment with type
  condition `some "User"`, an empty directive list, and nested direct field selections exactly
  `["id"]` with empty directives, and exactly one fragment spread named `IncludedFields` with no
  arguments and an empty directive list. It contains no inline fragment or selection carrying
  the field `nickname` or `bestFriend`, and no spread named `ExcludedFields`. The document's
  fragment definitions list names exactly `["IncludedFields"]`; that definition's selection
  contains exactly the field `name` with empty directives.
- The assertion program's decode results: decoding
  `{"data":{"user":{"id":"u1","name":"Ada","nickname":"extra"}}}` yields `Some` user with
  `gql_id = "u1"` and `gql_name = "Ada"`; decoding `{"data":{"user":{"name":"Ada"}}}` fails
  (the id included through the included inline fragment is required and non-presence); decoding
  `{"data":{"user":{"id":"u1"}}}` fails (the name included through the included fragment spread
  is required and non-presence).
- Every assertion holds and the assertion program exits 0 printing one `ok` line per assertion;
  the check exits 0.

Relation binding: parsed inline-fragment and spread structure binds the included and excluded
fragment selections to their literal conditions (the included inline fragment and spread remain
with empty directives, excluded ones are absent and exclude their fields); the fragment
definition list binds only the reached included fragment to the emitted document; decoder
success/failure binds the fields contributed by the included inline fragment and spread to
non-presence required fields.

Reachability: `red`.

Base observation: at `acfc083` the same invocation exits nonzero: an inline fragment carrying a
directive is refused at `codegen/Codegen/Model.lean:737` with
`an inline fragment carries a directive; directives on an inline fragment are not supported`
(analogous abstract path at `:840`), and a spread carrying a directive is refused at `:751`
(analogous abstract path at `:849`) with
`fragment spread ... carries a directive; directives on a spread are not supported`. The CLI
writes no output, so the scenario's exit-0 assertion fails at its own assertion.

Expected failure: the CLI exit-status assertion (`run.exitCode == 0`).

### VFRAG1 — variable-controlled conditions on a field, an inline fragment, and a fragment spread produce presence in the generated decoder (C2)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedVariableConditions` module.

Boundary: the codegen CLI over `fixtures/codegen/schema.graphql` and a scratch operation written
to a temporary directory:

```graphql
query VariableConditions($showName: Boolean!, $hideId: Boolean!, $withNickname: Boolean!) {
  user(id: "u1") {
    id @skip(if: $hideId)
    ... on User @include(if: $showName) {
      name
    }
    ...ConditionalNickname @include(if: $withNickname)
  }
}

fragment ConditionalNickname on User {
  nickname
}
```

requested name `VariableConditions`, output `GeneratedVariableConditions.lean` in a fresh
temporary directory; then the generated module compiled and exercised by an embedded
`lean --run` assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_VariableConditions`.
- Parsing the module's `gqlDocument` yields exactly one operation definition named
  `some "VariableConditions"` with variable definitions in source order `showName`, `hideId`,
  `withNickname`, each of non-null type `Boolean`. Its `user` selection contains:
  - a direct field `id` with exactly one directive `skip` whose single `if` argument is the
    variable `hideId`;
  - exactly one inline fragment with type condition `some "User"` carrying exactly one directive
    `include` whose single `if` argument is the variable `showName`, whose nested direct field
    selections are exactly `["name"]` with empty directives; and
  - exactly one fragment spread named `ConditionalNickname` with no arguments carrying exactly
    one directive `include` whose single `if` argument is the variable `withNickname`.
  The document's fragment definitions list names exactly `["ConditionalNickname"]`; that
  definition's selection contains exactly the field `nickname` with empty directives.
- The assertion program's decode results:
  - decoding `{"data":{"user":{"id":"u1","name":"Ada","nickname":"Ada"}}}` yields `Some` user
    with `gql_id = .present "u1"`, `gql_name = .present "Ada"`, and
    `gql_nickname = .present (some "Ada")`;
  - decoding `{"data":{"user":{}}}` yields `Some` user with `gql_id = .omitted`,
    `gql_name = .omitted`, and `gql_nickname = .omitted`;
  - decoding `{"data":{"user":{"nickname":null}}}` yields `Some` user with
    `gql_nickname = .present none`, `gql_id = .omitted`, and `gql_name = .omitted`.
- Every assertion holds and the assertion program exits 0 printing one `ok` line per assertion;
  the check exits 0.

Relation binding: each parsed directive's name and `if` variable argument binds to its exact
location (`id` field, `User` inline fragment, `ConditionalNickname` spread) and variable name;
the decoded `GqlPresence` states bind the three generated projections to the corresponding
selected fields: omitted member decodes `.omitted`, present value decodes `.present value` with
its typed payload, and present null decodes `.present none` only for the nullable nickname.

Reachability: `red`.

Base observation: at `acfc083` the variable-controlled field `id @skip(if: $hideId)` already
generates, but the same operation also carries an inline-fragment directive refused at
`codegen/Codegen/Model.lean:737` and a spread directive refused at `:751`; the CLI exits nonzero
and writes no output, so the scenario's exit-0 assertion fails at its own assertion. The inline
fragment/spread refusals are what separate this scenario from already-supported field-only
conditional generation.

Expected failure: the CLI exit-status assertion (`run.exitCode == 0`).

### COMB1 — two conditional directives on one response key combine into one presence and decode both shapes (C3)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedCombinedPresence` module.

Boundary: the codegen CLI over `fixtures/codegen/schema.graphql` and a scratch operation written
to a temporary directory:

```graphql
query CombinedPresence($a: Boolean!, $b: Boolean!) {
  user(id: "u1") {
    id
    name @include(if: $a) @skip(if: $b)
  }
}
```

requested name `CombinedPresence`, output `GeneratedCombinedPresence.lean` in a fresh temporary
directory; then the generated module compiled and exercised by an embedded `lean --run`
assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_CombinedPresence`.
- Parsing the module's `gqlDocument` yields exactly one operation definition named
  `some "CombinedPresence"` with variable definitions `a`, `b` of non-null type `Boolean`; its
  `user` selection's direct field selections are exactly `id` (no directives) and `name` (two
  directives in source order: `include` whose single `if` argument is the variable `a`, then
  `skip` whose single `if` argument is the variable `b`).
- The assertion program's decode results:
  - decoding `{"data":{"user":{"id":"u1","name":"Ada"}}}` yields `Some` user with
    `gql_id = "u1"` and `gql_name = .present "Ada"`;
  - decoding `{"data":{"user":{"id":"u1"}}}` yields `Some` user with `gql_id = "u1"` and
    `gql_name = .omitted`;
  - decoding `{"data":{"user":{"name":"Ada"}}}` fails to decode (the unconditioned `id` field
    is required).
- Every assertion holds and the assertion program exits 0 printing one `ok` line per assertion;
  the check exits 0.

Relation binding: the parsed `name` field's directive list binds both condition directives (in
source order, each `if` argument to its variable) to the one response key `name`; the decoded
`GqlPresence` states on `gql_name` bind the combined presence to both included and excluded
response shapes, while `gql_id` stays required.

Reachability: `red`.

Base observation: at `acfc083` the same invocation exits nonzero because
`resolvePresenceCondition` (`codegen/Codegen/Model.lean:688-689`) refuses more than one directive
on a key with `response key name carries more than one directive; only one variable-controlled
@include or @skip is supported`. The CLI writes no output, so the scenario's exit-0 assertion
fails at its own assertion.

Expected failure: the CLI exit-status assertion (`run.exitCode == 0`).

## Approval and pinning

The scenario check is drafted from this record into `tests/codegen/CheckDirectiveConditions.lean`
without editing any approved scenario semantics. A scaffolding repair (helper, import, embedded
schema derivation, assertion-program compilation mechanics) is re-run after each repair; a
change to actor, boundary, observable outcome, reachability, expected failure, or relation
binding is a decision revision to this record. The check is run against an isolated
`git archive acfc0833a9c5a586880d667d7099dcb23e555b9f | tar -x` copy to record each assertion
red, and against the worktree to record the green run; the approved bytes are staged before the
item commit.
