# Custom directive preservation code generation checks

Boundary: the built `codegen/.lake/build/bin/codegen` executable invoked through
`IO.Process.output` from the repository root over a schema derived from the tracked
`fixtures/codegen/schema.graphql` by inserting custom directive definitions, and a scratch
operation document written into a temporary directory, writing a generated module to a fresh
temporary output path; a companion `GeneratedVocabulary` vocabulary module generated from the
derived schema with `fixtures/codegen/scalar-mapping.json` and compiled before the operation
module; the emitted module's `gqlDocument` constant parsed with `GraphQL.Language.parseLocated`;
and the generated module compiled with `lean -o` and exercised by an embedded assertion program
importing and opening `GeneratedVocabulary` and run through `lean --run`. The actor for
generation and document
assertions is a package consumer invoking the built codegen executable; the actor for decoder
assertions is a package consumer of the generated module. No scenario reaches a network, clock,
or external system; mocks and fakes are not needed because the boundary is the built executable,
the Lean compiler, and temporary directories only.

Both scenarios are `red` at base revision `77f23b602a6f787b2f6a45d9e725da974b4bbef3` (item 1's
committed tip): the base generator refuses operation-level and fragment-definition directives
and refuses non-condition field, spread, and inline-fragment directives. The scenarios are
drafted against the worktree and run against that base revision in an isolated
`git archive 77f23b602a6f787b2f6a45d9e725da974b4bbef3 | tar -x` copy to record the assertion
red, then run green on the worktree.

## Focused commands

From the repository root of the worktree, after the root and codegen builds
(`nix develop "path:$PWD" -c lake build` and
`nix develop "path:$PWD" -c lake -d codegen build`):

- Scenario check: `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckDirectivePreservation.lean`

The check writes derived schemas, scratch operations, the companion `GeneratedVocabulary` module,
generated modules, oleans, and assertion programs only into temporary directories; the
vocabulary module is generated with `fixtures/codegen/scalar-mapping.json` and compiled before
each generated operation module. Repository: the worktree root (repository root). Scenario and
fixture paths:

- Check file (drafted from this record): `tests/codegen/CheckDirectivePreservation.lean`
- Tracked schema input: `fixtures/codegen/schema.graphql` (read, never written; each scratch
  schema is derived in a temporary file by one textual insertion with a refused no-op)
- Generated-module outputs: `GeneratedTracedQuery.lean` and `GeneratedTaggedSelection.lean` in
  each case's temporary directory, compiled to matching `.olean` files there
- Assertion programs: `<tempdir>/assertion.lean` written per case and run with `lean --run` from
  that directory with `LEAN_PATH` containing the temporary directory, the repository root build,
  the http dependency build, and inherited entries (the `CheckSubscriptionOperation.lean`
  compile-and-run mechanics)

## Scenarios

### PRESOP1 — operation and fragment-definition custom directives are preserved in the emitted document (C4)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedTracedQuery` module.

Boundary: a schema derived from `fixtures/codegen/schema.graphql` by inserting
`directive @trace(label: String) on QUERY | FRAGMENT_DEFINITION` after the tracked `@skip`
declaration line, and the scratch operation written to a temporary directory:

```graphql
query TracedQuery @trace(label: "operation") {
  user(id: "u1") {
    ...TracedFields
  }
}

fragment TracedFields on User @trace(label: "fragment") {
  id
  name
}
```

requested name `TracedQuery`, output `GeneratedTracedQuery.lean` in a fresh temporary directory;
then the generated module compiled with `lean -o` and an embedded `lean --run` assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_TracedQuery`.
- Parsing the module's `gqlDocument` with `GraphQL.Language.parseLocated` yields exactly one
  operation definition named `some "TracedQuery"` with no variable definitions and
  `operation.directives` exactly one directive `trace` whose single argument is `label` carrying
  the string value `"operation"`. Its `user` selection contains a single spread `TracedFields`
  with no arguments and no directives. The document's fragment definitions are exactly one
  definition named `TracedFields`; that definition's `directives` are exactly one directive
  `trace` whose single argument is `label` carrying `"fragment"`; its selection's direct field
  selections are exactly `id` and `name` in that order, each with no directives.
- The assertion program's decode results over response envelopes parsed from JSON: decoding
  `{"data":{"user":{"id":"u1","name":"Ada"}}}` yields `Some` user with `gql_id = "u1"` and
  `gql_name = "Ada"`; decoding `{"data":{"user":{"id":"u1"}}}` fails to decode (the response
  shape is the ordinary non-conditional shape with required `name`). The assertion program exits
  0 printing one `ok` line per assertion and the check exits 0.
- The generated module compiles with `lean -o` and produces its olean.

Relation binding: the operation's `directives` list binds the exact directive name and
`label` string argument to the operation node, the fragment definitions' `directives` list binds
the exact directive name and argument to the `TracedFields` definition node, and the decoder's
success and required-field failure bind the response shape to the ordinary selected `id`/`name`
fields.

Reachability: `red`.

Base observation: at `77f23b6` the same invocation exits nonzero because `buildOperation` refuses
operation directives with the diagnostic
`the operation carries a directive; operation-level directives are not supported`. The CLI
writes no output, so the scenario's exit-0 assertion fails at its own assertion.

Expected failure: the CLI exit-status assertion (`run.exitCode == 0`).

### PRESEL1 — field, spread, and inline-fragment custom directives are preserved with an ordinary response shape (C4)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedTaggedSelection` module.

Boundary: a schema derived from `fixtures/codegen/schema.graphql` by inserting
`directive @tag(note: String) on FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT` after the tracked
`@skip` declaration line, and the scratch operation written to a temporary directory:

```graphql
query TaggedSelection {
  user(id: "u1") {
    id @tag(note: "field")
    ... on User @tag(note: "inline") {
      name
    }
    ...TaggedFields @tag(note: "spread")
  }
}

fragment TaggedFields on User {
  nickname
}
```

requested name `TaggedSelection`, output `GeneratedTaggedSelection.lean` in a fresh temporary
directory; then the generated module compiled with `lean -o` and an embedded `lean --run`
assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_TaggedSelection`.
- Parsing the module's `gqlDocument` with `GraphQL.Language.parseLocated` yields exactly one
  operation definition named `some "TaggedSelection"` with an empty `operation.directives` list
  and no variable definitions. Its `user` selection contains:
  - direct field selections exactly one field `id` with directives exactly one `tag` directive
    whose single argument is `note` carrying `"field"`;
  - exactly one inline fragment with type condition `some "User"` whose directives are exactly
    one `tag` directive with argument `note` carrying `"inline"`, and whose nested direct field
    selections are exactly `name` with no directives; and
  - exactly one fragment spread named `TaggedFields` with no arguments whose directives are
    exactly one `tag` directive with argument `note` carrying `"spread"`.
  The document's fragment definitions are exactly one definition named `TaggedFields` with an
  empty `directives` list and direct field selections exactly `nickname` with no directives.
- The assertion program's decode results over response envelopes parsed from JSON:
  - decoding `{"data":{"user":{"id":"u1","name":"Ada","nickname":"Ada"}}}` yields `Some` user
    with `gql_id = "u1"`, `gql_name = "Ada"`, and `gql_nickname = some "Ada"`;
  - decoding `{"data":{"user":{"id":"u1","name":"Ada"}}}` (no `nickname` member) fails to
    decode (the ordinary nullable field decoder `GraphQL.Response.field`
    (`GraphQL/Response.lean:73-81`) treats a missing member as a decode error, distinguishing
    the ordinary `Option String` from a `GqlPresence` wrapper whose absent member would decode
    `.omitted`);
  - decoding `{"data":{"user":{"id":"u1","name":"Ada","nickname":null}}}` yields `Some` user
    with `gql_nickname = none` (an explicit null member decodes to `none`);
  - decoding `{"data":{"user":{"id":"u1","nickname":"Ada"}}}` fails to decode (the required
    `name` field stays required). The assertion program exits 0 printing one `ok` line per
    assertion and the check exits 0.
- The generated module compiles with `lean -o` and produces its olean.

- Relation binding: each parsed directive's name and `note` string argument binds to its exact
AST location — the `id` field selection, the `User` inline fragment, and the `TaggedFields`
spread — rather than to concatenated document text; the decoder's typed values bind the response
shape to the ordinary selected fields (`id`/`name` required, `nickname` ordinary nullable:
missing member fails, explicit null yields `none`, present value yields `some`).

Reachability: `red`.

Base observation: at `77f23b6` the same invocation exits nonzero because the field's custom
directive is refused with the diagnostic
`directive @tag on id is not supported; only a variable-controlled @include or @skip is supported`
(spread and inline-fragment custom directives are likewise refused at that revision). The CLI
writes no output, so the scenario's exit-0 assertion fails at its own assertion.

Expected failure: the CLI exit-status assertion (`run.exitCode == 0`).

## Approval and pinning

The scenario check is drafted from this record into
`tests/codegen/CheckDirectivePreservation.lean` without editing approved scenario semantics. A
scaffolding repair (helper, import, schema derivation, assertion-program compilation mechanics)
is re-run after each repair; a change to actor, boundary, observable outcome, reachability,
expected failure, or relation binding is a decision revision to this record. The check is run
against an isolated `git archive 77f23b602a6f787b2f6a45d9e725da974b4bbef3 | tar -x` copy to
record each assertion red, and against the worktree to record the green run; the approved bytes
are staged before the item commit.
