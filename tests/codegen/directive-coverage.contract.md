# Tracked codegen directive coverage

Boundary: the tracked fixture/check pair `fixtures/codegen/directives_schema.graphql`,
`fixtures/codegen/directives.graphql`, `fixtures/codegen/GeneratedDirectives.lean`,
`fixtures/codegen/GeneratedDirectivesSchema.lean`, and `tests/codegen/CheckDirectives.lean`,
plus the tracked generated-module enumeration and
compilation check in `tests/codegen/Check.lean` (`checkFixtureModules`, VT22). The repository's
own check idiom is the detector: a generated-module check compiled with `lean -o` and run with
`lean --run`, reading the tracked generated module through its public namespace, decoder,
variable encoder, and `gqlDocument` constant, parsing the document with
`GraphQL.Language.parseLocated`, validating it against the tracked schema, and invoking the built
codegen executable for regeneration. The actor for DR1-DR3 is a package consumer of the generated
`Directives` module; the actor for DR4 is a package consumer invoking the built codegen
executable. No check reaches a network, clock, or external service.

Classification: **`new surface`**. Nominated base: `39753567f0020302990d7a83c0e8d625b23d637a`
(item-2's corrected committed tip). No isolated red is reconstructed: the intended tracked
boundary is genuinely absent at that revision, so the base observations below replace a pre-fix
red run, and the approved contract is pinned green on the final worktree bytes.

## Focused commands

From the repository root of the worktree, after the root and codegen builds
(`nix develop "path:$PWD" -c lake build` and
`nix develop "path:$PWD" -c lake -d codegen build`):

- Compile the tracked shared vocabulary module into a temporary directory:
  `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean -o <dir>/GeneratedDirectivesSchema.olean fixtures/codegen/GeneratedDirectivesSchema.lean`
- Compile the tracked generated module into that directory:
  `LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean -o <dir>/GeneratedDirectives.olean fixtures/codegen/GeneratedDirectives.lean`
- Run the tracked pair check:
  `LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckDirectives.lean`
- Tracked-module enumeration and compile check:
  `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/Check.lean`

Repository: the worktree root (repository root).

## Scenario

### DPAIR1 — tracked executable-directive fixture/check pair

Boundary: the tracked `fixtures/codegen/directives_schema.graphql` (shared fixture schema with
`@trace(label: String!) on QUERY | FIELD | FRAGMENT_DEFINITION | FRAGMENT_SPREAD | INLINE_FRAGMENT`
added), `fixtures/codegen/directives.graphql` (operation `Directives` combining variable
conditions, two directives on one response key, literal condition resolution, and `@trace`
directives on the operation, fragment definition, field, spread, and inline fragment),
`fixtures/codegen/GeneratedDirectives.lean`, and `tests/codegen/CheckDirectives.lean`.

Then (the check's `DR1`-`DR4` cases, exiting nonzero if any assertion fails):

- `DR1` — the tracked module declares the exact line `namespace Generated_Directives`; parsing
  `Generated_Directives.gqlDocument` with `GraphQL.Language.parseLocated` yields exactly one
  operation named `Directives` carrying exactly `@trace(label: "operation")` and variable
  definitions `showName`, `hideId`, `withNickname` in order; the `user` field carries its literal
  `id: "u1"` argument and direct response keys exactly `id`, `name`, `bestFriend`; the `id` field
  carries exactly `skip(if: $hideId)` with no selection set; the `name` field carries exactly
  `trace(label: "field")`; the literal-resolved `bestFriend @include(if: true)` directive is
  stripped and its selection selects exactly `id`; the excluded literal `nickname
  @include(if: false)` field is absent; the `user` selection has exactly one inline fragment on
  `User` carrying `[trace(label: "inline"), include(if: $showName)]` in source order whose direct
  `aliasName: nickname` field carries `skip(if: $hideId)` and no selection set; the `user`
  selection has exactly one fragment spread `DirectiveFields` with no arguments carrying
  `[trace(label: "spread"), include(if: $withNickname)]`; the `DirectiveFields` fragment definition
  is on `User` carrying exactly `trace(label: "fragment")`; its `friends` field carries
  `[include(if: $showName), skip(if: $hideId)]` side by side and selects exactly `id`; and the
  emitted document validates against `directives_schema.graphql` with `GraphQL.Validation.validate`.
- `DR2` — `GqlDecode_Directives` decodes the present response envelope with `id = .present "u1"`,
  `name = "Ada"`, `bestFriend` id `"u2"`, `aliasName = .present (some "AdaNick")`, and `friends`
  present as `[f1, null]`; an extra excluded `nickname` member leaves the decoded user equal; an
  omitted envelope (`name` present, `bestFriend: null`, conditional members absent) decodes `id`,
  `aliasName`, `friends` as `.omitted`, `bestFriend` as `none`, and `name` as `"Ada"`; a
  present-null envelope decodes `aliasName` and `friends` as `.present none`, `id` as
  `.present "u1"`; an envelope missing the required `name` is refused, and an envelope missing
  the ordinary nullable `bestFriend` member is refused.
- `DR3` — `GqlEncodeVariables_Directives` with all three Boolean variables set to
  `true`/`false`/`true` encodes exactly `showName = true`, `hideId = false`,
  `withNickname = true` in declaration order, and a flipped set encodes the flipped values.
- `DR4` — invoking the built codegen executable through the `operation` subcommand with
  vocabulary module `GeneratedDirectivesSchema` over the tracked `directives_schema.graphql` and
  `directives.graphql` with requested name `Directives` exits 0, writes the output module, and
  its bytes equal the tracked `fixtures/codegen/GeneratedDirectives.lean` byte for byte.
- Additionally `tests/codegen/Check.lean` (`VT22`) enumerates every tracked
  `fixtures/codegen/Generated*.lean` module, compiles the vocabulary modules first with the
  temporary directory on `LEAN_PATH` and then each operation module with `lean -o`, including
  `GeneratedDirectives.lean`, and its tracked list contains `GeneratedDirectives.lean`.

Classification: **`new surface`**. Base observation — absence evidence: at
`39753567f0020302990d7a83c0e8d625b23d637a` none of
`fixtures/codegen/directives_schema.graphql`, `fixtures/codegen/directives.graphql`,
`fixtures/codegen/GeneratedDirectives.lean`, or `tests/codegen/CheckDirectives.lean` exists in
the tracked tree (`git cat-file -e`/`git ls-tree` at that revision), and `tests/codegen/Check.lean`
does not list `GeneratedDirectives.lean`. Detector-validity control: the same detector — a
tracked generated-module pair compiled and run through `lean --run` and enumerated by
`Check.lean` VT22 — finds and passes an existing pair at that revision:
`fixtures/codegen/GeneratedEvent.lean` with `tests/codegen/CheckEvent.lean`, and VT22 enumerates
and compiles every tracked `Generated*.lean` module at that revision (including the thirteen
pre-existing pairs). Equivalent-exposure check: at `39753567f0020302990d7a83c0e8d625b23d637a` no
tracked fixture/check pair covers a dedicated executable-directive operation under any name; the
existing `schema.graphql`/`get_user.graphql`/`Check.lean` and
`schema.graphql`/`get_user_card.graphql`/`CheckUserCard.lean` pairs cover only field-level
`@include`/`@skip` conditions (and fragment-parameter uses) without a dedicated directive
operation fixture, while the nearest full-coverage checks are the scratch CLI checks
`CheckDirectiveConditions.lean`, `CheckDirectivePreservation.lean`,
`CheckDirectiveRefusal.lean`, and `CheckDirectiveAbstract.lean`, which construct operations in
temporary directories or embed schema/operation text and are not tracked fixture/check pairs;
neither substitutes for the absent tracked `Directives` pair. No cut or waiver: the approved
contract is pinned green on the final worktree bytes by the observed `CheckDirectives.lean`,
`Check.lean` VT22, and byte-equality runs, and pass 2 re-runs the full pinned union including
this pair.

Pinned inputs (sha256): `fixtures/codegen/directives_schema.graphql`
`b19c8fd3e79ff40cf91c5290b031e96dbe6a6b61d09cb256970dfc928278c76f`;
`fixtures/codegen/directives.graphql`
`bbd31e15717e94ac71c557eaf70f17c2d2f2e85d291ce96c255909ce7fc650c7`;
`fixtures/codegen/GeneratedDirectives.lean`
`b411cd15b31af2cecc9679ec7e69be510aa9e6b3a86a4da2105ab35cbbf8a1ce`;
`tests/codegen/CheckDirectives.lean`
`e9c5b1fe6f1b4dd1f038743ffd314959fa924d71452da7a1d5ac50c1ecd19fab`.

## Approval and pinning

The check bytes were inspected against this record: DR1 binds the exact parsed document
structure and directive lists, DR2 the presence/required/nullable decode states, DR3 the variable
encoder output, and DR4 the regeneration byte equality; no assertion is weaker than the Then
conditions above. A scaffolding repair is re-run after each repair; a change to actor, boundary,
observable outcome, reachability, expected failure, or relation binding is a decision revision to
this record. The approved bytes are staged before the item commit.
