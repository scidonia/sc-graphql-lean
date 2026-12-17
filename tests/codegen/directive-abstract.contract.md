# Abstract selection directive emission code generation checks

Boundary: the built `codegen/.lake/build/bin/codegen` executable invoked through
`IO.Process.output` from the repository root over an embedded interface schema and operation
written into a temporary directory, writing a generated module to a fresh temporary output path;
the emitted module's `gqlDocument` constant parsed with `GraphQL.Language.parseLocated`; and the
generated module compiled with `lean -o` and exercised by an embedded assertion program run
through `lean --run`. The actor for generation and document assertions is a package consumer
invoking the built codegen executable; the actor for decoder assertions is a package consumer of
the generated `GeneratedAbstractDirectives` module. No scenario reaches a network, clock, or
external system; mocks and fakes are not needed because the boundary is the built executable,
the Lean compiler, and temporary directories only.

Both scenarios are `red` at base revision
`77f23b602a6f787b2f6a45d9e725da974b4bbef3` (item 1's committed tip, also item 2's
pre-item-start revision): that revision accepts both operations and generates modules, but for
ABSTR1 emits unconditional bare common copies of fields selected only inside directive-bearing
covering inline fragments and covering spreads, omits the covering inline fragment from the
emitted document, and emits the narrowing spread's synthetic variant inline fragment without the
spread's directives; and for ABSTR2 drops nested directive-bearing inline fragments and spreads
inside a narrowing abstract selection, emitting bare variant fields instead. Each scenario is
drafted against the worktree and run against that base revision in an isolated
`git archive 77f23b602a6f787b2f6a45d9e725da974b4bbef3 | tar -x` copy to record the assertion
red, then run green on the worktree after the item-2 abstract-emission fix.

## Focused commands

From the repository root of the worktree, after the root and codegen builds
(`nix develop "path:/home/maren/.omp/agent/work-dag/sc-graphql-lean/G4" -c lake build` and
`nix develop "path:/home/maren/.omp/agent/work-dag/sc-graphql-lean/G4" -c lake -d codegen build`):

- Scenario check: `LEAN_PATH="$PWD/.lake/build/lib/lean" nix develop "path:/home/maren/.omp/agent/work-dag/sc-graphql-lean/G4" -c lean --run tests/codegen/CheckDirectiveAbstract.lean`

The check writes the scratch schema, operation, generated module, olean, and assertion program
only into temporary directories. Repository:
`/home/maren/.omp/agent/work-dag/sc-graphql-lean/G4`. Scenario and fixture paths:

- Check file (drafted from this record): `tests/codegen/CheckDirectiveAbstract.lean`
- Scratch schema and operation: embedded in the check and written into a temporary directory
  (no tracked fixture is written)
- Generated-module output: `GeneratedAbstractDirectives.lean` in the case's temporary directory,
  compiled to `GeneratedAbstractDirectives.olean` there
- Assertion program: `<tempdir>/assertion.lean` run with `lean --run` from that directory with
  `LEAN_PATH` containing the temporary directory, the repository root build, and inherited
  entries (the `CheckSubscriptionOperation.lean` compile-and-run mechanics)

## Scenario

### ABSTR1 — directive-bearing covering and narrowing constructs on an abstract parent are emitted conditionally without unconditional copies (C2)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractDirectives` module.

Boundary: the codegen CLI over a scratch schema and operation written to a temporary directory.
The schema is:

```graphql
interface Node {
  id: ID!
  label: String
}

type AdminUser implements Node {
  id: ID!
  label: String
  adminLevel: Int!
}

type GuestUser implements Node {
  id: ID!
  label: String
  guestSince: String
}

type Query {
  node(id: ID!): Node
}
```

The operation is:

```graphql
query AbstractDirectives($showLabel: Boolean!, $showId: Boolean!, $showAdmin: Boolean!, $showGuest: Boolean!) {
  node(id: "n1") {
    ... on Node @include(if: $showLabel) {
      label
    }
    ...NodeFields @include(if: $showId)
    ...AdminCard @include(if: $showAdmin)
    ... on GuestUser @include(if: $showGuest) {
      guestSince
    }
  }
}

fragment NodeFields on Node {
  id
}

fragment AdminCard on AdminUser {
  adminLevel
}
```

requested name `AbstractDirectives`, output `GeneratedAbstractDirectives.lean` in a fresh
temporary directory; then the generated module compiled with `lean -o` and an embedded
`lean --run` assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_AbstractDirectives`.
- Parsing the module's `gqlDocument` with `GraphQL.Language.parseLocated` yields exactly one
  operation definition named `some "AbstractDirectives"` with variable definitions in source
  order `showLabel`, `showId`, `showAdmin`, `showGuest`, each of non-null type `Boolean`.
- The `node` selection's direct field selections (ignoring inline fragments and spreads) are
  exactly `__typename` with no directives; it contains no bare direct field selection named
  `id`, `label`, `adminLevel`, or `guestSince`.
- The `node` selection contains exactly three inline fragments:
  - one with type condition `some "Node"` and directives exactly `[include(if: $showLabel)]`
    whose nested direct field selections are exactly `label` with no directives (covering
    inline fragment; no bare common `label` copy);
  - one with type condition `some "AdminUser"` and directives exactly `[include(if: $showAdmin)]`
    whose nested direct field selections are exactly `adminLevel` with no directives (synthetic
    variant carries the narrowing spread's condition; no unconditional variant copy);
  - one with type condition `some "GuestUser"` and directives exactly `[include(if: $showGuest)]`
    whose nested direct field selections are exactly `guestSince` with no directives (narrowing
    inline fragment).
- The `node` selection contains exactly two fragment spreads:
  - `NodeFields` with no arguments and directives exactly `[include(if: $showId)]` (covering
    spread; no bare common `id` copy); and
  - `AdminCard` with no arguments and directives exactly `[include(if: $showAdmin)]`.
- The document's fragment definitions are exactly `NodeFields` and `AdminCard` in source order;
  `NodeFields` declares direct field `id` with no directives and `AdminCard` declares direct
  field `adminLevel` with no directives.
- The assertion program's decode results over response envelopes parsed from JSON:
  - decoding `{"data":{"node":{"__typename":"AdminUser","label":"N","id":"n1","adminLevel":7}}}`
    yields a present `node` matching the `AdminUser` variant whose common object has
    `gql___typename = "AdminUser"`, `gql_label = .present (some "N")`, `gql_id = .present "n1"`,
    and whose specific object has `gql_adminLevel = .present 7`;
  - decoding `{"data":{"node":{"__typename":"AdminUser"}}}` yields a present `node` matching the
    `AdminUser` variant with `gql_label = .omitted`, `gql_id = .omitted`, and
    `gql_adminLevel = .omitted`;
  - decoding `{"data":{"node":{"__typename":"GuestUser"}}}` yields a present `node` matching the
    `GuestUser` variant with `gql_label = .omitted`, `gql_id = .omitted`, and
    `gql_guestSince = .omitted`;
  - decoding `{"data":{"node":{"__typename":"GuestUser","guestSince":null}}}` yields a present
    `node` matching the `GuestUser` variant with
    `gql_guestSince = .present none` and `gql_label = .omitted`, `gql_id = .omitted`.
  The assertion program exits 0 printing one `ok` line per assertion and the check exits 0.
- The generated module compiles with `lean -o` and produces its olean.

Relation binding: every parsed directive binds to the exact emitted construct it guards — the
covering `Node` inline fragment's `include(if: $showLabel)`, the covering `NodeFields` spread's
`include(if: $showId)`, the `AdminUser` synthetic variant inline fragment's
`include(if: $showAdmin)` and the `AdminCard` spread's `include(if: $showAdmin)`, and the
`GuestUser` inline fragment's `include(if: $showGuest)` — and the direct-field assertion binds
the absence of unconditional bare common copies; the decoded `GqlPresence` states bind the
generated common and variant projections to omitted/present payloads for each covering and
narrowing selection.

Reachability: `red`.

Base observation: at `77f23b6` the same invocation exits 0 and writes the module, and its
decoder presence assertions already hold, but its parsed `gqlDocument` fails the relation
binding: the abstract renderer emits common fields bare, so `label` and `id` appear as
unconditional direct selections in `node` even though they are selected only inside the
directive-bearing covering inline fragment and covering spread; no `Node` inline fragment
carrying `include(if: $showLabel)` is emitted; and the synthetic `AdminUser` variant inline
fragment lacks `include(if: $showAdmin)` while the `AdminCard` spread carries it. At that
revision `AbstractSelections.entries` retained spreads only, covering inline fragments were not
recorded as entries, and spreads did not pass their preserved directives to variants.

Expected failure: the parsed-document AST assertions (bare direct `label`/`id` selections and
the missing/mismatched directive-bearing inline-fragment and variant assertions), while the CLI
exit-status and decoder assertions pass.

### ABSTR2 — directive-bearing constructs nested inside a narrowing abstract selection are emitted inside the variant with their directives and reach nested fragment definitions (C2)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractNestedDirectives` module.

Boundary: the codegen CLI over the same embedded `Node`/`AdminUser`/`GuestUser` interface schema
as ABSTR1 and the scratch operation written to a temporary directory:

```graphql
query AbstractNestedDirectives($nested: Boolean!, $spread: Boolean!) {
  node(id: "n1") {
    ... on AdminUser {
      ... on AdminUser @include(if: $nested) {
        adminLevel
      }
      ...NestedLabel @include(if: $spread)
    }
  }
}

fragment NestedLabel on AdminUser {
  label
}
```

requested name `AbstractNestedDirectives`, output `GeneratedAbstractNestedDirectives.lean` in a
fresh temporary directory; then the generated module compiled with `lean -o` and an embedded
`lean --run` assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_AbstractNestedDirectives`.
- Parsing the module's `gqlDocument` with `GraphQL.Language.parseLocated` yields exactly one
  operation definition named `some "AbstractNestedDirectives"` with variable definitions
  `nested`, `spread`, each of non-null type `Boolean`.
- The `node` selection's direct field selections (ignoring inline fragments and spreads) are
  exactly `__typename` with no directives. It contains exactly one inline fragment with type
  condition `some "AdminUser"` and an empty directive list (the narrowing variant). Inside that
  `AdminUser` inline fragment:
  - the direct field selections (ignoring inline fragments and spreads) are empty — no bare
    `adminLevel` or `label` direct selection appears in the variant;
  - there is exactly one nested inline fragment with type condition `some "AdminUser"` and
    directives exactly `[include(if: $nested)]`, whose nested direct field selections are
    exactly `adminLevel` with no directives;
  - there is exactly one fragment spread named `NestedLabel` with no arguments and directives
    exactly `[include(if: $spread)]`;
  - there are no other inline fragments or spreads.
- The document's fragment definitions are exactly one definition named `NestedLabel` whose
  direct field selections are exactly `label` with no directives.
- The assertion program's decode results over response envelopes parsed from JSON:
  - decoding `{"data":{"node":{"__typename":"AdminUser","adminLevel":7,"label":"A"}}}`
    yields a present `node` matching the `AdminUser` variant whose common object has
    `gql___typename = "AdminUser"` and whose specific object has
    `gql_adminLevel = .present 7` and `gql_label = .present (some "A")`;
  - decoding `{"data":{"node":{"__typename":"AdminUser"}}}` yields a present `node` matching the
    `AdminUser` variant with `gql_adminLevel = .omitted` and `gql_label = .omitted`;
  - decoding `{"data":{"node":{"__typename":"AdminUser","label":null}}}` yields a present `node`
    matching the `AdminUser` variant with `gql_label = .present none` and
    `gql_adminLevel = .omitted`.
  The assertion program exits 0 printing one `ok` line per assertion and the check exits 0.
- The generated module compiles with `lean -o` and produces its olean.

Relation binding: the nested inline fragment's `include(if: $nested)` binds to the nested
`AdminUser` inline fragment construct inside the synthetic `AdminUser` variant and the spread's
`include(if: $spread)` binds to the `NestedLabel` spread inside that variant; the variant's
direct-field assertion binds the absence of bare nested field copies; the reached fragment
definition list binds `NestedLabel` to the nested spread; the decoded `GqlPresence` states bind
the variant's specific projections to present and omitted payloads.

Reachability: `red`.

Base observation: at `77f23b6` the same invocation exits 0 and writes the module, and its
decoder presence assertions already hold, but the parsed `gqlDocument` fails the relation
binding: nested constructs inside the narrowing `AdminUser` selection are expanded with
`direct := false`, so the emitted variant emits bare `adminLevel` and `label` fields, contains no nested
`AdminUser` inline fragment carrying `include(if: $nested)`, contains no `NestedLabel` spread
carrying `include(if: $spread)`, and no `NestedLabel` fragment definition is reached.

Expected failure: the parsed-document AST assertions (nested directive-bearing inline
fragment/spread and fragment definition presence, and absence of bare variant field copies),
while the CLI exit-status and decoder assertions pass.

## Approval and pinning

The scenario check is drafted from this record into
`tests/codegen/CheckDirectiveAbstract.lean` without editing approved scenario semantics. A
scaffolding repair (helper, import, embedded schema/operation text, assertion-program compilation
mechanics) is re-run after each repair; a change to actor, boundary, observable outcome,
reachability, expected failure, or relation binding is a decision revision to this record. The
check is run against an isolated
`git archive 77f23b602a6f787b2f6a45d9e725da974b4bbef3 | tar -x` copy to record the assertion
reds, and against the fixed worktree to record the green runs; the approved bytes are staged
before the item-2 fix commit.
