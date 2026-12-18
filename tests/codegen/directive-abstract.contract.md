# Abstract selection directive emission code generation checks

Boundary: the built `codegen/.lake/build/bin/codegen` executable invoked through
`IO.Process.output` from the repository root over an embedded interface schema and operation
written into a temporary directory, writing a generated module to a fresh temporary output path;
a companion `GeneratedVocabulary` vocabulary module generated from the embedded schema and
compiled before the operation module; the emitted module's `gqlDocument` constant parsed with
`GraphQL.Language.parseLocated`; and the generated module compiled with `lean -o` and exercised
by an embedded assertion program importing and opening `GeneratedVocabulary` and run through
`lean --run`. The actor for generation and document assertions is a package consumer
invoking the built codegen executable; the actor for decoder assertions is a package consumer of
the generated `GeneratedAbstractDirectives` module. No scenario reaches a network, clock, or
external system; mocks and fakes are not needed because the boundary is the built executable,
the Lean compiler, and temporary directories only.

ABSTR1 and ABSTR2 are `red` at base revision
`77f23b602a6f787b2f6a45d9e725da974b4bbef3` (item 1's committed tip, also item 2's
pre-item-start revision): that revision accepts their operations and generates modules, but for
ABSTR1 emits unconditional bare common copies of fields selected only inside directive-bearing
covering inline fragments and covering spreads, omits the covering inline fragment from the
emitted document, and emits the narrowing spread's synthetic variant inline fragment without the
spread's directives; and for ABSTR2 drops nested directive-bearing inline fragments and spreads
inside a narrowing abstract selection, emitting bare variant fields instead. ABSTR3 is `red` at
revision `5a84eb6821e44d578eb2f670ea53c5c5c8885c6b` (the post-item-3 pre-fix tip, where custom
directive preservation is present): that revision accepts the operation and exits 0, but
merges repeated common response-key occurrences into one bare field carrying only the first
occurrence's directives, losing later custom directives and moving a conditional directive onto
a bare field (`77f23b6` predates custom directive preservation and refuses `@trace` at CLI exit
1, so it is not ABSTR3's nominated red revision). ABSTR4 is `red` at
`49ca82b2b6990ea528a7bac4d849afd50c362730` (the pre-fix tip after the ABSTR3 fix, where
ABSTR1/ABSTR2/ABSTR3 are green): covering inline/spread wrappers carrying directives around a
narrowing abstract selection lose the wrapper's directives and emit bare synthetic variant inline
fragments. ABSTR5 is `red` at `59ed17ddd73aeadc32b6b9cfc40cdd19437d3401` (where ABSTR1-ABSTR4
are green): a type receiving decode-only fields from suppressed covering narrowing plus an
unsuppressed narrowing whose selection yields no entries is marked emitted and Render falls back
to the merged fields, leaking the suppressed field as a bare unconditional synthetic variant.
Each scenario is drafted against the worktree and run against its nominated revision in an
isolated `git archive <revision> | tar -x` copy to record the assertion red, then run green on
the worktree after the abstract-emission fixes.

## Focused commands

From the repository root of the worktree, after the root and codegen builds
(`nix develop "path:$PWD" -c lake build` and
`nix develop "path:$PWD" -c lake -d codegen build`):

- Scenario check: `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckDirectiveAbstract.lean`

The check writes the scratch schema, operation, companion `GeneratedVocabulary` module,
generated module, oleans, and assertion program only into temporary directories; the vocabulary
module is generated from the scratch schema and compiled before the operation module. Repository:
the worktree root (repository root). Scenario and fixture paths:

- Check file (drafted from this record): `tests/codegen/CheckDirectiveAbstract.lean`
- Scratch schema and operation: embedded in the check and written into a temporary directory
  (no tracked fixture is written)
- Generated-module output: `GeneratedAbstractDirectives.lean` in the case's temporary directory,
  compiled to `GeneratedAbstractDirectives.olean` there
- Assertion program: `<tempdir>/assertion.lean` run with `lean --run` from that directory with
  `LEAN_PATH` containing the temporary directory, the repository root build, the http dependency
  build, and inherited entries (the `CheckSubscriptionOperation.lean` compile-and-run mechanics)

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

### ABSTR3 — repeated response-key occurrences on an abstract common field preserve each occurrence's directives without moving conditions onto a bare field (C2, C4)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractRepeatedFields` module.

Boundary: the codegen CLI over the `Node`/`AdminUser`/`GuestUser` interface schema with
`directive @trace(label: String!) on FIELD` added, and the scratch operation written to a
temporary directory:

```graphql
query AbstractRepeatedFields($showLabel: Boolean!) {
  node(id: "n1") {
    label @include(if: $showLabel)
    label
    id @trace(label: "a")
    id @trace(label: "b")
  }
}
```

requested name `AbstractRepeatedFields`, output `GeneratedAbstractRepeatedFields.lean` in a
fresh temporary directory; then the generated module compiled with `lean -o` and an embedded
`lean --run` assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_AbstractRepeatedFields`.
- Parsing the module's `gqlDocument` with `GraphQL.Language.parseLocated` yields exactly one
  operation definition named `some "AbstractRepeatedFields"` with variable definitions
  `showLabel` of non-null type `Boolean`.
- The `node` selection's direct field selections, in emitted order, are exactly:
  1. `__typename` with no directives;
  2. `label` with directives `[include(if: $showLabel)]`;
  3. `label` with no directives;
  4. `id` with directives `[trace(label: "a")]`;
  5. `id` with directives `[trace(label: "b")]`.
  Thus repeated response-key occurrences with distinct directive lists each emit one selection
  carrying their own directives; no single merged `label @include(if: $showLabel)` stands in for
  the unconditional occurrence, and neither `trace(label: "b")` nor the unconditional `label`
  is lost.
- There are no inline fragments, fragment spreads, or fragment definitions in the emitted
  document.
- The assertion program's decode results over response envelopes parsed from JSON:
  - decoding `{"data":{"node":{"__typename":"AdminUser","id":"n1","label":"Ada"}}}` yields a
    present `node` matching the `other` variant whose common object has
    `gql___typename = "AdminUser"`, `gql_id = "n1"`, and `gql_label = some "Ada"` (ordinary
    required `id` and ordinary nullable `label`, not presence wrappers);
  - decoding `{"data":{"node":{"__typename":"AdminUser","id":"n1","label":null}}}` yields a
    present `node` whose common object has `gql_label = none` and `gql_id = "n1"`;
  - decoding `{"data":{"node":{"__typename":"AdminUser","label":"Ada"}}}` fails to decode
    (required `id` missing);
  - decoding `{"data":{"node":{"__typename":"AdminUser","id":"n1"}}}` fails to decode
    (ordinary nullable `label` missing member).
  The assertion program exits 0 printing one `ok` line per assertion and the check exits 0.
- The generated module compiles with `lean -o` and produces its olean.

Relation binding: each emitted direct selection occurrence binds its own directive list to the
response key (including the unconditional occurrence and both custom occurrences), rather than
binding only the first occurrence's directives; the decoder assertions bind the merged decode
shape to the ordinary required `id` and ordinary nullable `label` types (condition merging
unchanged).

Reachability: `red` at `5a84eb6821e44d578eb2f670ea53c5c5c8885c6b`.

Base observation: at `5a84eb6821e44d578eb2f670ea53c5c5c8885c6b` the same invocation exits 0 and
writes the module, and its decoder assertions already hold, but the parsed `gqlDocument` fails
the relation binding: the merged common field emits one `label @include(if: $showLabel)`
selection (losing the unconditional `label` occurrence and moving the condition onto the merged
field) and one `id @trace(label: "a")` selection (losing `trace(label: "b")`), instead of the
five expected occurrences. At `77f23b6` the operation is refused earlier with the old
custom-directive diagnostic `directive @trace on id is not supported`, which is why the
nominated base for this scenario is `5a84eb6`.

Expected failure: the parsed-document AST assertions (the missing unconditional `label`
selection, the missing `trace(label: "b")` occurrence, and the merged conditional-only `label`),
while the CLI exit-status and decoder assertions pass.

### ABSTR4 — directive-bearing covering constructs wrapping a narrowing abstract selection keep the covering directive and suppress bare synthetic variants (C2, C4)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractCoveringNesting` module.

Boundary: the codegen CLI over the `Node`/`AdminUser`/`GuestUser` interface schema with
`directive @trace(label: String!) on FIELD | INLINE_FRAGMENT` added, and the scratch operation
written to a temporary directory:

```graphql
query AbstractCoveringNesting($wrapAdmin: Boolean!, $wrapSpread: Boolean!) {
  node(id: "n1") {
    ... on Node @include(if: $wrapAdmin) {
      ... on AdminUser {
        adminLevel
      }
    }
    ...NodeAdminSpread @include(if: $wrapSpread)
    ... on Node @trace(label: "wrap") {
      ... on GuestUser {
        guestSince
      }
    }
  }
}

fragment NodeAdminSpread on Node {
  ... on AdminUser {
    aliasLevel: adminLevel
  }
}
```

requested name `AbstractCoveringNesting`, output `GeneratedAbstractCoveringNesting.lean` in a
fresh temporary directory; then the generated module compiled with `lean -o` and an embedded
`lean --run` assertion program.

Then:

- The CLI exits 0 and writes the output file; the module declares the exact line
  `namespace Generated_AbstractCoveringNesting`.
- Parsing the module's `gqlDocument` with `GraphQL.Language.parseLocated` yields exactly one
  operation definition named `some "AbstractCoveringNesting"` with variable definitions
  `wrapAdmin`, `wrapSpread`, each of non-null type `Boolean`.
- The `node` selection's direct field selections (ignoring inline fragments and spreads) are
  exactly `__typename` with no directives; it has no bare `adminLevel`, `aliasLevel`, or
  `guestSince` direct selection.
- The `node` selection contains exactly two inline fragments, both with type condition
  `some "Node"`, in source order:
  1. directives exactly `[include(if: $wrapAdmin)]`, whose nested selections have no direct
     fields and exactly one inline fragment with type condition `some "AdminUser"`, no
     directives, whose nested direct field selections are exactly `adminLevel` with no
     directives (no fragment spreads);
  2. directives exactly `[trace(label: "wrap")]`, whose nested selections have no direct fields
     and exactly one inline fragment with type condition `some "GuestUser"`, no directives,
     whose nested direct field selections are exactly `guestSince` with no directives (no
     fragment spreads).
- The `node` selection contains exactly one fragment spread named `NodeAdminSpread` with no
  arguments and directives exactly `[include(if: $wrapSpread)]`.
- There are no synthetic top-level `AdminUser` or `GuestUser` inline fragments in the `node`
  selection (the only top-level inline fragments are the two `Node` wrappers above).
- The document's fragment definitions are exactly one definition named `NodeAdminSpread`; its
  direct field selections are empty and it contains exactly one inline fragment with type
  condition `some "AdminUser"`, no directives, whose nested direct field selections are exactly
  one field with alias `some "aliasLevel"`, field name `adminLevel`, no directives, and no
  selection set.
- The assertion program's decode results over response envelopes parsed from JSON:
  - decoding `{"data":{"node":{"__typename":"AdminUser","adminLevel":7,"aliasLevel":9}}}`
    yields a present `node` matching the `AdminUser` variant whose common object has
    `gql___typename = "AdminUser"` and whose specific object has
    `gql_adminLevel = .present 7` and `gql_aliasLevel = .present 9`;
  - decoding `{"data":{"node":{"__typename":"AdminUser"}}}` yields a present `node` matching the
    `AdminUser` variant with `gql_adminLevel = .omitted` and `gql_aliasLevel = .omitted`;
  - decoding `{"data":{"node":{"__typename":"GuestUser","guestSince":"2024"}}}` yields a
    present `node` matching the `GuestUser` variant whose specific object has
    `gql_guestSince = some "2024"` (ordinary nullable `Option String`, not presence);
  - decoding `{"data":{"node":{"__typename":"GuestUser","guestSince":null}}}` yields a present
    `node` matching the `GuestUser` variant with `gql_guestSince = none`;
  - decoding `{"data":{"node":{"__typename":"GuestUser"}}}` fails to decode (the ordinary
    nullable `guestSince` member is missing, distinguishing it from a presence wrapper).
  The assertion program exits 0 printing one `ok` line per assertion and the check exits 0.
- The generated module compiles with `lean -o` and produces its olean.

Relation binding: each covering wrapper's directive binds to that wrapper's emitted inline
fragment or spread at the `node` selection (`include(if: $wrapAdmin)` on the first `Node`
wrapper, `include(if: $wrapSpread)` on the `NodeAdminSpread` spread, `trace(label: "wrap")` on
the second `Node` wrapper); the nested `AdminUser`/`GuestUser` inline fragments bind inside those
wrappers and the `NodeAdminSpread` fragment definition; the absence of synthetic top-level
variant inline fragments and bare direct fields binds suppression of suppressed variants; the
decoder assertions bind the conditional presence states (`GqlPresence`) of `adminLevel` and
`aliasLevel` and the ordinary nullable state of `guestSince`.

Reachability: `red` at `49ca82b2b6990ea528a7bac4d849afd50c362730`.

Base observation: at `49ca82b2b6990ea528a7bac4d849afd50c362730` the same invocation exits 0 and
writes the module, and its decoder presence assertions already hold, but the parsed `gqlDocument`
fails the relation binding: the covering inline `@include` wrapper is omitted (its only child is
a narrowing inline fragment, which `abstractEntrySelections` did not recurse into), the
`@trace` wrapper is likewise omitted, the `NodeAdminSpread` spread is retained with
`@include(if: $wrapSpread)` beside a bare unconditional synthetic `AdminUser` variant, and bare
synthetic `AdminUser`/`GuestUser` inline fragments are emitted instead of the wrappers with
their nested narrowing selections. (The same defect exists at `5a84eb6`, where ABSTR3 is also
red; `49ca82b` is nominated so ABSTR1-ABSTR3 are green at ABSTR4's red revision.)

Expected failure: the parsed-document AST assertions (covering `Node` wrappers with their
directives and nested narrowing entries, spread wrapper, and absence of bare synthetic variant
inline fragments), while the CLI exit-status and decoder assertions pass.

### ABSTR5 — partial suppression: an unsuppressed narrowing with no emitted entries does not leak suppressed decode-only variant fields (C2)

Actor: a package consumer invoking the built codegen executable and a package consumer of the
generated `GeneratedAbstractPartialSuppression` and
`GeneratedAbstractPartialSuppressionIncluded` modules.

Boundary: the codegen CLI over the `Node`/`AdminUser`/`GuestUser` interface schema (no custom
directive needed) and two scratch operations written to temporary directories:

Sub-case A — literal-excluded companion:

```graphql
query AbstractPartialSuppression($wrapAdmin: Boolean!) {
  node(id: "n1") {
    ... on Node @include(if: $wrapAdmin) {
      ... on AdminUser {
        adminLevel
      }
    }
    ... on AdminUser {
      label @include(if: false)
    }
  }
}
```

requested name `AbstractPartialSuppression`, output `GeneratedAbstractPartialSuppression.lean`.

Sub-case B — literal-included companion with a distinct suppressed field:

```graphql
query AbstractPartialSuppressionIncluded($wrapAdmin: Boolean!) {
  node(id: "n1") {
    ... on Node @include(if: $wrapAdmin) {
      ... on AdminUser {
        suppressedLevel: adminLevel
      }
    }
    ... on AdminUser {
      adminLevel @include(if: true)
    }
  }
}
```

requested name `AbstractPartialSuppressionIncluded`, output
`GeneratedAbstractPartialSuppressionIncluded.lean`.

Then:

- Both CLI invocations exit 0 and write their output files; the modules declare the exact lines
  `namespace Generated_AbstractPartialSuppression` and
  `namespace Generated_AbstractPartialSuppressionIncluded` respectively.
- Sub-case A parsed document: exactly one operation named `some "AbstractPartialSuppression"`
  with variable definition `wrapAdmin` of non-null type `Boolean`; the `node` selection's direct
  field selections are exactly `__typename` with no directives and no bare `adminLevel` or
  `label`; it contains exactly one inline fragment with type condition `some "Node"` and
  directives exactly `[include(if: $wrapAdmin)]`, whose nested selections have no direct fields
  and exactly one inline fragment with type condition `some "AdminUser"`, no directives, whose
  nested direct field selections are exactly `adminLevel` with no directives; there is no
  synthetic top-level `AdminUser` inline fragment and no fragment spread or fragment definition.
- Sub-case A decoder assertions: decoding
  `{"data":{"node":{"__typename":"AdminUser","adminLevel":7}}}` yields a present `node`
  matching the `AdminUser` variant whose specific object has
  `gql_adminLevel = .present 7`; decoding `{"data":{"node":{"__typename":"AdminUser"}}}` yields
  the `AdminUser` variant with `gql_adminLevel = .omitted`.
- Sub-case B parsed document: exactly one operation named
  `some "AbstractPartialSuppressionIncluded"` with variable definition `wrapAdmin` of non-null
  type `Boolean`; the `node` selection's direct field selections are exactly `__typename` with
  no directives and no bare `adminLevel` or `suppressedLevel`; it contains exactly two inline
  fragments in source order:
  1. a `Node` wrapper with directives exactly `[include(if: $wrapAdmin)]`, no direct fields,
     and exactly one nested `AdminUser` inline fragment, no directives, whose nested direct
     field selections are exactly one field with alias `some "suppressedLevel"`, field name
     `adminLevel`, no directives, no selection set;
  2. a synthetic `AdminUser` inline fragment with no directives whose direct field selections
     are exactly `adminLevel` with no directives (no `suppressedLevel` field).
  There is no fragment spread or fragment definition.
- Sub-case B decoder assertions:
  - decoding `{"data":{"node":{"__typename":"AdminUser","adminLevel":7,"suppressedLevel":9}}}`
    yields a present `node` matching the `AdminUser` variant whose specific object has
    `gql_adminLevel = 7` (ordinary required `Int`) and
    `gql_suppressedLevel = .present 9`;
  - decoding `{"data":{"node":{"__typename":"AdminUser","adminLevel":7}}}` yields the
    `AdminUser` variant with `gql_adminLevel = 7` and `gql_suppressedLevel = .omitted`;
  - decoding `{"data":{"node":{"__typename":"AdminUser","suppressedLevel":9}}}` fails to
    decode (the ordinary required `adminLevel` member is missing).
- Both generated modules compile with `lean -o` and produce their oleans; each assertion program
  exits 0 printing one `ok` line per assertion and the check exits 0.

Relation binding: sub-case A binds the single `Node` wrapper directive `include(if: $wrapAdmin)`
to its nested `AdminUser` adminLevel occurrence and binds the absence of any top-level synthetic
`AdminUser` inline fragment or bare `adminLevel`; sub-case B binds the suppressed wrapper's
`suppressedLevel: adminLevel` occurrence inside the `Node` wrapper and the unsuppressed
`adminLevel` occurrence inside the synthetic `AdminUser` variant, and the decoder assertions
bind the `GqlPresence` state of `suppressedLevel` and the ordinary required `Int` state of
`adminLevel`.

Reachability: `red` at `59ed17ddd73aeadc32b6b9cfc40cdd19437d3401`.

Base observation: at `59ed17ddd73aeadc32b6b9cfc40cdd19437d3401` the unsuppressed narrowing's
selection yields no entries (its only field is literal-excluded), yet the variant is marked
emitted with empty entries and Render falls back to merged fields, so sub-case A emits a bare
top-level synthetic `... on AdminUser { adminLevel }` variant alongside the `Node @include`
wrapper; the CLI exits 0 and decoder presence already holds. Sub-case B assertions hold at that
revision (its unsuppressed selection yields entries). The scenario fails at sub-case A's
AST assertions.

Expected failure: sub-case A's parsed-document AST assertions (top-level synthetic `AdminUser`
inline fragment present and `node` inline-fragment count two instead of one), while CLI exit
status and decoder assertions pass.

## Approval and pinning

The scenario check is drafted from this record into
`tests/codegen/CheckDirectiveAbstract.lean` without editing approved scenario semantics. A
scaffolding repair (helper, import, embedded schema/operation text, assertion-program compilation
mechanics) is re-run after each repair; a change to actor, boundary, observable outcome,
reachability, expected failure, or relation binding is a decision revision to this record. The
check is run against an isolated
`git archive 77f23b602a6f787b2f6a45d9e725da974b4bbef3 | tar -x` copy for ABSTR1/ABSTR2 reds and
against an isolated
`git archive 5a84eb6821e44d578eb2f670ea53c5c5c8885c6b | tar -x` copy for the ABSTR3 red (where
ABSTR1/ABSTR2 are asserted green and ABSTR3 assertion-red), against an isolated
`git archive 49ca82b2b6990ea528a7bac4d849afd50c362730 | tar -x` copy for the ABSTR4 red (where
ABSTR1/ABSTR2/ABSTR3 are asserted green and ABSTR4 assertion-red), against an isolated
`git archive 59ed17ddd73aeadc32b6b9cfc40cdd19437d3401 | tar -x` copy for the ABSTR5 red (where
ABSTR1-ABSTR4 are asserted green and ABSTR5 assertion-red), and against the fixed worktree to
record the green runs; the approved bytes are staged before the item commit.
