# Executable directive refusal code generation checks

Boundary: the built `codegen/.lake/build/bin/codegen` executable invoked through
`IO.Process.output` from the repository root over schemas derived from the tracked
`fixtures/codegen/schema.graphql` (and one scratch schema reproducing the outside-spec
experimental-directive document) and scratch operation documents written into a temporary
directory, writing to fresh temporary output paths. The actor is a package consumer invoking the
built codegen executable, observing exit status, stderr diagnostic lines, and whether the output
path exists. Each refusal invocation has an affirmative control in the same run over the same
schema with a valid operation that exits 0 and creates its output file, proving the
`pathExists` detector finds a written output when one should exist. No scenario reaches a
network, clock, or external system; mocks and fakes are not needed because the boundary is the
built executable and temporary directories only.

All four scenarios are `red` at base revision
`77f23b602a6f787b2f6a45d9e725da974b4bbef3` (item 1's committed tip): the base generator refuses
`@defer`/`@stream` and unsupported placements with old diagnostics that lack the shape-changing
and placement wording, and it does not pre-scan unselected fragment definitions. The scenarios
are drafted against the worktree and run against that base revision in an isolated
`git archive 77f23b602a6f787b2f6a45d9e725da974b4bbef3 | tar -x` copy to record the assertion
red, then run green on the worktree.

## Focused commands

From the repository root of the worktree, after the root and codegen builds
(`nix develop "path:/home/maren/.omp/agent/work-dag/sc-graphql-lean/G4" -c lake build` and
`nix develop "path:/home/maren/.omp/agent/work-dag/sc-graphql-lean/G4" -c lake -d codegen build`):

- Scenario check: `LEAN_PATH="$PWD/.lake/build/lib/lean" nix develop "path:/home/maren/.omp/agent/work-dag/sc-graphql-lean/G4" -c lean --run tests/codegen/CheckDirectiveRefusal.lean`

The check writes derived schemas, scratch operations, and temporary outputs only into temporary
directories. Repository: `/home/maren/.omp/agent/work-dag/sc-graphql-lean/G4`. Scenario and
fixture paths:

- Check file (drafted from this record): `tests/codegen/CheckDirectiveRefusal.lean`
- Tracked schema input: `fixtures/codegen/schema.graphql` (read, never written; derived schemas
  are inserted in temporary files by textual replacement that refuses a no-op or unchanged
  replacement)
- Outside-spec reference fixture (read or reproduced in a scratch schema/operation, never
  written): `fixtures/codegen-corpus/tla/noPropagation.graphql`
- Temporary outputs: fresh paths named per case under `IO.FS.withTempDir`, never an existing
  fixture

## Derived schemas

- **Defer/stream schema**: the tracked schema with the two declarations inserted immediately
  after the tracked `@skip` declaration line:

  ```graphql
  directive @defer(if: Boolean = true, label: String) on FRAGMENT_SPREAD | INLINE_FRAGMENT
  directive @stream(if: Boolean = true, label: String, initialCount: Int = 0) on FIELD
  ```

- **Subscription defer/stream schema**: the defer/stream schema further derived by inserting
  `type Subscription { eventAdded(status: EventStatus!): Event }` before `type Mutation {`
  (the `CheckSubscriptionOperation.lean` derivation, refusing a no-op replacement).

- **Placement schema**: the tracked schema with its `@include` declaration line replaced by
  `directive @include(if: Boolean!) on QUERY | FRAGMENT_DEFINITION | FIELD | FRAGMENT_SPREAD | INLINE_FRAGMENT`.

- **Variable-directive schema**: the tracked schema with
  `directive @keep on VARIABLE_DEFINITION` inserted after the tracked `@skip` declaration line.

- **Outside-spec schema**: a scratch schema text with no directive declarations:

  ```graphql
  type Query {
    version: String!
    user: User
  }

  type User {
    id: ID!
    bestFriend: User!
  }
  ```

## Scenarios

### DEFER1 — `@defer` on a spread and an inline fragment is refused with the shape-changing diagnostic (C5)

Actor: a package consumer invoking the built codegen executable.

Boundary: the CLI over the defer/stream schema and a scratch operation written to a temporary
directory:

```graphql
query DeferredSelection {
  user(id: "u1") {
    ...FieldsWithDefer @defer(label: "spread")
    ... on User @defer(label: "inline") {
      name
    }
    nickname @stream(initialCount: 1)
  }
}

fragment FieldsWithDefer on User {
  id
}
```

requested name `DeferredSelection`, output a fresh temporary path; an affirmative control
invokes the same CLI over the same schema with a valid operation
`query DeferredControl { user(id: "u1") { id } }`, requested `DeferredControl`, and a distinct
fresh temporary output path.

Then:

- The refusal invocation exits nonzero, its stderr has exactly one nonempty diagnostic line, and
  that line contains `@defer` and `shape-changing directive`; the refused output path does not
  exist. The first shape-changing directive in source order is the `@defer` on the spread, so
  the diagnostic names `@defer`.
- The affirmative control exits 0 and creates its output file.
- The check exits 0.

Relation binding: the refusal diagnostic's directive name `@defer` and phrase
`shape-changing directive` bind the observed stderr to the `@defer` application in the operated
selection; the control's `pathExists` result binds the detector to a real written output.

Reachability: `red`.

Base observation: at `77f23b6` the invocation already exits nonzero and writes no output, but the
diagnostic lacks `shape-changing directive` and `@defer` (the base generator refuses the
directive through its old "only a variable-controlled @include or @skip is supported"/directive-
placement diagnostics), so the diagnostic-content assertion fails at its own assertion while the
exit/nonzero/no-output assertions pass.

Expected failure: the diagnostic-content assertion (nonempty single line containing `@defer`
and `shape-changing directive`).

### STREAM1 — `@stream` on a field, including in an unselected fragment, is refused with the shape-changing diagnostic (C5)

Actor: a package consumer invoking the built codegen executable.

Boundary: the CLI over the defer/stream schema in two refusal invocations with fresh temporary
output paths, plus an affirmative control over the same schema:

(a) a scratch operation applying `@stream` to a field:

```graphql
query StreamedField {
  user(id: "u1") {
    id
    friends @stream(initialCount: 1) {
      id
    }
  }
}
```

requested `StreamedField`; and

(b) a multi-operation document whose selected operation does not reach the fragment carrying
`@stream`:

```graphql
query StreamedSelected {
  user(id: "u1") {
    id
  }
}

query OtherOperation {
  user(id: "u1") {
    ...StreamingFragment
  }
}

fragment StreamingFragment on User {
  friends @stream(initialCount: 1) {
    id
  }
}
```

requested `StreamedSelected`; the affirmative control invokes the CLI over the same schema with
`query StreamedControl { user(id: "u1") { id } }`, requested `StreamedControl`, and a distinct
fresh temporary output path.

Then:

- Invocation (a) exits nonzero, its stderr has exactly one nonempty diagnostic line containing
  `@stream` and `shape-changing directive`, and its output path does not exist.
- Invocation (b) exits nonzero, its stderr has exactly one nonempty diagnostic line containing
  `@stream` and `shape-changing directive`, and its output path does not exist; the unselected
  fragment carrying `@stream` is still refused by the upfront scan.
- The affirmative control exits 0 and creates its output file.
- The check exits 0.

Relation binding: each refusal diagnostic's directive name `@stream` and phrase
`shape-changing directive` bind the observed stderr to the `@stream` application in the operated
field selection (a) or unselected fragment selection (b); the control's `pathExists` result binds
the detector to a real written output.

Reachability: `red`.

Base observation: at `77f23b6` invocation (a) exits nonzero with the old generic directive
diagnostic lacking `shape-changing directive` and `@stream` (so its diagnostic assertion fails);
invocation (b) exits 0 and writes output because the base generator does not scan unselected
fragment definitions (so its refusal exit-status assertion fails). The control already holds.

Expected failure: invocation (a)'s diagnostic-content assertion and invocation (b)'s nonzero-exit
assertion.

### SUBDF1 — `@defer` in a subscription operation is refused with the shape-changing diagnostic (C5)

Actor: a package consumer invoking the built codegen executable.

Boundary: the CLI over the subscription defer/stream schema and a scratch subscription operation
written to a temporary directory:

```graphql
subscription SubscribeWithDefer($status: EventStatus!) {
  eventAdded(status: $status) {
    ... on Event @defer(label: "sub") {
      id
    }
  }
}
```

requested `SubscribeWithDefer`, output a fresh temporary path; an affirmative control invokes
the same CLI over the same schema with the subscription operation

```graphql
subscription SubscribeControl($status: EventStatus!) {
  eventAdded(status: $status) {
    id
  }
}
```

requested `SubscribeControl`, and a distinct fresh temporary output path.

Then:

- The refusal invocation exits nonzero, its stderr has exactly one nonempty diagnostic line
  containing `@defer` and `shape-changing directive`, and its output path does not exist.
- The affirmative control exits 0 and creates its output file declaring the exact line
  `namespace Generated_SubscribeControl`.
- The check exits 0.

Relation binding: the refusal diagnostic's `@defer` and `shape-changing directive` bind the
observed stderr to the `@defer` application inside the subscription selection; the control's
output namespace line and `pathExists` result bind the detector to a genuine generated module.

Reachability: `red`.

Base observation: at `77f23b6` the invocation exits nonzero and writes no output, but the old
diagnostic (`an inline fragment carries a directive; directives on an inline fragment are not
supported`) lacks `shape-changing directive` and `@defer`, so the diagnostic-content assertion
fails at its own assertion.

Expected failure: the diagnostic-content assertion.

### PLACE1 — unsupported operation/fragment-definition placements are refused with placement diagnostics; variable-definition and outside-spec validation refusals are preserved (C6)

Actor: a package consumer invoking the built codegen executable.

Boundary: the CLI over the placement schema (for operation-level and fragment-definition
`@include`), the variable-directive schema (for a directive on an operation variable
definition), and the outside-spec schema with the outside-spec operation, each writing to a
fresh temporary output path; one affirmative control over the placement schema:

- Operation placement invocation:

  ```graphql
  query OperationInclude @include(if: true) {
    user(id: "u1") {
      id
    }
  }
  ```

  requested `OperationInclude`.

- Fragment-definition placement invocation:

  ```graphql
  query FragmentInclude {
    user(id: "u1") {
      ...IncludedFragment
    }
  }

  fragment IncludedFragment on User @include(if: true) {
    id
  }
  ```

  requested `FragmentInclude`.

- Variable-definition invocation over the variable-directive schema:

  ```graphql
  query VariableDirective($id: ID! @keep) {
    user(id: $id) {
      id
    }
  }
  ```

  requested `VariableDirective`.

- Outside-spec invocation over the outside-spec schema and operation:

  ```graphql
  query @experimental_disableErrorPropagation {
    version
    user {
      id
      bestFriend {
        id
      }
    }
  }
  ```

  requested name `ExperimentalDisable` (the operation is anonymous).

- Affirmative control over the placement schema:
  `query PlacementControl { user(id: "u1") { id } }`, requested `PlacementControl`, distinct
  fresh output path.

Then:

- Operation placement invocation exits nonzero, stderr has exactly one nonempty line containing
  `@include is not supported at the operation placement`, and the output path does not exist.
- Fragment-definition placement invocation exits nonzero, stderr has exactly one nonempty line
  containing `@include is not supported at the fragment definition placement`, and the output
  path does not exist.
- Variable-definition invocation exits nonzero, stderr has exactly one nonempty line containing
  `variable $id carries a directive; directives on variable definitions are not supported`, and
  the output path does not exist.
- Outside-spec invocation exits nonzero, stderr contains `operation validation failed` and
  `experimental_disableErrorPropagation`, and the output path does not exist; the validation
  error's `repr` spans multiple lines, so the directive name may appear on a later line and this
  validation refusal carries no single-line or same-line co-occurrence requirement. No codegen
  special case is reached because validation refuses the unknown outside-spec directive first.
  (The single-nonempty-line requirement above applies to the codegen model refusals, whose CLI
  path prints one `error: <message>` line.)
- The affirmative control exits 0 and creates its output file, proving the `pathExists`
  detector finds a written output.
- The check exits 0.

Relation binding: each refusal diagnostic's exact message binds the observed refusal to the
specific directive and placement (operation node, fragment-definition node, variable-definition
node, or validation layer for the unknown outside-spec operation directive); the control's
`pathExists` result binds the detector to a real written output.

Reachability: `red`.

Base observation: at `77f23b6` the operation-placement invocation already exits nonzero and
writes no output, but its diagnostic is the old
`the operation carries a directive; operation-level directives are not supported`, which lacks
`@include is not supported at the operation placement`; the fragment-definition placement
invocation's old diagnostic lacks `@include is not supported at the fragment definition
placement`; the variable-definition refusal already holds with the same wording; the outside-spec
validation refusal already holds with the validation diagnostic. The placement diagnostic
assertions fail at their own assertions.

Expected failure: the operation-placement and fragment-definition placement diagnostic-content
assertions.

## Approval and pinning

The scenario check is drafted from this record into
`tests/codegen/CheckDirectiveRefusal.lean` without editing approved scenario semantics. A
scaffolding repair (helper, import, schema derivation, affirmative-control plumbing) is re-run
after each repair; a change to actor, boundary, observable outcome, reachability, expected
failure, or relation binding is a decision revision to this record. The check is run against an
isolated `git archive 77f23b602a6f787b2f6a45d9e725da974b4bbef3 | tar -x` copy to record each
assertion red, and against the worktree to record the green run; the approved bytes are staged
before the item commit.
