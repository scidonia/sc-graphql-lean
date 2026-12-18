# Tracked codegen fixture/check coverage and refusal observation

Boundary: the tracked fixture/check pairs under `fixtures/codegen/` and `tests/codegen/`. The
repository's own check idiom is the detector: Lean check files run through the flake dev shell,
driving the built `codegen/.lake/build/bin/codegen` executable and the compiled tracked
`fixtures/codegen/Generated*.lean` modules, printing one result per case and exiting nonzero on
a mismatch. The actor for the three generated-module pairs is a package consumer of the
generated module; the actor for the refusal observation is a package consumer invoking the
built codegen executable. No check reaches a network, clock, or external service.

Classification (each pair): `new surface`. Nominated base: `43986b0` (item 2's committed tip on
`wi/g3`). No isolated red is reconstructed: the intended boundaries are genuinely absent at
`43986b0`, so the base observations below replace a pre-fix red run, and the approved contracts
are pinned green on the final worktree bytes.

## Focused commands

The codegen check recipe from `AGENTS.md`: build the root library and the codegen package, then
compile the pair's tracked shared vocabulary module into a directory `<dir>` on `LEAN_PATH`,
compile the pair's tracked operation module into that directory with `<dir>` on `LEAN_PATH`, and
run the check with `<dir>`, the root build, and the http dependency build on `LEAN_PATH`. For the
refusal pair only the built
executable is needed, so no generated module is compiled.

- Prerequisites: `nix develop "path:$PWD" -c lake build` and
  `nix develop "path:$PWD" -c lake -d codegen build`
- Compile a tracked vocabulary module into `<dir>`:
  `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean -o <dir>/GeneratedSchema.olean fixtures/codegen/GeneratedSchema.lean`
  (likewise `GeneratedSubscriptionSchema` for EventAdded and `GeneratedGitHubSchema` for the
  GitHub pairs; the event-schema pairs use `GeneratedSchema`)
- Compile a tracked operation module into `<dir>`:
  `LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean -o <dir>/GeneratedAnonymousEvent.olean fixtures/codegen/GeneratedAnonymousEvent.lean`
  (likewise `GeneratedSelectedOperation` and `GeneratedEventAdded` for their pairs)
- Run each check:
  `LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckAnonymousEvent.lean`
- Run the tracked refusal check:
  `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckRefusalObservation.lean`

### ANONPAIR1 — anonymous single-operation fixture/check pair

Boundary: the tracked `fixtures/codegen/anonymous_event.graphql` operation,
`fixtures/codegen/GeneratedAnonymousEvent.lean` generated module, and
`tests/codegen/CheckAnonymousEvent.lean` check. Actor: a package consumer of the generated
`AnonymousEvent` module.

Then (the check's `AE1` and `AE2` cases, exiting nonzero if either fails):

- `AE1`: the tracked module declares the exact line `namespace Generated_AnonymousEvent`; its
  `Generated_AnonymousEvent.gqlDocument` constant equals
  `query {\n  event(id: "e1", until: "2024-01-01T00:00:00Z") {\n    id\n    title\n    status\n  }\n}`;
  `(Generated_AnonymousEvent.gqlDocument ++ "\n").toUTF8` equals the tracked
  `fixtures/codegen/anonymous_event.graphql` bytes; and parsing the constant with
  `GraphQL.Language.parseLocated` yields exactly one operation definition whose `name` is
  `none`, whose `operationType` is `query`, and whose root response keys contain `event`.
- `AE2`: `GqlDecode_AnonymousEvent` applied to
  `{"data":{"event":{"id":"e1","title":"Launch","status":"LIVE"}}}` yields present response
  data, a present `event` whose `id` is `e1`, `title` is `Launch`, and `status` is the emitted
  `LIVE` enum variant.

Classification: `new surface`. Base observation — absence evidence: at `43986b0` none of
`fixtures/codegen/anonymous_event.graphql`, `fixtures/codegen/GeneratedAnonymousEvent.lean`, and
`tests/codegen/CheckAnonymousEvent.lean` exists in the tracked tree, and no tracked fixture or
check covers an anonymous single-operation document. Detector-validity control: the same
detector — a check file over a compiled tracked generated module — finds and passes an existing
pair at `43986b0`: `fixtures/codegen/GeneratedEvent.lean` with
`tests/codegen/CheckEvent.lean` (listed among the ten pairs green at every item boundary so
far), and `VT22` in `tests/codegen/Check.lean` enumerates and compiles every tracked
`Generated*.lean` module. Equivalent-exposure check: at `43986b0` no tracked pair covers an
anonymous single-operation document under any other name; the nearest equivalent is `ANON1` in
`tests/codegen/CheckOperationSelection.lean`, which writes a scratch operation document into a
temporary directory against the tracked schema and is not a tracked fixture/check pair.
Pinned-green acceptance: the observed green run of
`tests/codegen/CheckAnonymousEvent.lean` on the final worktree bytes at the item-3 verify step
is this contract's pinned green run; pass 2 re-runs the full pinned union including it.

Focused command: the `GeneratedAnonymousEvent` commands under `## Focused commands`.

### SELPAIR1 — multi-operation selection fixture/check pair

Boundary: the tracked `fixtures/codegen/multi_operation.graphql` document,
`fixtures/codegen/GeneratedSelectedOperation.lean` generated module, and
`tests/codegen/CheckSelectedOperation.lean` check. Actor: a package consumer of the generated
`SelectedOperation` module.

Then (the check's `SO1` and `SO2` cases, exiting nonzero if either fails):

- `SO1`: the tracked `fixtures/codegen/multi_operation.graphql` parses to operations whose
  declared names include `some "SelectedOperation"` and `some "OtherOperation"`; the tracked
  module declares the exact line `namespace Generated_SelectedOperation`; its
  `Generated_SelectedOperation.gqlDocument` constant equals
  `query SelectedOperation {\n  event(id: "e1", until: "2024-01-01T00:00:00Z") {\n    id\n    title\n  }\n}`;
  and parsing the constant with `GraphQL.Language.parseLocated` yields exactly one operation
  definition named `some "SelectedOperation"` whose `operationType` is `query`, whose root
  response keys contain `event`, and whose root response keys do not contain `users`.
- `SO2`: `GqlDecode_SelectedOperation` applied to
  `{"data":{"event":{"id":"e1","title":"Launch"}}}` yields present response data, a present
  `event` whose `id` is `e1` and `title` is `Launch`.

Classification: `new surface`. Base observation — absence evidence: at `43986b0` none of
`fixtures/codegen/multi_operation.graphql`,
`fixtures/codegen/GeneratedSelectedOperation.lean`, and
`tests/codegen/CheckSelectedOperation.lean` exists in the tracked tree, and no tracked fixture
or check covers selecting one operation from a multi-operation document. Detector-validity
control: the same detector — a check file over a compiled tracked generated module — finds and
passes an existing pair at `43986b0`: `fixtures/codegen/GeneratedEvent.lean` with
`tests/codegen/CheckEvent.lean`, and `VT22` in `tests/codegen/Check.lean` enumerates and
compiles every tracked `Generated*.lean` module. Equivalent-exposure check: at `43986b0` no
tracked pair covers a multi-operation document under any other name; the nearest equivalent is
`SELECT1` in `tests/codegen/CheckOperationSelection.lean`, which writes a two-named-query scratch
document into a temporary directory and is not a tracked fixture/check pair. Pinned-green
acceptance: the observed green run of `tests/codegen/CheckSelectedOperation.lean` on the final
worktree bytes at the item-3 verify step is this contract's pinned green run; pass 2 re-runs
the full pinned union including it.

Focused command: the `GeneratedSelectedOperation` commands under `## Focused commands`.

### SUBPAIR1 — subscription fixture/check pair

Boundary: the tracked `fixtures/codegen/subscription_schema.graphql` schema,
`fixtures/codegen/event_added.graphql` subscription operation,
`fixtures/codegen/GeneratedEventAdded.lean` generated module, and
`tests/codegen/CheckEventAdded.lean` check. Actor: a package consumer of the generated
`EventAdded` module.

Then (the check's `EA1` and `EA2` cases, exiting nonzero if either fails):

- `EA1`: the tracked module declares the exact line `namespace Generated_EventAdded`; its
  `Generated_EventAdded.gqlDocument` constant equals
  `subscription EventAdded($status: EventStatus!) {\n  eventAdded(status: $status) {\n    id\n    title\n    status\n  }\n}`;
  `(Generated_EventAdded.gqlDocument ++ "\n").toUTF8` equals the tracked
  `fixtures/codegen/event_added.graphql` bytes; and parsing the constant with
  `GraphQL.Language.parseLocated` yields exactly one operation definition named
  `some "EventAdded"` whose `operationType` is `subscription`, and whose root response keys
  contain `eventAdded`.
- `EA2`: `GqlDecode_EventAdded` applied to
  `{"data":{"eventAdded":{"id":"e1","title":"Launch","status":"LIVE"}}}` yields present
  response data, a present `eventAdded` whose `id` is `e1`, `title` is `Launch`, and `status`
  is the emitted `LIVE` enum variant; and `GqlEncodeVariables_EventAdded` applied to the
  variables structure whose `gql_status` field is the emitted `SCHEDULED` variant yields JSON
  parsed to an object with exactly one member `status` carrying `"SCHEDULED"`.

Classification: `new surface`. Base observation — absence evidence: at `43986b0` none of
`fixtures/codegen/subscription_schema.graphql`, `fixtures/codegen/event_added.graphql`,
`fixtures/codegen/GeneratedEventAdded.lean`, and `tests/codegen/CheckEventAdded.lean` exists in
the tracked tree, and no tracked fixture or check covers a subscription operation against a
tracked schema. Detector-validity control: the same detector — a check file over a compiled
tracked generated module — finds and passes an existing pair at `43986b0`:
`fixtures/codegen/GeneratedEvent.lean` with `tests/codegen/CheckEvent.lean`, and `VT22` in
`tests/codegen/Check.lean` enumerates and compiles every tracked `Generated*.lean` module.
Equivalent-exposure check: at `43986b0` no tracked pair covers a subscription operation under
any other name; the nearest equivalent is `VT21` in `tests/codegen/Check.lean`, which derives a
subscription schema in a temporary directory from embedded schema text and writes a scratch
operation there, so it is not a tracked fixture/check pair and does not expose
`fixtures/codegen/subscription_schema.graphql` or `fixtures/codegen/event_added.graphql`.
Pinned-green acceptance: the observed green run of `tests/codegen/CheckEventAdded.lean` on the
final worktree bytes at the item-3 verify step is this contract's pinned green run; pass 2
re-runs the full pinned union including it.

Focused command: the `GeneratedEventAdded` commands under `## Focused commands`.

### REFTRACK1 — tracked missing-operation refusal observation

Boundary: `tests/codegen/CheckRefusalObservation.lean` driving the built
`codegen/.lake/build/bin/codegen` executable from the repository root over the tracked
`fixtures/codegen/schema.graphql` and `fixtures/codegen/multi_operation.graphql`, writing to
fresh temporary output paths. Actor: a package consumer invoking the built codegen executable.

Then (the check's `REFUSE-TRACKED1` case, exiting nonzero if any assertion fails):

- The refusal invocation requests `NoSuchOperation` over the tracked schema and multi-operation
  fixture with a fresh temporary output path: it exits nonzero, writes no output file, emits
  exactly one nonempty stderr line, and that diagnostic line contains both
  `declares no operation named` and `NoSuchOperation`.
- The affirmative control in the same run invokes the same executable over the same tracked
  fixtures with the valid requested name `SelectedOperation` and a distinct fresh temporary
  output path: it exits 0, creates its output file, and the written module's text declares the
  exact line `namespace Generated_SelectedOperation`, proving the `pathExists` detector finds a
  written output when one should exist.

Classification: `new surface`. Base observation — absence evidence: at `43986b0` neither
`tests/codegen/CheckRefusalObservation.lean` nor `fixtures/codegen/multi_operation.graphql`
exists in the tracked tree, and no tracked check observes the refusal against a tracked
multi-operation fixture. Detector-validity control: the same detector — a check file invoking
the built executable over tracked schema and operation fixtures — finds and passes an existing
pair at `43986b0`: `fixtures/codegen/GeneratedEvent.lean` with
`tests/codegen/CheckEvent.lean` (green at every item boundary so far), and
`tests/codegen/Check.lean` invokes the built executable over tracked fixtures in its generation
cases. Equivalent-exposure check: at `43986b0` no tracked fixture/check pair observes a missing
requested operation name over a tracked operation fixture under any other name; item 1's
`REFUSE1` in `tests/codegen/CheckOperationSelection.lean` uses a scratch temp-dir
two-operation document, not a tracked pair, and does not substitute for the tracked boundary.
Relation to `REFUSE1` (C3): `REFUSE1` carries the assertion red at `3a1e9f9` against scratch
inputs, while `REFTRACK1` re-pins the same observable — same CLI boundary, same detector —
against the tracked multi-operation fixture as the persisted tracked regression guard.
Pinned-green acceptance: the observed green run of `tests/codegen/CheckRefusalObservation.lean`
on the final worktree bytes at the item-3 verify step is this contract's pinned green run; pass
2 re-runs the full pinned union including it.

Focused command: the `CheckRefusalObservation` command under `## Focused commands`.
