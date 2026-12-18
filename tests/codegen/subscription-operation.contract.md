# Subscription operation generation

Boundary: the built `codegen/.lake/build/bin/codegen` executable through the `operation`
subcommand with vocabulary module `GeneratedSubscriptionSchema` from the repository root over a
subscription schema derived from the tracked `fixtures/codegen/schema.graphql` by inserting
`type Subscription { eventAdded(status: EventStatus!): Event }` before `type Mutation {`, and a
scratch subscription document written into a temporary directory, writing
`GeneratedOnEventAdded.lean` to a fresh temporary output path. The round-trip scenario also
generates and compiles a companion `GeneratedSubscriptionSchema` vocabulary module from the
derived schema with `fixtures/codegen/scalar-mapping.json` and compiles it before the operation
module. The actor is a package consumer invoking the executable and, for the round-trip
scenario, a package consumer of the generated module. The observable output is the CLI exit
status, the presence of the written module, the module's exact namespace declaration line, its
emitted `gqlDocument` parsed with `GraphQL.Language.parseLocated`, and the decoded and encoded
values of the generated module observed by a compiled assertion program run through `lean --run`.

A subscription operation generates like a query through the CLI: the document
`subscription OnEventAdded($status: EventStatus!) { eventAdded(status: $status) { id status title } }`
requested as `OnEventAdded` produces a module declaring `namespace Generated_OnEventAdded` whose
emitted document is that subscription operation. The generated module's decoder round-trips a
response envelope and its variable encoder emits the exact wire JSON for the enum variable.

## Focused command

- `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckSubscriptionOperation.lean`

### SUB1 — a subscription operation generates like a query through the CLI

Boundary action: the codegen executable is invoked once over the derived subscription schema and
the scratch subscription document, requested as `OnEventAdded`, with
`GeneratedOnEventAdded.lean` written to a fresh temporary output path.

Then: the invocation exits 0 and writes the output file; the module text declares the exact line
`namespace Generated_OnEventAdded`; and the module's `gqlDocument` string parses to exactly one
operation definition whose `name` is `some "OnEventAdded"` and whose `operationType` is
`subscription`, with root response key `eventAdded`.

### RT1 — the generated subscription module's decoder and variable encoder round-trip

Boundary action: the scenario performs these steps: the codegen executable produces the
companion `GeneratedSubscriptionSchema.lean` vocabulary module from the derived schema with
`fixtures/codegen/scalar-mapping.json` and produces `GeneratedOnEventAdded.lean` against
`GeneratedSubscriptionSchema`; the check compiles `GeneratedSubscriptionSchema.lean` first with
a spawned `lean -o <tempdir>/GeneratedSubscriptionSchema.olean`, then compiles
`GeneratedOnEventAdded.lean` with `<tempdir>`, the root build, and the http dependency build on
`LEAN_PATH`; and the check writes an embedded assertion program importing and opening
`GeneratedSubscriptionSchema` into the temporary directory and spawns `lean --run` on it with
the temporary directory, the repository root build, and the http dependency build on `LEAN_PATH`.

Then: the spawned assertion run exits 0 and prints one `ok` result per assertion; the decoder
`GqlDecode_OnEventAdded` applied to the response JSON
`{"data":{"eventAdded":{"id":"e1","title":"Launch","status":"LIVE"}}}` yields a present
`eventAdded` whose `id` is `"e1"`, `title` is `"Launch"`, and `status` is the emitted enum's
`LIVE` variant; and the variable encoder `GqlEncodeVariables_OnEventAdded` applied to the
variables structure whose `status` field is the `SCHEDULED` variant yields the JSON object whose
exactly-one member is `status` carrying `"SCHEDULED"`. The assertion program derives the enum
constructor spellings from the emitted vocabulary module's `GqlEnum_EventStatus` inductive
declaration.
