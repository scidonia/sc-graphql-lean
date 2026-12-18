# Operation selection and anonymous documents

Boundary: one invocation of the built `codegen/.lake/build/bin/codegen` executable through the
`operation` subcommand with vocabulary module `GeneratedSchema` from the repository root over
the tracked schema `fixtures/codegen/schema.graphql` and a scratch operation document written
into a temporary directory, writing to a fresh temporary output path. The actor is a package
consumer invoking the executable. The generated module's namespace declaration line and its
emitted `gqlDocument` string, parsed with `GraphQL.Language.parseLocated`, are the observable
output.

An anonymous single-operation document generates under the requested operation name: the
namespace and generated identifiers carry the requested name, while the emitted `gqlDocument`
is an anonymous operation definition. A document with several named operations generates the
selected one by name. A missing requested operation name in a multi-operation document is
refused with a diagnostic and no output written. A document with an ambiguous operation choice
— several anonymous operations, or an anonymous operation alongside named operations — is
refused with a diagnostic and no output written.

## Focused command

- `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckOperationSelection.lean`

### ANON1 — an anonymous single-operation document generates under the requested name

Boundary action: the codegen executable is invoked once over the tracked schema and a scratch
anonymous query — `query { event(id: "e1", until: "2024-01-01T00:00:00Z") { id } }`, with no
operation name — requested as `AnonymousEvent`, with a fresh temporary output path.

Then: the invocation exits 0 and writes the output file; the module text declares the exact line
`namespace Generated_AnonymousEvent`; and the module's `gqlDocument` string parses to a document
with exactly one operation definition whose `name` is `none` and whose `operationType` is
`query`, with root response key `event`.

### SELECT1 — several named operations generate the selected one by name

Boundary action: the codegen executable is invoked once over the tracked schema and a scratch
document declaring two named queries — `query FirstEvent { event(id: "e1", until: "2024-01-01T00:00:00Z") { id } }`
and `query SecondEvent { users { id } }` — requested as `FirstEvent`, with a fresh temporary
output path.

Then: the invocation exits 0 and writes the output file; the module text declares the exact line
`namespace Generated_FirstEvent`; and the module's `gqlDocument` string parses to exactly one
operation definition named `some "FirstEvent"` whose selection's root response keys contain
`event` and do not contain `users`.

### REFUSE1 — a missing requested operation name in a multi-operation document is refused, no output

Boundary action: the codegen executable is invoked once over the tracked schema and the same
two-named-query scratch document as SELECT1, requested as `NoSuchOperation`, with a fresh
temporary output path. In the same run, an affirmative control invokes the executable over the
same document with the valid requested name `FirstEvent` and a distinct fresh output path.

Then: the refusal invocation exits nonzero, writes no output file, and its stderr contains
`declares no operation named` and the requested name `NoSuchOperation`; the control invocation
exits 0 and creates its output file, proving the `pathExists` detector finds the boundary before
the refusal proves its absence.

### AMBIG1 — ambiguous documents are refused with a diagnostic, no output

Boundary action: the codegen executable is invoked twice over the tracked schema, each with its
own scratch ambiguous document written to a temporary directory, a valid GraphQL requested name,
and a fresh temporary output path: two anonymous queries — `query { event(id: "e1", until: "2024-01-01T00:00:00Z") { id } }`
and `query { users { id } }` — requested as `AnonymousEvent`; and one anonymous query
`query { event(id: "e1", until: "2024-01-01T00:00:00Z") { id } }` alongside the named query
`query FirstEvent { users { id } }`, requested as `FirstEvent`. In the same run, an affirmative
control invokes the executable over the anonymous single-operation document requested as
`AnonymousEvent` with a distinct fresh output path.

Then: both refusal invocations exit nonzero, write no output file, and their stderr contains
`anonymous`; the control invocation exits 0 and creates its output file, proving the
`pathExists` detector finds the boundary before the refusal proves its absence.
