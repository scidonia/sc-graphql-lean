# Elaboration-time GraphQL quotation macro contract

Boundary: the `GqlMacro` library's term quotation surface — a package consumer writing a temp Lean
program importing `GqlMacro` and a compiled schema module, elaborating
`gql% <schemaConstant> r#"..."#` in a term definition, and running the program with `lean --run`
through the check harness. The same boundary covers compile-failure probes run with `lean`, the
`GqlMacro.expansionTimings` observation accessor read at program run time, and the macro library
closure's import and call surface as read from source. Each case writes only into temporary
directories, reads tracked local fixtures relative to the repository root, and reaches no
network, model, clock-based assertion, or external service. Scenario cases live in
`tests/macro/MacroCheck/C1.lean`, `tests/macro/MacroCheck/C3.lean`, and
`tests/macro/MacroCheck/C5.lean` and are run by the `tests/macro/.lake/build/bin/macro-check`
executable from the repository root. No mock or fake is used: tracked fixtures
(`fixtures/codegen/get_event.graphql`, `fixtures/codegen/github_repository_issues.graphql`,
`fixtures/codegen/github-schema.graphql`, `fixtures/schema-module/FixtureSchema.lean`) and
generated temp consumer and probe sources supply every input.

## Focused commands

From the repository root:

```
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d codegen build
nix develop "path:$PWD" -c lake -d meta build
nix develop "path:$PWD" -c lake -d tests/macro build
nix develop "path:$PWD" -c ./tests/macro/.lake/build/bin/macro-check
```

Child `lean` processes run with a 120-second bound and a `LEAN_PATH` carrying the built root,
`codegen`, `meta`, and `http` libraries plus the temporary directory holding compiled scratch
modules.

## Base observation

Nominated base revision: `cb094e6e896518d04f7d33d662c5087c4f4cda80` (the item base; the `GqlMacro`
implementation and check package sit in the worktree uncommitted). All base observation commands
below ran in the worktree reading that revision; no cut was staged and no scenario was run
against it.

Worktree state observed:

- `git rev-parse HEAD` → `cb094e6e896518d04f7d33d662c5087c4f4cda80` (exit 0).
- `git status --porcelain` →
  ```
   M meta/lake-manifest.json
   M meta/lakefile.lean
   M tests/schema-module/lake-manifest.json
  ?? meta/GqlMacro.lean
  ?? meta/GqlMacro/
  ?? tests/macro/
  ```

Absence evidence at `cb094e6e896518d04f7d33d662c5087c4f4cda80`:

- `git ls-tree -r --name-only cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta/GqlMacro.lean meta/GqlMacro tests/macro`
  → no output (exit 0).
- `git show cb094e6e896518d04f7d33d662c5087c4f4cda80:meta/lakefile.lean` (exit 0) declares only
  `require graphql`, `lean_lib SchemaModule`, and `lean_exe «schema-module-gen»`; it has no
  `require codegen` and no `lean_lib GqlMacro`.
- `git grep -n -E 'gql%|gqlTerm|gqlSchema|GqlMacro|expansionTimings|schemaCacheHit' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → exit 0, matching only documentation strings for a future macro:
  `meta/Main.lean:123` (the generator's emitted module docstring) and `meta/README.md:158` (future
  macro prose). There is no `gql%` elaboration, `GqlMacro` library, `gqlSchema` registration, or
  timing accessor; no executable macro boundary matches.

Detector-validity positive control (same `git show`/`git grep`/`git ls-tree` detector at the same
base):

- `git show cb094e6e896518d04f7d33d662c5087c4f4cda80:meta/SchemaModule/Facts.lean >/dev/null` →
  exit 0.
- `git show cb094e6e896518d04f7d33d662c5087c4f4cda80:meta/SchemaModule.lean >/dev/null` → exit 0.
- `git show cb094e6e896518d04f7d33d662c5087c4f4cda80:fixtures/schema-module/FixtureSchema.lean >/dev/null`
  → exit 0.
- `git show cb094e6e896518d04f7d33d662c5087c4f4cda80:meta/Main.lean >/dev/null` → exit 0.
- `git grep -n 'def printDocument' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- GraphQL/Language/Printer.lean`
  → `cb094e6e896518d04f7d33d662c5087c4f4cda80:GraphQL/Language/Printer.lean:239:def printDocument (document : Document) : String :=`
  (exit 0).
- `git grep -n 'def parseLocated' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- GraphQL/Language/Parser.lean GraphQL/Language/Located.lean`
  → `cb094e6e896518d04f7d33d662c5087c4f4cda80:GraphQL/Language/Located.lean:37:def parseLocated (source : String) : Except ParseError LocatedDocument :=`
  (exit 0).
- `git grep -n 'def validate' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- GraphQL/Validation.lean`
  → `cb094e6e896518d04f7d33d662c5087c4f4cda80:GraphQL/Validation.lean:92:def validate (schema : Schema) (located : LocatedDocument) : Except ValidationError Unit := do`
  (exit 0).
- `git grep -n 'import GraphQL.Schema.SDL' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta/Main.lean`
  → `cb094e6e896518d04f7d33d662c5087c4f4cda80:meta/Main.lean:2:import GraphQL.Schema.SDL` (exit 0).
- `git grep -n 'SDL\.parse' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta/Main.lean` → exit 0,
  including `meta/Main.lean:157:      match GraphQL.Schema.SDL.parse source with`.

Equivalent-exposure search under other names at the same base:

- `git grep -n -E 'term_elab' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → no output (exit 1).
- `git grep -n -E 'elab_rules' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → exit 0, only `meta/Main.lean:73`, a reserved-word string list in the generator.
- `git grep -n -E 'macro_rules' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → exit 0, only `meta/Main.lean:72` and `codegen/Codegen/Vocabulary.lean:86`, both reserved-word
  string lists.
- `git grep -n -E 'syntax.*term' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → no output (exit 1).
- `git grep -n -E 'schemaCache' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → no output (exit 1).
- `git grep -n -E 'expansionTimings' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → no output (exit 1).
- `git grep -n -E 'schemaCacheHit' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → no output (exit 1).
- `git grep -n -i -E 'quotation macro|decode cache|schema decode cache|term quotation|gql quotation' cb094e6e896518d04f7d33d662c5087c4f4cda80 -- meta codegen GraphQL tests`
  → exit 0, matching only `meta/Main.lean:125` and `meta/README.md:160`, future-macro documentation
  prose about the access shape.

No GraphQL quotation macro, `GqlMacro` library, `gqlSchema` registration, or schema decode cache
exists at the base under those names or an equivalent name. The intended external boundary is
absent, so the approved scenarios are checked green on the implemented worktree bytes.

## Scenarios

### GM1 — term quotation elaborates to the parsed document with canonical printed text

Actor: a package consumer running a temp Lean program via `Harness.runLeanProgram` after
compiling tracked `FixtureSchema`.

Boundary: elaboration of `gql% FixtureSchema.schema r#"<content of fixtures/codegen/get_event.graphql>"#`
in a term definition, observed by `lean --run` exit status and stdout alongside an independent
`GraphQL.Language.parse` of the tracked fixture text.

Then: the program parses the fixture text with `GraphQL.Language.parse` (binding `.ok parsed`),
binds `elaborated` from the `gql%` term, and asserts `elaborated == parsed`,
`GraphQL.Language.printDocument elaborated == GraphQL.Language.printDocument parsed`, and
`GraphQL.Language.printDocument elaborated == expectedCanonical`, where `expectedCanonical` is

```
query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) {
  event(id: $id, since: $since, until: $until) {
    id
    startsAt
    recordedAt
    milestones
  }
}
```

The program prints one structured line `GM1 documentEq=<bool> printerEq=<bool> canonicalEq=<bool>`
and the printed document between the `GM1-PRINTED-BEGIN` and `GM1-PRINTED-END` markers; the check
asserts `lean --run` exits 0, every parsed boolean is true, and the printed block equals the
canonical text.

Classification: `new surface`. Base observation at
`cb094e6e896518d04f7d33d662c5087c4f4cda80`: the `GqlMacro` library and `gql%` term syntax are
absent (`git ls-tree` and `git grep` above), while the same detector finds the existing parser,
printer, validator, and schema-module fixture.

### GM3a — unknown field diagnostic

Actor: a package consumer compiling a temp probe source importing `GqlMacro` and compiled
`FixtureSchema` with `lean`.

Boundary: term elaboration of a probe whose GraphQL document selects an undeclared field,
template `def probe : GraphQL.Language.Document :=` followed by
`gql% FixtureSchema.schema r#"<DOC>"#`, with
`<DOC>` = `query { event(id: "1", until: "2024-01-01T00:00:00Z") { noSuchField } }`.

Then: compilation exits nonzero; the captured diagnostic contains
`GraphQL validation failed in the field rules (fieldExists)`, `noSuchField`, and
`(GraphQL 1:<column of noSuchField in DOC>)`; the compiler's `: error:` location for the probe
file is the independently computed mapped Lean line and column of the first byte of `noSuchField`
inside the raw-string content (one-based line, zero-based character column as Lean reports
positions). The probe's own source bytes determine the expected coordinate.

Classification: `new surface`. Base observation: same base as GM1; `gql%` term elaboration is
absent at `cb094e6e896518d04f7d33d662c5087c4f4cda80`.

### GM3b — wrong argument type diagnostic

Actor: a package consumer compiling a temp probe source with `lean` as in GM3a.

Boundary: term elaboration of a probe with `<DOC>` = `query { users(first: "ten") { id } }`
(`users.first` is `Int`, given a string literal).

Then: compilation exits nonzero; the captured diagnostic contains
`GraphQL validation failed in the field rules (argumentType)`, the argument name `first`, and
`(GraphQL 1:<column of first in DOC>)`; the compiler's `: error:` location is the independently
computed mapped Lean line and column of the `first` argument occurrence start.

Classification: `new surface`. Base observation: same base as GM1.

### GM3c — bad enum value diagnostic

Actor: a package consumer compiling a temp probe source with `lean` as in GM3a.

Boundary: term elaboration of a probe with
`<DOC>` = `query { events(status: NOT_A_STATUS, requiredStatus: LIVE) { id } }`
(`events.status` is `EventStatus`; `NOT_A_STATUS` is not a member). The field/argument validator
reports the enum literal incompatibility through `FieldRule.argumentType` at the `status`
argument occurrence.

Then: compilation exits nonzero; the captured diagnostic contains
`GraphQL validation failed in the field rules (argumentType)`, the argument name `status`, and
`(GraphQL 1:<column of status in DOC>)`; the compiler's `: error:` location is the independently
computed mapped Lean line and column of the `status` argument occurrence start.

Classification: `new surface`. Base observation: same base as GM1.

### GM3d — parse error diagnostic

Actor: a package consumer compiling a temp probe source with `lean` as in GM3a.

Boundary: term elaboration of a probe with
`<DOC>` = `query { event(id: "1", until: "2024-01-01T00:00:00Z") { id ? } }`
(the stray `?` is a lexer error reported as a `ParseError` with message
`unexpected character '?'`).

Then: compilation exits nonzero; the captured diagnostic contains `GraphQL parse error`,
`unexpected character '?'`, and `(GraphQL 1:<column of the ? token>)`; the compiler's `: error:`
location is the independently computed mapped Lean line and column of the `?` content byte.

Classification: `new surface`. Base observation: same base as GM1.

### GM3e — schema error diagnostics at the schema identifier

Actor: a package consumer compiling temp scratch schema modules and probes with `lean`.

Boundary: term elaboration of probes importing `GqlMacro` and a scratch schema module, with
expected Lean location at the start of the dotted schema identifier in the probe source computed
independently from the probe bytes:

1. Malformed codec payload: scratch `BadSchema.lean` importing `SchemaModule.Facts`, defining
   `BadSchema.encoded : String := "NOT_A_FACTS_PAYLOAD\n"` and
   `BadSchema.schema : GraphQL.Schema.Schema := SchemaModule.Facts.decodeOrEmpty encoded`; probe
   `def probe : GraphQL.Language.Document :=` followed by
   `gql% BadSchema.schema r#"query { __typename }"#`.
2. Missing sibling payload constant: scratch `IncompleteSchema.lean` importing
   `SchemaModule.Facts`, defining
   `IncompleteSchema.schema : GraphQL.Schema.Schema := SchemaModule.Facts.decodeOrEmpty ""` with no
   `encoded`; probe `gql% IncompleteSchema.schema r#"query { __typename }"#`.

Then: each probe exits nonzero. Probe 1's diagnostic contains the exact message

```
gql%: schema constant `BadSchema.schema` payload failed to decode: facts line 1: expected a roots record `R` with query, mutation, and subscription columns, got 1 tab-separated field(s)
```

at the mapped start line and column of `BadSchema.schema` in the probe, with no GraphQL
parse/validation suffix. Probe 2's diagnostic contains the exact message

```
gql%: schema constant `IncompleteSchema.schema` has no sibling payload constant `IncompleteSchema.encoded`
```

at the mapped start line and column of `IncompleteSchema.schema`.

Classification: `new surface`. Base observation: same base as GM1; the macro schema-access
diagnostic surface is absent at `cb094e6e896518d04f7d33d662c5087c4f4cda80`, while the tracked
`SchemaModule.Facts` and `FixtureSchema` codec modules exist there.

### GM5 — codec schema cache and no SDL parse per expansion

Actor: package consumers running temp Lean programs via `Harness.runLeanProgram` — one over
compiled tracked `FixtureSchema`, one over a codec `GithubSchema` module generated and compiled
by `schema-module-gen sdl fixtures/codegen/github-schema.graphql <tmp>/GithubSchema.lean GithubSchema`
— and a source census of the macro library closure.

Boundary: two term quotations of the same schema constant in one elaboration process, with
`GqlMacro.expansionTimings` printed by the consumer program after elaboration; the generated
GitHub codec consumer temp directory and source; and the macro closure source files
`meta/GqlMacro.lean`, `meta/GqlMacro/Timing.lean`, `meta/GqlMacro/Schema.lean`,
`meta/GqlMacro/Diagnostics.lean`, `meta/GqlMacro/ToExpr.lean`, and `meta/GqlMacro/Term.lean`.

Then:

1. Fixture consumer: the temp source imports `GqlMacro` and compiled `FixtureSchema`, defines two
   term values from `gql% FixtureSchema.schema` over `fixtures/codegen/get_event.graphql`, and
   prints each timing record as
   `timing form=<form> schemaConstant=<name> schemaCacheHit=<true|false> schemaAccessMs=<n> validationMs=<n> generationMs=<n> elaborationMs=<n> totalMs=<n>`.
   The check parses the lines and asserts exactly two records: record 1 has `form=term`,
   `schemaConstant=FixtureSchema.schema`, `schemaCacheHit=false`, `generationMs=0`; record 2 has
   `form=term`, `schemaConstant=FixtureSchema.schema`, `schemaCacheHit=true`, `generationMs=0`;
   every cost field parses as `Nat` and is recorded without a cost bound assertion; the program
   exits 0 within the 120-second bound.
2. GitHub codec-module consumer: the generated and compiled `GithubSchema` module is consumed by a
   temp source importing `GqlMacro` and `GithubSchema` with two term values from
   `gql% GithubSchema.schema` over `fixtures/codegen/github_repository_issues.graphql`; the check
   asserts exit 0 within 120 seconds, that the consumer temp directory contains no `.graphql`
   input and the consumer imports no SDL module, exactly two parsed timing records with
   `form=term` and `schemaConstant=GithubSchema.schema`, first `schemaCacheHit=false` and second
   `schemaCacheHit=true`, `generationMs=0`, and recorded numeric costs. The tracked SDL is read
   only by the setup generator before the consumer runs.
3. SDL source census with affirmative control: the six closure files contain no import line for
   `GraphQL.Schema.SDL` and no `SDL.parse` token; the same detector applied to `meta/Main.lean`
   finds both `import GraphQL.Schema.SDL` and `GraphQL.Schema.SDL.parse` (line 157), proving the
   detector catches an existing SDL consumer. No SDL parse is reachable from the macro closure.

Classification: `new surface`. Base observation at
`cb094e6e896518d04f7d33d662c5087c4f4cda80`: `GqlMacro.expansionTimings`, `schemaCacheHit`, and
the `GqlMacro` library are absent (`git grep` above has no match), while the detector finds
`import GraphQL.Schema.SDL` and `GraphQL.Schema.SDL.parse` in `meta/Main.lean` at the same base.
