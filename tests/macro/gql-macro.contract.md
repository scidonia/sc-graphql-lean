# Elaboration-time GraphQL quotation macro contract

Boundary: the `GqlMacro` library's quotation surface — a package consumer writing a temp Lean
program importing `GqlMacro`, a compiled schema module, and a generated vocabulary module,
elaborating `gql% <schemaConstant> r#"..."#` in a term definition, registering a schema constant
with `gqlSchema <schemaConstant> "<vocabularyModule>" "<scalarMappingJson>"`, and elaborating
`gql% <schemaConstant> <operationName> r#"..."#` as a command at file root or inside a namespace,
observed by running the program with `lean --run` through the check harness. The same boundary
covers compile-failure probes run with `lean`, generated-command diagnostic remapping to the
invoking command source and generated-declaration linter isolation observed by compiling temp
probes and controls, the `GqlMacro.expansionTimings` observation accessor read at program run
time, and the macro library closure's import and call surface as read from source. Each case
writes only into temporary directories, reads tracked local fixtures relative to the repository
root, and reaches no network, model, clock-based assertion, or external service. Scenario cases
live in `tests/macro/MacroCheck/C1.lean`, `tests/macro/MacroCheck/C2.lean`,
`tests/macro/MacroCheck/C3.lean`, `tests/macro/MacroCheck/C4.lean`,
`tests/macro/MacroCheck/C5.lean`, `tests/macro/MacroCheck/C6.lean`, and
`tests/macro/MacroCheck/C7.lean` and are run by the
`tests/macro/.lake/build/bin/macro-check` executable from the repository root. No mock or fake is
used: tracked fixtures (`fixtures/codegen/get_event.graphql`,
`fixtures/codegen/github_repository_issues.graphql`, `fixtures/codegen/github-schema.graphql`,
`fixtures/schema-module/FixtureSchema.lean`, `fixtures/codegen/GeneratedSchema.lean`,
`fixtures/codegen/GeneratedGitHubSchema.lean`,
`fixtures/codegen/GeneratedRepositoryIssues.lean`,
`fixtures/codegen/scalar-mapping.json`, `fixtures/codegen/github-scalars.json`) and generated temp
consumer and probe sources supply every input.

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
exists at the base under those names or an equivalent name. The same base observation covers the
command quotation `gql% <schemaConstant> <operationName> r#"..."#` and registration scenarios
below: `gqlSchema` and the command form of `gql%` are absent at the nominated base under those
names and under the equivalent-exposure search above, while the same detector finds the existing
parser, validator, printer, code generator, and schema/codec modules. The same base observation
also covers generated-command diagnostic remapping (GM4) and generated-declaration linter
suppression (GM7): command-quotation elaboration and any generated-command diagnostic or
linter-isolation behavior are absent at the nominated base under those names and under the
equivalent-exposure search above, while the same detector finds the existing parser, validator,
printer, code generator, generated operation fixture, and schema/codec modules. The intended
external boundary is absent, so the approved scenarios are checked green on the implemented
worktree bytes.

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

### GM2a — top-level command quotation elaborates usable generated declarations

Actor: a package consumer running a temp Lean program via `Harness.runLeanProgram` after
compiling tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: elaboration of the top-level `gqlSchema FixtureSchema.schema "GeneratedSchema"
"<scalar-mapping JSON as a Lean string literal>"` registration and the command quotation
`gql% FixtureSchema.schema GetEvent r#"<content of fixtures/codegen/get_event.graphql>"#`,
observed by `lean --run` exit status and stdout and by use of the generated declarations under
`Generated_GetEvent`.

Then: the program exits 0 within the 120-second bound and observes usable generated declarations:

1. `Generated_GetEvent.gqlDocument` equals the canonical `get_event.graphql` text:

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
2. A `Generated_GetEvent.GqlVariables_GetEvent` value built with `gql_id := "event-1"`,
   `gql_since := .omitted`, and `gql_until := "2026-01-01T00:00:00Z"` (the field type is the
   registered mapped scalar `String`, matching `GeneratedSchema.GqlScalar_DateTime`) encoded
   through `GqlEncodeVariables_GetEvent` yields `.ok json` whose object member `id` equals
   `Json.str "event-1"`, member `until` equals `Json.str "2026-01-01T00:00:00Z"`, and member
   `since` is absent.
3. `GqlDecode_GetEvent` decodes the envelope
   `{"data":{"event":{"id":"event-1","startsAt":"2026-01-01T08:00:00Z","recordedAt":"2026-01-05T10:00:00Z","milestones":["2026-02-02T09:00:00Z","2026-03-03T09:00:00Z"]}}}`;
   response data is present, `event` is present, and the bound fields hold:
   `gql_id == "event-1"`, `gql_startsAt == "2026-01-01T08:00:00Z"`,
   `gql_recordedAt == some "2026-01-05T10:00:00Z"`, and
   `gql_milestones == some #["2026-02-02T09:00:00Z","2026-03-03T09:00:00Z"]`.
4. `Generated_GetEvent.GqlOperation_GetEvent` returns `.ok`, and
   `Generated_GetEvent.GqlRequest_GetEvent "event-1" "2026-01-01T00:00:00Z"` returns `.ok` with
   the default omitted `since`.

The program prints one structured line
`GM2a documentEq=<bool> encodeEq=<bool> decodeEq=<bool> operationOk=<bool> requestOk=<bool>`;
the check asserts exit 0 and the exact line with every boolean true. Compiler warnings from
generated declarations are tolerated and not asserted.

Classification: `new surface`. Base observation: same base as GM1; `gqlSchema`, the command form of
`gql%`, and the `GqlMacro` library are absent at `cb094e6e896518d04f7d33d662c5087c4f4cda80`, while
the same detector finds the existing code generator, schema module, and vocabulary fixture.

### GM2b — nested-namespace command quotation, scope restoration, and no leak

Actor: a package consumer running a temp Lean program via `Harness.runLeanProgram` plus
compile probes run with `lean` via `Harness.runLeanFile` in one temp directory holding compiled
tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: the same registration followed by
`gql% FixtureSchema.schema GetEvent r#"<get_event.graphql>"#` elaborated inside `namespace Demo`,
observed through the positive consumer and the negative and control sources below.

Then:

1. Positive nested consumer: the temp source imports `GqlMacro`, `FixtureSchema`, and
   `GeneratedSchema`, registers `gqlSchema FixtureSchema.schema "GeneratedSchema"
   "<scalar-mapping JSON as a Lean string literal>"`, opens `namespace Demo`, expands the
   `GetEvent` command quotation, declares `def afterNested : Nat := 1` still inside `namespace
   Demo`, closes `end Demo`, and declares `def afterRoot : Nat := 2` at root. The program asserts
   `Demo.Generated_GetEvent.gqlDocument` equals the canonical `get_event.graphql` text;
   constructs and encodes `Demo.Generated_GetEvent.GqlVariables_GetEvent` with the GM2a values and
   asserts the same bound JSON members; decodes the GM2a envelope via
   `Demo.Generated_GetEvent.GqlDecode_GetEvent` and asserts the same bound event fields; asserts
   `Demo.Generated_GetEvent.GqlOperation_GetEvent` returns `.ok`; and asserts
   `Demo.afterNested == 1` and `afterRoot == 2`, so declarations after the quotation stay in the
   enclosing `Demo` namespace and the root scope is restored after `end Demo`. It prints
   `GM2b documentEq=<bool> encodeEq=<bool> decodeEq=<bool> operationOk=<bool> scopeRestored=<bool>`;
   the check asserts exit 0 and the exact line with every boolean true.
2. Negative root-leak probe: a temp source imports the same modules, registers at root, expands
   inside `namespace Demo`, closes `end Demo`, and declares
   `def leak : String := Generated_GetEvent.gqlDocument`. Compilation exits nonzero with an
   unknown-identifier diagnostic (`unknownIdentifier`, `Unknown identifier`) naming
   `Generated_GetEvent`. Affirmative control in the same case: the same source shape with the
   quotation at root (no `namespace Demo`) and `def sink : String := Generated_GetEvent.gqlDocument`
   compiles with exit 0.
3. Negative open-leak probe: a temp source imports the same modules, registers at root, opens
   `namespace Demo`, expands `GetEvent` inside it, and declares
   `def openLeak : Type := GqlScalar_DateTime` still inside `namespace Demo` before `end Demo`.
   Compilation exits nonzero with an unknown-identifier diagnostic (`unknownIdentifier`,
   `Unknown identifier`) naming `GqlScalar_DateTime`, showing that the generated
   `open GeneratedSchema` inside `Generated_GetEvent` does not leak into the invoking
   namespace. Affirmative control in the same case: a temp source importing `GeneratedSchema`,
   executing `open GeneratedSchema`, and declaring `def sink : Type := GqlScalar_DateTime`
   compiles with exit 0.

Classification: `new surface`. Base observation: same base as GM1; command quotation and
`gqlSchema` are absent at `cb094e6e896518d04f7d33d662c5087c4f4cda80`.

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

### GM3f — command-form validation failure maps to Lean source before generation

Actor: a package consumer compiling a temp probe source importing `GqlMacro`, compiled
`FixtureSchema`, and compiled `GeneratedSchema` with `lean`.

Boundary: command elaboration of `gqlSchema FixtureSchema.schema "GeneratedSchema"
"<scalar-mapping JSON as a Lean string literal>"` followed by a top-level
`gql% FixtureSchema.schema GetEvent r#"<DOC>"#` with
`<DOC>` = `query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) { event(id: $id, since: $since, until: $until) { id noSuchField } }`
on one line. The expected GraphQL column of `noSuchField` in `<DOC>` and the mapped Lean line and
column of the first byte of `noSuchField` inside the raw-string content are computed
independently from the probe source bytes (one-based line, zero-based character column as Lean
reports positions).

Then: compilation exits nonzero; the captured `: error:` diagnostic contains
`GraphQL validation failed in the field rules (fieldExists)`, `noSuchField`, and
`(GraphQL 1:<column of noSuchField in DOC>)`; the compiler's `: error:` location for the probe
file equals the independently computed mapped Lean line and column of the `noSuchField` content
byte; and the output is the validation diagnostic rather than a code-generation or
generated-command diagnostic, so validation fails before generation.

Classification: `new surface`. Base observation: same base as GM1; the command form of `gql%` and
`gqlSchema` registration are absent at `cb094e6e896518d04f7d33d662c5087c4f4cda80`.

### GM4 — duplicate expansion diagnostic remapped to invoking source

Actor: a package consumer compiling temp probe sources with `lean` via `Harness.runLeanFile` in a
temp directory holding compiled tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: command elaboration of a probe that imports `GqlMacro`, `FixtureSchema`, and
`GeneratedSchema`, registers `gqlSchema FixtureSchema.schema "GeneratedSchema"
"<scalar-mapping JSON as a Lean string literal>"` once, opens `namespace DuplicateNs`, and
elaborates the same `gql% FixtureSchema.schema GetEvent r#"<content of
fixtures/codegen/get_event.graphql>"#` command twice in that namespace before `end DuplicateNs`.
The check locates the second occurrence of the `gql%` command token in the probe source and
computes its position independently (one-based line, zero-based character column, matching
`FileMap.toPosition`).

Then:

1. Duplicate probe (second `gql%` unindented): compilation exits nonzero; the output lines
   containing `: error:` and `has already been declared` are nonempty, at least one names
   `DuplicateNs.Generated_GetEvent` and `has already been declared`, and every such diagnostic
   parses to the probe source file and the independently computed line and zero-based column (0)
   of the second `gql%` token. The combined stdout and stderr contains no `gql-generated`
   substring.
2. Indented variant probe: the same source shape with the second `gql%` indented by two leading
   spaces exits nonzero; every `: error:` line containing `has already been declared` reports the
   probe file and the independently computed line and zero-based column (2) of the second `gql%`
   token, and the combined output contains no `gql-generated` substring.
3. Single-expansion control: the same source shape with one `gql%` expansion compiles exit 0 with
   no `has already been declared` diagnostic.

Classification: `new surface`. Base observation at
`cb094e6e896518d04f7d33d662c5087c4f4cda80`: the shared base observation above records the absent
`GqlMacro` library, command form of `gql%`, and any generated-command diagnostic remapping under
those names, with the same-detector controls and equivalent-exposure search; the existing code
generator and generated operation fixture exist at the base. No pre-fix run or cut is recorded.

### GM5 — codec schema cache and no SDL parse per expansion

Actor: package consumers running temp Lean programs via `Harness.runLeanProgram` — over compiled
tracked `FixtureSchema` and compiled `GeneratedSchema` for term and command quotations, and over
a codec `GithubSchema` module generated and compiled by
`schema-module-gen sdl fixtures/codegen/github-schema.graphql <tmp>/GithubSchema.lean GithubSchema`
with compiled `GeneratedGitHubSchema` for term and command quotations — and a source census of
the macro library closure read with the harness fixture reader.

Boundary: two term quotations and two command quotations of the same schema constant in one
elaboration process, with `GqlMacro.expansionTimings` printed by the consumer program after
elaboration; the generated GitHub codec consumer temp directory and source; and the macro
closure source files `meta/GqlMacro.lean`, `meta/GqlMacro/Timing.lean`,
`meta/GqlMacro/Schema.lean`, `meta/GqlMacro/Diagnostics.lean`, `meta/GqlMacro/ToExpr.lean`,
`meta/GqlMacro/Term.lean`, `meta/GqlMacro/Registration.lean`, and
`meta/GqlMacro/Command.lean`.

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
3. SDL source census with affirmative control: the eight closure files listed above contain no
   import line for `GraphQL.Schema.SDL` and no `SDL.parse` token (including
   `GraphQL.Schema.SDL.parse`); the same detector applied to `meta/Main.lean` finds both
   `import GraphQL.Schema.SDL` and `GraphQL.Schema.SDL.parse` (line 157), proving the detector
   catches an existing SDL consumer. No SDL parse is reachable from the macro closure.
4. Fixture command cache and costs: a temp program imports `GqlMacro`, `FixtureSchema`, and
   `GeneratedSchema`, registers `gqlSchema FixtureSchema.schema "GeneratedSchema"
   "<scalar-mapping JSON as a Lean string literal>"`, expands
   `gql% FixtureSchema.schema GetEvent r#"<content of fixtures/codegen/get_event.graphql>"#` at
   top level and again inside `namespace Demo` (two successful command expansions in one
   process), and prints every timing record in the same ordered format. The check asserts exit 0
   within 120 seconds, exactly two parsed records in order with both `form=command` and
   `schemaConstant=FixtureSchema.schema`, first `schemaCacheHit=false` and second
   `schemaCacheHit=true`, and every cost field (`schemaAccessMs`, `validationMs`, `generationMs`,
   `elaborationMs`, `totalMs`) parsing as `Nat` and printed without a cost assertion.
5. GitHub command cache and no SDL input: after `Harness.generateGitHubSchemaModule` and
   `Harness.compileGitHubVocabularyModule`, a temp program imports `GqlMacro`, `GithubSchema`,
   and `GeneratedGitHubSchema`, registers `gqlSchema GithubSchema.schema "GeneratedGitHubSchema"
   "<github-scalars JSON as a Lean string literal>"`, expands
   `gql% GithubSchema.schema RepositoryIssues r#"<content of fixtures/codegen/github_repository_issues.graphql>"#`
   at top level and again inside `namespace Demo`, and prints the timing records identically. The
   check asserts exit 0 within 120 seconds, that the consumer temp directory contains no
   `.graphql` input and the consumer source imports no SDL module and contains no
   `GraphQL.Schema.SDL`, exactly two parsed records in order with both `form=command` and
   `schemaConstant=GithubSchema.schema`, first `schemaCacheHit=false` and second
   `schemaCacheHit=true`, and every cost field parsing as `Nat` and printed without a cost
   assertion.

The term observations (1 and 2) and command observations (4 and 5) all hold in the same check;
no term observation is dropped. Compiler warnings from generated declarations are tolerated on
exit-0 consumers.

Classification: `new surface`. Base observation at
`cb094e6e896518d04f7d33d662c5087c4f4cda80`: `GqlMacro.expansionTimings`, `schemaCacheHit`,
`gqlSchema`, command quotation, and the `GqlMacro` library are absent (`git grep` above has no
match), while the detector finds `import GraphQL.Schema.SDL` and `GraphQL.Schema.SDL.parse` in
`meta/Main.lean` at the same base.

### GM6 — GitHub-scale command operation and recorded costs

Actor: a package consumer running a temp Lean program via `Harness.runLeanProgram` after
generating and compiling the codec `GithubSchema` module with `schema-module-gen` from
`fixtures/codegen/github-schema.graphql` and compiling tracked `GeneratedGitHubSchema`.

Boundary: the temp program imports `GqlMacro`, `GithubSchema`, and `GeneratedGitHubSchema`,
registers `gqlSchema GithubSchema.schema "GeneratedGitHubSchema" "<github-scalars JSON as a Lean
string literal>"`, and expands `gql% GithubSchema.schema RepositoryIssues
r#"<content of fixtures/codegen/github_repository_issues.graphql>"#` once at file root and once
inside `namespace Demo`; it uses the generated declarations under `Generated_RepositoryIssues`
and `Demo.Generated_RepositoryIssues` and reads `GqlMacro.expansionTimings` in `main`.

Then:

1. `lean --run` exits 0 within the 120-second bound; the consumer temp directory contains no
   `.graphql` input, and the consumer source imports no SDL module and contains no
   `GraphQL.Schema.SDL` (the tracked SDL is read only by the setup generator).
2. Output contains exactly two timing records in the ordered format
   `timing form=<form> schemaConstant=<name> schemaCacheHit=<true|false> schemaAccessMs=<n> validationMs=<n> generationMs=<n> elaborationMs=<n> totalMs=<n>`;
   both have `form=command` and `schemaConstant=GithubSchema.schema`; the first has
   `schemaCacheHit=false` and the second `schemaCacheHit=true`; `schemaAccessMs`,
   `validationMs`, `generationMs`, `elaborationMs`, and `totalMs` all parse as `Nat`, are printed
   and echoed in the check output, and no cost bound is asserted.
3. Generated declarations are usable in both namespaces:
   `Generated_RepositoryIssues.gqlDocument` and `Demo.Generated_RepositoryIssues.gqlDocument` both
   equal the canonical `github_repository_issues.graphql` operation text (the tracked fixture
   content without its trailing newline);
   `Generated_RepositoryIssues.GqlEncodeVariables_RepositoryIssues` encodes variables with
   `gql_owner := "octo"`, `gql_name := "repo"`, `gql_pageSize := 5`, `gql_after := .omitted`,
   `gql_orderBy := { gql_direction := .«DESC», gql_field := .«CREATED_AT» }` (using
   `GeneratedGitHubSchema` constructors), `gql_query := "is:issue"`, and
   `gql_searchType := .«ISSUE»`; the resulting JSON binds object member `owner` to `Json.str
   "octo"`, `name` to `Json.str "repo"`, `pageSize` to `Json.num 5`, `orderBy.direction` to
   `Json.str "DESC"`, `orderBy.field` to `Json.str "CREATED_AT"`, `query` to `Json.str
   "is:issue"`, `searchType` to `Json.str "ISSUE"`, and has no `after` member. Top-level
   `Generated_RepositoryIssues.GqlDecode_RepositoryIssues` decodes the envelope
   `{"data":{"repository":{"id":"R_1","nameWithOwner":"octo/repo","createdAt":"2020-01-01T00:00:00Z","url":"https://github.com/octo/repo","issues":{"pageInfo":{"hasNextPage":true,"endCursor":"cursor-2"},"nodes":[{"__typename":"Issue","id":"I_1","number":7,"title":"First issue","createdAt":"2024-01-02T03:04:05Z","url":"https://github.com/octo/repo/issues/7","author":{"__typename":"User","login":"alice","name":"Alice","createdAt":"2019-05-06T07:08:09Z"}}]}},"search":{"nodes":[]}}}`
   and binds repository `gql_id == "R_1"`, `gql_nameWithOwner == "octo/repo"`,
   `gql_createdAt == "2020-01-01T00:00:00Z"`, `gql_url == "https://github.com/octo/repo"`,
   pageInfo `gql_hasNextPage == true`, `gql_endCursor == some "cursor-2"`, first node Issue
   `gql_id == "I_1"`, `gql_number == 7`, `gql_title == "First issue"`,
   `gql_createdAt == "2024-01-02T03:04:05Z"`,
   `gql_url == "https://github.com/octo/repo/issues/7"`, author user common
   `gql_login == "alice"`, specific `gql_name == some "Alice"`, and
   `gql_createdAt == "2019-05-06T07:08:09Z"`;
   `Demo.Generated_RepositoryIssues.GqlDecode_RepositoryIssues` decodes the same envelope and
   binds repository `gql_id == "R_1"`; and
   `Demo.Generated_RepositoryIssues.GqlOperation_RepositoryIssues` returns `.ok`. The program
   prints one structured line
   `GM6 documentEq=<bool> encodeEq=<bool> decodeEq=<bool> nestedDecodeEq=<bool> nestedOperationOk=<bool>`;
   the check asserts exit 0 and the exact line with every boolean true. Compiler warnings from
   generated declarations are tolerated and not asserted.

Classification: `new surface`. Base observation: same base as GM1; command quotation, `gqlSchema`
registration, `GqlMacro`, and `GqlMacro.expansionTimings` are absent at
`cb094e6e896518d04f7d33d662c5087c4f4cda80`, while the same detector finds the existing code
generator and tracked GitHub fixtures.

### GM7 — no generated-code linter warnings leak, with same-run warning controls

Actor: package consumers compiling temp Lean sources with `lean` via `Harness.runLeanFile` in one
temp directory after generating and compiling codec `GithubSchema` with `schema-module-gen` from
`fixtures/codegen/github-schema.graphql` and compiling tracked `GeneratedGitHubSchema`.

Boundary: command elaboration of the GitHub `RepositoryIssues` operation
(`gql% GithubSchema.schema RepositoryIssues r#"<content of
fixtures/codegen/github_repository_issues.graphql>"#`) after `gqlSchema GithubSchema.schema
"GeneratedGitHubSchema" "<github-scalars JSON as a Lean string literal>"`, observed through a
shared warning scanner collecting every combined stdout and stderr warning diagnostic line
carrying the `: warning:` header marker (hint lines that merely mention `warning:` are not
diagnostics). The generated-declaration surface is the GitHub `RepositoryIssues` operation's
generated declarations, including its generated abstract declarations (`GqlAbstract_5`,
`GqlAbstract_11`, and their variant-specific objects). Three sources share the same scanner in
one run:

1. Clean consumer: a temp source importing `GqlMacro`, `GithubSchema`, and
   `GeneratedGitHubSchema`, registering `gqlSchema GithubSchema.schema "GeneratedGitHubSchema"
   "<github-scalars JSON as a Lean string literal>"`, elaborating the `RepositoryIssues` command
   quotation under `set_option linter.missingDocs true in`, and declaring
   `def gqlGeneratedDoc : String := Generated_RepositoryIssues.gqlDocument`. Compilation exits 0
   within 120 seconds and the scanner finds zero warning diagnostic lines.
2. Generated-declaration affirmative control: a temp copy of tracked
   `fixtures/codegen/GeneratedRepositoryIssues.lean` with `set_option linter.missingDocs true`
   inserted after its module docstring and immediately before
   `namespace Generated_RepositoryIssues`, compiled against the compiled `GeneratedGitHubSchema`.
   Compilation exits 0 and the same scanner finds at least one warning diagnostic line containing
   `missing doc string` and naming `GqlAbstract_5`.
3. Combined command-plus-user warning control: a consumer with the same GitHub registration and
   `RepositoryIssues` command quotation under `set_option linter.missingDocs true in`, followed
   by `def gqlUnusedControl (gqlUnusedArg : Nat) : Nat := 1` at a source position computed
   independently from the control bytes, compiles with exit 0 within 120 seconds. The same
   scanner finds exactly one warning diagnostic line; its `<file>:<line>:<column>: warning:`
   prefix names the control source file and the independently computed line and zero-based column
   of the `gqlUnusedArg` binder, and the warning text names `gqlUnusedArg`. No
   generated-declaration warning is present.

Classification: `new surface`. Base observation at
`cb094e6e896518d04f7d33d662c5087c4f4cda80`: the shared base observation above records the absent
`GqlMacro` library, command form of `gql%`, and any generated-declaration linter isolation under
those names, with the same-detector controls and equivalent-exposure search; the existing code
generator and tracked GitHub fixtures exist at the base. No pre-fix run or cut is recorded.
