# Elaboration-time GraphQL quotation macro contract

Boundary: the `GqlMacro` library's quotation surface — a package consumer writing a temp Lean
program importing `GqlMacro`, a compiled schema module, and a generated vocabulary module,
elaborating `gql% <schemaConstant> r#"..."#` in a term definition, registering a schema constant
with `gqlSchema <schemaConstant> "<vocabularyModule>" "<scalarMappingJson>"`, and elaborating
`gql% <schemaConstant> <operationName> r#"..."#` as a command at file root or inside a namespace,
as well as the inferred command form `gql% <schemaConstant> r#"..."#` at file root or inside a
namespace, which derives the operation name from the sole named operation of the quoted document
and refuses zero, multiple, or sole-anonymous operations at the invoking command,
observed by running the program with `lean --run` through the check harness. The same boundary
covers compile-failure probes run with `lean`, generated-command diagnostic remapping to the
invoking command source, generated-declaration linter isolation observed by compiling temp
probes and controls, the advertised refusal diagnostics for duplicate and missing `gqlSchema`
registration, invalid vocabulary module names, malformed scalar-mapping JSON shape and members,
scalar-mapping `import` members, non-raw document literals in both quotation forms,
`Codegen.buildOperation` failures, and missing vocabulary imports during generated-command
elaboration, the `GqlMacro.expansionTimings` and `GqlMacro.clearExpansionTimings` observation
accessors read at program run time, and the macro library closure's import and call surface as
read from source. Each case
writes only into temporary directories, reads tracked local fixtures relative to the repository
root, and reaches no network, model, clock-based assertion, or external service. Scenario cases
live in `tests/macro/MacroCheck/C1.lean`, `tests/macro/MacroCheck/C2.lean`,
`tests/macro/MacroCheck/C3.lean`, `tests/macro/MacroCheck/C4.lean`,
`tests/macro/MacroCheck/C5.lean`, `tests/macro/MacroCheck/C6.lean`,
`tests/macro/MacroCheck/C7.lean`, `tests/macro/MacroCheck/C9.lean`, and
`tests/macro/MacroCheck/C10.lean` and are run by the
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
for GM1–GM8 below ran in the worktree reading that revision; no cut was staged and no scenario
was run against it. The nested inferred-command subsection records its own base observation at
its own nominated revision.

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
worktree bytes. The same base observation also covers the advertised refusal diagnostics
(GM8a–GM8h) and the timing-reset observation (GM5.6): no `GqlMacro` library, `gql%` syntax,
`gqlSchema` command, registration or scalar-mapping refusal path, macro
`Codegen.buildOperation` failure path, missing-vocabulary-import generated-elaboration path, or
`clearExpansionTimings` accessor exists at `cb094e6e896518d04f7d33d662c5087c4f4cda80` under any
name; the same detector finds the existing codegen `validateModuleName`, scalar-mapping parser,
and `buildOperation`, the GraphQL parser/validator/printer, and
`SchemaModule.Facts`/`FixtureSchema` as positive controls, and the equivalent-exposure search
above found no equivalent exposure. No pre-fix run or cut is recorded for GM8a–GM8h or GM5.6.

### Inferred command form base observation at `b23197e79b14ee18d6577913866a4e54dec96760`

Nominated base revision for GM9a–GM11d: `b23197e79b14ee18d6577913866a4e54dec96760`.
Classification: `new surface`. The inferred command form — a command-category `gql%` syntax
accepting a schema constant and a raw-string document without an operation name and elaborating
generated declarations — is genuinely absent at this revision under any name. No pre-fix run or
cut is recorded; the contract is checked green on the implementation bytes. The explicit-form
controls inside GM10a–GM10c and the explicit consumers inside GM9a, GM9b, and GM11a exercise
existing explicit behavior and are affirmative controls, not standalone vacuous scenarios.

Absence evidence at `b23197e79b14ee18d6577913866a4e54dec96760`:

- `git show b23197e79b14ee18d6577913866a4e54dec96760:meta/GqlMacro/Command.lean` exits 0 and
  shows exactly one command syntax rule,
  `syntax (name := gqlCommand) "gql%" ident ident str : command` (line 169), registered by
  `@[command_elab gqlCommand]` (line 171) with an elaborator matching only the three-operand
  explicit pattern. The file contains no `gqlCommandInferred`, no second `command_elab`
  registration, no inferred match arm, and none of the refusal messages
  `the document declares no operation`, `the document declares more than one operation`, or
  `the sole operation is anonymous`.
- `git grep -n -E 'gqlCommandInferred|elabCommandForm|declares no operation; the explicit operation-name form|declares more than one operation; the explicit operation-name form|sole operation is anonymous; the explicit operation-name form' b23197e79b14ee18d6577913866a4e54dec96760 -- meta tests/macro`
  prints nothing and exits 1.
- `git grep -n -E 'syntax.*"gql%".*: command' b23197e79b14ee18d6577913866a4e54dec96760 -- meta codegen GraphQL tests`
  exits 0, matching only
  `b23197e79b14ee18d6577913866a4e54dec96760:meta/GqlMacro/Command.lean:169:syntax (name := gqlCommand) "gql%" ident ident str : command`;
  no command rule with two operands exists.

Detector-validity controls on the same detector at the same base:

- `git show b23197e79b14ee18d6577913866a4e54dec96760:meta/GqlMacro/Command.lean | grep -n 'syntax (name := gqlCommand)'`
  exits 0 and prints
  `169:syntax (name := gqlCommand) "gql%" ident ident str : command`, proving the detector finds
  an existing command syntax at the base.
- `git show b23197e79b14ee18d6577913866a4e54dec96760:meta/GqlMacro/Term.lean | grep -n 'syntax (name := gqlTerm)'`
  exits 0 and prints `20:syntax (name := gqlTerm) "gql%" ident str : term`, proving the same
  detector finds an existing `gql% <ident> <str>` syntax in the `term` category only. That term
  rule elaborates to a `GraphQL.Language.Document` term through `parseAndValidate` and generates
  no declarations; it cannot stand in command position and is not an equivalent exposure of the
  inferred command boundary.
- `git grep -n 'the document declares no operation' b23197e79b14ee18d6577913866a4e54dec96760 -- codegen/Codegen/Model.lean`
  exits 0 and prints
  `b23197e79b14ee18d6577913866a4e54dec96760:codegen/Codegen/Model.lean:1649:  | [] => .error "the document declares no operation"`
  and
  `b23197e79b14ee18d6577913866a4e54dec96760:codegen/Codegen/Model.lean:1665:      | none => .error s!"the document declares no operation named {name}"`,
  proving the message detector finds existing operation-selection prose elsewhere while the
  macro grep above finds none.
- `git grep -n 'command_elab' b23197e79b14ee18d6577913866a4e54dec96760 -- meta/GqlMacro/Command.lean`
  exits 0 and matches only
  `b23197e79b14ee18d6577913866a4e54dec96760:meta/GqlMacro/Command.lean:171:@[command_elab gqlCommand]`.

Equivalent-exposure search under other names at the same base:

- `git grep -n -E 'syntax.*"gql%".*: command|@\[command_elab|elab_rules|macro_rules' b23197e79b14ee18d6577913866a4e54dec96760 -- meta codegen GraphQL`
  exits 0, matching only:
  `codegen/Codegen/Vocabulary.lean:86` (`"macro_rules"` in the vocabulary reserved-word list),
  `meta/GqlMacro/Command.lean:169` (the explicit `gqlCommand` syntax),
  `meta/GqlMacro/Command.lean:171` (`@[command_elab gqlCommand]`),
  `meta/GqlMacro/Registration.lean:117` (`@[command_elab gqlSchemaCommand]`, the separate
  `gqlSchema` command elaborator), `meta/Main.lean:72` (`"macro_rules"` in a reserved-word list),
  and `meta/Main.lean:73` (`"elab_rules"` in a reserved-word list). No command syntax, command
  elaborator, macro rule, or elab rule under another name accepts `gql%` with one schema
  identifier and one document string.
- `git grep -n -E 'filterMap.*operation|operation\.name|definitions.*operation' b23197e79b14ee18d6577913866a4e54dec96760 -- meta/GqlMacro`
  exits 0, matching only
  `meta/GqlMacro/Command.lean:51:    stripped ++ s!"end Generated_{operation.name}\n"` and
  `meta/GqlMacro/Command.lean:53:    stripped ++ s!"\nend Generated_{operation.name}\n"`;
  no command-form operation inspection or inference helper exists at the base.
- `git grep -n 'gql%' b23197e79b14ee18d6577913866a4e54dec96760 -- meta/GqlMacro`
  exits 0, matching the term rule in `meta/GqlMacro/Term.lean:20`, the explicit command rule in
  `meta/GqlMacro/Command.lean:169`, and `gql%` diagnostic and match-arm text in the existing
  `meta/GqlMacro/Command.lean` (lines 95, 147, 174, 183, 191, 195, 198),
  `meta/GqlMacro/Diagnostics.lean` (lines 36, 39, 47, 51, 53, 55, 176, 182),
  `meta/GqlMacro/Schema.lean` (lines 63, 77, 83, 85, 89, 97, 100, 105), and
  `meta/GqlMacro/Term.lean:24`.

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
with compiled `GeneratedGitHubSchema` for term and command quotations, a clear-timing consumer
over compiled tracked `FixtureSchema` — and a source census of
the macro library closure read with the harness fixture reader.

Boundary: two term quotations and two command quotations of the same schema constant in one
elaboration process, with `GqlMacro.expansionTimings` printed by the consumer program after
elaboration; the clear-timing consumer's `GqlMacro.expansionTimings` read, its
`GqlMacro.clearExpansionTimings` call, and the subsequent read; the generated GitHub codec
consumer temp directory and source; and the macro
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
6. Clear expansion timings: a temp program imports `GqlMacro` and compiled `FixtureSchema`,
   elaborates one term quotation from `gql% FixtureSchema.schema` over
   `fixtures/codegen/get_event.graphql`, reads `GqlMacro.expansionTimings` (expecting one
   report), calls `GqlMacro.clearExpansionTimings`, reads `GqlMacro.expansionTimings` again,
   and prints `GM5.6 before=<n> after=<n>`. The check asserts exit 0 within 120 seconds and
   exactly one structured line matching `GM5.6 before=1 after=0`.

The term observations (1 and 2), command observations (4 and 5), and timing-reset observation
(6) all hold in the same check;
no term observation is dropped. Compiler warnings from generated declarations are tolerated on
exit-0 consumers.

Classification: `new surface`. Base observation at
`cb094e6e896518d04f7d33d662c5087c4f4cda80`: `GqlMacro.expansionTimings`,
`GqlMacro.clearExpansionTimings`, `schemaCacheHit`, `gqlSchema`, command quotation, and the
`GqlMacro` library are absent (`git grep` above has no match), while the detector finds
`import GraphQL.Schema.SDL` and `GraphQL.Schema.SDL.parse` in `meta/Main.lean` at the same base.
Observed line for observation 6: `GM5.6 before=1 after=0`.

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

### GM8a — duplicate `gqlSchema` registration refused at the second schema identifier

Actor: a package consumer compiling a temp probe with `lean` via `Harness.runLeanFile` in a temp
directory holding compiled tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: elaboration of a probe importing `GqlMacro`, `FixtureSchema`, and `GeneratedSchema`
and containing two consecutive valid registrations
`gqlSchema FixtureSchema.schema "GeneratedSchema" "<tracked scalar-mapping JSON as a Lean string literal>"`;
the second registration is observed.

Then: compilation exits nonzero; the `: error:` diagnostic line contains the exact message
``gqlSchema: schema constant `FixtureSchema.schema` already has a registration``; its parsed
`file:line:column:` equals the probe name and the independently computed position of the
`FixtureSchema.schema` identifier in the second `gqlSchema` command; the diagnostic carries no
GraphQL parse or validation suffix. Single-registration consumers in GM2a and GM2b compile exit 0
in the same check run.

Classification: `new surface`. Base observation: shared base observation above; registration
and duplicate-registration refusal are absent at `cb094e6e896518d04f7d33d662c5087c4f4cda80`,
while the same detector finds the existing code generator, schema module, and vocabulary
fixture. Observed line: ``Gm8aDuplicateRegistrationProbe.lean:6:10: error: gqlSchema: schema constant `FixtureSchema.schema` already has a registration``.

### GM8b — command quotation without registration refused at the schema identifier

Actor: a package consumer compiling a temp probe with `lean` via `Harness.runLeanFile` in a temp
directory holding compiled tracked `FixtureSchema`.

Boundary: command elaboration of a probe importing `GqlMacro` and `FixtureSchema` with no
`gqlSchema` command and a top-level
`gql% FixtureSchema.schema GetEvent r#"<content of fixtures/codegen/get_event.graphql>"#`.

Then: compilation exits nonzero; the `: error:` diagnostic line contains the exact message
``gql%: schema constant `FixtureSchema.schema` has no gqlSchema registration``; its parsed
`file:line:column:` equals the probe name and the independently computed position of
`FixtureSchema.schema` in the `gql%` command; no code-generation or generated-command diagnostic
is present.

Classification: `new surface`. Base observation: shared base observation above; no pre-fix run
or cut is recorded. Observed line: ``Gm8bUnregisteredCommandProbe.lean:4:5: error: gql%: schema constant `FixtureSchema.schema` has no gqlSchema registration``.

### GM8c — invalid vocabulary module name refused at the vocabulary string literal

Actor: a package consumer compiling a temp probe with `lean` via `Harness.runLeanFile` in a temp
directory holding compiled tracked `FixtureSchema`.

Boundary: `gqlSchema FixtureSchema.schema "bad-module" "[]"` in a probe importing `GqlMacro`
and `FixtureSchema`; the vocabulary string is not a dotted Lean module or namespace name.

Then: compilation exits nonzero; the `: error:` diagnostic line contains the exact message
`invalid vocabulary module name bad-module; expected a dotted Lean module name`; its parsed
`file:line:column:` equals the probe name and the independently computed position of the opening
quote of the `"bad-module"` literal; no GraphQL or code-generation suffix is present.

Classification: `new surface`. Base observation: shared base observation above; no pre-fix run
or cut is recorded. Observed line: `Gm8cInvalidVocabularyProbe.lean:4:31: error: invalid vocabulary module name bad-module; expected a dotted Lean module name`.

### GM8d — malformed scalar-mapping JSON shape and member refusals at the mapping literal

Actor: package consumers compiling temp probes with `lean` via `Harness.runLeanFile` in a temp
directory holding compiled tracked `FixtureSchema`.

Boundary: six probes, each importing `GqlMacro` and `FixtureSchema` and issuing
`gqlSchema FixtureSchema.schema "GeneratedSchema" <mapping literal>`, where the mapping literal
decodes to one of the JSON texts below. Each probe's expected position is the opening quote of
that mapping literal, computed independently from the probe bytes.

Then: each probe exits nonzero; its `: error:` diagnostic line is at the computed mapping-literal
position and carries the stated message; no GraphQL or code-generation suffix is present:

1. malformed JSON `[` — message contains `scalar mapping spec parse error:`; the observed full
   detail is `offset 1: unexpected end of input`;
2. non-array spec `{}` — exact message
   `scalar mapping spec must be a JSON array of mapping objects`;
3. non-object entry `["x"]` — exact message
   `scalar mapping entry 0 must be a JSON object`;
4. unknown member `[{"name":"DateTime","leanType":"String","decoder":"asString","encoder":"e","extra":"x"}]`
   — exact message `scalar mapping entry 0 has unknown member(s): extra`;
5. missing member `[{"name":"DateTime","leanType":"String","encoder":"e"}]` — exact message
   `scalar mapping entry 0 is missing the member decoder`;
6. non-string member `[{"name":1,"leanType":"String","decoder":"asString","encoder":"e"}]` —
   exact message `scalar mapping entry 0 member name must be a string`.

Classification: `new surface`. Base observation: shared base observation above; scalar-mapping
registration refusal is absent at `cb094e6e896518d04f7d33d662c5087c4f4cda80`, while the same
detector finds the existing codegen scalar-mapping parser. No pre-fix run or cut is recorded.
Observed lines:
`Gm8dMalformedJsonProbe.lean:4:49: error: scalar mapping spec parse error: offset 1: unexpected end of input`;
`Gm8dNonArrayProbe.lean:4:49: error: scalar mapping spec must be a JSON array of mapping objects`;
`Gm8dNonObjectEntryProbe.lean:4:49: error: scalar mapping entry 0 must be a JSON object`;
`Gm8dUnknownMemberProbe.lean:4:49: error: scalar mapping entry 0 has unknown member(s): extra`;
`Gm8dMissingMemberProbe.lean:4:49: error: scalar mapping entry 0 is missing the member decoder`;
`Gm8dNonStringMemberProbe.lean:4:49: error: scalar mapping entry 0 member name must be a string`.

### GM8e — scalar-mapping `import` member refusals at the mapping literal

Actor and boundary: the same probe shape and `Harness.runLeanFile` boundary as GM8d, with two
mapping specs:

1. non-string `import` member
   `[{"name":"DateTime","leanType":"String","decoder":"asString","encoder":"e","import":1}]`;
2. invalid `import` module name
   `[{"name":"DateTime","leanType":"String","decoder":"asString","encoder":"e","import":"bad-import"}]`.

Then: each probe exits nonzero; its `: error:` diagnostic line is at the independently computed
opening quote of the mapping literal and contains the exact message
`scalar mapping entry 0 member import must be a string` (probe 1) and
`scalar mapping entry 0: invalid import module name bad-import; expected a dotted Lean module name`
(probe 2); no GraphQL or code-generation suffix is present.

Classification: `new surface`. Base observation: shared base observation above; no pre-fix run
or cut is recorded. Observed lines:
`Gm8eNonStringImportProbe.lean:4:49: error: scalar mapping entry 0 member import must be a string`;
`Gm8eInvalidImportNameProbe.lean:4:49: error: scalar mapping entry 0: invalid import module name bad-import; expected a dotted Lean module name`.

### GM8f — non-raw document literals refused at the literal in both quotation forms

Actor: package consumers compiling temp probes with `lean` via `Harness.runLeanFile` in a temp
directory holding compiled tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: two probes in one temp directory:

1. term probe importing `GqlMacro` and `FixtureSchema` with
   `def probe : GraphQL.Language.Document :=` followed by
   `gql% FixtureSchema.schema "query { __typename }"` (ordinary string literal);
2. command probe importing `GqlMacro`, `FixtureSchema`, and `GeneratedSchema`, issuing a valid
   `gqlSchema` registration, followed by
   `gql% FixtureSchema.schema GetEvent "query { __typename }"` (ordinary string literal; the
   literal refusal occurs before registration lookup or generated elaboration).

Then: each probe exits nonzero; the `: error:` diagnostic line contains the exact message
``gql% requires a raw string literal `r#"..."#` for the GraphQL document so GraphQL positions map into the Lean source``;
its parsed `file:line:column:` equals the probe name and the independently computed opening-quote
position of the ordinary document string literal; the output contains no `GraphQL parse error`,
GraphQL validation, or generated-command diagnostic.

Classification: `new surface`. Base observation: shared base observation above; no pre-fix run
or cut is recorded. Observed lines:
``Gm8fNonRawTermProbe.lean:5:28: error: gql% requires a raw string literal `r#"..."#` for the GraphQL document so GraphQL positions map into the Lean source``;
``Gm8fNonRawCommandProbe.lean:7:35: error: gql% requires a raw string literal `r#"..."#` for the GraphQL document so GraphQL positions map into the Lean source``.

### GM8g — `Codegen.buildOperation` failure reports at the invoking `gql%` command

Actor: a package consumer compiling a temp probe with `lean` via `Harness.runLeanFile` in a temp
directory holding compiled tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: probe imports `GqlMacro`, `FixtureSchema`, and `GeneratedSchema`, issues a valid
`gqlSchema` registration with the tracked scalar-mapping JSON, then elaborates
`gql% FixtureSchema.schema GetMissing r#"<content of fixtures/codegen/get_event.graphql>"#`;
the document validates but declares only the `GetEvent` operation, so
`Codegen.buildOperation` refuses the requested name.

Then: compilation exits nonzero; the `: error:` diagnostic line contains the exact message
`gql%: code generation failed: the operation is named GetEvent, not GetMissing`; its parsed
`file:line:column:` equals the probe name and the independently computed position of the `gql%`
command token; combined output contains no `gql-generated` text and no GraphQL validation-failed
or generated-command diagnostic, so the failure is the `buildOperation` refusal remapped to the
invoking command.

Classification: `new surface`. Base observation: shared base observation above; no pre-fix run
or cut is recorded. Observed line: `Gm8gBuildOperationProbe.lean:7:0: error: gql%: code generation failed: the operation is named GetEvent, not GetMissing`.

### GM8h — missing vocabulary import fails during generated-command elaboration at the invoking `gql%` command

Actor: a package consumer compiling a temp probe with `lean` via `Harness.runLeanFile` in a temp
directory holding compiled tracked `FixtureSchema` and `GeneratedSchema` (present in the temp
directory but deliberately not imported by the probe).

Boundary: probe imports only `GqlMacro` and `FixtureSchema`, issues
`gqlSchema FixtureSchema.schema "GeneratedSchema" "<tracked scalar-mapping JSON as a Lean string literal>"`,
and elaborates `gql% FixtureSchema.schema GetEvent r#"<content of fixtures/codegen/get_event.graphql>"#`;
validation and `buildOperation` succeed, and generated declarations reference the unimported
vocabulary module's symbols.

Then: compilation exits nonzero; a `: error:` diagnostic line parses to the probe name and the
independently computed position of the invoking `gql%` command token (6:0 in this shape) and
contains `` unknown namespace `GeneratedSchema` ``; combined output contains the unresolved
vocabulary diagnostics `` Unknown identifier `GqlDecodeScalar_DateTime` ``,
`` Unknown identifier `GqlDecodeArray` ``, and
`` Unknown identifier `GqlEncodeScalar_DateTime` ``, and
names `GqlPresence` with typeclass-stuck errors; at least one unresolved-identifier diagnostic is
at the computed position; every `: error:` line carrying a probe-file location reports that same
computed line and column. Combined output contains none of
`gql%: generated command failed to elaborate:`, `gql-generated`, `code generation failed`,
schema diagnostics (`schema constant` or registration refusal), `GraphQL parse error`,
`GraphQL validation`, or a `(GraphQL` suffix.

Classification: `new surface`. Base observation: shared base observation above; no pre-fix run
or cut is recorded. Observed diagnostics (all probe-file error headers at the independently
computed invoking command position `6:0`):

```
Gm8hMissingVocabularyImportProbe.lean:6:0: error: unknown namespace `GeneratedSchema`
Gm8hMissingVocabularyImportProbe.lean:6:0: error: typeclass instance problem is stuck
Gm8hMissingVocabularyImportProbe.lean:6:0: error: typeclass instance problem is stuck
Gm8hMissingVocabularyImportProbe.lean:6:0: error(lean.unknownIdentifier): Unknown identifier `GqlDecodeScalar_DateTime`
Gm8hMissingVocabularyImportProbe.lean:6:0: error(lean.unknownIdentifier): Unknown identifier `GqlDecodeScalar_DateTime`
Gm8hMissingVocabularyImportProbe.lean:6:0: error(lean.unknownIdentifier): Unknown identifier `GqlDecodeArray`
Gm8hMissingVocabularyImportProbe.lean:6:0: error: Type mismatch
Gm8hMissingVocabularyImportProbe.lean:6:0: error: Function expected at
Gm8hMissingVocabularyImportProbe.lean:6:0: error(lean.invalidField): Invalid field notation: Field projection operates on types of the form `C ...` where C is a constant. The expression
Gm8hMissingVocabularyImportProbe.lean:6:0: error(lean.unknownIdentifier): Unknown identifier `GqlEncodeScalar_DateTime`
Gm8hMissingVocabularyImportProbe.lean:6:0: error(lean.invalidField): Invalid field notation: Field projection operates on types of the form `C ...` where C is a constant. The expression
Gm8hMissingVocabularyImportProbe.lean:6:0: error(lean.invalidField): Invalid field notation: Field projection operates on types of the form `C ...` where C is a constant. The expression
Gm8hMissingVocabularyImportProbe.lean:6:0: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.omitted` could not be determined
Gm8hMissingVocabularyImportProbe.lean:6:0: error: Application type mismatch: The argument
Gm8hMissingVocabularyImportProbe.lean:6:0: error: Function expected at
Gm8hMissingVocabularyImportProbe.lean:6:0: error: invalid {...} notation, expected type is not of the form (C ...)
Gm8hMissingVocabularyImportProbe.lean:6:0: error: Function expected at
```

Continuation lines name `GqlScalar_DateTime` in the type-mismatch diagnostic and `GqlPresence` in
the function-expected and invalid-application diagnostics. No
`gql%: generated command failed to elaborate:` line, `gql-generated` filename, `code generation
failed` text, schema/registration refusal, or GraphQL parse/validation diagnostic is emitted.
`Command.elabCommand` logs elaboration exceptions through `withLogging` rather than rethrowing,
so generated-command errors are logged directly at the remapped invoking command position.

### GM9a — inferred command quotation matches explicit GetEvent declarations at file root

Actor: a package consumer running two temp Lean programs (inferred and explicit control) via
`Harness.runLeanProgram` in one temp directory after compiling tracked `FixtureSchema` and
`GeneratedSchema`.

Boundary: elaboration at file root of
`gql% FixtureSchema.schema r#"<content of fixtures/codegen/get_event.graphql>"#` in the inferred
program and `gql% FixtureSchema.schema GetEvent r#"<content of fixtures/codegen/get_event.graphql>"#`
in the explicit program, each after a root
`gqlSchema FixtureSchema.schema "GeneratedSchema" "<scalar-mapping JSON as a Lean string literal>"`
registration; both sources import `GqlMacro`, `FixtureSchema`, `GeneratedSchema`, and
`open Lean (Json)`.

Then:

1. Both programs exit 0 within 120 seconds and each prints exactly one line matching
   `GM9a documentEq=<bool> fieldsEq=<bool> builderEq=<bool> encodeEq=<bool> decodeEq=<bool> operationOk=<bool> requestOk=<bool>`.
   The inferred line equals the explicit line byte-for-byte, and both equal
   `GM9a documentEq=true fieldsEq=true builderEq=true encodeEq=true decodeEq=true operationOk=true requestOk=true`.
2. `Generated_GetEvent.gqlDocument : String` equals the canonical GetEvent text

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

   with no trailing newline; `documentEq` binds this.
3. The generated declarations match `fixtures/codegen/GeneratedEvent.lean` bytes by typed
   bindings rather than text matching: variables type
   `Generated_GetEvent.GqlVariables_GetEvent` with record literal
   `{ gql_id := "event-1", gql_since := .omitted, gql_until := "2026-01-01T00:00:00Z" }` and
   typed field projections `gql_id : String`,
   `gql_since : GeneratedSchema.GqlPresence (Option GeneratedSchema.GqlScalar_DateTime)`,
   `gql_until : GeneratedSchema.GqlScalar_DateTime`; encoder
   `Generated_GetEvent.GqlEncodeVariables_GetEvent : Generated_GetEvent.GqlVariables_GetEvent → Except String Json`;
   builder bound at type
   `(gql_id : String) → (gql_until : GeneratedSchema.GqlScalar_DateTime) → (gql_since : GeneratedSchema.GqlPresence (Option GeneratedSchema.GqlScalar_DateTime)) → Generated_GetEvent.GqlVariables_GetEvent`,
   exercised both positionally as `GqlBuildVariables_GetEvent "event-1" "2026-01-01T00:00:00Z"`
   (default `since`) and by named arguments `(gql_id := "event-1") (gql_until := "2026-01-01T00:00:00Z") (gql_since := .omitted)`,
   with `builderEq` asserting both results equal `variables` via derived `BEq`; decoder
   `Generated_GetEvent.GqlDecode_GetEvent : Json → Except GraphQL.Response.DecodeError (GraphQL.Response.Response Generated_GetEvent.GqlObject_0)`;
   operation
   `Generated_GetEvent.GqlOperation_GetEvent : Except GraphQL.Protocol.Operation.OperationError (GraphQL.Protocol.Operation.Operation Generated_GetEvent.GqlVariables_GetEvent)`;
   request bound at type
   `(gql_id : String) → (gql_until : GeneratedSchema.GqlScalar_DateTime) → (gql_since : GeneratedSchema.GqlPresence (Option GeneratedSchema.GqlScalar_DateTime)) → Except GraphQL.Protocol.Operation.OperationError GraphQL.Protocol.Http.Request`,
   called as `GqlRequest_GetEvent "event-1" "2026-01-01T00:00:00Z"` with the default `since`.
4. Encoding `variables` yields `.ok encoded` whose object member `id` equals
   `Json.str "event-1"`, member `until` equals `Json.str "2026-01-01T00:00:00Z"`, and member
   `since` is absent; `encodeEq` binds these.
5. Decoding the envelope
   `{"data":{"event":{"id":"event-1","startsAt":"2026-01-01T08:00:00Z","recordedAt":"2026-01-05T10:00:00Z","milestones":["2026-02-02T09:00:00Z","2026-03-03T09:00:00Z"]}}}`
   yields `response.data` `.value data`, `data.gql_event : Option Generated_GetEvent.GqlObject_1`
   holding `some event`, and typed field values
   `event.gql_id : String == "event-1"`,
   `event.gql_startsAt : GeneratedSchema.GqlScalar_DateTime == "2026-01-01T08:00:00Z"`,
   `event.gql_recordedAt : Option GeneratedSchema.GqlScalar_DateTime == some "2026-01-05T10:00:00Z"`,
   and
   `event.gql_milestones : Option (Array GeneratedSchema.GqlScalar_DateTime) == some #["2026-02-02T09:00:00Z", "2026-03-03T09:00:00Z"]`;
   `decodeEq` binds response and event presence and `fieldsEq` binds the four field values.
6. `Generated_GetEvent.GqlOperation_GetEvent` results in `.ok _` and
   `Generated_GetEvent.GqlRequest_GetEvent "event-1" "2026-01-01T00:00:00Z"` results in `.ok _`;
   `operationOk` and `requestOk` bind these.

Why: an inferred sole-named-operation document must elaborate the same declarations and runtime
values as naming that operation explicitly.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM9a`.

### GM9b — inferred command quotation matches explicit form in a nested namespace, restores scope, and does not leak

Actor: a package consumer running two temp programs (nested inferred and nested explicit control)
via `Harness.runLeanProgram`, plus compile probes via `Harness.runLeanFile`, in one temp directory
after compiling tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: elaboration inside `namespace Demo` of
`gql% FixtureSchema.schema r#"<content of fixtures/codegen/get_event.graphql>"#` (inferred) and
`gql% FixtureSchema.schema GetEvent r#"<content of fixtures/codegen/get_event.graphql>"#`
(explicit control), each after the root registration; plus negative and affirmative probes for
scope and open leakage.

Then:

1. Both nested consumers declare the command inside `namespace Demo`, then
   `def afterNested : Nat := 1` inside `Demo`, `end Demo`, and `def afterRoot : Nat := 2` at
   root. Each exits 0 within 120 seconds and prints exactly one line matching
   `GM9b documentEq=<bool> fieldsEq=<bool> builderEq=<bool> encodeEq=<bool> decodeEq=<bool> operationOk=<bool> requestOk=<bool> scopeRestored=<bool>`;
   the inferred line equals the explicit line byte-for-byte and both equal the exact all-true
   line. Every declaration access is qualified under `Demo.Generated_GetEvent` (`gqlDocument`,
   `GqlVariables_GetEvent`, `GqlEncodeVariables_GetEvent`, `GqlBuildVariables_GetEvent`,
   `GqlDecode_GetEvent`, `GqlObject_0`, `GqlObject_1`, `GqlOperation_GetEvent`,
   `GqlRequest_GetEvent`) and asserts the same typed bindings and values as GM9a; `scopeRestored`
   holds when `Demo.afterNested == 1 && afterRoot == 2`.
2. Root-leak probe: a source with the root registration, `namespace Demo`, the inferred command
   inside `Demo`, `end Demo`, and `def leak : String := Generated_GetEvent.gqlDocument` exits
   nonzero with an unknown-identifier diagnostic (`unknownIdentifier` or `Unknown identifier`)
   naming `Generated_GetEvent`. Affirmative control in the same case: the same source shape with
   the inferred command at root and `def sink : String := Generated_GetEvent.gqlDocument`
   compiles with exit 0.
3. Open-leak probe: a source with the root registration, `namespace Demo`, the inferred command
   inside `Demo`, and `def openLeak : Type := GqlScalar_DateTime` inside `Demo` before
   `end Demo` exits nonzero with an unknown-identifier diagnostic naming `GqlScalar_DateTime`.
   Affirmative control in the same case: a source importing `GeneratedSchema`, executing
   `open GeneratedSchema`, and declaring `def sink : Type := GqlScalar_DateTime` compiles with
   exit 0.

Why: inferred declarations belong to the invoking namespace, and the enclosing scope and open
set must be exactly as the explicit form leaves them.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM9b`.

### GM10a — inferred command refuses a fragment-only document at the invoking command; explicit form's validation refusal is unchanged

Actor: a package consumer compiling temp probes via `Harness.runLeanFile` in one temp directory
holding compiled tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: probe sources import `GqlMacro`, `FixtureSchema`, and `GeneratedSchema`, issue the root
`gqlSchema FixtureSchema.schema "GeneratedSchema" "<scalar-mapping JSON as a Lean string literal>"`
registration, and elaborate either the inferred command
`gql% FixtureSchema.schema r#"fragment EventFields on Event { id }"#` or the explicit control
`gql% FixtureSchema.schema GetEvent r#"fragment EventFields on Event { id }"#`. Positions are
computed independently from the probe source bytes (one-based line, zero-based character column,
`FileMap.toPosition` convention).

Then:

1. Inferred probe: compilation exits nonzero. The `: error:` diagnostic line contains the exact
   message
   `gql%: the document declares no operation; the explicit operation-name form is required`;
   its parsed `file:line:column:` equals the probe name and the independently computed position of
   the `gql%` token (first character of `gql%`). Combined stdout and stderr contain none of
   `GraphQL parse error`, `GraphQL validation`, `code generation failed`,
   `generated command failed`, `gql-generated`, or `(GraphQL`, proving inference refuses before
   validation or generation.
2. Explicit control: compilation exits nonzero. The `: error:` diagnostic text contains
   `GraphQL validation failed in the fragment rules (fragmentUsed)`, `EventFields`, and
   `(GraphQL 1:1)` across its header and continuation lines; its parsed `file:line:column:`
   equals the probe name and the independently
   computed mapped Lean position of the raw-string content's first byte (`fragment`); combined
   output contains none of `code generation failed`, `generated command failed`, `gql-generated`,
   or the inferred no-operation refusal message, so validation refuses before generation.

Why: zero-operation documents are refused by the inferred form before validation with the
explicit-form guidance, while the explicit form keeps its existing validation refusal.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM10a`.

### GM10b — inferred command refuses a multi-operation document at the invoking command; explicit form still selects one named operation

Actor: a package consumer compiling a temp probe via `Harness.runLeanFile` and running a temp
consumer via `Harness.runLeanProgram` in one temp directory holding compiled tracked
`FixtureSchema` and `GeneratedSchema`.

Boundary: tracked document `fixtures/codegen/multi_operation.graphql` (declaring named operations
`SelectedOperation` and `OtherOperation`). Inferred probe: registration followed by
`gql% FixtureSchema.schema r#"<content of fixtures/codegen/multi_operation.graphql>"#`. Explicit
control consumer: registration followed by
`gql% FixtureSchema.schema SelectedOperation r#"<content of fixtures/codegen/multi_operation.graphql>"#`,
then uses `Generated_SelectedOperation`.

Then:

1. Inferred probe: compilation exits nonzero; the `: error:` diagnostic line contains the exact
   message
   `gql%: the document declares more than one operation; the explicit operation-name form is required`;
   its parsed `file:line:column:` equals the probe name and the independently computed position of
   the `gql%` token. Combined output contains none of `GraphQL parse error`, `GraphQL validation`,
   `code generation failed`, `generated command failed`, `gql-generated`, or `(GraphQL`.
2. Explicit control: `lean --run` exits 0 within 120 seconds and prints exactly
   `GM10b documentEq=true decodeEq=true operationOk=true requestOk=true`.
   `Generated_SelectedOperation.gqlDocument : String` equals

   ```
   query SelectedOperation {
     event(id: "e1", until: "2024-01-01T00:00:00Z") {
       id
       title
     }
   }
   ```

   `Generated_SelectedOperation.GqlDecode_SelectedOperation` decodes
   `{"data":{"event":{"id":"e1","title":"Milestone"}}}` binding
   `event.gql_id : String == "e1"` and `event.gql_title : String == "Milestone"`;
   `Generated_SelectedOperation.GqlOperation_SelectedOperation` and
   `Generated_SelectedOperation.GqlRequest_SelectedOperation` each return `.ok _`.

Why: multi-operation documents are refused by the inferred form with the explicit-name guidance,
while the explicit form still selects the requested operation from the same document.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM10b`.

### GM10c — inferred command refuses a sole anonymous operation at the invoking command; explicit form still names it

Actor: a package consumer compiling a temp probe via `Harness.runLeanFile` and running a temp
consumer via `Harness.runLeanProgram` in one temp directory holding compiled tracked
`FixtureSchema` and `GeneratedSchema`.

Boundary: tracked document `fixtures/codegen/anonymous_event.graphql` (a sole operation with no
declared name). Inferred probe: registration followed by
`gql% FixtureSchema.schema r#"<content of fixtures/codegen/anonymous_event.graphql>"#`. Explicit
control consumer: registration followed by
`gql% FixtureSchema.schema AnonymousEvent r#"<content of fixtures/codegen/anonymous_event.graphql>"#`,
then uses `Generated_AnonymousEvent`.

Then:

1. Inferred probe: compilation exits nonzero; the `: error:` diagnostic line contains the exact
   message
   `gql%: the sole operation is anonymous; the explicit operation-name form is required`;
   its parsed `file:line:column:` equals the probe name and the independently computed position of
   the `gql%` token. Combined output contains none of `GraphQL parse error`, `GraphQL validation`,
   `code generation failed`, `generated command failed`, `gql-generated`, or `(GraphQL`.
2. Explicit control: `lean --run` exits 0 within 120 seconds and prints exactly
   `GM10c documentEq=true decodeEq=true operationOk=true requestOk=true`.
   `Generated_AnonymousEvent.gqlDocument : String` equals

   ```
   query {
     event(id: "e1", until: "2024-01-01T00:00:00Z") {
       id
       title
       status
     }
   }
   ```

   `Generated_AnonymousEvent.GqlDecode_AnonymousEvent` decodes
   `{"data":{"event":{"id":"e1","title":"Opening","status":"LIVE"}}}` binding
   `event.gql_id : String == "e1"`, `event.gql_title : String == "Opening"`, and
   `event.gql_status : GeneratedSchema.GqlEnum_EventStatus == .«LIVE»`;
   `Generated_AnonymousEvent.GqlOperation_AnonymousEvent` and
   `Generated_AnonymousEvent.GqlRequest_AnonymousEvent` each return `.ok _`.

Why: a sole anonymous operation is refused by the inferred form with the explicit-name guidance,
while the explicit form still names and elaborates it as before.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM10c`.

### GM11a — inferred command preserves schema cache and timing records

Actor: a package consumer running two temp programs (inferred and explicit control) via
`Harness.runLeanProgram` in one temp directory after compiling tracked `FixtureSchema` and
`GeneratedSchema`.

Boundary: the inferred program registers the schema, expands
`gql% FixtureSchema.schema r#"<content of fixtures/codegen/get_event.graphql>"#` at top level
and again inside `namespace Demo`, and prints every `GqlMacro.expansionTimings` record in `main`;
the explicit control program does the same with
`gql% FixtureSchema.schema GetEvent r#"<content of fixtures/codegen/get_event.graphql>"#`.

Then: both programs exit 0 within 120 seconds and print exactly two `timing ...` lines in the
ordered format
`timing form=<form> schemaConstant=<name> schemaCacheHit=<true|false> schemaAccessMs=<n> validationMs=<n> generationMs=<n> elaborationMs=<n> totalMs=<n>`.
Each line parses into ordered key-value pairs with keys exactly
`[form, schemaConstant, schemaCacheHit, schemaAccessMs, validationMs, generationMs, elaborationMs, totalMs]`.
For both programs, record 1 has `form=command`, `schemaConstant=FixtureSchema.schema`,
`schemaCacheHit=false`; record 2 has `form=command`, `schemaConstant=FixtureSchema.schema`,
`schemaCacheHit=true`; every one of `schemaAccessMs`, `validationMs`, `generationMs`,
`elaborationMs`, `totalMs` parses as `Nat` with no cost bound asserted. The inferred program's two
`(form, schemaConstant, schemaCacheHit)` tuples equal the explicit program's two tuples in order.

Why: the inferred form expands through the same per-constant schema cache and records the same
command timing shape as the explicit form.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM11a`.

### GM11b — inferred command maps GraphQL validation diagnostics into the raw-string content position

Actor: a package consumer compiling two temp probes (inferred and explicit control) via
`Harness.runLeanFile` in one temp directory holding compiled tracked `FixtureSchema` and
`GeneratedSchema`.

Boundary: probes with the root registration followed by
`gql% FixtureSchema.schema r#"<DOC>"#` (inferred) and
`gql% FixtureSchema.schema GetEvent r#"<DOC>"#` (explicit control), where `<DOC>` is
`query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) { event(id: $id, since: $since, until: $until) { id noSuchField } }`
on one line. The GraphQL column of `noSuchField` in `<DOC>` and the mapped Lean line and
zero-based character column of its first content byte in each probe are computed independently
from the probe bytes.

Then: both probes exit nonzero. Each has a `: error:` diagnostic containing
`GraphQL validation failed in the field rules (fieldExists)`, `noSuchField`, and
`(GraphQL 1:<independently computed column of noSuchField in DOC>)` across its header and
continuation lines; its parsed
`file:line:column:` equals that probe's file name and the independently computed mapped Lean
position of the first byte of `noSuchField` inside the raw-string content; the message text after
`: error: ` is byte-equal between the inferred and explicit probes. The inferred probe's combined
output contains none of `code generation failed`, `generated command failed`, or
`gql-generated`, proving validation fails before generation.

Why: the inferred form reports the same mapped GraphQL validation diagnostic at the raw-string
content position as the explicit form.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM11b`.

### GM11c — inferred command remaps generated-command duplicate-declaration diagnostics to the invoking command

Actor: a package consumer compiling temp probes and a control via `Harness.runLeanFile` in one
temp directory holding compiled tracked `FixtureSchema` and `GeneratedSchema`.

Boundary: probe sources import `GqlMacro`, `FixtureSchema`, and `GeneratedSchema`, register the
schema, open `namespace DuplicateInferredNs` (or `DuplicateExplicitNs` for the explicit control),
and elaborate the same command twice inside that namespace before `end`. Inferred command
`gql% FixtureSchema.schema r#"<content of fixtures/codegen/get_event.graphql>"#`; explicit
control `gql% FixtureSchema.schema GetEvent r#"<content of fixtures/codegen/get_event.graphql>"#`.
The second `gql%` token position is computed independently from each probe's bytes.

Then:

1. Inferred duplicate probe (second `gql%` unindented): compilation exits nonzero; there is at
   least one `: error:` line containing `has already been declared`; at least one such line names
   `DuplicateInferredNs.Generated_GetEvent` and `has already been declared`; every such line
   parses to the probe file and the independently computed line and zero-based column of the
   second `gql%` token; combined stdout and stderr contain no `gql-generated` substring.
2. Inferred indented variant (second `gql%` indented two leading spaces): compilation exits
   nonzero; every `: error:` line containing `has already been declared` reports the probe file
   and the independently computed line and column (column 2) of the second `gql%` token; combined
   output contains no `gql-generated` substring.
3. Explicit duplicate control (same shape with the explicit command, namespace
   `DuplicateExplicitNs`): compilation exits nonzero; `: error:` lines containing
   `has already been declared` name `DuplicateExplicitNs.Generated_GetEvent` and report the probe
   file and the independently computed line and column of the second `gql%` token; combined
   output contains no `gql-generated` substring.
4. Single-inferred-expansion control: the same inferred source shape with one command expansion
   compiles with exit 0 and emits no line containing `has already been declared`.

Why: diagnostics from elaborating generated declarations are attributed to the invoking inferred
`gql%` command, never to a generated source name.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM11c`.

### GM11d — inferred command suppresses generated-declaration linter warnings with same-run affirmative controls

Actor: a package consumer compiling temp sources via `Harness.runLeanFile` in one temp directory
holding compiled tracked `FixtureSchema` and `GeneratedSchema`, through a shared warning scanner
collecting every combined stdout and stderr warning diagnostic line carrying `: warning:` (hint
lines mentioning `warning:` are not diagnostics).

Boundary: the inferred command
`gql% FixtureSchema.schema r#"<content of fixtures/codegen/get_event.graphql>"#` under
`set_option linter.missingDocs true in` after the root registration. Three sources share the
scanner in one run:

1. Clean inferred consumer: imports `GqlMacro`, `FixtureSchema`, and `GeneratedSchema`, registers
   the schema, elaborates the inferred command under `set_option linter.missingDocs true in`, and
   declares `def gqlGeneratedDoc : String := Generated_GetEvent.gqlDocument`. Compilation exits 0
   within 120 seconds and the scanner finds zero warning lines.
2. Generated-declaration affirmative control: a temp copy of tracked
   `fixtures/codegen/GeneratedEvent.lean` with `set_option linter.missingDocs true` inserted
   after its module docstring and immediately before `namespace Generated_GetEvent`, compiled
   against the compiled `GeneratedSchema`. Compilation exits 0 and the same scanner finds at
   least one warning line containing `missing doc string` and naming `GqlObject_1`.
3. Combined command-plus-user warning control: inferred consumer with the same registration and
   inferred command under `set_option linter.missingDocs true in`, followed by
   `def gqlUnusedControl (gqlUnusedArg : Nat) : Nat := 1` at a source position computed
   independently from the control bytes. Compilation exits 0 within 120 seconds; the same
   scanner finds exactly one warning line; its `<file>:<line>:<column>: warning:` prefix names
   the control source file and the independently computed line and zero-based column of the
   `gqlUnusedArg` binder, and the warning text names `gqlUnusedArg`; no generated-declaration
   warning is present.

Why: generated declarations from the inferred command stay isolated from the missing-docs linter
while the user's own linter diagnostics remain active.

Classification: `new surface`. Base observation: shared base observation for
`b23197e79b14ee18d6577913866a4e54dec96760` above. No pre-fix run or cut.

Focused check: `tests/macro/.lake/build/bin/macro-check` from the repository root; case `GM11d`.
