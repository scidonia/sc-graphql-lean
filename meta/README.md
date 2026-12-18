# Schema facts codec, schema-module generator, and quotation macro

`meta/` is the `schema-module` Lake package. It carries a compact validation-facts codec for a
pinned GraphQL schema, the `schema-module-gen` executable that emits a Lean module holding those
facts, the `GqlMacro` library that supplies the elaboration-time `gql%` quotation and `gqlSchema`
registration over generated schema modules, and the tracked generated fixture modules under
`fixtures/schema-module/`. Its check packages are `tests/schema-module/` and `tests/macro/`.

The package is separate from the root `graphql` package, so a plain root `lake build` compiles
only `GraphQL`. The package requires the root `graphql` package and the `codegen` package as path
dependencies. The codec library has no `Lean` meta dependency; the generator executable may
import `Lean` for JSON parsing and `reprStr`, and the `GqlMacro` library imports `Lean`, the
GraphQL and codegen modules, and `SchemaModule.Facts`.

## Package layout

All paths below are relative to the repository root.

- `meta/SchemaModule/Facts.lean` - the validation-facts codec, namespace
  `SchemaModule.Facts`.
- `meta/SchemaModule.lean` - the codec library root module.
- `meta/GqlMacro.lean` - the macro library root module, importing the GraphQL, codegen, and codec
  modules that the quotation surface needs.
- `meta/GqlMacro/Timing.lean` - expansion timing report types and the process-global accessors.
- `meta/GqlMacro/Schema.lean` - schema constant resolution, payload access, decode, and cache.
- `meta/GqlMacro/Diagnostics.lean` - raw-string document handling and GraphQL diagnostic mapping.
- `meta/GqlMacro/ToExpr.lean` - `ToExpr` instances for executable-document AST values.
- `meta/GqlMacro/Term.lean` - the term quotation form.
- `meta/GqlMacro/Registration.lean` - the `gqlSchema` command and registration environment
  extension.
- `meta/GqlMacro/Command.lean` - the command quotation form and generated-declaration
  elaboration.
- `meta/Main.lean` - the `schema-module-gen` executable.
- `meta/lakefile.lean`, `meta/lean-toolchain`, `meta/lake-manifest.json` - the package
  definition and Lake manifest; the default targets are the `SchemaModule` and `GqlMacro`
  libraries and the `schema-module-gen` executable.
- `fixtures/schema-module/FixtureSchema.lean`,
  `fixtures/schema-module/ServiceNeutralSchema.lean` - the tracked generated fixture modules.
- `tests/schema-module/` - the schema-module check package: its Lake package files, `Main.lean`,
  the `SchemaModuleCheck/Harness.lean` helpers, the case modules under
  `tests/schema-module/SchemaModuleCheck/`, and the behavior contract document
  `tests/schema-module/schema-module.contract.md`.
- `tests/macro/` - the `gql-macro-check` package: `lakefile.lean`, `lean-toolchain`,
  `lake-manifest.json`, `Main.lean`, the `MacroCheck/Harness.lean` helpers, the scenario modules
  `tests/macro/MacroCheck/C1.lean` through `C7.lean`, `C9.lean`, and `C10.lean`, and the behavior
  contract document `tests/macro/gql-macro.contract.md`. No tracked fixtures live under
  `fixtures/macro/`; the check uses the tracked schema-module and codegen fixtures.

## Validation-facts codec

The codec lives in `meta/SchemaModule/Facts.lean` under namespace `SchemaModule.Facts`, and
imports only `GraphQL.Schema.Type` and the language types it re-exports. It has no `Lean` meta
dependency.

Public surface:

- `encodeFacts : GraphQL.Schema.Schema → String` - deterministic encoding of the
  validation-fact surface.
- `decodeFacts : String → Except String GraphQL.Schema.Schema` - decoding that preserves
  declaration and member order, reconstructs only the carried surface, and refuses malformed
  input with a labelled line-and-shape error.
- `decodeOrEmpty : String → GraphQL.Schema.Schema` - decoding that returns the empty schema `{}`
  when the payload does not decode; generated modules use this for their `schema` constant.

### Validation-fact contract

The encoded facts preserve the surface validation reads:

- query, mutation, and subscription root type names;
- declared types in declaration order: scalars, objects with implemented interfaces and fields,
  interfaces with implemented interfaces and fields, unions with member types, enums with value
  names, and input objects with their `@oneOf` flag and input fields;
- object and interface fields with arguments and type references, and each argument's
  default-value presence;
- input fields with type references and default-value presence;
- enum values, implemented interface names, and union member names in declared order;
- directive definitions with their arguments, locations, and repeatable flag, including each
  directive argument's type reference and default-value presence.

The following are explicitly outside the validation-fact surface and are dropped:

- descriptions everywhere (schema, types, fields, arguments, enum values, input fields, and
  directive definitions);
- default-value contents: a present default decodes as the placeholder `some .null`, so
  `isSome` remains true while the written value is not recoverable;
- schema descriptions and applied directives, and applied directive applications other than an
  input object's `@oneOf`.

An input object's `@oneOf` application is preserved. Decoding an encoded schema and encoding the
result again reproduces the same payload.

### Facts line format

The payload is tab-separated lines ending with LF and a trailing LF. Each record is one line:

| Record | Meaning |
| --- | --- |
| `R\t<query\|->\t<mutation\|->\t<subscription\|->` | roots line, always first; `-` means absent |
| `S\t<name>` | scalar type |
| `O\t<name>\t<interfaces>` | object type, followed by its `F` records |
| `I\t<name>\t<interfaces>` | interface type, followed by its `F` records |
| `F\t<name>\t<typeRef>\t<arguments>` | object or interface field |
| `U\t<name>\t<members>` | union type |
| `E\t<name>\t<values>` | enum type |
| `N\t<name>\t<oneOf 0\|1>` | input object type, followed by its `f` records |
| `f\t<name>\t<typeRef>\t<defaultPresence 0\|1>` | input-object field |
| `D\t<name>\t<locations>\t<repeatable 0\|1>\t<arguments>` | directive definition |

Lists are comma-separated, with `-` for an empty list. Type references use GraphQL's written
syntax: `T`, `T!`, `[T]`, `[T]!`. Argument lists are comma-separated `name:typeRef:0|1` entries
with `-` for no arguments. Directive locations use camelCase names such as `query`, `field`,
`fieldDefinition`, `inputFieldDefinition`, and `directiveDefinition`. `decodeFacts` reports
malformed input as a labelled `facts line <n>: ...` error.

## Generator executable

Build the package and its binary from the repository root:

```sh
nix develop "path:$PWD" -c lake -d meta build
```

The binary is written to `meta/.lake/build/bin/schema-module-gen`.

### Commands

The command forms match the executable's `--help` output:

```text
usage: schema-module-gen sdl <schema.graphql> <output.lean> <namespace>
       schema-module-gen introspection <introspection.json> <output.lean> <namespace>
       schema-module-gen --help | -h
```

With the built binary:

```sh
nix develop "path:$PWD" -c ./meta/.lake/build/bin/schema-module-gen sdl <schema.graphql> <output.lean> <namespace>
nix develop "path:$PWD" -c ./meta/.lake/build/bin/schema-module-gen introspection <introspection.json> <output.lean> <namespace>
nix develop "path:$PWD" -c ./meta/.lake/build/bin/schema-module-gen --help
```

`-h` is equivalent to `--help` and prints the same usage text, exiting 0.

`<namespace>` must be one or more dot-separated ASCII Lean identifier components, for example
`My.Schema`. `sdl` mode parses the input with `GraphQL.Schema.SDL.parse`; `introspection` mode
parses the JSON with `Lean.Data.Json.parse` and converts it with
`GraphQL.Schema.Introspection.fromIntrospection`.

### Refusal protocol and determinism

On success, the generator writes exactly the deterministic module bytes to `<output.lean>` and
exits 0. Output is a pure function of the encoded facts, the namespace, and a fixed template:
there are no timestamps, input or output paths, tool versions, or other generation-time data in
the emitted text.

A refusal - wrong argument count, unknown mode, invalid or empty namespace, unreadable input,
SDL parse error, introspection JSON parse error, or introspection conversion error - prints
exactly one line beginning `error: ` on stderr, exits with status 1, and writes no output file.
The output path is written only after arguments, namespace, input, parse or conversion, and
encoding all succeed; a write failure also prints one `error: ` line and exits with status 1.

### Generated module

For namespace `<Ns>`, the emitted text is pure ASCII with LF line endings and a trailing newline.
It imports only `SchemaModule.Facts` (no Lean meta dependency) and exposes:

- `def encoded : String` - the encoded validation-facts payload;
- `def decode : Except String GraphQL.Schema.Schema` -
  `SchemaModule.Facts.decodeFacts encoded`, reporting a labelled facts-decode error;
- `def schema : GraphQL.Schema.Schema` - `SchemaModule.Facts.decodeOrEmpty encoded`, the
  decoded schema constant.

Its module docstring states the public names and the validation-fact boundary. A module compiled
from the facts needs no `maxRecDepth` or `maxHeartbeats` option and embeds no SDL or full schema
literal.

The quotation macro accesses a generated module through its public names: `<Ns>.schema` names the
schema constant and the sibling `<Ns>.encoded` constant is the payload string. The macro reads
that string literal from the constant's value, decodes it with `SchemaModule.Facts.decodeFacts`,
and caches the decoded schema per resolved schema constant name. No extra accessor is emitted.

## Elaboration-time quotation macro

The `GqlMacro` library supplies two `gql%` quotation forms and the `gqlSchema` registration
command. A consumer imports `GqlMacro`, the generated schema module whose `<Namespace>.schema`
constant it names, and (for command quotations) the generated vocabulary module it registers.
`GqlMacro` imports `Lean`, the GraphQL modules and codegen modules the generated declarations
refer to, and `SchemaModule.Facts`, so a generated operation needs no additional imports beyond
`GqlMacro`, the schema module, and the vocabulary module. The macro library never imports
`GraphQL.Schema.SDL` and never calls `SDL.parse`.

A consumer module has this shape:

```lean
import GqlMacro
import FixtureSchema
import GeneratedSchema

gqlSchema FixtureSchema.schema "GeneratedSchema"
  "[{\"name\":\"DateTime\",\"leanType\":\"String\",\"decoder\":\"asString\",\"encoder\":\"fun gqlValue => .ok (Json.str gqlValue)\"}]"

def eventDocument : GraphQL.Language.Document :=
  gql% FixtureSchema.schema r#"query { users(first: 10) { id name } }"#

gql% FixtureSchema.schema GetEvent r#"query GetEvent($id: ID!, $since: DateTime, $until: DateTime!) { event(id: $id, since: $since, until: $until) { id startsAt recordedAt milestones } }"#

#check Generated_GetEvent.GqlDecode_GetEvent
```

### Term form

```text
gql% <schemaConstant> <rawString>
```

The term form takes a generated schema constant and a raw-string GraphQL executable document. It
parses and validates the document against the schema at elaboration time and elaborates to the
validated `GraphQL.Language.Document` value. Canonical printed text is available through the
existing printer, for example `GraphQL.Language.printDocument eventDocument`. The form needs no
`gqlSchema` registration and no vocabulary module; the consumer imports `GqlMacro` and the schema
module.

### Command form

```text
gql% <schemaConstant> <operationName> <rawString>
gql% <schemaConstant> <rawString>
```

The command form takes a generated schema constant, optionally an operation-name identifier, and
a raw-string GraphQL document. It parses and validates the document against the schema, requires
a `gqlSchema` registration for the resolved schema constant, runs `Codegen.buildOperation` with
the schema, document, operation name, and registered scalar mappings for that operation, and
renders it with `Codegen.render operation vocabularyModule`.

The first syntax is the explicit form: the operation-name identifier selects the operation to
generate. It continues to select one of several named operations, to require the matching name
for a single named operation, and to name a sole anonymous operation.

The second syntax is the inferred form. It is accepted when the document declares exactly one
named operation: the macro parses the document, derives the operation name from that sole
operation, and validates and generates with that derived name. The generated declarations are
identical to the explicit form's output for that operation, with the same schema cache behavior,
diagnostics and source mapping, generated-command remapping, linter isolation, and timing
records (`form = "command"`). A document that declares no operations, more than one operation,
or a sole anonymous operation is refused in the inferred form at the invoking `gql%` command
token, after parsing and before validation or generation, with the explicit-name guidance listed
under Refusals and requirements.

The rendered module header (blank lines, `import` lines, and the module doc comment) is stripped;
the generated `namespace Generated_<operation>` and its in-namespace `open` commands are retained,
and `end Generated_<operation>` is appended. The resulting commands are parsed and elaborated into
the invoking namespace, so the generated declarations appear under `Generated_<operation>` in the
current namespace: `Generated_GetEvent` at file root or `Demo.Generated_GetEvent` inside
`namespace Demo`. The renderer's declarations include the response types and decoder
(`GqlDecode_<operation>`), the variables type (`GqlVariables_<operation>`) and encoder
(`GqlEncodeVariables_<operation>`), `gqlDocument`, the operation binding
(`GqlOperation_<operation>`), and the request helper (`GqlRequest_<operation>`).

Because generated commands are elaborated into the invoking namespace, a quotation inside an
enclosing namespace places the generated namespace there and restores the enclosing namespace and
open state afterward. The generated `open <vocabularyModule>` inside `Generated_<operation>` does
not leak into the invoking namespace, and a nested expansion does not create a root-level name.
The caller must import the generated vocabulary module and the generated schema module: generated
`import` lines are stripped at command position, while `GqlMacro` supplies the GraphQL, codegen,
and Lean imports the generated declarations need.

### Schema registration

```text
gqlSchema <schemaConstant> "<vocabularyModule>" "<scalarMappingJson>"
```

`gqlSchema` is a command that associates one schema constant with its generated vocabulary module
name and scalar mappings. `<schemaConstant>` must resolve in scope to the generated schema
constant, the `<Namespace>.schema` constant used by `gql%`.

The vocabulary module string is validated by `Codegen.validateVocabularyModule` as a dotted Lean
module or namespace name (for example `GeneratedSchema`), and the consumer imports that generated
vocabulary module. The scalar-mapping string is a JSON array of mapping objects in the same shape
as the codegen CLI scalar-mapping spec: each object has required string members `name`,
`leanType`, `decoder`, and `encoder`, and the optional string member `import`, which must be a
valid dotted Lean module name. Malformed JSON, a non-array spec, non-object entries, unknown
members, missing or non-string members, and invalid `import` module names are refused at the
mapping string literal. A vocabulary module string that is not a valid dotted module or
namespace name is refused at the vocabulary string literal.

Registrations live in a Lean environment extension keyed by the resolved schema constant name.
A second registration for the same schema constant is refused at the schema identifier with
`gqlSchema: schema constant ... already has a registration`. A command quotation of a schema
constant with no registration is refused at the schema identifier with `gql%: schema constant ...
has no gqlSchema registration`.

### Schema access and cache

The schema identifier must name a global constant whose final component is `schema`, so
`<Namespace>.schema` is required; the schema module must be imported by the consumer. The sibling
`<Namespace>.encoded` constant must be a `def` whose definition value is a string literal (the
generated schema module contract). The macro reads that literal from the constant definition's
value, decodes it with `SchemaModule.Facts.decodeFacts`, and does not evaluate `<Namespace>.schema`
with `evalConst` and does not parse SDL or read a file. `<Namespace>.schema` must be a definition
of type `GraphQL.Schema.Schema`.

A schema error is reported at the schema identifier: a name that is not of the form
`<Namespace>.schema`, an undeclared or non-definition schema constant, an ill-typed schema
constant, a missing or non-literal/non-definition `<Namespace>.encoded` payload, or a
`decodeFacts` failure carrying the codec's `facts line <n>: ...` error (for example
`` gql%: schema constant `BadSchema.schema` payload failed to decode: facts line 1: ... ``).

The decoded schema is cached in a process-global reference keyed by the resolved
`<Namespace>.schema` constant name. In one elaboration process the first expansion of a constant
reports `schemaCacheHit = false` and performs the payload read and decode; later expansions of the
same constant report `schemaCacheHit = true` without repeating the decode.

### Diagnostics and source mapping

GraphQL parse and validation errors are reported at the raw-string content position mapped into
the invoking Lean source (one-based line and zero-based character column, Lean's position
convention). Columns count Unicode scalar values and byte offsets are UTF-8; `\r\n`, `\r`, and
`\n` each advance one line, and the raw-string prefix and hash overhead are accounted for. When
the GraphQL diagnostic carries a position, the message retains `(GraphQL <line>:<column>)`:
parse errors read `gql%: GraphQL parse error: <message>`, and validation errors name the layer and
rule, for example `gql%: GraphQL validation failed in the field rules (fieldExists): ...`.

A literal that is not a raw string is refused at the literal with a diagnostic asking for a
raw-string GraphQL document, and a raw literal whose content span cannot be mapped into the Lean
source is refused at the literal with a mapping diagnostic. Schema
errors report at the schema identifier; registration and mapping-JSON errors report at the
registration literal or schema identifier; `Codegen.buildOperation` failures report at the
invoking `gql%` command syntax. Generated-source parse failures report at the
invoking command.

Before generated commands are elaborated, every generated syntax node's source information is
replaced with a synthetic range spanning the invoking `gql%` command. Diagnostics from generated
declarations, including duplicate-declaration errors and generated elaboration failures, are
therefore reported at the invoking Lean source and command position rather than at synthetic
generated-source offsets, and no synthetic generated filename appears in those diagnostics.

### Linter behavior

Generated declarations are elaborated in a temporary command scope whose options erase every
explicit `linter.*` option and set `linter.all := false`, with generated info trees disabled. New
warnings logged while generated commands elaborate are dropped, while errors and informational
messages are preserved. The enclosing command scope and options are restored even when generated
elaboration fails. User declarations keep their normal linter behavior, and no linter warning
from generated declarations leaks into the consumer build.

### Expansion timing and observation

`GqlMacro.ExpansionTiming` records one successful expansion's cost breakdown:

| Field | Type | Meaning |
| --- | --- | --- |
| `form` | `String` | `"term"` or `"command"` |
| `schemaConstant` | `String` | the resolved schema constant name |
| `schemaCacheHit` | `Bool` | whether the schema came from the per-constant decode cache |
| `schemaAccessMs` | `Nat` | cache lookup plus payload read and decode on a miss |
| `validationMs` | `Nat` | GraphQL parse and validation, command-form registration lookup, and operation-name inference when omitted |
| `generationMs` | `Nat` | command-only generation: `Codegen.buildOperation`, `Codegen.render`, and generated header stripping and parsing; `0` for a term quotation |
| `elaborationMs` | `Nat` | AST `ToExpr` construction (term) or the `Command.elabCommand` loop (command) |
| `totalMs` | `Nat` | wall time for the expansion |

The accessors are:

- `GqlMacro.expansionTimings : IO (List ExpansionTiming)` - reports of successful expansions in
  this process, in expansion order;
- `GqlMacro.clearExpansionTimings : IO Unit` - clears the recorded reports.

Times are measured with `IO.monoMsNow` and are recorded costs, not asserted. `schemaCacheHit` is
deterministic: `false` for the first expansion of a schema constant in an elaboration process and
`true` for later expansions of the same constant. Both command quotation syntaxes record
`form = "command"`, the same schema constant and cache-hit sequence, and the same phase fields;
inferring the operation name adds no timing field.

### Refusals and requirements

- A `gql%` document literal must be a raw string literal (for example `r#"..."#`); an ordinary
  string literal is refused at the literal.
- The schema constant must be `<Namespace>.schema` with a sibling `<Namespace>.encoded` string
  literal that decodes with `SchemaModule.Facts`; invalid schema or payload terms are refused at
  the schema identifier.
- The term form needs no registration or vocabulary module. The command form requires a
  `gqlSchema` registration for the resolved schema constant, and the consumer must import the
  generated schema module and the generated vocabulary module.
- Scalar-mapping JSON must match the codegen scalar-mapping spec; unknown, missing, malformed, or
  non-string members and invalid `import` or vocabulary module names are refused at the
  registration literal. A duplicate registration is refused at the schema identifier.
- Generated vocabulary references resolve through the caller's imported vocabulary module and the
  generated `open <vocabularyModule>` inside `Generated_<operation>`; generated `import` lines are
  not elaborated. A missing vocabulary import therefore fails during generated-command
  elaboration with the diagnostic remapped to the invoking command.
- In the inferred command form the document must declare exactly one named operation, whose name
  is derived from the document. A document with no operations, more than one operation, or a sole
  anonymous operation is refused at the invoking `gql%` command token, after parsing and before
  validation or generation, with:
  - `gql%: the document declares no operation; the explicit operation-name form is required`
  - `gql%: the document declares more than one operation; the explicit operation-name form is required`
  - `gql%: the sole operation is anonymous; the explicit operation-name form is required`
- The operation must exist in the document and generate successfully; validation runs before
  generation. In the explicit form the supplied operation name selects among several named
  operations, must match a single named operation, and names a sole anonymous operation.
  Re-expanding the same operation into the same namespace produces Lean's duplicate-declaration
  refusal at the invoking command.
- No ambient options, environment variables, or file paths enter the macro; schemas come only
  from generated codec modules.

## Tracked fixture modules

Two generated fixture modules are tracked under `fixtures/schema-module/`:

- `fixtures/schema-module/FixtureSchema.lean`, namespace `FixtureSchema`, generated from the
  tracked SDL fixture `fixtures/codegen/schema.graphql` in `sdl` mode.
- `fixtures/schema-module/ServiceNeutralSchema.lean`, namespace `ServiceNeutralSchema`,
  generated from the tracked introspection fixture
  `fixtures/schema/introspection/service-neutral.json` in `introspection` mode. The fixture
  carries descriptions and default-value examples, which the validation-fact boundary drops.

These files are generator output only and are never hand-edited. Regenerate them from the
repository root with:

```sh
nix develop "path:$PWD" -c ./meta/.lake/build/bin/schema-module-gen sdl fixtures/codegen/schema.graphql fixtures/schema-module/FixtureSchema.lean FixtureSchema
nix develop "path:$PWD" -c ./meta/.lake/build/bin/schema-module-gen introspection fixtures/schema/introspection/service-neutral.json fixtures/schema-module/ServiceNeutralSchema.lean ServiceNeutralSchema
```

Regeneration from the same inputs produces byte-identical files. No GitHub schema module is
tracked in `fixtures/schema-module/`: the check generates that module into an OS temporary
directory and removes the temporary directory.

## Check package

`tests/schema-module/` is its own Lake package whose default target is the
`schema-module-check` executable. It requires the root `graphql` package and the `meta`
`schema-module` package.

Build and run the check from the repository root:

```sh
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d meta build
nix develop "path:$PWD" -c lake -d tests/schema-module build
nix develop "path:$PWD" -c ./tests/schema-module/.lake/build/bin/schema-module-check
```

The root `lake build` builds the `GraphQL` library, `lake -d meta build` builds the codec
library, the `GqlMacro` library, and the generator binary at
`meta/.lake/build/bin/schema-module-gen`, and `lake -d tests/schema-module build` builds the
check. The executable is run from the repository
root because it reads tracked fixtures by relative path and invokes
`meta/.lake/build/bin/schema-module-gen` and `lean`. Missing build prerequisites report a clear
error naming the build command to run. Every command the check runs is bounded at 120 seconds.

The check prints one line per case and exits nonzero on any mismatch. Its cases cover:

- codec facts round-trips for the fixture SDL and introspection schemas, validation agreement
  between decoded and source schemas, description and default-value content omission with
  default presence and input-object `@oneOf` retained, malformed-payload refusals with
  `decodeOrEmpty` returning `{}`, and the codec module importing only `GraphQL.` modules with
  no Lean meta import;
- the generator's `--help` text, SDL and introspection generation, deterministic regeneration,
  namespace acceptance and refusal, the one-line-stderr/exit-1/no-output refusal protocol,
  compilation of generated modules, and their public names, imports, and module docstring;
- byte-identical regeneration and compilation of the two tracked fixture modules, and
  validation agreement between each decoded module schema and its SDL source;
- GitHub-scale evidence: generation of `GithubSchema.lean` from
  `fixtures/codegen/github-schema.graphql` into an OS temporary directory, compilation of the
  module, and a consumer program that decodes its `schema`/`decode`/`encoded` surface, parses
  the same tracked GitHub SDL with `GraphQL.Schema.SDL.parse`, and validates
  `fixtures/codegen/github_repository_issues.graphql`,
  `fixtures/codegen/github_create_issue.graphql`, an unknown field on `repository`, and a
  missing required `name` argument on `repository` under both schemas. The check asserts
  accept/refuse agreement and equal `ValidationError` on refusals, and prints the consumer's
  `types` and `result` lines plus a cost line with `generation_ms`, `compile_ms`,
  `module_bytes`, `olean_bytes`, `decode_ms`, `reference_parse_ms`, and `validation_total_ms`.
  The timing values are recorded costs and are not asserted.

Scratch output goes to an OS temporary directory outside the repository and is removed on every
controlled path; nothing is written into the repository. `IO.monoMsNow` enforces the 120-second
process bounds and measures the reported GitHub-scale costs; the recorded cost values are not
asserted and do not affect pass/fail or byte comparisons. `fixtures/schema-module/` contains
only the two tracked fixture modules; the GitHub module is scratch and is never tracked.

## Macro check package

`tests/macro/` is its own Lake package (`«gql-macro-check»`) whose default target is the
`macro-check` executable; its `MacroCheck` library holds `Harness.lean` and the scenario modules
`C1.lean` through `C7.lean`, `C9.lean`, and `C10.lean`, and `tests/macro/gql-macro.contract.md`
records the behavior contract. The package requires the root `graphql` package, the `codegen`
package, and the `meta` `schema-module` package; `lean-toolchain` pins Lean `v4.35.0`.

Build the root library, `codegen`, `meta`, and the check package, then run the executable from
the repository root:

```sh
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d codegen build
nix develop "path:$PWD" -c lake -d meta build
nix develop "path:$PWD" -c lake -d tests/macro build
nix develop "path:$PWD" -c ./tests/macro/.lake/build/bin/macro-check
```

The root build compiles the `GraphQL` library, `lake -d codegen build` builds `codegen`,
`lake -d meta build` builds `SchemaModule`, `GqlMacro`, and `schema-module-gen`, and
`lake -d tests/macro build` builds `MacroCheck` and `macro-check`. The check reads tracked
fixtures by relative path, generates the GitHub codec module with
`meta/.lake/build/bin/schema-module-gen`, and compiles or runs temporary Lean consumer and probe
sources. Child `lean` processes get a `LEAN_PATH` carrying the built root, `codegen`, `meta`, and
`http` libraries plus the scratch directory holding compiled schema, vocabulary, and codec
modules; a missing prerequisite reports the exact build command to run. Every spawned process is
bounded at 120 seconds, scratch files live in OS temporary directories removed on every controlled
path, and no network or external service is reached. The check prints one line per case and exits
nonzero on any mismatch. Its 35 cases cover:

- `MacroCheck.C1` (GM1): term quotation against the tracked fixture schema elaborates to the
  parsed `GraphQL.Language.Document` with canonical printed text;
- `MacroCheck.C2` (GM2a, GM2b): registered command quotation produces usable generated
  declarations at file root and inside an enclosing namespace, with restored namespace state and
  no root-level or open leak;
- `MacroCheck.C3` (GM3a–GM3f): compile-failure probes for an unknown field, wrong argument type,
  bad enum value, parse error, schema errors at the schema identifier, and command-form
  validation failure before generation, asserting rule/diagnostic text and mapped Lean positions;
- `MacroCheck.C4` (GM4): duplicate expansion diagnostics report the invoking `gql%` command
  position, including an indented variant and a single-expansion control;
- `MacroCheck.C5` (GM5.1–GM5.6): fixture and GitHub codec schema cache-hit sequences, phase
  timing records, clearing recorded reports with `GqlMacro.clearExpansionTimings`, and a
  macro-closure source census showing no SDL parse path;
- `MacroCheck.C6` (GM6): GitHub-scale `RepositoryIssues` command expansion at root and in a
  nested namespace, generated declaration use, timing records, and no `.graphql` or SDL input in
  the consumer;
- `MacroCheck.C7` (GM7): no generated-code linter warning leaks under `linter.missingDocs`, with a
  generated-declaration warning control and a user-declaration warning control;
- `MacroCheck.C9` (GM8a–GM8h): refusal diagnostics at documented Lean source positions for
  duplicate and missing `gqlSchema` registration, invalid vocabulary module names, malformed
  scalar-mapping JSON shape and members, scalar-mapping `import` member and module-name errors,
  non-raw document literals in both quotation forms, `Codegen.buildOperation` failure, and a
  missing vocabulary import during generated-command elaboration remapped to the invoking
  command;
- `MacroCheck.C10` (GM9a–GM11d): inferred command quotation produces the explicit form's generated
  declarations at file root and in a nested namespace with scope restoration and no leak; refuses
  zero-operation, multi-operation, and sole-anonymous documents at the invoking command while the
  explicit form keeps its behavior; and preserves schema cache and timing records, mapped GraphQL
  validation diagnostics, generated-command duplicate remapping, and generated-declaration linter
  isolation with same-run controls.
