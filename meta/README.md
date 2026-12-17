# Schema facts codec and schema-module generator

`meta/` is the `schema-module` Lake package. It carries a compact validation-facts codec for a
pinned GraphQL schema, the `schema-module-gen` executable that emits a Lean module holding those
facts, and the tracked generated fixture modules under `fixtures/schema-module/`. Its check
package is `tests/schema-module/`.

The package is separate from the root `graphql` package, so a plain root `lake build` compiles
only `GraphQL`. The codec library has no `Lean` meta dependency; the generator executable may
import `Lean` for JSON parsing and `reprStr`.

## Package layout

All paths below are relative to the repository root.

- `meta/SchemaModule/Facts.lean` - the validation-facts codec, namespace
  `SchemaModule.Facts`.
- `meta/SchemaModule.lean` - the package library root module.
- `meta/Main.lean` - the `schema-module-gen` executable.
- `meta/lakefile.lean`, `meta/lean-toolchain`, `meta/lake-manifest.json` - the package
  definition and Lake manifest.
- `fixtures/schema-module/FixtureSchema.lean`,
  `fixtures/schema-module/ServiceNeutralSchema.lean` - the tracked generated fixture modules.
- `tests/schema-module/` - the check package: its Lake package files, `Main.lean`, the
  `SchemaModuleCheck/Harness.lean` helpers, the case modules under
  `tests/schema-module/SchemaModuleCheck/`, and the behavior contract document
  `tests/schema-module/schema-module.contract.md`.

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

Its module docstring states the public names, the validation-fact boundary, and the
elaboration-time access shape below. A module compiled from the facts needs no `maxRecDepth` or
`maxHeartbeats` option and embeds no SDL or full schema literal.

Elaboration-time access shape for the future `gql%` macro: evaluate the constant `<Ns>.schema`
with `evalConst` (a `def` of type `GraphQL.Schema.Schema`, so the decode runs once per
evaluation), and key any decode cache on the constant name `<Ns>.schema`, or read `<Ns>.encoded`
as the payload string. No extra accessor is emitted.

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
library and generator binary at `meta/.lake/build/bin/schema-module-gen`, and
`lake -d tests/schema-module build` builds the check. The executable is run from the repository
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
