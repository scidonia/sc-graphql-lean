# Schema-module validation-facts codec contract

Boundary: one invocation of the public validation-facts codec surface `SchemaModule.Facts` —
`encodeFacts : GraphQL.Schema.Schema → String`, `decodeFacts : String → Except String
GraphQL.Schema.Schema`, and `decodeOrEmpty : String → GraphQL.Schema.Schema` — together with the
codec module's direct import declarations as observed in `meta/SchemaModule/Facts.lean`. The actor
is a generated schema module (or a Lean package consumer) holding a schema built by
`GraphQL.Schema.SDL.parse` or `GraphQL.Schema.Introspection.fromIntrospection`, encoding its
validation facts to the compact payload, and decoding a payload back to a `GraphQL.Schema.Schema`
to validate operations. Scenario cases live in
`tests/schema-module/SchemaModuleCheck/C1.lean` and are run by the
`tests/schema-module/.lake/build/bin/schema-module-check` executable from the repository root.
No mock or fake is used: the codec is pure and deterministic over tracked local fixtures
(`fixtures/codegen/schema.graphql`, `fixtures/schema/introspection/service-neutral.json`,
`fixtures/schema/introspection/service-neutral.graphql`) and inline SDL/payload strings.

## Focused commands

From the repository root:

```
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d meta build
nix develop "path:$PWD" -c lake -d tests/schema-module build
nix develop "path:$PWD" -c ./tests/schema-module/.lake/build/bin/schema-module-check
```

## Base observation

Nominated pre-item base revision: `62a0e8f2f3c1d5cce94b2a777a21914fb295bb89` (the C1 pre-item
state; the C1 implementation sits in the worktree uncommitted). All base observation commands
below ran in the item worktree against that revision; no cut was staged.

Worktree state observed:

- `git rev-parse HEAD` → `62a0e8f2f3c1d5cce94b2a777a21914fb295bb89` (exit 0)
- `git status --porcelain` →
  ```
  ?? meta/
  ?? tests/schema-module/
  ```

Absence evidence at `62a0e8f2f3c1d5cce94b2a777a21914fb295bb89`:

- `git ls-tree -r --name-only 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- meta tests/schema-module fixtures/schema-module`
  → no output (exit 0). `git ls-tree -r --name-only 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- meta`
  likewise prints nothing (exit 0).
- `git show 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89:meta/SchemaModule/Facts.lean` →
  ```
  fatal: path 'meta/SchemaModule/Facts.lean' exists on disk, but not in '62a0e8f2f3c1d5cce94b2a777a21914fb295bb89'
  ```
  (exit 128).
- `git grep -n -E 'encodeFacts|decodeFacts|decodeOrEmpty|SchemaModule\.Facts' 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89`
  → no output (exit 1).

Detector-validity positive control (same `git show`/`git grep`/`git ls-tree` detector at the same
base):

- `git show 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89:GraphQL/Schema/Type.lean >/dev/null` → exit 0.
- `git grep -n 'def parse' 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- GraphQL/Schema/SDL.lean`
  → exit 0, matches including `GraphQL/Schema/SDL.lean:1470:def parse (source : String) : Except ParseError Schema := do`.
- `git grep -n 'def fromIntrospection' 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- GraphQL/Schema/Introspection.lean`
  → exit 0, `GraphQL/Schema/Introspection.lean:540:def fromIntrospection (json : Json) : Except IntrospectionError Schema :=`.
- `git grep -n 'def parse' 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- GraphQL/Schema/Introspection.lean`
  → exit 0, `GraphQL/Schema/Introspection.lean:231:private def parseValueLiteral (loc text : String) : Except IntrospectionError Value :=`.
- `git ls-tree -r --name-only 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- fixtures/codegen/schema.graphql`
  → `fixtures/codegen/schema.graphql` (exit 0).

Equivalent-exposure search under another name at the same base:

- `git grep -n -i -E 'schema.?facts|facts.*schema|encodeSchema|decodeSchema|SchemaCodec' 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89`
  → exit 0, matching `GraphQL/Schema/Introspection.lean:503,546,556` (`private def decodeSchema`,
  the introspection-JSON decoder into the full `Schema` model) and `ROADMAP.md:2187,2188,2206,2212`
  (planning prose). None is a compact validation-facts codec boundary.
- `git grep -n -i -E 'validation.?facts|compact.*schema|schema.*codec|facts.*codec|codec.*facts' 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- ':!ROADMAP.md'`
  → no output (exit 1).
- `git ls-tree -r --name-only 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 | grep -i facts`
  → no output (exit 1).
- `git ls-tree -r --name-only 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- codegen` →
  `codegen/Codegen.lean`, `codegen/Codegen/Model.lean`, `codegen/Codegen/Render.lean`,
  `codegen/Main.lean`, plus the package files; no schema-facts codec.
- `git grep -n -i -E 'encode.*fact|decode.*fact|encode.*schema|decode.*schema' 62a0e8f2f3c1d5cce94b2a777a21914fb295bb89 -- GraphQL codegen`
  → exit 0, matching only the private introspection `decodeSchema` and its comment/uses, plus
  `codegen/Codegen/Model.lean:31` prose; no compact facts encoding.

`GraphQL.Schema.SDL.parse` and `GraphQL.Schema.Introspection.fromIntrospection` convert
SDL/introspection sources to the full `Schema` model and are not a compact validation-facts codec;
`codegen/` consumes a `Schema` to generate operation modules and exposes no schema-facts encoding.
The intended external boundary and the `meta/` package are absent at the base under those names
and any equivalent name, so no assertion red is reconstructed and no staged cut is made.

## Scenarios

### SM1 — fixture SDL schema facts round-trip

Actor: a consumer encoding the parsed fixture schema and decoding its payload.

Boundary: `SchemaModule.Facts.encodeFacts` / `decodeFacts`.

Observable outcome: parse `fixtures/codegen/schema.graphql` with `GraphQL.Schema.SDL.parse`
(roots inferred because the file has no schema definition block); `enc1 := encodeFacts parsed`;
`decoded := decodeFacts enc1` succeeds; `encodeFacts decoded = enc1` (facts idempotence, via
`expectFactsIdempotence`); decoded roots equal the parsed roots (`queryRoot`, `mutationRoot`,
`subscriptionRoot`); decoded type names/kinds in declaration order equal the parsed schema's. Both
operands bind to the same parsed schema and decoded schema through the public `Schema` fields and
`encodeFacts` output; the assertion is on decoded schema structure, not substring presence.

Reachability: `new surface`.

Base observation: at `62a0e8f2f3c1d5cce94b2a777a21914fb295bb89`, `meta/` and
`meta/SchemaModule/Facts.lean` are absent from the tree (`git ls-tree ... -- meta` empty;
`git show ...:meta/SchemaModule/Facts.lean` fails with "exists on disk, but not in ..."), and the
`encodeFacts|decodeFacts|decodeOrEmpty|SchemaModule.Facts` grep has no match; the same detector
finds `GraphQL/Schema/Type.lean` and `GraphQL/Schema/SDL.lean:1470:def parse`.

### SM2 — introspection fixture schema facts round-trip

Actor: a consumer converting the tracked introspection JSON and round-tripping its facts.

Boundary: `GraphQL.Schema.Introspection.fromIntrospection` (input) →
`SchemaModule.Facts.encodeFacts` / `decodeFacts`.

Observable outcome: read `fixtures/schema/introspection/service-neutral.json`;
`Json.parse` + `fromIntrospection` produces a schema (18 types, query/mutation/subscription roots);
`enc := encodeFacts converted`; `decoded := decodeFacts enc` succeeds; `encodeFacts decoded = enc`;
decoded roots equal the converted schema's roots and decoded type names/kinds in declaration order
equal the converted schema's. The SDL twin `fixtures/schema/introspection/service-neutral.graphql`
is parsed, facts-idempotent, and its facts payload equals the introspection fixture's payload.

Reachability: `new surface`.

Base observation: same base absence as SM1 — `meta/` is absent at
`62a0e8f2f3c1d5cce94b2a777a21914fb295bb89`, the codec names have no match, and the positive
control finds `GraphQL/Schema/Introspection.lean:540:def fromIntrospection`.

### SM3 — decoded fixture facts reproduce SDL-parsed validation outcomes

Actor: a validator validating operations against the decoded facts schema and the SDL-parsed
fixture schema.

Boundary: `SchemaModule.Facts.decodeFacts` → `GraphQL.Validation.validate`.

Observable outcome: parse the fixture SDL with `SDL.parse` and decode
`decodeFacts (encodeFacts parsed)`; parse inline executable operations and validate under both
schemas:
- valid operation `query { user(id: "1") { id name nickname } }` is accepted under both;
- invalid operation `query { user(id: "1") { missingField } }` is refused under both with equal
  `ValidationError` (field-layer unknown field), via `Harness.expectSameValidation` plus checks
  that both outcomes are `.error` at the `.fields` layer, not parse errors;
- `query { users(first: "ten") { id } }` (wrong argument type) and
  `query { event(id: "1") { id } }` (missing non-null `until` argument) are each refused under
  both with equal `ValidationError` at the field layer.

Reachability: `new surface`.

Base observation: same base absence as SM1 — `meta/` and the codec names are absent at
`62a0e8f2f3c1d5cce94b2a777a21914fb295bb89`; the positive control finds the base validator and
schema modules (`GraphQL/Schema/SDL.lean:1470:def parse`, `GraphQL/Schema/Type.lean`).

### SM4 — descriptions and default-value contents are outside the surface; presence and `@oneOf` are inside

Actor: a consumer comparing the facts payload and decoded model of schemas differing only in
description and default-value content.

Boundary: `SchemaModule.Facts.encodeFacts` / `decodeFacts`.

Observable outcome:
1. Parse `fixtures/schema/introspection/service-neutral.graphql`, encode and decode. Decoded
   `description = none` on the schema, every type, field, argument, enum value, input field, and
   directive definition while source positive controls show non-`none` descriptions on the fixture
   categories. (The tracked fixture carries no schema description and no directive-definition
   description; those two categories' positive controls are exercised by an inline described SDL
   schema whose parsed schema and directive definition carry descriptions, and whose decoded schema
   and directive definition drop them.)
2. Default-value presence is preserved and contents are not: for every field argument, input
   field, and directive argument, source and decoded definitions are bound by the same
   type/member/argument name path; `source.defaultValue.isSome = decoded.defaultValue.isSome`;
   where present in both, decoded value is `Value.null` and differs from the source's written
   value; at least one written non-null default and one absent default are observed.
3. Input-object `@oneOf` is preserved: decoded `ChoiceInput` carries the `@oneOf` directive
   application; other applied directive applications are dropped: decoded `Timestamp` scalar,
   `EntryKind.PERSON` enum value, and `Category.oldName` field have no directives, and decoded
   schema `directives` is empty; source positive controls show those applications exist, with an
   inline schema providing the schema-level applied-directive positive control.
4. Encoded facts are invariant under description and default-content changes: two inline SDL
   schemas (with described Query type, field, and argument; default contents `1` vs `999`, and a
   described `Other` type) produce byte-identical `encodeFacts` payloads; a no-default inline schema
   and a present-default inline schema produce different payloads.

Reachability: `new surface`.

Base observation: same base absence as SM1 — `meta/SchemaModule/Facts.lean` and the codec names
are absent at `62a0e8f2f3c1d5cce94b2a777a21914fb295bb89`; the detector positive control finds
`fixtures/codegen/schema.graphql` and existing base modules under the same `git ls-tree`/`git
grep` detector.

### SM5 — malformed facts are refused with a labelled line/shape error; `decodeOrEmpty` returns the empty schema

Actor: a consumer handing malformed payloads to `decodeFacts` / `decodeOrEmpty`.

Boundary: `SchemaModule.Facts.decodeFacts` and `decodeOrEmpty`.

Observable outcome: for each malformed payload, `decodeFacts` returns `.error message` naming the
offending facts line and expected shape:
- `"S\tDateTime\n"` (no roots line) — error names `facts line 1` and the roots record;
- `"R\tQuery\t-\t-\nZ\tT\n"` (unknown tag on line 2) — error names `facts line 2` and the unknown
  tag;
- `"R\tQuery\t-\t-\nO\tQ\t-\nF\tf\t[T\t-\n"` (unclosed list type ref on line 3) — error names
  `facts line 3` and the missing closing bracket;
- `"R\tQuery\t-\t-\nF\tf\tInt\t-\n"` (`F` outside object/interface) — error names `facts line 2`
  and the placement failure.
`decodeOrEmpty` on a malformed payload returns the empty schema (`types = []`, roots `none`,
`directives = []`, directive definitions empty); on a valid minimal payload
`"R\tQuery\t-\t-\nS\tDateTime\n"`, `decodeFacts` decodes successfully to one scalar type
`DateTime` with query root `Query`, and `decodeOrEmpty` returns that decoded schema with the same
type count.

Reachability: `new surface`.

Base observation: same base absence as SM1 — `meta/SchemaModule/Facts.lean` and the codec names
are absent at `62a0e8f2f3c1d5cce94b2a777a21914fb295bb89`; the detector positive control finds
existing base modules and the tracked fixture under the same `git show`/`git grep`/`git ls-tree`
commands.

### SM6 — the codec module carries no `Lean` meta import (pure consumer dependency)

Actor: a generated schema module (which imports only `SchemaModule.Facts`) and the build
dependency surface.

Boundary: the direct import declarations of `meta/SchemaModule/Facts.lean` as observed through the
source file's import lines (and the build of the pure library).

Observable outcome: read `meta/SchemaModule/Facts.lean`; select lines starting with `import `;
there is at least one and the positive control `import GraphQL.Schema.Type` is present; no
selected import names `Lean` or any `Lean.` module (including `import Lean`, `import Lean.Data.Json`,
or `import Lean.Elab`); every selected import is under `GraphQL.` (the pure core).

Reachability: `new surface`.

Base observation: `meta/SchemaModule/Facts.lean` is absent at
`62a0e8f2f3c1d5cce94b2a777a21914fb295bb89` (`git show` fails; `meta/` absent from `git ls-tree`),
while the detector finds the base module `GraphQL/Schema/Type.lean` at the same revision.

## C2 base observation (SM7–SM13)

Nominated pre-item base revision: `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb` (the C1 tip; the C2
implementation sits in the worktree uncommitted on top of it). All base observation commands below
ran against that revision from the repository root; no cut was staged.

Worktree state observed at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`:

- `git rev-parse HEAD` → `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb` (exit 0).
- `git status --porcelain` →
  ```
   M meta/lakefile.lean
  ?? meta/Main.lean
  ```

Absence evidence at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`:

- `git show f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:meta/Main.lean` →
  `fatal: path 'meta/Main.lean' exists on disk, but not in 'f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb'`
  (exit 128).
- `git show f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:meta/lakefile.lean` declares only
  `lean_lib SchemaModule`; it has no `lean_exe` target.
- `git ls-tree -r --name-only f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb -- meta` →
  `meta/SchemaModule.lean`, `meta/SchemaModule/Facts.lean`, `meta/lake-manifest.json`,
  `meta/lakefile.lean`, `meta/lean-toolchain` (exit 0); no generator source and no generated-module
  template.
- `git show f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:tests/schema-module/Main.lean` imports only
  `SchemaModuleCheck.C1` and calls `C1.cases`; no C2 module is tracked at the base.
- `git grep -n 'schema-module-gen' f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb` (exit 0) matches only
  the check package's own harness and lakefile (`tests/schema-module/SchemaModuleCheck/Harness.lean`
  lines 128, 409, 416 and `tests/schema-module/lakefile.lean` line 6); no production source or
  executable declaration names it. A clean build of the base tree therefore produces no
  `meta/.lake/build/bin/schema-module-gen` binary; the binary present in the current worktree is
  built from the uncommitted `meta/Main.lean`.

Detector-validity positive control (same `git show`/`git grep`/`git ls-tree` detector at the same
base):

- `git show f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:codegen/Main.lean >/dev/null` → exit 0.
- `git grep -n 'lean_exe' f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb -- codegen/lakefile.lean` →
  `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:codegen/lakefile.lean:16:lean_exe codegen where`
  (exit 0).
- `git show f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:GraphQL/Schema/SDL.lean >/dev/null` → exit 0.
- `git show f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:GraphQL/Schema/Introspection.lean >/dev/null`
  → exit 0.
- `git show f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:meta/SchemaModule/Facts.lean >/dev/null`
  → exit 0.
- `git show f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb:tests/schema-module/SchemaModuleCheck/C1.lean >/dev/null`
  → exit 0.

Equivalent-exposure search under another name at the same base:

- `git grep -n -i -E 'schema.?module.?gen|generate.?schema.?module|schema-module-gen|def moduleSource' f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb -- ':!ROADMAP.md'`
  (exit 0) matches only `meta/lakefile.lean:14` description prose ("Validation-facts codec and
  schema module generator for a pinned GraphQL schema.") and the check package's harness/lakefile;
  there is no production schema-module emitter or template.
- `git ls-tree -r --name-only f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb | grep -i -E 'generator|codec|schema-module'`
  matches only `tests/schema-module/` check files; `meta/` holds only the validation-facts codec.
- `codegen/Main.lean` usage is
  `usage: codegen <schema.graphql> <operation.graphql> <operation-name> <output.lean> [scalar-mapping.json]`;
  it generates an operation module from a schema and an operation, not a facts-carrying schema
  module.
- `GraphQL/Schema/SDL.lean:1677:def print (schema : Schema) : String` prints canonical SDL text,
  not a Lean module.
- The `meta/` package at the base carries only `SchemaModule.Facts` (the codec), not a generator
  executable or generated-module template.

The intended external boundary — the `schema-module-gen` executable process boundary and the
emitted schema-module surface — is absent at the base under any name, so no assertion red is
reconstructed and no staged cut is made. On the current worktree bytes (C2 uncommitted on top of
`f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`), all SM7–SM13 cases run green alongside C1's nine cases.

### SM7 — help text is the pinned advertised CLI route

Actor: a developer asking the generator for its command form.

Boundary: `schema-module-gen --help` and `schema-module-gen -h`.

Observable outcome: both invocations exit 0; stderr is empty; stdout contains the usage forms
`schema-module-gen sdl <schema.graphql> <output.lean> <namespace>` and
`schema-module-gen introspection <introspection.json> <output.lean> <namespace>` plus `--help`,
`-h`, `GraphQL.Schema.SDL.parse`, and `GraphQL.Schema.Introspection.fromIntrospection`, with a
positive control that the run printed non-empty stdout.

Reachability: `new surface`.

Base observation: at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`, `meta/Main.lean` is absent
(`git show` exits 128), `meta/lakefile.lean` has no `lean_exe`, and no production source names
`schema-module-gen`; the same detector finds `codegen/Main.lean` and
`codegen/lakefile.lean:16:lean_exe codegen where` as positive controls. The help route is absent
under any name (see the C2 base observation above); no cut was staged.

### SM8 — SDL generation and deterministic regeneration (no diff)

Actor: a consumer generating a schema module from the tracked SDL fixture.

Boundary: `schema-module-gen sdl fixtures/codegen/schema.graphql <out.lean> FixtureSchema`.

Observable outcome: two invocations into temp files (`FixtureSchemaA.lean`, `FixtureSchemaB.lean`)
both exit 0 and produce non-empty byte-identical outputs; a second namespace (`OtherNs`) from the
same input produces a module equal to the first with the namespace substituted and distinct from
it.

Reachability: `new surface`.

Base observation: at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`, the generator executable and
template are absent (`meta/Main.lean` missing; `meta/` lists only the codec package and
`lean_lib SchemaModule`); no equivalent schema-module emitter exists — `codegen/` emits operation
modules and `SDL.print` prints SDL. The positive control `git show ...:codegen/Main.lean` finds the
operation generator at the same base.

### SM9 — introspection generation and deterministic regeneration (no diff)

Actor: a consumer generating a schema module from the tracked introspection JSON fixture.

Boundary: `schema-module-gen introspection fixtures/schema/introspection/service-neutral.json
<out.lean> ServiceNeutralSchema`.

Observable outcome: two invocations into temp files both exit 0 and produce non-empty
byte-identical modules; the module's `encoded` equals `SchemaModule.Facts.encodeFacts` of
`GraphQL.Schema.Introspection.fromIntrospection` of the fixture, and differs from the SDL fixture
module generated with the same namespace.

Reachability: `new surface`.

Base observation: at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`, the CLI boundary is absent under
any name (`meta/Main.lean` absent; no `lean_exe` in `meta/lakefile.lean`); the equivalent-exposure
search matches only the check package's harness and no production emitter, while the positive
control finds `GraphQL/Schema/Introspection.lean` and `GraphQL/Schema/SDL.lean` with the same
detector.

### SM10 — generated modules compile, expose `encoded`/`decode`/`schema`, and decode correctly

Actor: a consumer Lean package importing a generated module.

Boundary: `lean` compilation of the emitted module and a consumer program using its public
constants.

Observable outcome: for both the SDL-generated module (`FixtureSchema`, output of the tracked SDL
fixture) and the introspection-generated module (`ServiceNeutralSchema`, output of the tracked
introspection JSON): `Harness.compileLean` succeeds with no `maxRecDepth`/`maxHeartbeats` option;
a consumer module importing the generated module and `SchemaModule.Facts` compiles and runs via
`lean --run`; `encoded : String` is non-empty; `decode : Except String GraphQL.Schema.Schema`
returns `.ok decoded`; `decodeFacts encoded` succeeds; `schema : GraphQL.Schema.Schema` has the
expected roots (`FixtureSchema`: Query/Mutation; `ServiceNeutralSchema`: Query/Mutation/
Subscription), `FixtureSchema.schema` contains `Event` and the SDL fixture type count,
`ServiceNeutralSchema.schema` has 18 types, `encodeFacts schema = encoded`, and `decode` agrees
with `schema`; the consumer prints `ok` and exits 0.

Reachability: `new surface`.

Base observation: at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`, no generator executable or emitted
template exists (`meta/` has only the codec package; no `lean_exe` declaration), so there is no
generated module to compile; the detector's positive controls find `GraphQL/Schema/SDL.lean`,
`GraphQL/Schema/Introspection.lean`, and `meta/SchemaModule/Facts.lean` at the same base.

### SM11 — generated module imports only `SchemaModule.Facts` and its docstring documents public names, boundary, and M4 access shape

Actor: a consumer/reader of a generated module.

Boundary: the emitted source bytes' import lines and module docstring.

Observable outcome: the emitted source declares at least one import, contains
`import SchemaModule.Facts`, every `import ` line is exactly `import SchemaModule.Facts`, and no
import names `Lean` or a `Lean.*` module; the source contains a non-empty `/-!` module docstring
documenting `encoded : String`, `decode : Except String GraphQL.Schema.Schema`,
`schema : GraphQL.Schema.Schema`, the codec calls `SchemaModule.Facts.decodeFacts` and
`SchemaModule.Facts.decodeOrEmpty`, the boundary statement that descriptions and default-value
contents are outside the validation-fact surface while default-value presence is preserved with
the `some .null` placeholder, and the delivered `gql%` elaboration-time access shape: resolve
`FixtureSchema.schema`, read the payload string literal of its sibling `FixtureSchema.encoded`,
decode that payload with `SchemaModule.Facts.decodeFacts`, key the decode cache on the resolved
`FixtureSchema.schema` constant name, and retain `schema` as
`SchemaModule.Facts.decodeOrEmpty encoded` for consumers. The docstring makes no `evalConst`
claim, asserted with the same whitespace-normalized substring detector after a positive control
on a present access-shape fragment, alongside positive controls for each docstring section. This
docstring-only wording update describes the delivered access shape; the emitted public
constants and codec bindings are unchanged.

Reachability: `new surface`.

Base observation: at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`, the generated-module template is
absent along with the generator (`meta/Main.lean` missing; `meta/` lists only the codec); no
production source emits a Lean schema module (see the equivalent-exposure search above), while
`git show ...:meta/SchemaModule/Facts.lean` and `git show ...:GraphQL/Schema/SDL.lean` succeed as
detector positive controls.

### SM12 — namespace validation: valid dotted namespaces accepted, invalid ones refused

Actor: a consumer supplying a namespace argument.

Boundary: `schema-module-gen sdl <fixture> <out.lean> <namespace>` for valid and invalid namespace
values.

Observable outcome: valid dotted ASCII identifier namespaces (`My.Schema`, `A`) exit 0, write a
non-empty module whose source contains `namespace <ns>` and `end <ns>`, and compile via
`Harness.compileLean`; each invalid namespace (`""`, `.Foo`, `Foo.`, `Foo..Bar`, `1Foo`,
`Foo-Bar`, `Foo.def`, `Foo.1Bar`) exits 1, prints exactly one stderr line starting `error: `
(non-empty, no interior newline after trimming the trailing newline), and writes no output file.

Reachability: `new surface`.

Base observation: at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`, no generator executable exists
(`meta/Main.lean` absent; `meta/lakefile.lean` has only `lean_lib SchemaModule`); the search for
any schema-module emitter under another name matches only check-package scaffolding, and the
positive control `git grep -n 'lean_exe' ... -- codegen/lakefile.lean` finds the existing codegen
executable. No cut was staged.

### SM13 — refusal protocol for bad mode/arguments, missing input, and parse/conversion errors

Actor: a consumer invoking the generator incorrectly or with malformed input.

Boundary: process exit code, stderr shape, and output-file absence for refusals.

Observable outcome: each refusal case exits 1, prints exactly one non-empty stderr line starting
`error: ` with no interior newline after trimming the trailing newline, and leaves a fresh temp
output path absent: no args; three args (`sdl <input> <out>`); five args (`sdl <input> <out> <ns>
extra`); unknown mode `bogus <input> <out> <ns>`; unreadable input; SDL parse error (an unclosed `type
Query` block); introspection JSON parse error (`{`); introspection conversion error (`{}`). A positive
control invoking the valid fixture and a fresh output path exits 0 and writes a non-empty file.

Reachability: `new surface`.

Base observation: at `f033b1bcb014de7d19bc9d68b50cb5f7c9495aeb`, the generator executable boundary is
absent under any name (`meta/Main.lean` absent, no `lean_exe` target, no production source naming
`schema-module-gen`), so the refusal protocol has no pre-change observation; the same detector
finds `codegen/Main.lean` and `codegen/lakefile.lean:16:lean_exe codegen where` as positive
controls. No cut was staged; the contract is pinned green on the current worktree bytes.

## C3 base observation (SM14–SM18)

Nominated pre-item base revision: `7ea4021be680cc16258d0a3e188df5c490db7d8e` (the C2 tip; the C3
generated fixture modules sit uncommitted in the worktree on top of it). All base observation
commands below ran against that revision from the repository root; no cut was staged.

Worktree state observed at `7ea4021be680cc16258d0a3e188df5c490db7d8e`:

- `git rev-parse HEAD` → `7ea4021be680cc16258d0a3e188df5c490db7d8e` (exit 0).
- `git status --porcelain` →
  ```
  ?? fixtures/schema-module/
  ```

Absence evidence at `7ea4021be680cc16258d0a3e188df5c490db7d8e`:

- `git ls-tree -r --name-only 7ea4021be680cc16258d0a3e188df5c490db7d8e -- fixtures/schema-module`
  → no output (exit 0); the tracked fixture-module directory is absent.
- `git show 7ea4021be680cc16258d0a3e188df5c490db7d8e:fixtures/schema-module/FixtureSchema.lean`
  →
  ```
  fatal: path 'fixtures/schema-module/FixtureSchema.lean' exists on disk, but not in '7ea4021be680cc16258d0a3e188df5c490db7d8e'
  ```
  (exit 128).
- `git show 7ea4021be680cc16258d0a3e188df5c490db7d8e:fixtures/schema-module/ServiceNeutralSchema.lean`
  →
  ```
  fatal: path 'fixtures/schema-module/ServiceNeutralSchema.lean' exists on disk, but not in '7ea4021be680cc16258d0a3e188df5c490db7d8e'
  ```
  (exit 128).
- `git grep -n -E 'FixtureSchema|ServiceNeutralSchema' 7ea4021be680cc16258d0a3e188df5c490db7d8e`
  (exit 0) matches only check-package scaffolding that names the future modules and temp files:
  `tests/schema-module/SchemaModuleCheck/C2.lean` (SM8–SM10 generation scenarios and embedded
  consumer sources), `tests/schema-module/SchemaModuleCheck/Harness.lean` lines 121 and 125 (the
  future tracked-module paths), and `tests/schema-module/schema-module.contract.md` (SM8–SM11 and
  the contract prose). No tracked fixture schema module source matches.

Detector-validity positive control (same `git ls-tree`/`git show`/`git grep` detector at the same
base):

- `git ls-tree -r --name-only 7ea4021be680cc16258d0a3e188df5c490db7d8e -- fixtures/codegen | grep 'Generated'`
  (exit 0) finds the existing tracked generated operation modules:
  `fixtures/codegen/Generated.lean`, `fixtures/codegen/GeneratedAbstractTypes.lean`,
  `fixtures/codegen/GeneratedAddEvent.lean`, `fixtures/codegen/GeneratedAnonymousEvent.lean`,
  `fixtures/codegen/GeneratedCreateIssue.lean`, `fixtures/codegen/GeneratedDirectives.lean`,
  `fixtures/codegen/GeneratedEvent.lean`, `fixtures/codegen/GeneratedEventAdded.lean`,
  `fixtures/codegen/GeneratedFilteredEvents.lean`, `fixtures/codegen/GeneratedListOps.lean`,
  `fixtures/codegen/GeneratedRepositoryIssues.lean`,
  `fixtures/codegen/GeneratedSelectedOperation.lean`,
  `fixtures/codegen/GeneratedTournament.lean`, `fixtures/codegen/GeneratedUserCard.lean`.
- `git ls-tree -r --name-only 7ea4021be680cc16258d0a3e188df5c490db7d8e -- meta` (exit 0) →
  `meta/Main.lean`, `meta/SchemaModule.lean`, `meta/SchemaModule/Facts.lean`,
  `meta/lake-manifest.json`, `meta/lakefile.lean`, `meta/lean-toolchain`.
- `git show <base>:<path> >/dev/null` (all exit 0) for `codegen/Main.lean`,
  `codegen/lakefile.lean`, `meta/Main.lean`, `meta/lakefile.lean`,
  `fixtures/codegen/schema.graphql`, `fixtures/schema/introspection/service-neutral.json`, and
  `fixtures/schema/introspection/service-neutral.graphql`.
- `git grep -n 'schema-module-gen' 7ea4021be680cc16258d0a3e188df5c490db7d8e -- meta/Main.lean`
  (exit 0) matches the generator usage text and argument diagnostic at lines 7, 13, 14, 15, 32,
  33, 34, and 198.

Equivalent-exposure search under another name at the same base:

- `git grep -n -E 'namespace FixtureSchema|namespace ServiceNeutralSchema|def schema : GraphQL.Schema.Schema = SchemaModule.Facts.decodeOrEmpty' 7ea4021be680cc16258d0a3e188df5c490db7d8e`
  → no output (exit 1).
- `git ls-tree -r --name-only 7ea4021be680cc16258d0a3e188df5c490db7d8e | grep -E 'Schema\.lean$|schema-module'`
  (exit 0) → `GraphQL/Schema.lean` and the check-package files `tests/schema-module/Main.lean`,
  `tests/schema-module/SchemaModuleCheck/C1.lean`,
  `tests/schema-module/SchemaModuleCheck/C2.lean`,
  `tests/schema-module/SchemaModuleCheck/Harness.lean`,
  `tests/schema-module/lake-manifest.json`, `tests/schema-module/lakefile.lean`,
  `tests/schema-module/lean-toolchain`, `tests/schema-module/schema-module.contract.md`; no
  tracked generated schema module exists.
- `git grep -n 'def moduleSource\|schema-module' 7ea4021be680cc16258d0a3e188df5c490db7d8e -- ':!ROADMAP.md'`
  (exit 0) matches only the generator template `meta/Main.lean:106:private def moduleSource`,
  the generator usage/diagnostic lines in `meta/Main.lean`, `meta/SchemaModule.lean` prose,
  `meta/lakefile.lean` package/exe names, and the check-package files. The generator template
  emits into a caller-chosen output path; it supplies the generator, not a tracked fixture
  module constant.
- `git grep -n -i -E 'fixture schema module|tracked.*schema.*module|namespace.*Schema' 7ea4021be680cc16258d0a3e188df5c490db7d8e -- ':!ROADMAP.md'`
  (exit 0) matches the `GraphQL.Schema` namespaces, the `meta/Main.lean` generated-module
  template text, the `SchemaModuleCheck` modules, and `tests/codegen/CheckDirectives.lean`
  prose; no tracked fixture schema module exists.

The intended external boundary — the tracked generated fixture modules
`fixtures/schema-module/FixtureSchema.lean` and
`fixtures/schema-module/ServiceNeutralSchema.lean` and their `FixtureSchema`/
`ServiceNeutralSchema` module constants — is absent at the base under any name, so no assertion
red is reconstructed and no staged cut is made. The C2 generator's ability to emit equivalent
bytes into a scratch path does not supply the tracked fixture module boundary; classification is
`new surface`, not `red`, `prerequisite-blocked`, or `vacuous`. On the current worktree bytes
(C3 fixture modules uncommitted on top of `7ea4021be680cc16258d0a3e188df5c490db7d8e`), SM14–SM18
run green alongside C1+C2's sixteen cases.

### SM14 — regeneration of both tracked fixture modules is byte-identical

Actor: a developer regenerating the tracked fixture modules with the documented command.

Boundary: `schema-module-gen sdl fixtures/codegen/schema.graphql <temp>/FixtureSchema.lean FixtureSchema`
and `schema-module-gen introspection fixtures/schema/introspection/service-neutral.json
<temp>/ServiceNeutralSchema.lean ServiceNeutralSchema`, plus byte comparison with
`fixtures/schema-module/FixtureSchema.lean` and
`fixtures/schema-module/ServiceNeutralSchema.lean`.

Observable outcome: both tracked files exist and are non-empty (positive control); each
generator invocation exits 0; the generated temp files are byte-identical
(`IO.FS.readBinFile` equality, with non-empty generated bytes asserted) to the corresponding
tracked files; a second regeneration of each into another temp file is also byte-identical
(deterministic no-diff).

Reachability: `new surface`.

Base observation: at `7ea4021be680cc16258d0a3e188df5c490db7d8e`, `fixtures/schema-module` is
absent from the tree (`git ls-tree` empty for the directory; `git show` fails for both module
paths with "exists on disk, but not in ..."), so there is no tracked module to compare generated
bytes against; the same detector finds the tracked `fixtures/codegen/Generated*.lean` modules
and the tracked generator source `meta/Main.lean` and fixtures as positive controls. No cut was
staged.

### SM15 — both tracked fixture modules compile and carry no Lean meta import

Actor: a consumer Lean package compiling the tracked fixture modules.

Boundary: `lean <tracked path> -o <temp>/<Module>.olean` for both
`fixtures/schema-module/FixtureSchema.lean` and
`fixtures/schema-module/ServiceNeutralSchema.lean` (with `LEAN_PATH` root `graphql` and `meta`
libraries plus the temp dir), and the tracked source `import ` lines.

Observable outcome: both tracked-file compilations exit 0 without passing any
`maxRecDepth`/`maxHeartbeats` option; for each tracked source, lines starting with `import `
number at least one with the positive control `import SchemaModule.Facts`, every `import ` line
is exactly `import SchemaModule.Facts`, and no import names `Lean` or a `Lean.*` module.

Reachability: `new surface`.

Base observation: at `7ea4021be680cc16258d0a3e188df5c490db7d8e`, both tracked module paths are
absent from the tree (`git ls-tree ... -- fixtures/schema-module` empty; `git show` fails), so
there is no tracked fixture module to compile; the same detector finds `meta/Main.lean`,
`meta/SchemaModule/Facts.lean`, and the existing tracked modules as positive controls. No cut
was staged.

### SM16 — `FixtureSchema` module decodes to the fixture schema

Actor: a consumer importing the compiled `FixtureSchema` module.

Boundary: public constants `FixtureSchema.encoded`, `FixtureSchema.decode`,
`FixtureSchema.schema`.

Observable outcome: a consumer program importing `FixtureSchema` (and `SchemaModule.Facts`)
compiles and runs via `lean --run`, exits 0, and prints `ok` after asserting: `encoded : String`
is non-empty; `decode : Except String GraphQL.Schema.Schema` returns `.ok decoded`; `schema`
equals `decoded` and equals `decodeFacts encoded`; `encodeFacts schema = encoded`;
`schema.types.length = 8`; `schema.queryRoot = some "Query"`,
`schema.mutationRoot = some "Mutation"`, `schema.subscriptionRoot = none`; `findType "Event"`,
`findType "User"`, `findType "EventStatus"`, and `findType "EventFilter"` are `some`.

Reachability: `new surface`.

Base observation: at `7ea4021be680cc16258d0a3e188df5c490db7d8e`, the tracked
`fixtures/schema-module/FixtureSchema.lean` and the `FixtureSchema` module constant are absent
(`git show` fails; equivalent-exposure grep for `namespace FixtureSchema` has no match), while
the same detector finds `meta/SchemaModule/Facts.lean` and the tracked SDL fixture
`fixtures/codegen/schema.graphql` as positive controls. No cut was staged.

### SM17 — `FixtureSchema.schema` validates operations identically to the SDL-parsed fixture schema

Actor: a validator validating operations against the decoded fixture module schema and
`GraphQL.Schema.SDL.parse fixtures/codegen/schema.graphql`.

Boundary: `FixtureSchema.schema` → `GraphQL.Validation.validate` versus the SDL-parsed fixture
schema.

Observable outcome: a consumer program binds the tracked fixture SDL source parsed with
`SDL.parse` and `FixtureSchema.schema`, then validates: valid
`query { user(id: "1") { id name nickname } }` accepted under both; invalid
`query { user(id: "1") { missingField } }` refused under both with equal `ValidationError` at
the `.fields` layer; invalid `query { users(first: "ten") { id } }` refused under both with
equal `ValidationError` at the `.fields` layer; invalid `query { event(id: "1") { id } }`
refused under both with equal `ValidationError` at the `.fields` layer. Both operands bind to
the tracked SDL source and the module constant, the full error value is compared, and each
refusal is observed as a validation error rather than a parse error. The consumer prints `ok`
and exits 0.

Reachability: `new surface`.

Base observation: at `7ea4021be680cc16258d0a3e188df5c490db7d8e`, `fixtures/schema-module/
FixtureSchema.lean` and `FixtureSchema.schema` are absent (`git ls-tree` empty for the fixture
directory; `git show` fails; the equivalent-exposure grep finds no `namespace FixtureSchema`),
while the same detector finds `GraphQL/Schema/SDL.lean` and `fixtures/codegen/schema.graphql`
at the same base. No cut was staged.

### SM18 — `ServiceNeutralSchema` module decodes to the introspection fixture schema

Actor: a consumer importing the compiled `ServiceNeutralSchema` module.

Boundary: public constants `ServiceNeutralSchema.encoded`, `.decode`, `.schema`, plus validation
agreement against `fixtures/schema/introspection/service-neutral.graphql`.

Observable outcome: a consumer program importing `ServiceNeutralSchema` compiles and runs via
`lean --run`, exits 0, and prints `ok` after asserting: `encoded : String` is non-empty; `decode`
returns `.ok decoded`; `schema` equals `decoded` and `decodeFacts encoded`; `encodeFacts schema =
encoded`; `schema.types.length = 18`; roots Query, Mutation, and Subscription
(`subscriptionRoot = some "Subscription"`); parsing the SDL twin
`fixtures/schema/introspection/service-neutral.graphql` with `SDL.parse` and validating a valid
`query { entry(id: "1") { id name } }` (accepted under both) and an invalid
`query { entry(id: "1") { missingField } }` (refused under both with equal `ValidationError`)
yields identical validation outcomes under `ServiceNeutralSchema.schema` and the SDL-parsed
twin, with each refusal a validation error rather than a parse error.

Reachability: `new surface`.

Base observation: at `7ea4021be680cc16258d0a3e188df5c490db7d8e`,
`fixtures/schema-module/ServiceNeutralSchema.lean` and the `ServiceNeutralSchema` module constant
are absent (`git show` fails; the equivalent-exposure grep for `namespace ServiceNeutralSchema`
has no match), while the same detector finds `fixtures/schema/introspection/service-neutral.json`,
`fixtures/schema/introspection/service-neutral.graphql`, and `meta/SchemaModule/Facts.lean` at
the same base. No cut was staged.

## C4 base observation (SM19–SM20)

Nominated pre-item base revision: `ab3afe1cc05c7159f306332e66d523467cb269fa` (the C3 tip).
All base observation commands below ran in the item worktree against that revision; no cut was
staged.

Worktree state observed at `ab3afe1cc05c7159f306332e66d523467cb269fa`:

- `git rev-parse HEAD` → `ab3afe1cc05c7159f306332e66d523467cb269fa` (exit 0).
- `git status --porcelain=v1` → no output (clean worktree).

Absence evidence at `ab3afe1cc05c7159f306332e66d523467cb269fa`:

- `git show ab3afe1cc05c7159f306332e66d523467cb269fa:tests/schema-module/SchemaModuleCheck/C4.lean`
  →
  ```
  fatal: path 'tests/schema-module/SchemaModuleCheck/C4.lean' does not exist in 'ab3afe1cc05c7159f306332e66d523467cb269fa'
  ```
  (exit 128).
- `git grep -n -E 'SM19|SM20|GithubSchema' ab3afe1cc05c7159f306332e66d523467cb269fa -- tests/schema-module`
  → no output (exit 1).
- `git grep -n -E 'github_repository_issues|github_create_issue' ab3afe1cc05c7159f306332e66d523467cb269fa -- tests/schema-module`
  (exit 0) matches only the existing fixture path constants in
  `tests/schema-module/SchemaModuleCheck/Harness.lean:115` and `:118`; no scenario uses them.
- `git ls-tree -r --name-only ab3afe1cc05c7159f306332e66d523467cb269fa -- fixtures/schema-module`
  → `fixtures/schema-module/FixtureSchema.lean` and
  `fixtures/schema-module/ServiceNeutralSchema.lean`; no `GithubSchema.lean`.
- `git ls-tree -r --name-only ab3afe1cc05c7159f306332e66d523467cb269fa -- tests/schema-module`
  → `Main.lean`, `SchemaModuleCheck/C1.lean`, `SchemaModuleCheck/C2.lean`,
  `SchemaModuleCheck/C3.lean`, `SchemaModuleCheck/Harness.lean`, `lake-manifest.json`,
  `lakefile.lean`, `lean-toolchain`, and `schema-module.contract.md`; no `C4.lean`.

Detector-validity positive control (same `git show`/`git grep`/`git ls-tree` detector at the same
base):

- `git cat-file -e <base>:<path>` (all exit 0) for
  `tests/schema-module/SchemaModuleCheck/C1.lean`, `C2.lean`, `C3.lean`,
  `fixtures/schema-module/FixtureSchema.lean`, `fixtures/schema-module/ServiceNeutralSchema.lean`,
  `fixtures/codegen/github-schema.graphql`,
  `fixtures/codegen/github_repository_issues.graphql`, and
  `fixtures/codegen/github_create_issue.graphql`.
- `git grep -n 'SM14' ab3afe1cc05c7159f306332e66d523467cb269fa -- tests/schema-module` (exit 0)
  matches the existing C3 scenario and contract heading lines, including
  `tests/schema-module/schema-module.contract.md:468:## C3 base observation (SM14–SM18)`.
- `git ls-tree -r --name-only ab3afe1cc05c7159f306332e66d523467cb269fa -- tests/codegen | grep -i -E 'repositoryissues|createissue'`
  (exit 0) → `tests/codegen/CheckCreateIssue.lean` and
  `tests/codegen/CheckRepositoryIssues.lean`.
- `git grep -n -E 'import GeneratedRepositoryIssues|import GeneratedCreateIssue' ab3afe1cc05c7159f306332e66d523467cb269fa -- tests/codegen`
  (exit 0) → `tests/codegen/CheckCreateIssue.lean:1:import GeneratedCreateIssue` and
  `tests/codegen/CheckRepositoryIssues.lean:1:import GeneratedRepositoryIssues`.
- `git ls-tree -r --name-only ab3afe1cc05c7159f306332e66d523467cb269fa | grep -i github`
  (exit 0) → `fixtures/codegen/github-scalars.json`,
  `fixtures/codegen/github-schema.graphql`, `fixtures/codegen/github-schema.md`,
  `fixtures/codegen/github_create_issue.graphql`, and
  `fixtures/codegen/github_repository_issues.graphql`.

Equivalent-exposure search under another name at the same base:

- `git grep -n 'GithubSchema' ab3afe1cc05c7159f306332e66d523467cb269fa` → no output (exit 1).
- `git grep -n -i github ab3afe1cc05c7159f306332e66d523467cb269fa -- tests/schema-module/SchemaModuleCheck/C1.lean tests/schema-module/SchemaModuleCheck/C2.lean tests/schema-module/SchemaModuleCheck/C3.lean`
  → no output (exit 1).
- `git grep -n -E 'SDL\.parse' ab3afe1cc05c7159f306332e66d523467cb269fa -- tests/schema-module/SchemaModuleCheck/C1.lean tests/schema-module/SchemaModuleCheck/C2.lean tests/schema-module/SchemaModuleCheck/C3.lean`
  (exit 0) matches `C2.lean:184` (help-text fragment) and `C3.lean:355` and `C3.lean:452`
  (fixture SDL parse in the tracked-fixture consumers); neither is a GitHub-scale schema-module
  check.
- The existing codegen checks under `tests/codegen/` import generated operation modules
  (`GeneratedCreateIssue` and `GeneratedRepositoryIssues`) and validate response decoding or
  operation encoding; neither generates and compiles a schema-facts module from
  `github-schema.graphql` or compares decoded-vs-SDL-parsed validation over the four SM19
  operations. No generated `GithubSchema` module is tracked.

The intended external boundary — a GitHub-scale schema-module check and cost-report surface
over a generated `GithubSchema` module — is absent at the base under any name, so no assertion
red is reconstructed and no staged cut is made; classification is `new surface`, not `red`,
`prerequisite-blocked`, or `vacuous`.

Green observation on the current worktree bytes (C4 scenario and scaffolding drafted on top of
`ab3afe1cc05c7159f306332e66d523467cb269fa`): after `lake build`, `lake -d meta build`, and
`lake -d tests/schema-module build` each exited 0, running
`./tests/schema-module/.lake/build/bin/schema-module-check` from the repository root exited 0
with all 23 cases (C1–C3's 21 plus SM19–SM20) passing. SM19 observed:
`cost generation_ms=12865 compile_ms=202 module_bytes=410705 olean_bytes=382392 decode_ms=689 reference_parse_ms=14743 validation_total_ms=530`
(recorded costs; no timing threshold is asserted).

### SM19 — GitHub module generates, compiles, decodes, and validates operations identically to the SDL-parsed GitHub schema, with costs recorded

Actor: a consumer Lean package importing the generated `GithubSchema` module, and the check
driving generation and compilation.

Boundary: `schema-module-gen sdl fixtures/codegen/github-schema.graphql <temp>/GithubSchema.lean GithubSchema`;
`lean` compilation of the generated module to `<temp>/GithubSchema.olean`; a consumer program
run via `lean --run` importing `GithubSchema` and inspecting `.schema`/`.decode`/`.encoded`,
parsing the embedded tracked `fixtures/codegen/github-schema.graphql` with
`GraphQL.Schema.SDL.parse`, and validating four operations under both schemas; the temp
directory's removal and observed absence.

Observable outcome: generation exits 0 and writes a non-empty module; compilation exits 0 and
writes a non-empty olean; the consumer exits 0 and its structured stdout has exactly one
`types` line (`decoded=1870 reference=1870 agree=yes`), exactly four `result` lines with
labels `repo_issues`, `create_issue`, `bad_field`, `missing_required` each once and exact
field maps (`repo_issues`/`create_issue`: `reference=accept candidate=accept agree=yes`;
`bad_field`/`missing_required`: `reference=refuse candidate=refuse error_equal=yes layer=`
matching the reference refusal layer derived from `GraphQL.Schema.SDL.parse`), and one `costs`
line with numeric `decode_ms`, `reference_parse_ms`, `validation_total_ms`; the consumer's
`decode` succeeds and agrees with `schema` and `decodeFacts encoded`; the check prints the
consumer output and a `cost generation_ms=… compile_ms=… module_bytes=… olean_bytes=…`
line without asserting timing values; the temp directory is outside the repository and is
observed absent after cleanup; each process stage keeps the 120 s default bound.

Reachability: `new surface`.

Base observation: at `ab3afe1cc05c7159f306332e66d523467cb269fa`, `C4.lean` and any
GitHub-scale schema-module case or `GithubSchema` module are absent (`git show` fails;
`git grep` finds no `SM19`/`SM20`/`GithubSchema` in `tests/schema-module`; `git ls-tree -- fixtures/schema-module`
lists only the two tracked fixture modules), while the same detector finds C1–C3, the tracked
fixture modules, the GitHub fixtures, and the codegen operation checks as positive controls.
The equivalent-exposure search finds only operation-module checks, no schema-facts GitHub case.
No cut was staged.

### SM20 — no GitHub module is tracked and tracked fixture modules are unchanged

Actor: the repository's tracked fixture-module surface.

Boundary: `fixtures/schema-module/` directory contents and the tracked file list.

Observable outcome: listing `fixtures/schema-module/` finds `FixtureSchema.lean` and
`ServiceNeutralSchema.lean` (positive control) and finds no entry starting with `Github`
(specifically no `GithubSchema.lean`), no compiled artifact (`.olean`/`.ilean`), and no hidden
or scratch artifact (`.tmp`, `~`, `.bak`, or non-`.lean` entry); SM19 scratch output lives
outside the repository and is removed, so no tracked GitHub module or scratch appears.

Reachability: `new surface`.

Base observation: at `ab3afe1cc05c7159f306332e66d523467cb269fa`, `git ls-tree -- fixtures/schema-module`
lists only `FixtureSchema.lean` and `ServiceNeutralSchema.lean`; no `GithubSchema.lean` exists
at the base (`git grep -n 'GithubSchema'` has no match, exit 1), while the same detector finds
the two tracked fixture modules and the GitHub fixture inputs as positive controls. No cut was
staged.
