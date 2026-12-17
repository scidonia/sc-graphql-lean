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

From the repository root `/home/maren/.omp/agent/work-dag/sc-graphql-lean/M2`:

```
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d meta build
nix develop "path:$PWD" -c lake -d tests/schema-module build
nix develop "path:$PWD" -c ./tests/schema-module/.lake/build/bin/schema-module-check
```

## Base observation

Nominated pre-item base revision: `62a0e8f2f3c1d5cce94b2a777a21914fb295bb89` (the C1 pre-item
state; the C1 implementation sits in the worktree uncommitted). All base observation commands
below ran in the worktree `/home/maren/.omp/agent/work-dag/sc-graphql-lean/M2` against that
revision; no cut was staged.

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
