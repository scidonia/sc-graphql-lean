# Shared schema vocabulary and operation helpers

Boundary: the built `codegen/.lake/build/bin/codegen` executable, invoked from the repository
root with the `vocabulary` and `operation` subcommands, the emitted vocabulary and operation
module sources, the compiled modules on a temporary `LEAN_PATH` directory, and embedded Lean
consumer programs run through `lean --run`. The actor for the generation scenarios is a package
consumer invoking the CLI and using the generated public declarations; the actor for the fixture
scenario is a maintainer regenerating the tracked fixtures. Each case writes only into temporary
directories, reads tracked fixture inputs relative to the repository root, and reaches no
network, clock, or external service.

The shared vocabulary module is emitted once per schema and carries the presence and array
helpers, sorted mapped-scalar aliases and decoders/encoders, sorted enum types, and dependency-
ordered input-object structures with shared encoders. Operation modules import and open the
vocabulary module and reference its shared declarations without redeclaring them.

## Focused commands

- Prerequisites: `nix develop "path:$PWD" -c lake build` and
  `nix develop "path:$PWD" -c lake -d codegen build`
- Run the shared-vocabulary checks:
  `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckSharedVocabulary.lean`
- Compile the tracked vocabulary modules into `<dir>` first, starting with:
  `LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean -o <dir>/GeneratedSchema.olean fixtures/codegen/GeneratedSchema.lean`
  and likewise `GeneratedGitHubSchema`, `GeneratedDirectivesSchema`,
  `GeneratedSubscriptionSchema`, and `GeneratedAbstractSchema`.
- Compile each tracked operation module into `<dir>` with the vocabulary oleans on `LEAN_PATH`:
  `LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean -o <dir>/GeneratedEvent.olean fixtures/codegen/GeneratedEvent.lean`
  and likewise each of the fourteen operation modules.
- Run each existing check with `<dir>`, the root build, and the http dependency build on `LEAN_PATH`:
  `LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" nix develop "path:$PWD" -c lean --run tests/codegen/CheckEvent.lean`
  and likewise every `tests/codegen/Check*.lean` file except `CheckSharedVocabulary.lean`.
  The vocabulary modules are `fixtures/codegen/GeneratedSchema.lean`,
  `GeneratedGitHubSchema.lean`, `GeneratedDirectivesSchema.lean`,
  `GeneratedSubscriptionSchema.lean`, and `GeneratedAbstractSchema.lean`; the operation modules
  are the fourteen tracked `fixtures/codegen/Generated*.lean` operation modules.

### SV1 — Shared vocabulary across two operations

Boundary action: the CLI writes one shared vocabulary module into a temporary directory from the
tracked `fixtures/codegen/schema.graphql` and `fixtures/codegen/scalar-mapping.json` with
`--operation fixtures/codegen/create_event_filter.graphql:GetFilteredEvents --operation
fixtures/codegen/add_event.graphql:AddEvent`, then writes the `GetFilteredEvents` and `AddEvent`
operation modules against that vocabulary module. The vocabulary and both operation modules are
compiled into the temporary directory, and a consumer program importing all three constructs one
`GqlInput_EventWindow` value and one `GqlEnum_EventStatus` value (`LIVE`) and uses them in both
operations' variables, encodes through `GqlEncodeVariables_GetFilteredEvents` and
`GqlEncodeVariables_AddEvent`, and decodes responses through `GqlDecode_GetFilteredEvents` and
`GqlDecode_AddEvent`.

Then: the vocabulary module declares `GqlPresence`, `GqlDecodePresent`, `GqlDecodeArray`,
`GqlEncodeArray`, `GqlDecodeFloat`, `GqlEncodeFloat`, `GqlScalar_DateTime`,
`GqlEnum_EventStatus`, `GqlInput_EventWindow`, and `GqlInput_EventFilter` exactly once; both
operation modules contain `import GeneratedVocabulary` and `open GeneratedVocabulary`; the shared
enum and input-object values typecheck in both operations; the encoders emit the expected JSON
with `status` `"LIVE"` and the nested window objects; the decoded enum fields bind to and compare
equal to the shared `GqlEnum_EventStatus` value; and neither operation module declares any shared
helper, mapped-scalar, enum, input-object, or shared encoder/decoder definition, with the same
declaration scan finding those definitions in the vocabulary module.

Classification: `new surface`. Base observation at `3337a828d45904dac0425d131cb04ce8d614233c`:
`codegen/Main.lean` accepts only the single positional four- or five-argument form and prints
`usage: codegen <schema.graphql> <operation.graphql> <operation-name> <output.lean>
[scalar-mapping.json]`; `codegen/Codegen/Vocabulary.lean`, `renderVocabulary`, and the
`vocabulary` subcommand are absent (`find codegen` lists only `Codegen.lean`,
`Codegen/Model.lean`, `Codegen/Render.lean`, and `Main.lean` under `codegen/`). The intended
external boundary is absent under any name: a search for `renderVocabulary`, `GqlScalar_`,
`--operation`, and `import GeneratedSchema` in `codegen/`, `fixtures/codegen/`, `tests/codegen/`,
`README.md`, and `AGENTS.md` finds no vocabulary-generation boundary. Same-detector control: the
base CLI generates an operation module from the old positional form, and the declaration scan of
the base fixtures finds `inductive GqlPresence (α : Type) where` at
`fixtures/codegen/Generated.lean:14` and in ten of the fourteen tracked operation modules,
with `GqlEnum_EventStatus` at `fixtures/codegen/GeneratedAddEvent.lean:26` and
`fixtures/codegen/GeneratedFilteredEvents.lean:31`, and `GqlInput_EventWindow` at
`fixtures/codegen/GeneratedAddEvent.lean:48` and `fixtures/codegen/GeneratedFilteredEvents.lean:53`.

### SV2 — GitHub reachability-limited vocabulary and size/compile cost line

Boundary action: the CLI writes a reachability-limited vocabulary module from
`fixtures/codegen/github-schema.graphql` with `fixtures/codegen/github-scalars.json` and the two
tracked operation specs `github_repository_issues.graphql:RepositoryIssues` and
`github_create_issue.graphql:CreateIssue`, using bounded child waits of 120 s. The check reads
the emitted source, measures generation and compile time with `IO.monoMsNow`, compiles the
module with `lean` and the root build on `LEAN_PATH`, and prints one cost line.

Then: the generation exits 0 and produces its olean; the source contains the reachable
definitions `GqlEnum_IssueEventConfidenceLevel`, `GqlEnum_IssueOrderField`, `GqlEnum_OrderDirection`,
`GqlEnum_SearchType`, `GqlInput_AgentAssignmentInput`, `GqlInput_IssueFieldCreateOrUpdateInput`,
`GqlInput_CreateIssueInput`, `GqlInput_IssueOrder`, `abbrev GqlScalar_DateTime`, and
`abbrev GqlScalar_URI`; the source does not contain the unreachable `GqlInput_IssueFilters`,
`GqlEnum_SponsorsCountryOrRegionCode`, or `GqlScalar_GitObjectID`, with the positive tokens
serving as the same-run affirmative control on the same scan; and the printed line records the
vocabulary source bytes, enum/input/scalar counts, generation milliseconds, and compile
milliseconds. Pass/fail depends only on content and process exit or timeout, not on a fixed
wall-clock threshold.

Classification: `new surface`. Base observation at `3337a828d45904dac0425d131cb04ce8d614233c`:
the base CLI has no `vocabulary` subcommand or reachability option; invoking it with the
vocabulary form prints the old usage line and exits 1; and the base GitHub operation modules
carry per-operation copies (`GeneratedRepositoryIssues.lean:26`, `:60`, `:79`, `:101`;
`GeneratedCreateIssue.lean:29`, `:51`, `:82`, `:146`), which a same-detector search finds.
No vocabulary module exists at base (`ls fixtures/codegen/Generated*Schema*.lean` reports no such
file), and the equivalent-exposure search finds no reachability or shared-vocabulary surface.

### SV3 — Unmapped input-referenced scalar refusal and mapped control

Boundary action: the CLI runs the `vocabulary` subcommand over a scratch schema with
`scalar CustomScalar` referenced only by `input ProbeInput { value: CustomScalar! }` and a
matching `Probe` operation. Schema-wide generation and reachability-limited generation
(`--operation operation.graphql:Probe`) both run with an empty `[]` mapping spec; a same-run
schema-wide control runs with `[{"name":"CustomScalar","leanType":"String","decoder":"asString","encoder":"fun gqlValue => .ok (Json.str gqlValue)"}]`.

Then: both refusals exit nonzero, write no output file, and print exactly one nonempty stderr
line containing `error:`, `CustomScalar`, and `not mapped`; the control exits 0, writes the
output file, contains `abbrev GqlScalar_CustomScalar := String` and `structure GqlInput_ProbeInput`,
and compiles with the root build on `LEAN_PATH`.

Classification: `new surface`. Base observation at `3337a828d45904dac0425d131cb04ce8d614233c`:
there is no vocabulary subcommand or shared input-object boundary. The base positional CLI
refuses an operation whose input-object field references an unmapped custom scalar with exit 1,
no output file, and the single stderr line `error: custom scalar type CustomScalar is not mapped;
supply a mapping for it` (the model's `buildNamedInput` at `codegen/Codegen/Model.lean:1523-1532`
is the detector-validity context); the same base CLI accepts the mapped control with exit 0 and
writes its output. The base tool has no vocabulary or schema-wide input-object generation surface
under any name.

### SV4 — Tracked fixtures regenerate byte-identically and share the vocabulary

Boundary action: the CLI regenerates every one of the nineteen tracked modules in
`fixtures/codegen/` twice into distinct temporary directories, using the schema-wide vocabulary
commands for `GeneratedSchema` (with `scalar-mapping.json`), `GeneratedDirectivesSchema` (with
`scalar-mapping.json`), `GeneratedSubscriptionSchema`, and `GeneratedAbstractSchema` (from the
inline abstract schema text), the reachability-limited command for `GeneratedGitHubSchema` from
SV2, and the `operation` subcommand for the fourteen tracked operation modules against their
expected vocabulary modules. The five vocabulary modules are compiled first into one temporary
directory, then the fourteen operation modules with that directory, the root build, and the http
dependency build on `LEAN_PATH`.

Then: all nineteen modules regenerate byte-identically across the two runs and match the tracked
files; all compile and produce their oleans; the shared-declaration scan finds no declaration in
any of the fourteen tracked operation modules, finds the shared declarations in each of the five
vocabulary modules, and finds every shared declaration name declared once per vocabulary module;
each operation module contains `import <VocabularyModule>` and `open <VocabularyModule>` for its
expected vocabulary module (`GeneratedSchema`, `GeneratedGitHubSchema`,
`GeneratedDirectivesSchema`, `GeneratedSubscriptionSchema`, or `GeneratedAbstractSchema`); and
the tracked operation modules that use `EventStatus`, `EventWindow`, `EventFilter`, mapped
scalars, or presence wrappers reference the shared declarations. The migrated existing check
suite passes under the existing-check command above.

Classification: `new surface`. Base observation at `3337a828d45904dac0425d131cb04ce8d614233c`:
the base tree has fourteen tracked generated operation modules and no `Generated*Schema*.lean`
vocabulary module; the base modules each declare their own `GqlPresence`, enum, or input-object
definitions (for example `Generated.lean:14`, `GeneratedAddEvent.lean:14,26,48`, and
`GeneratedFilteredEvents.lean:14,31,53`); the base CLI uses the old positional form. As the
preservation evidence for the existing checks, the base `tests/codegen/Check.lean` and
`tests/codegen/CheckEvent.lean` pass with the old CLI and compiled tracked modules (exit 0,
`all codegen checks passed` and `all generated event checks passed`). The intended vocabulary
regeneration boundary is absent at base, so no pre-fix red is reconstructed; the migrated
existing checks are re-run green on the final bytes.

### SV5 — Enum above the constructor limit emits a string-wrapper

Boundary action: the CLI writes a schema-wide vocabulary module `EnumVocab` from a scratch
schema declaring `BigEnum` with 245 values (`V_1` … `V_245`), `EdgeEnum` with 243 values
(`E_1` … `E_243`), `SmallEnum` with `A B C`, and
`type Query { probe(big: BigEnum!, edge: EdgeEnum!, small: SmallEnum!): BigEnum! }`, with no
scalar mapping; then writes `GeneratedEnumProbe.lean` for operation
`query EnumProbe($big: BigEnum!, $edge: EdgeEnum!, $small: SmallEnum!) { probe(big: $big, edge: $edge, small: $small) }`
against `EnumVocab`. The vocabulary module is compiled first and the operation module second
into the temporary directory with the root build and the http dependency build on `LEAN_PATH`,
and an embedded Lean consumer program imports both modules and exercises the generated public
enum, variables, encode, and decode declarations.

Then: both modules compile with no constructor-limit error; the vocabulary source contains
`structure GqlEnum_BigEnum where`, `  raw : String`, `deriving Repr, BEq` as the contiguous
wrapper declaration, one `namespace GqlEnum_BigEnum.Values` block, exact constants
`def «V_1» : GqlEnum_BigEnum := { raw := "V_1" }` and
`def «V_245» : GqlEnum_BigEnum := { raw := "V_245" }`, 245 wrapper constants, and one decoder
and one encoder for `BigEnum`, with no `inductive GqlEnum_BigEnum`; the source positive
controls find `inductive GqlEnum_EdgeEnum where` and `inductive GqlEnum_SmallEnum where` with no
wrapper structure or `Values` namespace for either; the consumer's `GqlEncodeVariables_EnumProbe`
over `gql_big := GqlEnum_BigEnum.Values.«V_1»`, `gql_edge := .«E_1»`, and
`gql_small := .«A»` emits member values `"V_1"`, `"E_1"`, and `"A"`; `GqlDecode_EnumProbe` over
`{"data":{"probe":"V_245"}}` binds `gql_probe` to a value equal to
`GqlEnum_BigEnum.Values.«V_245»`; decoding `{"data":{"probe":"BOGUS"}}` binds a wrapper equal to
`{ raw := "BOGUS" }` with raw field `"BOGUS"`; `GqlEncodeEnum_BigEnum` round-trips the declared
`V_1` constant and refuses `{ raw := "BOGUS" }` with the exact message
`enum type BigEnum has no declared value BOGUS; only declared values can be encoded`; and the
inductive `EdgeEnum` and `SmallEnum` round-trip their declared constructors, with an undeclared
`EdgeEnum` value decoding to `other` and being refused by the encoder with the enum diagnostic.

Classification: `new surface`. Base observation at `3337a828d45904dac0425d131cb04ce8d614233c`:
`codegen/Codegen/Vocabulary.lean` is absent and `find codegen -type f` lists only
`codegen/Codegen.lean`, `codegen/Codegen/Model.lean`, `codegen/Codegen/Render.lean`, and
`codegen/Main.lean` plus package files; base `codegen/Codegen/Render.lean:355-377` emits every
enum unconditionally as `inductive {typeName} where` (`:358`) with `other (raw : String)`
(`:360`) and has no constructor limit or wrapper branch; searches over `codegen` and
`fixtures/codegen` for `wrappedEnumBlock`, `renderVocabulary`, `GqlEnum_[A-Za-z0-9_]*\.Values`,
and `structure GqlEnum_` find no wrapper surface (exit 1, no output); an equivalent-exposure
search for `wrapper`, `constructor limit`, `244`, and `Values` finds only unrelated
type/directive wrapper prose and ordinary GraphQL value identifiers with no numeric 244 limit;
the same-detector control `grep -rnE '^inductive GqlEnum_' fixtures/codegen` finds ten base
inductive enum declarations, including `fixtures/codegen/GeneratedTournament.lean:26-31`
(`inductive GqlEnum_EventStatus where` through `| other (raw : String)`). No pre-fix red is
reconstructed; the generated wrapper and operation modules are pinned green on the final bytes.

### SV6 — Scalar mapping import/module compiles generated module

Boundary action: the CLI writes a schema-wide vocabulary module `ImportedVocab` and an
operation module `GeneratedProbeEvent` from a scratch schema declaring `scalar DateTime`,
`input EventProbeInput { at: DateTime! }`, `type Event { id: ID!, startsAt: DateTime! }`, and
`type Query { probe(input: EventProbeInput!, when: DateTime): Event! }`, and the operation
`query ProbeEvent($input: EventProbeInput!, $when: DateTime) { probe(input: $input, when: $when) { id startsAt } }`,
with a mapping entry `{"name":"DateTime","leanType":"TestScalars.Timestamp","decoder":"TestScalars.decodeTimestamp","encoder":"TestScalars.encodeTimestamp","import":"TestScalars"}`.
A temporary `TestScalars.lean` module defines `TestScalars.Timestamp` (a structure carrying
`millis : Int`), `decodeTimestamp` reading an integral JSON number, and `encodeTimestamp`
writing one; it is compiled first into the temporary directory. The vocabulary and operation
modules are compiled next with the temporary directory, the root build, and the http dependency
build on `LEAN_PATH`, and an embedded Lean consumer program imports `TestScalars`, `ImportedVocab`, and
`GeneratedProbeEvent` and exercises the generated public declarations. Three refusal mappings
run into fresh temporary outputs with the same schema: one adding an unknown member `bogus`,
one with `"import":"9Bad.Module"`, and one with `"import":7`.

Then: the vocabulary source starts with the import lines `import GraphQL.Response` followed by
`import TestScalars`, with each header import line unique, and declares
`abbrev GqlScalar_DateTime := TestScalars.Timestamp`,
`def GqlDecodeScalar_DateTime : Json → Except DecodeError GqlScalar_DateTime := TestScalars.decodeTimestamp`,
and
`def GqlEncodeScalar_DateTime : GqlScalar_DateTime → Except String Json := TestScalars.encodeTimestamp`;
the operation module contains no `TestScalars` token while the vocabulary source contains it as
the affirmative control, and the operation module references `GqlScalar_DateTime`,
`GqlDecodeScalar_DateTime`, and `GqlEncodeScalar_DateTime`; both modules compile with the mapped
module on `LEAN_PATH`; the consumer's `GqlEncodeVariables_ProbeEvent` encodes a
`TestScalars.Timestamp` value `{ millis := 1000 }` in `gql_input.gql_at` and in the nullable
`gql_when` as JSON numbers `1000`, `GqlDecode_ProbeEvent` over
`{"data":{"probe":{"id":"e1","startsAt":2000}}}` decodes `gql_startsAt` equal to `{ millis := 2000 }`
and re-encodes it as the number `2000`, and the mapped scalar encoder/decoder round-trip a
`Timestamp` value; each refusal control exits nonzero, writes no output file, and prints
exactly one nonempty `error:` stderr line — the unknown-member refusal naming `bogus` as an
unknown member, the malformed-import refusal naming `9Bad.Module` and the dotted Lean module
name expectation, and the non-string-import refusal naming that `import` must be a string.

Classification: `new surface`. Base observation at `3337a828d45904dac0425d131cb04ce8d614233c`:
`codegen/Codegen/Model.lean:161-170` declares `ScalarMapping` with only `name`, `leanType`,
`decoder`, and `encoder`; `codegen/Main.lean:56-60` accepts exactly those four mapping members
and refuses any other as an unknown member; searches over `codegen/` for `importModule`,
`validateModuleName`, and the JSON member `"import"` (including a `git grep` over the base
revision) find no mapping-import surface; `codegen/Codegen/Render.lean:214` emits only
`import GraphQL.Response` and every base `fixtures/codegen/Generated*.lean` module has only that
single import line; and `fixtures/codegen/Generated*Schema*.lean` does not exist. Same-detector
control: the base CLI accepts a four-member mapping (exit 0, output written) and refuses a
mapping carrying `"import"` with exit 1, no output, and the single stderr line
`error: scalar mapping entry 0 has unknown member(s): import`. No pre-fix red is reconstructed;
the generated vocabulary and operation modules are pinned green on the final bytes.

### SV7 — Builder and Operation binding produce typed requests

Boundary action: the CLI writes schema-wide vocabulary `BuilderVocab` and operation modules
`GeneratedBuilderProbe` and `GeneratedZeroProbe` from a scratch schema declaring
`input ProbeInput { value: String! }`, `enum Choice { A B }`,
`type Result { id: ID!, choice: Choice, at: Int }`, and
`type Query { probe(required: String!, count: Int!, flag: Boolean, input: ProbeInput!, choice: Choice, after: String): Result }`.
The `BuilderProbe` operation declares `$after: String` before the required `$required: String!`,
with defaulted non-null `$count: Int! = 5`, nullable `$flag: Boolean`, required `$input: ProbeInput!`,
and nullable `$choice: Choice`, selecting
`probe(required: $required, count: $count, flag: $flag, input: $input, choice: $choice, after: $after) { id choice at }`.
The `ZeroProbe` operation has no variables and selects
`probe(required: "r", count: 1, input: { value: "v" }) { id }`. The three modules are compiled in
order with the temporary directory, the repository root build, and the http dependency build on
`LEAN_PATH`, and an embedded Lean consumer program imports `GraphQL.Language`, `BuilderVocab`,
`GeneratedBuilderProbe`, and `GeneratedZeroProbe` and calls the generated public declarations.

Then: `GqlBuildVariables_BuilderProbe` and `GqlRequest_BuilderProbe` have the parameter prefix
`(gql_required : String) (gql_input : GqlInput_ProbeInput) (gql_after : GqlPresence (Option String) := .omitted) (gql_count : GqlPresence Int := .omitted) (gql_flag : GqlPresence (Option Bool) := .omitted) (gql_choice : GqlPresence (Option GqlEnum_Choice) := .omitted)`,
each declared once; the `ZeroProbe` module declares
`def GqlBuildVariables_ZeroProbe : GqlVariables_ZeroProbe := {}`, and no-argument
`GqlOperation_ZeroProbe` and `GqlRequest_ZeroProbe`; the required-only builder call
`GqlBuildVariables_BuilderProbe "req" { gql_value := "v" }` encodes `required` `"req"` and
`input.value` `"v"` while omitting `after`, `count`, `flag`, and `choice` (with those required
members found by the same member-lookup detector as the control); the explicit optional call
with `(.present (some "cursor")) (.present 7) (.present none) (.present (some .«A»))` encodes
`after` `"cursor"`, `count` `7`, `flag` JSON `null`, and `choice` `"A"` together with
`required` and `input`; the required-only request returns `.ok` with a
`GraphQL.Protocol.Http.Request` whose `document` equals the document parsed from `gqlDocument`,
whose `operationName` is `some "BuilderProbe"`, and whose `variables` equal the expected
required-only JSON and omit the four optional members; the request with `.omitted .omitted (.present none) .omitted`
preserves `flag` as JSON `null` while omitting `after`, `count`, and `choice`; `GqlOperation_BuilderProbe`
returns `.ok` with the same document and operation name and an encoder that produces the expected
required-only JSON for the built variables; and the zero-variable builder, binding, and request
have no parameters, return the empty variables object `{}`, and carry the parsed `gqlDocument`
document and `some "ZeroProbe"`.

Classification: `new surface`. Base observation at `3337a828d45904dac0425d131cb04ce8d614233c`
confirmed in an isolated `git archive 3337a828d45904dac0425d131cb04ce8d614233c | tar -x` copy:
`grep -rnE 'GqlBuildVariables_|GqlOperation_|GqlRequest_' codegen fixtures/codegen` exits 1 with
no matches; `grep -rnE 'Protocol\.Operation|Protocol\.Http' codegen fixtures/codegen` exits 1
with no matches; `grep -rnE 'ofText\?|Operation\.request' codegen fixtures/codegen` exits 1 with
no matches; `grep -rnE '^import GraphQL\.Protocol' fixtures/codegen` exits 1 with no matches; and
the equivalent-exposure search
`grep -rnEi 'builder|operation binding|request helper|GqlBuildVariables|GqlRequest_|Protocol\.Operation|Protocol\.Http' codegen fixtures/codegen`
exits 1 with no matches. Base `codegen/Codegen/Render.lean` declares `def render (operation : TypedOperation) : String`
at `:848` and only `variablesBlock` at `:572`, `entryPoint` at `:590`, and `documentBlock` at
`:782`, with no `builderBlock`, `operationBlock`, `requestBlock`, or `renderVocabulary`
(`codegen/Codegen/Vocabulary.lean` is absent). Same-detector control: the base tracked fixtures
contain 14 `def GqlEncodeVariables_` declarations (from `fixtures/codegen/Generated.lean:95` and
`GeneratedUserCard.lean:92`) and 14 `def gqlDocument` declarations (including
`Generated.lean:116` and `GeneratedUserCard.lean:107`), found by the same grep detector. No
pre-fix red is reconstructed and no cut is staged; the generated modules and consumer are pinned
green on the final bytes.

### SV8 — Documented CLI refusal and validation branches

Boundary action: the built `codegen` CLI (`./codegen/.lake/build/bin/codegen`) invoked from the
repository root with its `vocabulary` and `operation` subcommands over the tracked schema and
fixture paths and scratch schema, operation, and mapping files written into a temporary
directory. The scenario runs 36 cases: 8 usage cases and 28 semantic refusal cases. Each case
runs through a bounded process invocation with its own fresh temporary output path and observes
the exit code, stdout, stderr, and whether that path exists. Usage cases run: unknown subcommand
`unknown`; `vocabulary` with too few positional arguments; `operation` with too few arguments;
`vocabulary` with unknown flag `--bogus`; `vocabulary` with repeated `--mapping`; and `vocabulary`
with malformed `--operation` values lacking a colon or carrying an empty path or empty operation
name. Semantic refusal cases run: a missing schema file; a missing operation file through
`operation` and through `vocabulary --operation`; malformed schema `type Query {`; malformed
operation `query Broken {`; a two-named-operation document requested as `MissingProbe`; a sole
anonymous operation `query { probe }` requested as `bad-name`; a two-anonymous-operation document
`query { probe } query { probe }` and a mixed anonymous-plus-named document
`query { probe } query NamedProbe { probe }` through `operation`; an undeclared selected field
`bogusField`; invalid vocabulary module names `9Bad`, `def`, and `Bad..Name` on `vocabulary` and
`9Bad` and `Bad..Name` on `operation`; malformed mapping JSON `[`; non-array mapping spec `{}`;
non-object mapping entry `[1]`; a mapping entry omitting `encoder`; a mapping entry with
`"name": 7`; a mapping entry with unknown member `bogus`; a mapping entry with
`"import": "9Bad.Module"`; a mapping entry with `"import": 7`; recursive input objects
`input A { b: B } input B { a: A }` through schema-wide `vocabulary`,
`vocabulary --operation ...:Probe`, and `operation`; and an unmapped `CustomScalar` in an
operation output field and in an operation variable.

Then: every usage case exits nonzero, prints the usage text on stderr containing `usage:`, the
exact `  codegen vocabulary <schema.graphql> <output.lean> <vocabulary-module> [--mapping <scalar-mapping.json>] [--operation <operation.graphql>:<operation-name>]...`
and
`  codegen operation <schema.graphql> <operation.graphql> <operation-name> <output.lean> <vocabulary-module> [scalar-mapping.json]`
subcommand lines, and leaves its fresh output path absent. Every semantic refusal exits nonzero,
prints exactly one nonempty stderr line beginning `error:`, and leaves its fresh output path
absent; the line carries the branch's tokens: `cannot read` and the missing path; `schema parse
error`; `operation parse error`; `declares no operation named` and `MissingProbe`; `more than one
anonymous operation` and `anonymous`; `anonymous operation alongside named operations` and
`anonymous`; `anonymous`, `bad-name`, and `not a GraphQL name`; `operation validation failed`,
`fieldExists`, and `bogusField`; `invalid vocabulary module name`, the offending module name,
and `dotted Lean module name`; `scalar mapping spec parse error`; `scalar mapping spec` and
`JSON array`; `scalar mapping entry 0` and `must be a JSON object`; `missing the member` and
`encoder`; `must be a string` and `name`; `unknown member` and `bogus`; `9Bad.Module` and
`dotted Lean module name`; `must be a string` and `import`; `recursive` and `not supported`; and
`CustomScalar` and `not mapped`.

Classification: `new surface`. Base observation at
`3337a828d45904dac0425d131cb04ce8d614233c` confirmed in an isolated
`git archive 3337a828d45904dac0425d131cb04ce8d614233c | tar -x` copy outside the repository:
`find codegen -type f` lists only `codegen/Codegen.lean`, `codegen/Codegen/Model.lean`,
`codegen/Codegen/Render.lean`, `codegen/Main.lean`, and package files; `codegen/Main.lean:30`
carries the single old usage line
`usage: codegen <schema.graphql> <operation.graphql> <operation-name> <output.lean> [scalar-mapping.json]`;
`codegen/Main.lean:129-140` accepts only the old four- or five-argument positional forms;
searches over `codegen/`, `fixtures/codegen/`, `tests/codegen/`, `README.md`, and `AGENTS.md`
for `validateModuleName|validateVocabularyModule|renderVocabulary` and for
`codegen vocabulary|codegen operation` exit 1 with no matches; and the equivalent-exposure
search
`grep -rnEi 'subcommand|--mapping|--operation|vocabulary-module|validateVocabularyModule|invalid vocabulary module name|codegen vocabulary' codegen fixtures/codegen tests/codegen README.md AGENTS.md`
exits 1 with no matches. Same-detector control: the base CLI rejects an unknown first argument
and `vocabulary` as first argument with exit 1, no output, and the old usage line; refuses a
malformed operation and an unmapped custom scalar with exit 1, no output, and the single
`error:` stderr lines
`error: operation parse error at 1:15: expected a field name or alias, found the end of the document`
and
`error: custom scalar type CustomScalar is not mapped; supply a mapping for it`;
and accepts the old positional `GetEvent` invocation with exit 0, writing its output module
starting with `import GraphQL.Response`. No pre-fix red is reconstructed and no cut is staged;
the SV8 refusal cases and SV1–SV7 are pinned green on the final bytes.
