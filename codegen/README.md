# GraphQL code generator

The `codegen` package generates typed Lean modules from a pinned GraphQL SDL snapshot and
checked-in operation documents. It emits one shared schema vocabulary module per schema and one
operation module per selected operation. The generator parses the schema, validates and models
each operation with the repository's GraphQL library, and renders deterministic Lean source from
the resulting model; it performs no network access and reads no clock or path into its output.

## Build and run

Build the root `GraphQL` library first, then the `codegen` package:

```sh
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d codegen build
```

The executable is `codegen/.lake/build/bin/codegen`. Run it from the repository root so the
relative fixture paths below resolve.

## Command line

```text
usage:
  codegen vocabulary <schema.graphql> <output.lean> <vocabulary-module> [--mapping <scalar-mapping.json>] [--operation <operation.graphql>:<operation-name>]...
  codegen operation <schema.graphql> <operation.graphql> <operation-name> <output.lean> <vocabulary-module> [scalar-mapping.json]
```

The output path is the caller's choice and is never written into the generated module. Each
invocation computes the complete module text in memory and writes the output only on success.
Create the output directory first (`mkdir -p <dir>`) and use its path wherever an example
writes `<dir>/...`.

### `vocabulary`

Generates the shared schema vocabulary module.

- `<schema.graphql>` is the pinned SDL snapshot.
- `<output.lean>` is the destination file.
- `<vocabulary-module>` is the module and namespace name of the generated vocabulary. It must
  be a dotted Lean module name whose dot-separated components are nonempty Lean identifiers and
  not Lean keywords.
- `--mapping <scalar-mapping.json>` is optional and may appear at most once. It supplies the
  custom-scalar mappings described below.
- `--operation <operation.graphql>:<operation-name>` is optional and repeatable. Each value
  names an operation document and the operation to select from it; the colon-separated path and
  operation name must both be nonempty. With at least one `--operation`, the vocabulary is
  reachability-limited to the union of the types those operations reach. With no `--operation`,
  the vocabulary is schema-wide.

Example, schema-wide vocabulary for the tracked event fixture:

```sh
codegen/.lake/build/bin/codegen vocabulary \
    fixtures/codegen/schema.graphql \
    <dir>/GeneratedSchema.lean GeneratedSchema \
    --mapping fixtures/codegen/scalar-mapping.json
```

Example, reachability-limited vocabulary for the tracked GitHub fixtures:

```sh
codegen/.lake/build/bin/codegen vocabulary \
    fixtures/codegen/github-schema.graphql \
    <dir>/GeneratedGitHubSchema.lean GeneratedGitHubSchema \
    --mapping fixtures/codegen/github-scalars.json \
    --operation fixtures/codegen/github_repository_issues.graphql:RepositoryIssues \
    --operation fixtures/codegen/github_create_issue.graphql:CreateIssue
```

### `operation`

Generates one operation module against a named shared vocabulary module.

- `<schema.graphql>` is the pinned SDL snapshot.
- `<operation.graphql>` is an executable document.
- `<operation-name>` selects the operation. A named operation is selected by its declared name
  from a document that may declare several operations; an anonymous operation is selected by the
  requested name when it is the sole operation in the document. The requested name must be a
  GraphQL name and is also used for the generated module's `Generated_<operation-name>`
  namespace.
- `<output.lean>` is the destination file.
- `<vocabulary-module>` is the vocabulary module the operation module imports and opens. It is
  validated as a dotted Lean module name. The caller is responsible for generating that
  vocabulary module with the same schema and scalar mappings.
- `[scalar-mapping.json]` is an optional positional mapping spec, supplied as the optional
  argument after the vocabulary module (the sixth argument), with the same format and semantics
  as `--mapping`.

Example:

```sh
codegen/.lake/build/bin/codegen operation \
    fixtures/codegen/schema.graphql \
    fixtures/codegen/get_event.graphql GetEvent \
    <dir>/GeneratedEvent.lean GeneratedSchema \
    fixtures/codegen/scalar-mapping.json
```

Each operation document is validated against the schema with `GraphQL.Validation.validate`.
Directive placement, repeatability, argument legality, variable usage, fragment rules, and
selection validity are checked before generation. The model processes `@include`/`@skip`
conditions on selections, preserves declared or custom directives on the operation, its reached
fragment definitions, and its selections, and refuses `@defer`/`@stream` and unsupported
directive placements with one diagnostic.

### Refusals and determinism

Wrong arguments or an unknown subcommand print the usage text and exit nonzero. A semantic
failure prints one nonempty `error: ...` line to standard error, exits nonzero, and writes no
output file. Failures include an unreadable or unparsable schema or operation, an unknown or
ambiguous operation name, a validation failure, an invalid vocabulary or import module name, an
invalid scalar-mapping spec, recursive input objects, and unmapped custom scalars.

The rendered order is fixed: the module header, the shared helpers, the mapped custom scalars
sorted by GraphQL name, the enums sorted by GraphQL name, and the input objects in deterministic
dependency order with ties broken by GraphQL type name. Nothing depends on input or output
paths, clocks, or hash-map iteration, so the same schema, operations, mapping file, ordered
operation list, and vocabulary module name always render byte-identical modules.

## Scalar mappings

A scalar-mapping file is a JSON array of mapping objects. Each object has four required string
members and one optional string member:

| member | required | meaning |
| --- | --- | --- |
| `name` | yes | the custom GraphQL scalar type name |
| `leanType` | yes | the Lean type expression used for a value of that scalar |
| `decoder` | yes | a Lean expression of type `Json → Except DecodeError <leanType>` |
| `encoder` | yes | a Lean expression of type `<leanType> → Except String Json` |
| `import` | no | a dotted Lean module name imported by the vocabulary module that provides the mapped type or expressions |

Unknown members, non-string members, missing required members, a non-array mapping spec, and an
`import` value that is not a valid dotted Lean module name are refused with one diagnostic.

For each emitted mapped custom scalar the vocabulary module declares:

```lean
abbrev GqlScalar_<Name> := <leanType>
def GqlDecodeScalar_<Name> : Json → Except DecodeError GqlScalar_<Name> := <decoder>
def GqlEncodeScalar_<Name> : GqlScalar_<Name> → Except String Json := <encoder>
```

Only emitted scalar mappings contribute imports: when an emitted mapping carries `import`, the
vocabulary module imports that module after `import GraphQL.Response`, with mapping imports
sorted and deduplicated. Mappings that are not emitted — for example scalars unreachable from
the selected operations in a reachability-limited vocabulary, or mappings whose scalar is not
declared by the schema in schema-wide mode — contribute no import line. Operation modules
reference only `GqlScalar_<Name>`, `GqlDecodeScalar_<Name>`, and `GqlEncodeScalar_<Name>`, so
they need no direct import of the mapping module. Existing mappings without `import` have the
same behavior.

### Unmapped custom scalars

There is no implicit `String` fallback for an unmapped custom scalar. A custom scalar referenced
by a reachable vocabulary input-object field, or by a selected operation's output field or
variable, must have a mapping in the supplied spec; otherwise generation fails with the single
diagnostic:

```text
error: custom scalar type <Name> is not mapped; supply a mapping for it
```

Reachability limits the demand to the types the selected operations use. Schema-wide vocabulary
emission inspects every input object the schema declares, so schema-wide generation over a
large schema requires mappings for any custom scalar used by any schema input object; on the
tracked GitHub schema, which maps only `DateTime` and `URI`, schema-wide generation refuses on
the first unmapped input scalar, while the reachability-limited generation for the two tracked
GitHub operations succeeds because it touches only those two mapped scalars.

## Vocabulary module convention

The vocabulary module name supplied on the command line is both the Lean module name and the
generated namespace. The module declares `namespace <vocabulary-module>` and exposes its
declarations under that namespace; operation modules emit `import <vocabulary-module>` and
`open <vocabulary-module>`. Operation modules keep the namespace `Generated_<operation-name>`.
The vocabulary module imports `GraphQL.Response` plus the sorted unique modules named by the
emitted scalar mappings, and opens `Lean (Json JsonNumber)` and `GraphQL.Response`.

### Reachability-limited and schema-wide emission

- **Reachability-limited** (`vocabulary` with one or more `--operation`): emits only the enums,
  input objects, and mapped custom scalars reachable from the selected operations — enums on
  output shapes and variable or input-object input types, mapped custom scalars on output
  shapes, variables, and input-object fields, and the transitively referenced input-object
  definitions. Input objects are emitted in dependency order; recursive input objects are
  refused with `error: input object type <Name> is recursive; recursive input objects are not
  supported`.
- **Schema-wide** (`vocabulary` with no `--operation`): emits every enum and every input object
  the schema declares, in the same deterministic order, plus a mapped-scalar definition for
  every mapping entry whose scalar name is a custom scalar declared by the schema.

### Public vocabulary declarations

Every vocabulary module declares these shared public values and helpers exactly once:

- `inductive GqlPresence (α : Type)` with constructors `omitted` and `present (value : α)`,
  deriving `Repr, BEq`. It keeps an omitted value apart from a present value, including a
  present `none` or JSON null.
- `GqlDecodePresent (gqlName : String) (gqlDecode : Json → Except DecodeError α) (gqlJson : Json) : Except DecodeError (GqlPresence α)` — decodes an absent object member as `.omitted` and a present member through the regular field helper as `.present`.
- `GqlDecodeArray (gqlDecode : Json → Except DecodeError α) (gqlJson : Json) : Except DecodeError (Array α)` — decodes every element and prefixes an element failure with its index path segment.
- `GqlEncodeArray (gqlEncode : α → Except String Json) (gqlValues : Array α) : Except String Json` — encodes every element and propagates a refusal.
- `GqlDecodeFloat (gqlJson : Json) : Except DecodeError Float` and
  `GqlEncodeFloat (gqlValue : Float) : Except String Json` — decode and encode JSON numbers;
  encoding a non-finite `Float` fails rather than substituting a value.
- Per emitted mapped custom scalar: `GqlScalar_<Name>`, `GqlDecodeScalar_<Name>`, and
  `GqlEncodeScalar_<Name>` as shown above.
- Per emitted enum: `GqlEnum_<Name>`, `GqlDecodeEnum_<Name>`, and `GqlEncodeEnum_<Name>`.
- Per emitted input object: `GqlInput_<Name>` and `GqlEncodeInput_<Name>`.

The generated shared vocabulary is the single home for these declarations; operation modules
never redeclare any of them.

### Enums

An enum up to the Lean inductive constructor limit is emitted as an open-output inductive:

```lean
inductive GqlEnum_<Name> where
  | «DECLARED_VALUE»
  | other (raw : String)
deriving Repr, BEq
```

Declared GraphQL value names are escaped as Lean identifiers (`«VALUE»`), and a declared value
literally named `other` is emitted as `«other!»` so it does not collide with the fallback
constructor. `GqlDecodeEnum_<Name>` maps a declared value string to its constructor and any
other string to `.other raw`; `GqlEncodeEnum_<Name>` maps each declared constructor to its exact
GraphQL value string and refuses an undeclared raw value with:

```text
enum type <Name> has no declared value <raw>; only declared values can be encoded
```

The limit counts the emitted constructors, including `other`: an enum whose declared values plus
`other` exceed 244 constructors is emitted as a string-wrapper structure instead:

```lean
structure GqlEnum_<Name> where
  raw : String
deriving Repr, BEq
```

Its declared values are constants under `namespace GqlEnum_<Name>.Values`, one per declared
value:

```lean
namespace GqlEnum_<Name>.Values
def «DECLARED_VALUE» : GqlEnum_<Name> := { raw := "DECLARED_VALUE" }
end GqlEnum_<Name>.Values
```

The wrapper decoder accepts any JSON string as `{ raw := text }`, and the wrapper encoder
accepts only declared raw values and refuses any other with the same enum diagnostic. At or
below the limit the inductive form is kept.

### Input objects

Each reachable input object is emitted in deterministic dependency order (every referenced
input object precedes the definition naming it, ties broken by GraphQL type name) as:

```lean
structure GqlInput_<Name> where
  gql_<field> : <required-field-type>
  gql_<other> : GqlPresence <field-type>
deriving Repr, BEq
```

A required field has its declared Lean type. A non-required field has type
`GqlPresence <field-type>`, where `<field-type>` is the field's declared Lean type (parenthesized
when compound, such as `Option T` or `Array T`). A defaulted non-null field has type
`GqlPresence T`: `.omitted` means the member is absent and `.present value` is a present
non-null value. A nullable field has type
`GqlPresence (Option T)`: `.omitted` means the member is absent, `.present none` is a present
JSON null, and `.present (some value)` is a present value. `GqlEncodeInput_<Name>
(gqlInput : GqlInput_<Name>) : Except String Json` writes every required field, writes a
non-required field only when present, omits an omitted field so the server default applies, and
uses the shared encoders for nested input objects, lists, enums, floats, and mapped scalars.
Field labels are the `gql_` prefix in front of the unchanged GraphQL field name.

## Operation module declarations

An operation module starts with `import GraphQL.Response`, `import GraphQL.Protocol.Operation`,
`import GraphQL.Protocol.Http`, and `import <vocabulary-module>`, declares
`namespace Generated_<operation-name>`, and opens `Lean (Json)`, `GraphQL.Response`,
`GraphQL.Protocol.Operation`, and `<vocabulary-module>`. It contains only operation-specific
declarations; shared helpers, enums, inputs, and mapped scalars are referenced from the
vocabulary namespace.

Response shapes:

- `GqlObject_<id>` structures with `gql_<response-key>` fields and private `GqlDecodeObject_<id>`
  decoders in dependency order. A response key is the alias when present, otherwise the field
  name. A nullable field has type `Option T`; a conditional field has type
  `GqlPresence <field-type>`, so a conditional nullable field has type `GqlPresence (Option T)`
  with `.omitted` for an absent member and `.present none` for a present JSON null, while a
  conditional non-null field has type `GqlPresence T`.
- `GqlAbstract_<id>` inductive sums for abstract selections, discriminated by `__typename`,
  with one constructor `«<ConcreteType>» (gqlCommon : GqlObject_<commonId>) (gqlSpecific : GqlObject_<specificId>)`
  per selected concrete type plus `other (gqlCommon : GqlObject_<commonId>)`, and a private
  `GqlDecodeAbstract_<id>` decoder.
- Response fields whose types are shared enums or mapped custom scalars use the shared
  vocabulary types and decoders by name. Input objects are input-side shapes with shared
  encoders; they appear in variables and nested input-object fields, not in response
  structures.

Variables and request helpers:

- `GqlVariables_<operation-name>` — the variables structure; required variables have their plain
  declared type, while defaulted or optional variables have type `GqlPresence <variable-type>`:
  a defaulted non-null variable has type `GqlPresence T`, and a nullable variable has type
  `GqlPresence (Option T)` where `.present none` is a present JSON null.
- `GqlEncodeVariables_<operation-name> (gqlVariables : GqlVariables_<operation-name>) : Except String Json`
  — encodes required variables always, omits omitted optional variables, writes present nulls as
  JSON null (only for nullable variables), and propagates shared encoder refusals. A zero-variable
  operation still has the structure, encoder with parameter named `_gqlVariables`, and an
  encoder result of `{}`.
- `GqlDecode_<operation-name> (gqlJson : Json) : Except DecodeError (Response GqlObject_<root>)`
  — decodes the response envelope through `GraphQL.Response.decodeResponse`.
- `gqlDocument : String` — the operation document reconstructed from the model, with preserved
  directives and the fragment definitions the operation reaches.
- `GqlBuildVariables_<operation-name>` — the positional variables builder. All required
  variables come first, in declaration order, as plain undefaulted `gql_<name>` parameters; all
  defaulted or optional variables follow, in declaration order, as `GqlPresence <variable-type>`
  parameters defaulted to `.omitted` (using the same `GqlPresence T` /
  `GqlPresence (Option T)` types as the variables structure). A zero-variable operation emits a
  no-argument builder `:= {}`.
- `GqlOperation_<operation-name> : Except GraphQL.Protocol.Operation.OperationError (GraphQL.Protocol.Operation.Operation GqlVariables_<operation-name>)`
  — the `Operation` binding over `gqlDocument` and `GqlEncodeVariables_<operation-name>`, with
  the declared operation name (`some "Name"`) for a named operation and `none` for an anonymous
  one.
- `GqlRequest_<operation-name>` — the request helper with the same required-first parameter
  order as the builder. It returns
  `Except GraphQL.Protocol.Operation.OperationError GraphQL.Protocol.Http.Request`, builds the
  variables through `GqlBuildVariables_<operation-name>`, runs the binding, and composes the
  request with `GraphQL.Protocol.Operation.request`.

### Import and access shape for downstream macros

A downstream consumer or elaboration-time macro imports the vocabulary module and the operation
module and either opens both namespaces or qualifies generated names:

```lean
import GeneratedSchema
import GeneratedEvent

open GeneratedSchema
open Generated_GetEvent
```

Here `GeneratedEvent.lean` is the module `GeneratedEvent`, while its declarations live in
`namespace Generated_GetEvent`. Generated declarations live in two namespaces: the vocabulary
module's own namespace (the module name supplied on the command line, for example
`GeneratedSchema.GqlEnum_EventStatus`, `GeneratedSchema.GqlInput_EventWindow`,
`GeneratedSchema.GqlPresence`, and `GeneratedSchema.GqlScalar_DateTime`) and the operation
module's namespace `Generated_<op>` (for
example `Generated_GetEvent.GqlVariables_GetEvent`, `Generated_GetEvent.GqlBuildVariables_GetEvent`,
`Generated_GetEvent.GqlOperation_GetEvent`, `Generated_GetEvent.GqlRequest_GetEvent`,
`Generated_GetEvent.GqlDecode_GetEvent`, and `Generated_GetEvent.gqlDocument`). Importing an
operation module also imports its vocabulary module, but module-local `open` declarations are not
re-exported: a consumer that uses unqualified shared names opens the vocabulary namespace
itself. No name depends on the operation document's file path or output path.

## Checks and fixture regeneration

The codegen checks are standalone Lean programs under `tests/codegen/`. Build the root library
and the codegen package first. Then compile the five tracked vocabulary modules into one
directory (`<dir>`), compile the fourteen tracked operation modules against those vocabulary
oleans, and run each paired check and each standalone check other than
`CheckSharedVocabulary.lean` with the olean directory, the root build, and the `http` dependency
build on `LEAN_PATH` (`GraphQL.Protocol.Operation` and `GraphQL.Protocol.Http` reference the
`http` dependency package). `CheckSharedVocabulary.lean` needs no pre-compiled tracked module
and runs with only the root build and the `http` dependency build on `LEAN_PATH`.

```sh
nix develop "path:$PWD" -c lake build
nix develop "path:$PWD" -c lake -d codegen build
mkdir -p <dir>

# Vocabulary modules first, with the root build on LEAN_PATH.
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedSchema.olean fixtures/codegen/GeneratedSchema.lean
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedGitHubSchema.olean fixtures/codegen/GeneratedGitHubSchema.lean
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedDirectivesSchema.olean fixtures/codegen/GeneratedDirectivesSchema.lean
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedSubscriptionSchema.olean fixtures/codegen/GeneratedSubscriptionSchema.lean
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedAbstractSchema.olean fixtures/codegen/GeneratedAbstractSchema.lean

# Operation modules, with the vocabulary olean directory on LEAN_PATH.
LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean -o <dir>/GeneratedEvent.olean fixtures/codegen/GeneratedEvent.lean

# Run a paired check, the shared-vocabulary check, or a standalone check.
LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean --run tests/codegen/CheckEvent.lean
LEAN_PATH="$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean --run tests/codegen/CheckSharedVocabulary.lean
LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean" \
  nix develop "path:$PWD" -c lean --run tests/codegen/CheckOperationSelection.lean
```

Compile the other thirteen tracked operation modules (`Generated.lean`,
`GeneratedTournament.lean`, `GeneratedListOps.lean`, `GeneratedFilteredEvents.lean`,
`GeneratedAddEvent.lean`, `GeneratedUserCard.lean`, `GeneratedAnonymousEvent.lean`,
`GeneratedSelectedOperation.lean`, `GeneratedRepositoryIssues.lean`,
`GeneratedCreateIssue.lean`, `GeneratedDirectives.lean`, `GeneratedEventAdded.lean`, and
`GeneratedAbstractTypes.lean`) the same way. The paired checks are `Check.lean`,
`CheckEvent.lean`, `CheckTournament.lean`, `CheckListOps.lean`, `CheckFilteredEvents.lean`,
`CheckAddEvent.lean`, `CheckUserCard.lean`, `CheckAnonymousEvent.lean`,
`CheckSelectedOperation.lean`, `CheckRepositoryIssues.lean`, `CheckCreateIssue.lean`,
`CheckDirectives.lean`, `CheckEventAdded.lean`, and `CheckAbstractTypes.lean`; the standalone
checks are `CheckOperationSelection.lean`, `CheckSubscriptionOperation.lean`,
`CheckRefusalObservation.lean`, `CheckDirectiveConditions.lean`,
`CheckDirectivePreservation.lean`, `CheckDirectiveRefusal.lean`,
`CheckDirectiveAbstract.lean`, and `CheckSharedVocabulary.lean`. `Check.lean` also
compile-verifies every tracked generated module; `CheckSharedVocabulary.lean` regenerates and
compares all nineteen tracked fixture modules using the CLI recipes recorded in the check, so it
is the authoritative regeneration recipe.

Regenerating tracked fixtures uses only the CLI, writing each module with the vocabulary module
it imports; the GitHub fixture recipe and measured cost are recorded in
`fixtures/codegen/github-schema.md`.
