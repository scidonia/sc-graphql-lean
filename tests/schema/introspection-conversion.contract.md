# Schema introspection conversion

Boundary: one invocation of the conversion entry — `GraphQL.Schema.Introspection.fromIntrospection`
(`Json → Except IntrospectionError Schema`) in `GraphQL/Schema/Introspection.lean`, exercised by
`tests/schema/introspection/Check.lean`. The actor is a downstream Lean consumer decoding a GraphQL
introspection result: it parses response text with `Json.parse` and passes the resulting value to
the public entry point. The conversion accepts `{"data": {"__schema": …}}` and `{"__schema": …}`
documents and produces the `Schema` model with types of all six kinds, fields and arguments,
implemented interfaces, union members, enum values, input fields, directive definitions with their
locations and repeatability, descriptions, deprecation, `specifiedByURL` and `isOneOf` attachments,
root operation types, and default values. A malformed or unsupported document is refused with a
typed `IntrospectionError` whose constructor names the refusal class and whose location and detail
fields name the JSON location it failed at; the rendered `message` names that location too.

## Focused commands

- `nix develop "path:$PWD" -c lake build`
- `nix develop "path:$PWD" -c lake env lean --run tests/schema/introspection/Check.lean`

### IC1

Boundary action: the consumer parses the broad inline introspection document with `Json.parse` and
invokes `GraphQL.Schema.Introspection.fromIntrospection` once. The document carries all six type
kinds — scalars `ID`, `String`, `Int`, `Boolean`, and `DateTime` with `specifiedByURL`; interface
`Node`; object `Entry` implementing `Node`; union `SearchResult` with member `Entry`; enum `Mode`
with a deprecated value carrying a reason and one without a reason; input object `Filter` with
defaulted fields including an object literal; and input object `Choice` with `isOneOf` — together
with fields and arguments, descriptions, root operation types `Query`, `Mutation`, and
`Subscription`, nested list and non-null type references, and directive definitions `tag` (all 20
locations, repeatable, one defaulted argument) and `local`. The consumer also parses two minimal
documents with `Json.parse` and invokes `fromIntrospection` once on each: the
`{"data": {"__schema": …}}` envelope and the `{"__schema": …}` wrapper around the same schema
object.

Then: the broad document converts to a `Schema` equal to the hand-written expected model
(`expectBEq` whole-value equality over the converted `Schema`), and the envelope and the wrapper
each convert to the same expected minimal `Schema` — both document shapes produce the identical
schema value.

### IC2

Boundary action: the consumer parses each inline malformed or unsupported introspection document
with `Json.parse` and invokes `GraphQL.Schema.Introspection.fromIntrospection` once: a document
whose `data` object lacks `__schema` (`{"data": {}}`); the empty object `{}`; a bare schema object
with no `__schema` wrapper but a top-level `types` list; the array document `[]`; a document
declaring a type of kind `"WEIRD"`; a document whose object `Query` has field `widget` whose type
reference names the undeclared type `Widget`; and a document whose input object `Filter` has field
`term` with `defaultValue` `"["`.

Then: each invocation returns `Except.error` matching the exact refusal constructor, JSON location,
and detail — `missingSchema "data"` for the envelope document without `__schema`;
`missingSchema "document"` for both the empty object and the bare schema object; `notObject
"document"` for the array document; `badTypeKind "__schema.types[0].kind" "WEIRD"` for the unknown
type kind; `unresolvedReference "__schema.types[0].fields[0].type" "Widget"` for the undeclared
reference; and `malformedValue "__schema.types[0].inputFields[0].defaultValue" "["` for the
unparseable default value. The rendered `message` for the empty-object `missingSchema` refusal is
`"document: __schema is missing"`, and for the `notObject` refusal is
`"document: expected a JSON object"`.

### IC3

Boundary action: the consumer holds the tracked fixture files at the repository root —
`fixtures/schema/introspection/service-neutral.json` and
`fixtures/schema/introspection/service-neutral.graphql` — converts the introspection result with
`GraphQL.Schema.Introspection.fromIntrospection` and parses its SDL twin with
`GraphQL.Schema.SDL.parse`, exercised by `tests/schema/introspection/Check.lean` case
`checkServiceNeutralFixtures` ("The tracked service-neutral introspection fixture agrees with its
SDL twin").

Then: the converted introspection fixture equals the SDL-parsed twin as whole `Schema` values
(`expectBEq` over the entire model), covering roots, built-in scalar declarations, a
`specifiedBy`-attached scalar, two interfaces (one implementing the other), defaulted input
objects including an object-literal default and an `@oneOf` input object, an enum whose deprecated
values carry explicit reasons on both sides, objects with a deprecated field and `[Entry!]!`-nested
references, a two-member union, and the four explicitly written built-in directive definitions.
Both operands bind to their tracked file contents — the left side is the conversion of the JSON
fixture's bytes, the right side is the parse of the SDL twin's bytes — asserted as
parsed-structure equality, not token presence.

### IC4

Boundary action: the consumer holds the tracked fixture files at the repository root —
`fixtures/schema/introspection/service-neutral.json` and
`fixtures/schema/introspection/service-neutral.graphql` — converts the introspection result with
`GraphQL.Schema.Introspection.fromIntrospection` and parses its SDL twin with
`GraphQL.Schema.SDL.parse`, parses executable operations with
`GraphQL.Language.parseLocated`, and validates each operation under both schemas with
`GraphQL.Validation.validate`, exercised by `tests/schema/introspection/Check.lean` case
`checkValidationAgreement` ("Validation agrees under the converted and SDL-parsed schemas"). The
valid fixture operation exercises the fixture surface (a variable for the `@oneOf` input
`ChoiceInput` hitting `lookup`, an object-literal variable default for `FilterInput` feeding
`entries`, and nested `[Entry!]!` selections); the invalid operation selects the undeclared Query
field `missingField`.

Then: for the valid fixture operation, both validations return `.ok ()`; for the invalid
operation, both return `.error` with exactly equal `ValidationError` payloads (`expectEq` — the
error type derives `DecidableEq`). Both validations bind to the same located document and to their
respective schema operands (conversion of the tracked JSON fixture, `SDL.parse` of the tracked SDL
twin), and the assertion compares the full validation results, not their bare error-ness, on the
refusal case.
