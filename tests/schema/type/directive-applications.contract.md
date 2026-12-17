# Type-system directive applications

Boundary: one invocation of the schema well-formedness entry — `Schema.directiveApplicationErrors`,
`Schema.directiveArgumentErrors`, and `Schema.errors`, asserted together by the check's
`expectDirectiveErrors`/`expectDirectiveArgumentErrors` helpers, or `Schema.errors`, or
`Schema.wellFormed` — over an inline programmatically constructed `Schema`. The actor is a
downstream Lean module client that imports `GraphQL.Schema.Type` and `GraphQL.Schema.WellFormed`.
A resolved application's arguments are checked against its effective definition: an unknown
argument name, a repeated argument name, an omitted required argument (a non-null type without a
default), and an incompatible constant literal are each reported. A variable inside an applied
directive's argument is not a schema default and is not type-checked here.

A directive application attached to a type-system site is resolved against its effective directive
definition: the schema's own declaration when it declares one under that name, and otherwise the
specification's built-in definition for `skip`, `include`, `deprecated`, `specifiedBy`, or `oneOf`.
An application whose effective definition omits the site's location is reported as misplaced, and a
non-repeatable directive applied more than once at one site is reported as repeated. A declared
definition governs entirely over the built-in table. Applications whose name has neither a declared
nor a built-in definition are not reported. Directive-application errors follow default errors and
precede input-cycle errors in the combined error list, and every site that carries attached
directives is visited in declaration order.

## Focused commands

- `nix develop "path:$PWD" -c lake build`
- `nix develop "path:$PWD" -c lake env lean --run tests/schema/type/Check.lean`

### G1C1

Boundary action: `Schema.errors` is invoked once for a schema that applies the built-in directives at
their specification locations: `@specifiedBy(url: "https://example.test")` on scalar `DateTime`;
`@deprecated` — bare, since its `reason` argument has a default — on the fields and arguments of
object `Query` and interface `Node`, on enum value `MEMBER` of `Role`, on input field `legacy` of
`Filter`, and on the argument and definition itself of directive definition `auth`; and `@oneOf` on
input object `Filter`.

Then: the schema errors are empty (zero errors).

### G1C2

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose object `Holder` applies `@specifiedBy(url: "https://example.test")` on its field `id` of type `String`.

Then: both report exactly `[.directiveApplication "specifiedBy" .fieldDefinition .misplaced]`.

### G1C3

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose scalar `DateTime` applies `@oneOf`.

Then: both report exactly `[.directiveApplication "oneOf" .scalar .misplaced]`.

### G1C4

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose object `Holder` applies `@skip(if: true)` on its field `id` of type `String`.

Then: both report exactly `[.directiveApplication "skip" .fieldDefinition .misplaced]`.

### G1C5

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose input object `Filter` applies `@deprecated`.

Then: both report exactly `[.directiveApplication "deprecated" .inputObject .misplaced]`.

### G1C6

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema that applies `@specifiedBy(url: "https://example.test")` on the schema definition itself.

Then: both report exactly `[.directiveApplication "specifiedBy" .schema .misplaced]`.

### G1C7

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema that declares `@deprecated` with locations `[.fieldDefinition]` only and applies it both to
field `current` of object `Query` and to argument `old` of field `legacy` of object `Query`.

Then: both report exactly `[.directiveApplication "deprecated" .argumentDefinition .misplaced]` —
the declared definition's narrower locations accept the field application and refuse the argument
application.

### G1C8

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema that declares `@oneOf` with locations `[.scalar]` and applies `@oneOf` to scalar `DateTime`.

Then: both report zero errors, because the declared definition replaces the built-in definition's
locations entirely.

### G1C9

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose object `Holder` applies `@deprecated` twice on its field `id` of type `String`.

Then: both report exactly `[.directiveApplication "deprecated" .fieldDefinition .repeated]`.

### G1C10

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose scalar `DateTime` applies `@specifiedBy` twice; the two `@specifiedBy` applications
each supply `url: "https://example.test"`.

Then: both report exactly `[.directiveApplication "specifiedBy" .scalar .repeated]`.

### G1C11

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema that declares non-repeatable `@mark` with locations `[.object]` and applies `@mark` twice to
object `Holder`.

Then: both report exactly `[.directiveApplication "mark" .object .repeated]`.

### G1C12

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema that declares repeatable `@tag` with locations `[.fieldDefinition]` and applies `@tag` twice
to field `id` of object `Holder`.

Then: both report zero errors.

### G1C13

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose object `Holder` applies `@skip(if: true)` twice on its field `id` of type `String`.

Then: both report exactly the three errors
`[.directiveApplication "skip" .fieldDefinition .misplaced, .directiveApplication "skip" .fieldDefinition .misplaced, .directiveApplication "skip" .fieldDefinition .repeated]`
in that order — each application is misplaced, and the second is also repeated.

### G1C14

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose object `Holder` applies the undeclared, non-built-in `@cost` once on the object and
twice on its field `id` of type `String`.

Then: both report zero errors, because `@cost` has no effective definition and is not refused.

### G1C15

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema that applies `@specifiedBy` at all fourteen type-system sites: the schema definition; object
`Query`, its field `f`, and that field's argument `a`; interface `Node`, its field `g`, and that
field's argument `b`; union `Result`; enum `Role` and its value `ADMIN`; input object `Filter` and
its input field `x`; directive definition `mark` and its argument `y`. The application `app` is
`@specifiedBy(url: "https://example.test")` at every site.

Then: both report exactly fourteen misplaced errors in declaration order, each of the form
`.directiveApplication "specifiedBy" <location> .misplaced`, with locations in this order:
`.schema`, `.object`, `.fieldDefinition`, `.argumentDefinition`, `.interface`,
`.fieldDefinition`, `.argumentDefinition`, `.union`, `.enum`, `.enumValue`, `.inputObject`,
`.inputFieldDefinition`, `.directiveDefinition`, `.argumentDefinition`.

### G1C16

Boundary action: `Schema.errors` is invoked once for a schema whose object `Query` has field `lookup`
with argument `token` defaulting to the variable `token` and with the field application
`@skip(if: true)`, and whose input objects `First` and `Second` reference each other through required singular fields
(`First.second: Second!` and `Second.first: First!`).

Then: the schema errors are exactly
`[.nonConstantDefault "token", .directiveApplication "skip" .fieldDefinition .misplaced, .requiredInputCycle ["First", "Second", "First"]]`
in that order — the directive-application error follows the default error and precedes the input-cycle
error.

### G1C17

Boundary action: `Schema.wellFormed` is invoked once for a schema whose object `Query` has field
`flag` of type `Int` with `@deprecated(reason: $enabled)` applied on the field.

Then: `Schema.wellFormed` is true; a variable inside an applied directive's argument is not a schema
default, and `@deprecated` is valid at the field-definition location.

### G1D1

Boundary action: `Schema.directiveApplicationErrors`, `Schema.directiveArgumentErrors`, and
`Schema.errors` are invoked once for a schema whose scalar `DateTime` applies `@specifiedBy` with
no arguments.

Then: the directive-application errors are empty, and the directive-argument errors and schema
errors are exactly `[.directiveArgument "specifiedBy" "url" .missingRequired]`.

### G1D2

Boundary action: `Schema.directiveApplicationErrors`, `Schema.directiveArgumentErrors`, and
`Schema.errors` are invoked once for a schema whose object `Holder` applies
`@deprecated(reason: "a", reason: "b")` on its field `id` of type `String`.

Then: the directive-application errors are empty, and the directive-argument errors and schema
errors are exactly `[.directiveArgument "deprecated" "reason" .duplicate]`.

### G1D3

Boundary action: `Schema.directiveApplicationErrors`, `Schema.directiveArgumentErrors`, and
`Schema.errors` are invoked once for a schema whose input object `Filter` applies
`@oneOf(extra: true)`.

Then: the directive-application errors are empty, and the directive-argument errors and schema
errors are exactly `[.directiveArgument "oneOf" "extra" .unknown]`.

### G1D4

Boundary action: `Schema.directiveApplicationErrors`, `Schema.directiveArgumentErrors`, and
`Schema.errors` are invoked once for a schema whose object `Holder` applies
`@deprecated(reason: "use current", since: "1.0")` on its field `id` of type `String`.

Then: the directive-application errors are empty, and the directive-argument errors and schema
errors are exactly `[.directiveArgument "deprecated" "since" .unknown]`.

### G1D5

Boundary action: `Schema.directiveApplicationErrors`, `Schema.directiveArgumentErrors`, and
`Schema.errors` are invoked once for a schema whose scalar `DateTime` applies
`@specifiedBy(url: 3)`.

Then: the directive-application errors are empty, and the directive-argument errors and schema
errors are exactly `[.directiveArgument "specifiedBy" "url" .incompatibleType]`.

### G1D6

Boundary action: `Schema.directiveApplicationErrors`, `Schema.directiveArgumentErrors`, and
`Schema.errors` are invoked once for a schema declaring
`@limit(count: Int!, label: String, unit: String! = "items")` with locations `[.fieldDefinition]`
and applying `@limit(label: 3, extra: true)` to field `items` of object `Query`.

Then: the directive-application errors are empty, and the directive-argument errors and schema
errors are exactly
`[.directiveArgument "limit" "count" .missingRequired, .directiveArgument "limit" "label" .incompatibleType, .directiveArgument "limit" "extra" .unknown]`
in that order.

### G1D7

Boundary action: `Schema.directiveApplicationErrors`, `Schema.directiveArgumentErrors`, and
`Schema.errors` are invoked once for a schema declaring `@tag(label: String, count: Int! = 1)` with
locations `[.fieldDefinition]` and applying `@tag(label: "x", count: 2)` to field `id` of object
`Holder`.

Then: all three report zero errors.

### G1D8

Boundary action: `Schema.directiveApplicationErrors`, `Schema.directiveArgumentErrors`, and
`Schema.errors` are invoked once for a schema declaring `@specifiedBy(url: Int!)` with locations
`[.scalar]` and applying `@specifiedBy(url: 3)` to scalar `DateTime`.

Then: all three report zero errors — the declared argument list replaces the built-in definition's
argument list entirely.

### G1D9

Boundary action: `Schema.errors` is invoked once for the G1C16 schema shape with a bare `@skip`
application on field `lookup` of object `Query` instead of `@skip(if: true)`.

Then: the schema errors are exactly
`[.nonConstantDefault "token", .directiveApplication "skip" .fieldDefinition .misplaced, .directiveArgument "skip" "if" .missingRequired, .requiredInputCycle ["First", "Second", "First"]]`
in that order.

### G1D10

Boundary action: `Schema.errors` is invoked once for a schema whose object `Holder` applies
`@inject(cfg: { opts: "x" })` on its field `id` of type `String`, where `@inject(cfg: Cfg)` is
declared with locations `[.fieldDefinition]` and input object `Cfg` has field `opts` of type
`[String!]!`.

Then: the schema errors are empty (zero errors).
