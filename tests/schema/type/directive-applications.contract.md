# Type-system directive applications

Boundary: one invocation of the schema well-formedness entry — `Schema.directiveApplicationErrors`
and `Schema.errors`, asserted together by the check's `expectDirectiveErrors` helper, or
`Schema.errors` alone, or `Schema.wellFormed` — over an inline programmatically constructed
`Schema`. The actor is a downstream Lean module client that imports `GraphQL.Schema.Type` and
`GraphQL.Schema.WellFormed`.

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
their specification locations: `@specifiedBy` on scalar `DateTime`; `@deprecated` on the fields and
arguments of object `Query` and interface `Node`, on enum value `MEMBER` of `Role`, on input field
`legacy` of `Filter`, and on the argument and definition itself of directive definition `auth`; and
`@oneOf` on input object `Filter`.

Then: the schema errors are empty (zero errors).

### G1C2

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose object `Holder` applies `@specifiedBy` on its field `id` of type `String`.

Then: both report exactly `[.directiveApplication "specifiedBy" .fieldDefinition .misplaced]`.

### G1C3

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose scalar `DateTime` applies `@oneOf`.

Then: both report exactly `[.directiveApplication "oneOf" .scalar .misplaced]`.

### G1C4

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose object `Holder` applies `@skip` on its field `id` of type `String`.

Then: both report exactly `[.directiveApplication "skip" .fieldDefinition .misplaced]`.

### G1C5

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema whose input object `Filter` applies `@deprecated`.

Then: both report exactly `[.directiveApplication "deprecated" .inputObject .misplaced]`.

### G1C6

Boundary action: `Schema.directiveApplicationErrors` and `Schema.errors` are invoked once for a
schema that applies `@specifiedBy` on the schema definition itself.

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
schema whose scalar `DateTime` applies `@specifiedBy` twice.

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
schema whose object `Holder` applies `@skip` twice on its field `id` of type `String`.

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
its input field `x`; directive definition `mark` and its argument `y`.

Then: both report exactly fourteen misplaced errors in declaration order, each of the form
`.directiveApplication "specifiedBy" <location> .misplaced`, with locations in this order:
`.schema`, `.object`, `.fieldDefinition`, `.argumentDefinition`, `.interface`,
`.fieldDefinition`, `.argumentDefinition`, `.union`, `.enum`, `.enumValue`, `.inputObject`,
`.inputFieldDefinition`, `.directiveDefinition`, `.argumentDefinition`.

### G1C16

Boundary action: `Schema.errors` is invoked once for a schema whose object `Query` has field `lookup`
with argument `token` defaulting to the variable `token` and with `@skip` applied on the field, and
whose input objects `First` and `Second` reference each other through required singular fields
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
