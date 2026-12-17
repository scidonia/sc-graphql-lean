# Built-in directive placement

Boundary: one invocation of the public validation entry — `GraphQL.Validation.validateFields schema located`
for the field-layer cases, and the public `GraphQL.Validation.validate` composite for the end-to-end case — over an
inline schema and inline source text. The user is a downstream Lean module client that imports
`GraphQL.Validation.Fields` or `GraphQL.Validation`, parses executable GraphQL source with the public
`GraphQL.Language.parseLocated`, and invokes the validation entry once per case.

The specification's built-in executable directives `@skip` and `@include` are valid when the schema declares
no directive definitions: their specified locations are the field, fragment spread, and inline fragment
locations. A schema that does declare a built-in name retains its own declaration, and an undeclared
non-built-in directive is still refused.

## Focused commands

- `nix develop "path:$PWD" -c lake env lean --run tests/validation/fields/Check.lean`
- `nix develop "path:$PWD" -c lake env lean --run tests/validation/composition/Check.lean`

### G1A1

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []`
(a schema whose `Query` exposes `known: String` and which declares no directive definitions) with the
source `query { known @skip(if: true) }`.

Then: the returned `Array FieldError` is empty (zero errors).

### G1A2

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []` with the
source `query { known @include(if: false) }`.

Then: the returned `Array FieldError` is empty (zero errors).

### G1A3

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []` for each of
the four applications:

- `query { ...F @skip(if: true) } fragment F on Query { known }`
- `query { ...F @include(if: true) } fragment F on Query { known }`
- `query { ... on Query @skip(if: true) { known } }`
- `query { ... on Query @include(if: true) { known } }`

Then: each invocation returns an empty `Array FieldError` (zero errors for each source).

### G1A4

Boundary action: `GraphQL.Validation.validateFields` is invoked against `declaredSkipSchema` — a schema that
declares `@skip` with arguments `if: Boolean!` and locations `[.field]` only — for the source
`query { known @skip(if: true) }` and for the source
`query { ...F @skip(if: true) } fragment F on Query { known }`.

Then: the field application yields zero errors, and the fragment-spread application yields exactly
`[(.directiveLocation, .directive "skip" .fragmentSpread)]`. The schema's own declaration of `@skip`
governs its locations rather than the specification's built-in definition.

### G1A5

Boundary action: `GraphQL.Validation.validateFields` is invoked against `directiveSchema []` for the source
`query { known @scheduled(at: "noon") }` and for the pre-existing source `query { known @unknown }`.

Then: the `@scheduled` application yields exactly
`[(.directiveLocation, .directive "scheduled" .field)]`, and the `@unknown` application continues to yield
exactly `[(.directiveLocation, .directive "unknown" .field)]`. A directive that is neither declared by the
schema nor a specification built-in remains unknown.

### G1A6

Boundary action: `GraphQL.Validation.validate` is invoked once against `compositionSchema` — a schema
declaring no directive definitions — with the source:

```graphql
query {
  lookup(a: 1) @skip(if: false) @include(if: true)
  holder @skip(if: false) {
    ok
    ...F @skip(if: false) @include(if: true)
    ... on Holder @include(if: true) { ok }
  }
}
fragment F on Holder { ok }
```

Then: validation returns `.ok ()`; the operation applies `@skip` and `@include` on fields, a fragment spread,
and an inline fragment and all three layers (fields, variables, fragments) accept the document.

### G1B1

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []` with the
source `query { known @skip(if: true) @skip(if: false) }`.

Then: the returned `Array FieldError` is exactly
`[(.duplicateDirective, .directive "skip" .field)]` — zero errors are accepted nowhere, and exactly one
typed rejection is observed.

Position: with `directivePositionSchema` and the source
`query { item @skip(if: true) @skip(if: false) }`, the complete error is
`{ rule := .duplicateDirective, subject := .directive "skip" .field, position := { line := 1, column := 30 } }`
— the repeated directive is reported at the second application's `@`.

### G1B2

Boundary action: `GraphQL.Validation.validateFields` is invoked once against
`directiveSchema [{ name := "mark", locations := [.field] }]` — a schema declaring a non-repeatable `@mark`
on fields — with the source `query { known @mark @mark }`.

Then: the returned `Array FieldError` is exactly
`[(.duplicateDirective, .directive "mark" .field)]`.

### G1B3

Boundary action: `GraphQL.Validation.validateFields` is invoked once against
`directiveSchema [{ name := "tag", repeatable := true, locations := [.field] }]` — a schema declaring a
repeatable `@tag` on fields — with the source `query { known @tag @tag }`.

Then: the returned `Array FieldError` is empty (zero errors).

### G1B4

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []` with the
source `query { known @skip(if: true) ...F @skip(if: true) } fragment F on Query { known }`.

Then: the returned `Array FieldError` is empty (zero errors); the two applications are at distinct
locations, so the non-repeatable `@skip` is accepted.

### G1B5

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []` with the
source `query { known @skip(if: true, bogus: 1) }`.

Then: the returned `Array FieldError` is exactly
`[(.directiveArgumentExists, .directiveArgument "skip" "bogus")]`.

Position: with `directivePositionSchema` and the source
`query { item @skip(if: true, bogus: 1) }`, the complete error is
`{ rule := .directiveArgumentExists, subject := .directiveArgument "skip" "bogus", position := { line := 1, column := 30 } }`
— the unknown argument is reported at the argument name.

### G1B6

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []` with the
source `query { known @include(if: true, if: false) }`.

Then: the returned `Array FieldError` is exactly
`[(.duplicateDirectiveArgument, .directiveArgument "include" "if")]`.

### G1B7

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []` with the
source `query { known @skip }`.

Then: the returned `Array FieldError` is exactly
`[(.requiredDirectiveArgument, .directiveArgument "skip" "if")]`.

Position: with `directivePositionSchema` and the source `query { item @skip }`, the complete error is
`{ rule := .requiredDirectiveArgument, subject := .directiveArgument "skip" "if", position := { line := 1, column := 14 } }`
— the omitted required argument is reported at the directive's `@`.

### G1B8

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `directiveSchema []` with the
source `query { known @skip(if: "yes") }`.

Then: the returned `Array FieldError` is exactly
`[(.directiveArgumentType, .directiveArgument "skip" "if")]`.

### G1B9

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `limitSchema` — a schema
declaring `@limit(min: Int!, label: String = "none")` on fields — with the source
`query { known @limit(min: 1, max: 2) }`.

Then: the returned `Array FieldError` is exactly
`[(.directiveArgumentExists, .directiveArgument "limit" "max")]`.

### G1B10

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `limitSchema` with the source
`query { known @limit(min: 1, min: 2) }`.

Then: the returned `Array FieldError` is exactly
`[(.duplicateDirectiveArgument, .directiveArgument "limit" "min")]`.

### G1B11

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `limitSchema` with the source
`query { known @limit(label: "x") }`.

Then: the returned `Array FieldError` is exactly
`[(.requiredDirectiveArgument, .directiveArgument "limit" "min")]`.

### G1B12

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `limitSchema` with the source
`query { known @limit(min: "x") }`.

Then: the returned `Array FieldError` is exactly
`[(.directiveArgumentType, .directiveArgument "limit" "min")]`.

### G1B13

Boundary action: `GraphQL.Validation.validateFields` is invoked once against `limitSchema` for the source
`query { known @limit(min: 1) }`, once against `directiveSchema []` for the source
`query Q($v: Boolean!) { known @skip(if: $v) }`, and once against `limitSchema` for the source
`query Q($n: Int!) { known @limit(min: $n) }`.

Then: each invocation returns an empty `Array FieldError` (zero errors): the defaulted declared argument
`label` may be omitted, and a variable reference in a built-in or declared directive argument is left to
variable validation.

### G1B14

Boundary action: `GraphQL.Validation.validateVariables` is invoked through the existing variables-check
cases — with `variableSchema`, which declares `@flag(if: Boolean!)` and `@priced(price: Money!)` — for:

- `query Q($flag: Boolean) { search @skip(if: $flag) }`, which yields exactly
  `[{ rule := .disallowedPosition, name := "flag", position := { line := 1, column := 44 } }]`;
- `query Q($flag: Boolean) { search @flag(if: $flag) }`, which yields exactly
  `[{ rule := .disallowedPosition, name := "flag", position := { line := 1, column := 44 } }]`;
- the compatible-positions source containing `$flag: Boolean!` at `@skip(if: $flag)` and
  `@flag(if: $flag)`, which yields zero errors.

Then: the variables check accepts and rejects variable types inside built-in and schema-declared directive
arguments exactly as before; the shared effective-directive-definition table leaves its outcomes unchanged.

### G1B15

Boundary action: `GraphQL.Validation.validateFields` is invoked once against a schema declaring
`@inject(cfg: NestedInput)` with locations `[.field]` — where input object `NestedInput` has field
`opts` of type `[String!]!` — with the source `query { known @inject(cfg: { opts: "x" }) }`.

Then: the returned `Array FieldError` is empty (zero errors) — a bare literal at a list position is
coerced and accepted.
