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
