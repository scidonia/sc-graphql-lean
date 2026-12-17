import SchemaModule.Facts

/-!
# `SchemaModule`

The root module of the `schema-module` package. The validation-facts codec lives in
`SchemaModule.Facts`; its import cone is the GraphQL schema type model and language types only,
with no `Lean` meta dependency.
-/
