import GraphQL.Schema.Type
import GraphQL.Schema.WellFormed
import GraphQL.Schema.SDL
import GraphQL.Schema.Builtins
import GraphQL.Schema.Introspection

/-!
# `GraphQL.Schema`

The GraphQL schema layer: the type model, the well-formedness checks over a constructed schema,
the schema definition language parser and printer, and the specification's built-in directive
definitions.

The type model is usable on its own, so a caller may build a schema value directly and check it
with `GraphQL.Schema.WellFormed`; `GraphQL.Schema.SDL` turns schema definition language source
text into the same model and prints a parser-produced model back as canonical SDL, and
`GraphQL.Schema.Introspection` converts a GraphQL introspection result JSON document into the
same model.
-/
