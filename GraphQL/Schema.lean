import GraphQL.Schema.Type
import GraphQL.Schema.WellFormed
import GraphQL.Schema.SDL

/-!
# `GraphQL.Schema`

The GraphQL schema layer: the type model, the well-formedness checks over a constructed schema,
and the schema definition language parser and printer.

The type model is usable on its own, so a caller may build a schema value directly and check it
with `GraphQL.Schema.WellFormed`; `GraphQL.Schema.SDL` turns schema definition language source
text into the same model and prints a parser-produced model back as canonical SDL.
-/
