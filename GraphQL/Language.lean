import GraphQL.Language.Source
import GraphQL.Language.Ast
import GraphQL.Language.Lexer
import GraphQL.Language.Parser
import GraphQL.Language.Located
import GraphQL.Language.Printer

/-!
# `GraphQL.Language`

The GraphQL language layer: the executable-document AST, the lexer, the parser,
the located-document overlay, and the canonical printer.

`parse` accepts executable GraphQL source text and returns a `Document`, or a
`ParseError` carrying a one-based line and column whose column counts Unicode
scalar values. `parseLocated` accepts the same grammar and returns a
`LocatedDocument` holding the same structural `Document` plus a position
index; `LocatedDocument.positionAt?` resolves a `LocationStep` path from the
document root to the one-based position of the node's first syntactic token.
`printDocument` renders a parsed document as stable text that `parse` accepts,
and parsing that text yields an equal document on the canonical AST.
Source positions and block-string spelling are not part of the AST.

The parser is pure and total. It accepts operations, variables, selections and
aliases, arguments, fragments, directives, every value form, and type
references, with the specification's string rules: quoted escapes, `\uXXXX`
escapes, combined surrogate pairs, rejected lone surrogates, and dedented block
strings. Under the draft fragment-arguments proposal (graphql-spec#1081),
outside every released edition, a fragment definition may declare a parameter
list and a fragment spread may supply an argument list.
-/
