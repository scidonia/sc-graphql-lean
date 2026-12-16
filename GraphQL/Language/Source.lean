/-!
Positions in GraphQL source text.

A position is one-based in both line and column. The column counts Unicode
scalar values rather than UTF-8 bytes, so a supplementary character advances
the column by one. `\r\n` is a single line terminator.

Errors carry the position where parsing could not continue. A lexical error
points at the offending character; an error at the end of the input points
just past the last character.
-/
namespace GraphQL.Language

/-- A one-based line and column in GraphQL source text. -/
structure SourcePosition where
  /-- The one-based line number. -/
  line : Nat := 1
  /-- The one-based column, counted in Unicode scalar values. -/
  column : Nat := 1
deriving Repr, DecidableEq

namespace SourcePosition

/-- The position of the first character of a source text. -/
def start : SourcePosition := {}

/-- The position after consuming one character. A `\r` and the `\n` that
follows it are one line terminator; a caller that consumes the pair together
advances once. -/
def advance (position : SourcePosition) (c : Char) : SourcePosition :=
  if c = '\n' || c = '\r' then ⟨position.line + 1, 1⟩
  else ⟨position.line, position.column + 1⟩

end SourcePosition

/-- A GraphQL syntax error together with the position where parsing stopped. -/
structure ParseError where
  /-- A description of what could not be parsed. -/
  message : String
  /-- The position of the token or character at which parsing stopped. -/
  position : SourcePosition
deriving Repr, DecidableEq

end GraphQL.Language
