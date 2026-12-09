import GraphQL.Language.Source
import GraphQL.Language.Ast
import GraphQL.Language.Parser

/-!
Located executable documents.

`parseLocated` parses executable GraphQL source text in the same grammar as
`parse` and additionally captures the one-based position of each node's first
syntactic token. The structural `Document` is unchanged; the positions live in
a separate index that `positionAt?` queries with a path of `LocationStep`s
from the document root. Every index in a path is zero-based. The empty path
denotes the document root and yields the first non-ignored token's position,
including after leading comments.
-/
namespace GraphQL.Language

/-- A parsed executable document together with its captured node positions. -/
structure LocatedDocument where
  /-- The structural document, equal to what `parse` returns for the same
  source. -/
  document : Document
  /-- The position index; private so clients query through `positionAt?`. -/
  private positions : List LocationStep → Option SourcePosition

namespace LocatedDocument

/-- The position of the node at `path`, or `none` when `path` names no node of
the document. -/
def positionAt? (located : LocatedDocument) (path : List LocationStep) : Option SourcePosition :=
  located.positions path

end LocatedDocument

/-- Parse an executable document and capture the one-based position of each
node's first syntactic token. -/
def parseLocated (source : String) : Except ParseError LocatedDocument :=
  match Parser.parsePositionLookup source with
  | .ok (document, positions) => .ok ⟨document, positions⟩
  | .error error => .error error

end GraphQL.Language
