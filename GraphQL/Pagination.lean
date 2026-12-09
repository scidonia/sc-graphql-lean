import GraphQL.Response

/-!
# `GraphQL.Pagination`

The pagination layer: Relay's `PageInfo` value, its decoder, and the next-page decision.

The module is pure. It imports the response layer's decoder helpers and performs no IO. The
caller owns the loop, the request, and the transport; this layer returns one decision per
`PageInfo` value and never advances a page by itself.
-/

namespace GraphQL.Pagination

open Lean (Json)
open GraphQL.Response

/-- Relay's `pageInfo`: whether more pages exist in either direction and the cursors of the
current page. -/
structure PageInfo where
  /-- Whether a page follows the current page. -/
  hasNextPage : Bool
  /-- Whether a page precedes the current page. -/
  hasPreviousPage : Bool
  /-- The cursor of the current page's first entry, if any. -/
  startCursor : Option String
  /-- The cursor of the current page's last entry, if any. -/
  endCursor : Option String
deriving Repr, BEq, DecidableEq, Inhabited

/-- The next request's page selector: the connection's `after` argument. -/
structure Page where
  /-- The `after` cursor of a present next page. -/
  after : String
deriving Repr, BEq, DecidableEq, Inhabited

/-- Decode a `pageInfo` object. Both page booleans are required, and both cursors are nullable
strings. -/
def decodePageInfo (json : Json) : Except DecodeError PageInfo := do
  let hasNextPage ← field "hasNextPage" asBool json
  let hasPreviousPage ← field "hasPreviousPage" asBool json
  let startCursor ← field "startCursor" (nullable asString) json
  let endCursor ← field "endCursor" (nullable asString) json
  return {
    hasNextPage := hasNextPage
    hasPreviousPage := hasPreviousPage
    startCursor := startCursor
    endCursor := endCursor }

/-- The next page to request. The decision is `none` when the page has no successor or when it
carries no end cursor to page after; a present end cursor on a page with a successor becomes the
next request's `after` selector. -/
def nextPage? (info : PageInfo) : Option Page :=
  match info.endCursor with
  | some cursor => if info.hasNextPage then some { after := cursor } else none
  | none => none

end GraphQL.Pagination
