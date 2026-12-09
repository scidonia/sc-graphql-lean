import GraphQL.Pagination

/-!
# Pagination behavior checks

Actor: a Lean package consumer decoding a Relay connection's `pageInfo` and asking for the next
page.

Boundary: `GraphQL.Pagination.decodePageInfo`, alone and nested through
`GraphQL.Response.field`, and `GraphQL.Pagination.nextPage?`.

Each case prints one result and the run exits nonzero when any case does not hold. The inputs are
inline JSON values; no fixture, clock, network, or loop is involved.
-/

open Lean (Json)
open GraphQL.Response
open GraphQL.Pagination

/-- Actor: a Lean package consumer decoding a `pageInfo` object.
Boundary: `GraphQL.Pagination.decodePageInfo`.
Outcome: the two booleans and both string cursors decode, and JSON null cursors decode to no
cursor. -/
private def checkDecodePageInfo : List (String × Except String Unit) :=
  let withCursors : Json := Json.mkObj [
    ("hasNextPage", Json.bool true),
    ("hasPreviousPage", Json.bool false),
    ("startCursor", Json.str "start"),
    ("endCursor", Json.str "end")]
  let nullCursors : Json := Json.mkObj [
    ("hasNextPage", Json.bool false),
    ("hasPreviousPage", Json.bool true),
    ("startCursor", Json.null),
    ("endCursor", Json.null)]
  let expectedWith : PageInfo := {
    hasNextPage := true
    hasPreviousPage := false
    startCursor := some "start"
    endCursor := some "end" }
  let expectedNull : PageInfo := {
    hasNextPage := false
    hasPreviousPage := true
    startCursor := none
    endCursor := none }
  let decodesCursors : Except String Unit :=
    match decodePageInfo withCursors with
    | .error error => .error s!"decode failed: {error.message}"
    | .ok info =>
      if info == expectedWith then .ok ()
      else .error s!"decoded {repr info}, expected {repr expectedWith}"
  let decodesNullCursors : Except String Unit :=
    match decodePageInfo nullCursors with
    | .error error => .error s!"decode failed: {error.message}"
    | .ok info =>
      if info == expectedNull then .ok ()
      else .error s!"decoded {repr info}, expected {repr expectedNull}"
  [("a pageInfo decodes its booleans and cursors", decodesCursors),
   ("null cursors decode to no cursor", decodesNullCursors)]

/-- Actor: a Lean package consumer reading a connection value's nested `pageInfo`.
Boundary: `GraphQL.Response.field "pageInfo"` applied to `GraphQL.Pagination.decodePageInfo`.
Outcome: the nested pageInfo decodes with the same values as the object on its own. -/
private def checkNestedPageInfo : List (String × Except String Unit) :=
  let pageInfo : Json := Json.mkObj [
    ("hasNextPage", Json.bool true),
    ("hasPreviousPage", Json.bool false),
    ("startCursor", Json.str "start"),
    ("endCursor", Json.str "end")]
  let connection : Json := Json.mkObj [("pageInfo", pageInfo), ("totalCount", Json.num 2)]
  let expected : PageInfo := {
    hasNextPage := true
    hasPreviousPage := false
    startCursor := some "start"
    endCursor := some "end" }
  let decodesNested : Except String Unit :=
    match field "pageInfo" decodePageInfo connection with
    | .error error => .error s!"decode failed: {error.message}"
    | .ok info =>
      if info == expected then .ok ()
      else .error s!"decoded {repr info}, expected {repr expected}"
  [("a connection's nested pageInfo decodes", decodesNested)]

/-- Actor: a Lean package consumer asking for the next page of a last page with no end cursor.
Boundary: `GraphQL.Pagination.nextPage?`.
Outcome: no next page is returned. -/
private def checkEmptyPage : List (String × Except String Unit) :=
  let info : PageInfo := {
    hasNextPage := false
    hasPreviousPage := false
    startCursor := none
    endCursor := none }
  let decidesNoNextPage : Except String Unit :=
    match nextPage? info with
    | none => .ok ()
    | some page => .error s!"decided {repr page}, expected no next page"
  [("an empty page yields no next page", decidesNoNextPage)]

/-- Actor: a Lean package consumer asking for the next page of a page that has a successor.
Boundary: `GraphQL.Pagination.nextPage?`.
Outcome: for each distinct input end cursor, the decision is a `Page` whose `after` selector is
the end cursor that same input carried, so a fixed literal cannot satisfy both inputs. -/
private def checkNextPage : List (String × Except String Unit) :=
  let inputs : List (String × String) := [
    ("a page with a successor yields its end cursor", "cursor-one"),
    ("a different end cursor is yielded unchanged", "cursor-two")]
  inputs.map fun (label, cursor) =>
    let info : PageInfo := {
      hasNextPage := true
      hasPreviousPage := false
      startCursor := some "start"
      endCursor := some cursor }
    let expected := info.endCursor.getD ""
    let decidesNextPage : Except String Unit :=
      match nextPage? info with
      | none => .error "decided no next page, expected one"
      | some page =>
        if page.after == expected then .ok ()
        else .error s!"after {repr page.after}, but the input end cursor was {repr expected}"
    (label, decidesNextPage)

/-- Actor: a Lean package consumer asking for the next page of a page that has an end cursor but
reports no successor.
Boundary: `GraphQL.Pagination.nextPage?`.
Outcome: no next page is returned; a present end cursor does not by itself make a next page. -/
private def checkEndCursorWithoutSuccessor : List (String × Except String Unit) :=
  let info : PageInfo := {
    hasNextPage := false
    hasPreviousPage := false
    startCursor := some "start"
    endCursor := some "end" }
  let decidesNoNextPage : Except String Unit :=
    match nextPage? info with
    | none => .ok ()
    | some page => .error s!"decided {repr page}, expected no next page"
  [("a page without a successor yields no next page", decidesNoNextPage)]

/-- Actor: a Lean package consumer asking for the next page of a page whose end cursor is absent.
Boundary: `GraphQL.Pagination.nextPage?`.
Outcome: no next page is returned, even though the page reports a successor, because there is no
end cursor to use as the `after` selector. -/
private def checkMissingEndCursor : List (String × Except String Unit) :=
  let info : PageInfo := {
    hasNextPage := true
    hasPreviousPage := true
    startCursor := none
    endCursor := none }
  let decidesNoNextPage : Except String Unit :=
    match nextPage? info with
    | none => .ok ()
    | some page => .error s!"decided {repr page}, expected no next page"
  [("a page without an end cursor yields no next page", decidesNoNextPage)]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) := [
    ("A pageInfo object decodes", checkDecodePageInfo),
    ("A connection's nested pageInfo decodes", checkNestedPageInfo),
    ("An empty page has no next page", checkEmptyPage),
    ("A page with a successor yields its end cursor", checkNextPage),
    ("A page without a successor has no next page", checkEndCursorWithoutSuccessor),
    ("A page without an end cursor has no next page", checkMissingEndCursor)
  ]
  let mut failures := 0
  for (scenario, observations) in checks do
    IO.println s!"-- {scenario}"
    for (label, result) in observations do
      match result with
      | .ok () => IO.println s!"ok   {label}"
      | .error message =>
        failures := failures + 1
        IO.println s!"FAIL {label}: {message}"
  if failures == 0 then
    IO.println "all pagination checks passed"
  else
    IO.println s!"{failures} pagination check(s) failed"
    IO.Process.exit 1
