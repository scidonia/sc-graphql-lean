import GraphQL.Response

/-!
# Response behavior checks

Actor: a Lean package consumer decoding a GraphQL JSON response, or reading a response member
through the public decoder helpers.

Boundary: `GraphQL.Response.decodeResponse` for the envelope checks, and `field`, `index`,
`nullable`, `nonNull`, and `asString` for the decoder-helper checks.

Each case prints one result and the run exits nonzero when any case does not hold. The inputs are
inline JSON values; no fixture, clock, or network is involved.
-/

open Lean (Json)
open GraphQL.Response

private def describeData (data : Data Json) : String :=
  match data with
  | .absent => "absent"
  | .null => "null"
  | .value _ => "value"

private def decodeEnvelope (json : Json) : Except DecodeError (Response Json) :=
  decodeResponse (fun value => .ok value) json

/-- Actor: a Lean package consumer reading a response envelope.
Boundary: `GraphQL.Response.decodeResponse`.
Outcome: a missing `data` member reports `.absent`, an explicit null reports `.null`, and a
present value reports `.value`. -/
private def checkAbsentData : List (String × Except String Unit) :=
  let present : Json := Json.mkObj [("ok", Json.bool true)]
  let expect (label : String) (expected : Data Json) (json : Json) : String × Except String Unit :=
    let result : Except String Unit :=
      match decodeEnvelope json with
      | .error error => .error s!"decode failed: {error.message}"
      | .ok response =>
        if response.data == expected then .ok ()
        else .error s!"data was {describeData response.data}, expected {describeData expected}"
    (label, result)
  [ expect "missing data is absent" Data.absent (Json.mkObj [])
  , expect "explicit null data is null" Data.null (Json.mkObj [("data", Json.null)])
  , expect "present data is a value" (Data.value present) (Json.mkObj [("data", present)])
  ]

/-- Actor: a Lean package consumer decoding a response that carries partial data and one error.
Boundary: `GraphQL.Response.decodeResponse`.
Outcome: the partial data survives and the decoded error keeps the exact typed path
`["users", 1, "name"]`, including the list index. -/
private def checkErrorPath : List (String × Except String Unit) :=
  let users : Json := Json.arr #[
    Json.mkObj [("name", Json.str "a")],
    Json.mkObj [("name", Json.null)]]
  let partialData : Json := Json.mkObj [("users", users)]
  let envelope : Json := Json.mkObj [
    ("data", partialData),
    ("errors", Json.arr #[
      Json.mkObj [
        ("message", Json.str "boom"),
        ("path", Json.arr #[Json.str "users", Json.num 1, Json.str "name"])]])]
  let expectedPath : Path :=
    #[PathSegment.field "users", PathSegment.index 1, PathSegment.field "name"]
  let retainsData : Except String Unit :=
    match decodeEnvelope envelope with
    | .error error => .error s!"decode failed: {error.message}"
    | .ok response =>
      match response.data with
      | .value value =>
        if value == partialData then .ok ()
        else .error s!"data {value.compress}, expected {partialData.compress}"
      | state => .error s!"data was {describeData state}, expected a partial value"
  let keepsPath : Except String Unit :=
    match decodeEnvelope envelope with
    | .error error => .error s!"decode failed: {error.message}"
    | .ok response =>
      match response.errors[0]? with
      | none => .error "no decoded error"
      | some error =>
        if error.message == "boom" && error.path == expectedPath then .ok ()
        else .error s!"message {error.message}, path {repr error.path}, expected {repr expectedPath}"
  [("partial data is retained", retainsData), ("the error keeps its list index", keepsPath)]

/-- Actor: a Lean package consumer decoding a response whose error carries a source location.
Boundary: `GraphQL.Response.decodeResponse`.
Outcome: the decoded error keeps the same line and column. -/
private def checkLocations : List (String × Except String Unit) :=
  let envelope : Json := Json.mkObj [
    ("data", Json.null),
    ("errors", Json.arr #[
      Json.mkObj [
        ("message", Json.str "boom"),
        ("locations", Json.arr #[
          Json.mkObj [("line", Json.num 3), ("column", Json.num 7)]])]])]
  let expected : Array Location := #[{ line := 3, column := 7 }]
  let keepsLocation : Except String Unit :=
    match decodeEnvelope envelope with
    | .error error => .error s!"decode failed: {error.message}"
    | .ok response =>
      match response.errors[0]? with
      | none => .error "no decoded error"
      | some error =>
        if error.locations == expected then .ok ()
        else .error s!"locations {repr error.locations}, expected {repr expected}"
  [("the error keeps its source location", keepsLocation)]

/-- Actor: a Lean package consumer decoding a response that carries top-level extensions.
Boundary: `GraphQL.Response.decodeResponse`.
Outcome: the decoded response retains the same extension value. -/
private def checkExtensions : List (String × Except String Unit) :=
  let extensions : Json := Json.mkObj [("traceId", Json.str "abc")]
  let envelope : Json := Json.mkObj [("data", Json.null), ("extensions", extensions)]
  let keepsExtensions : Except String Unit :=
    match decodeEnvelope envelope with
    | .error error => .error s!"decode failed: {error.message}"
    | .ok response =>
      match response.extensions with
      | none => .error "extensions were dropped"
      | some value =>
        if value == extensions then .ok ()
        else .error s!"extensions {value.compress}, expected {extensions.compress}"
  [("the envelope retains its extensions", keepsExtensions)]

/-- Actor: a Lean package consumer reading a non-null field whose JSON value is null.
Boundary: `GraphQL.Response.field` applied to `GraphQL.Response.nonNull`.
Outcome: the failure carries the path segment `field "name"`; a nullable field over the same
object accepts the null value. -/
private def checkNonNullFieldPath : List (String × Except String Unit) :=
  let object : Json := Json.mkObj [("name", Json.null)]
  let namesField : Except String Unit :=
    match field "name" (nonNull asString) object with
    | .ok _ => .error "decoded a value, expected a non-null failure"
    | .error error =>
      if error.path == #[PathSegment.field "name"] then .ok ()
      else .error s!"path {repr error.path}, expected {repr #[PathSegment.field "name"]}"
  let acceptsNull : Except String Unit :=
    match field "name" (nullable asString) object with
    | .ok none => .ok ()
    | .ok (some value) => .error s!"decoded {value}, expected no value"
    | .error error => .error s!"failed: {error.message}"
  [("a failed non-null field names the field", namesField),
   ("a nullable field accepts null", acceptsNull)]

/-- Actor: a Lean package consumer reading an indexed scalar whose JSON kind is wrong.
Boundary: `GraphQL.Response.index` applied to `GraphQL.Response.asString`.
Outcome: the failure carries the path segment `index 1`; a string at the same index decodes. -/
private def checkIndexPath : List (String × Except String Unit) :=
  let wrongKind : Json := Json.arr #[Json.str "ok", Json.num 42]
  let matching : Json := Json.arr #[Json.str "ok", Json.str "fine"]
  let namesIndex : Except String Unit :=
    match index 1 asString wrongKind with
    | .ok _ => .error "decoded a value, expected a scalar failure"
    | .error error =>
      if error.path == #[PathSegment.index 1] then .ok ()
      else .error s!"path {repr error.path}, expected {repr #[PathSegment.index 1]}"
  let decodes : Except String Unit :=
    match index 1 asString matching with
    | .ok "fine" => .ok ()
    | .ok value => .error s!"decoded {value}, expected fine"
    | .error error => .error s!"failed: {error.message}"
  [("a failed indexed scalar names the index", namesIndex),
   ("a matching indexed scalar decodes", decodes)]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) := [
    ("A response without data retains the absent state", checkAbsentData),
    ("Partial data keeps its error's list-index path", checkErrorPath),
    ("A response error retains its source location", checkLocations),
    ("A response retains top-level extensions", checkExtensions),
    ("A non-null field failure carries its field path", checkNonNullFieldPath),
    ("A wrong-kind indexed scalar failure carries its index", checkIndexPath)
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
    IO.println "all response checks passed"
  else
    IO.println s!"{failures} response check(s) failed"
    IO.Process.exit 1
