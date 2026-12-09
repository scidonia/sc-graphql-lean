import Lean.Data.Json

/-!
# `GraphQL.Response`

The response layer: the `{ data, errors, extensions }` envelope, its error entries, and the
decoder helpers that read JSON members and convert scalars.

The module is pure. It imports Lean's JSON value type and performs no IO; it depends on neither
the language AST nor a transport.
-/

namespace GraphQL.Response

open Lean (Json)

/-- One segment of an error path: an object key or a list index. -/
inductive PathSegment where
  | field (name : String)
  | index (i : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

/-- A path from the response root into the `data` document. -/
abbrev Path := Array PathSegment

/-- A source location attached to an error. -/
structure Location where
  line : Nat
  column : Nat
deriving Repr, BEq, DecidableEq, Inhabited

/-- One entry of the response's `errors` array. -/
structure Error where
  /-- The error message. -/
  message : String
  /-- The path segments attached to the error. -/
  path : Path := #[]
  /-- The source locations attached to the error. -/
  locations : Array Location := #[]
deriving Repr, BEq, DecidableEq, Inhabited

/-- The three states of the top-level `data` member: absent, explicit null, or a value. -/
inductive Data (α : Type) where
  | absent
  | null
  | value (value : α)
deriving Repr, BEq, DecidableEq, Inhabited

/-- A decoded response envelope. -/
structure Response (α : Type) where
  /-- The state of the top-level `data` member. -/
  data : Data α := .absent
  /-- The response's error entries, in order. -/
  errors : Array Error := #[]
  /-- The top-level `extensions` member, if retained. -/
  extensions : Option Json := none
deriving BEq

/-- A decode failure, with the path segments the decoder recorded for it. -/
structure DecodeError where
  /-- The recorded path segments, from the response root. -/
  path : Path := #[]
  /-- What went wrong. -/
  message : String
deriving Repr, BEq, DecidableEq, Inhabited

/-- The value of an object member, if the value is an object and has that member. -/
def member? (json : Json) (name : String) : Option Json :=
  (json.getObjVal? name).toOption

/-- Locate an object member and decode it. A missing member or a non-object parent is a failure
naming that member; a failure from `decode` is prefixed with that member's path segment. -/
def field (name : String) (decode : Json → Except DecodeError α) (json : Json) :
    Except DecodeError α :=
  let segment : Path := #[.field name]
  match json with
  | .obj _ =>
    match member? json name with
    | some value => (decode value).mapError fun error => { error with path := segment ++ error.path }
    | none => .error { path := segment, message := s!"missing member {name}" }
  | _ => .error { path := segment, message := s!"expected an object at member {name}" }

/-- Locate an array element and decode it. An out-of-bounds index or a non-array parent is a
failure naming that index; a failure from `decode` is prefixed with that index's path segment. -/
def index (i : Nat) (decode : Json → Except DecodeError α) (json : Json) :
    Except DecodeError α :=
  let segment : Path := #[.index i]
  match json with
  | .arr values =>
    match values[i]? with
    | some value => (decode value).mapError fun error => { error with path := segment ++ error.path }
    | none => .error { path := segment, message := s!"index {i} is out of bounds" }
  | _ => .error { path := segment, message := s!"expected an array at index {i}" }

/-- Decode a JSON string; any other JSON kind is a failure. -/
def asString (json : Json) : Except DecodeError String :=
  match json with
  | .str value => .ok value
  | _ => .error { message := "expected a JSON string" }

/-- Decode an integral JSON number as an `Int`; any other JSON kind, including a fractional
number, is a failure. -/
def asInt (json : Json) : Except DecodeError Int :=
  match json.getInt? with
  | .ok value => .ok value
  | .error reason => .error { message := reason }

/-- Decode a natural JSON number; any other JSON kind, including a negative or fractional
number, is a failure. -/
def asNat (json : Json) : Except DecodeError Nat :=
  match json.getNat? with
  | .ok value => .ok value
  | .error reason => .error { message := reason }

/-- Decode a JSON boolean; any other JSON kind is a failure. -/
def asBool (json : Json) : Except DecodeError Bool :=
  match json.getBool? with
  | .ok value => .ok value
  | .error reason => .error { message := reason }

/-- Decode a JSON array; any other JSON kind is a failure. -/
def asArray (json : Json) : Except DecodeError (Array Json) :=
  match json.getArr? with
  | .ok value => .ok value
  | .error reason => .error { message := reason }

/-- Map JSON `null` to `none`, and decode any other value with `decode`. -/
def nullable (decode : Json → Except DecodeError α) (json : Json) :
    Except DecodeError (Option α) :=
  match json with
  | .null => .ok none
  | _ => (decode json).map some

/-- Reject JSON `null`, and decode any other value with `decode`. -/
def nonNull (decode : Json → Except DecodeError α) (json : Json) : Except DecodeError α :=
  match json with
  | .null => .error { message := "expected a non-null value" }
  | _ => decode json

/-- Decode a string field name or a nonnegative integer list index, or report why neither
applies. -/
private def decodePathSegmentChecked (json : Json) : Except DecodeError PathSegment :=
  match json with
  | .str name => .ok (.field name)
  | .num _ =>
    match json.getNat? with
    | .ok i => .ok (.index i)
    | .error reason =>
      .error { message := s!"error path index is not a nonnegative integer: {reason}" }
  | _ => .error { message := "error path segment is neither a string nor an integer" }

/-- Decode one error-path segment. A string is a field name, and a nonnegative integer is a list
index. Other JSON kinds are not path segments. -/
def decodePathSegment (json : Json) : Option PathSegment :=
  (decodePathSegmentChecked json).toOption

/-- Decode the segments of an error `path` array, reporting the offset of the first malformed
segment. -/
private def decodePathSegments (segments : Array Json) : Except DecodeError Path :=
  segments.foldlM (fun path segment =>
    match decodePathSegmentChecked segment with
    | .ok part => .ok (path.push part)
    | .error error =>
      .error { error with
        path := #[PathSegment.field "path", PathSegment.index path.size] ++ error.path }) #[]

/-- Decode one source location object. Both `line` and `column` are required natural numbers. -/
private def decodeLocation (json : Json) : Except DecodeError Location := do
  let line ← field "line" asNat json
  let column ← field "column" asNat json
  return { line := line, column := column }

/-- Decode the `locations` array of an error, reporting the offset of the first malformed
location. -/
private def decodeLocations (entries : Array Json) : Except DecodeError (Array Location) :=
  entries.foldlM (fun locations entry =>
    match decodeLocation entry with
    | .ok location => .ok (locations.push location)
    | .error error =>
      .error { error with
        path := #[PathSegment.field "locations", PathSegment.index locations.size] ++ error.path })
    #[]

/-- Decode one entry of the `errors` array. The `message` member is required; string and
integer path segments and source locations are retained. -/
def decodeError (json : Json) : Except DecodeError Error :=
  match json with
  | .obj _ => do
    let message ←
      match json.getObjVal? "message" with
      | .error _ => .error { path := #[.field "message"], message := "error has no message" }
      | .ok value =>
        match value.getStr? with
        | .error _ =>
          .error { path := #[.field "message"], message := "error message is not a string" }
        | .ok text => .ok text
    let path : Path ←
      match json.getObjVal? "path" with
      | .error _ => .ok #[]
      | .ok value =>
        match value.getArr? with
        | .error _ =>
          .error { path := #[.field "path"], message := "error path is not an array" }
        | .ok segments => decodePathSegments segments
    let locations : Array Location ←
      match json.getObjVal? "locations" with
      | .error _ => .ok #[]
      | .ok value =>
        match value.getArr? with
        | .error _ =>
          .error { path := #[.field "locations"], message := "error locations is not an array" }
        | .ok entries => decodeLocations entries
    .ok { message := message, path := path, locations := locations }
  | _ => .error { message := "error entry is not an object" }

/-- Decode a response envelope. `decodeData` decodes a present, non-null `data` value. A missing
`data` member is `.absent`, an explicit null is `.null`, errors and locations are retained, and
a present top-level `extensions` value is preserved verbatim. -/
def decodeResponse (decodeData : Json → Except DecodeError α) (json : Json) :
    Except DecodeError (Response α) :=
  match json with
  | .obj _ =>
    let errors : Except DecodeError (Array Error) :=
      match json.getObjVal? "errors" with
      | .error _ => .ok #[]
      | .ok value =>
        match value.getArr? with
        | .ok entries => entries.mapM decodeError
        | .error _ => .error { path := #[.field "errors"], message := "errors is not an array" }
    let data : Except DecodeError (Data α) :=
      match json.getObjVal? "data" with
      | .error _ => .ok .absent
      | .ok value =>
        match value with
        | .null => .ok .null
        | _ => (decodeData value).map .value
    let extensions : Option Json :=
      match json.getObjVal? "extensions" with
      | .ok value => some value
      | .error _ => none
    match errors with
    | .error error => .error error
    | .ok errors =>
      match data with
      | .error error => .error error
      | .ok data => .ok { data := data, errors := errors, extensions := extensions }
  | _ => .error { message := "response is not an object" }

/-- Decode a response envelope whose `data` value is kept as JSON. -/
def decodeResponseJson (json : Json) : Except DecodeError (Response Json) :=
  decodeResponse (fun value => .ok value) json

end GraphQL.Response
