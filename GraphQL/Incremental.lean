import Lean.Data.Json
import GraphQL.Response

/-!
# `GraphQL.Incremental`

The pure incremental-delivery merge for GraphQL `@defer` and `@stream` payloads.

Actor: a Lean package consumer that receives the JSON payloads of an incremental response — one
`Initial` payload followed by zero or more `Subsequent` payloads — and folds them into a single
document. Boundary: the decoded payload types and the `MergeState` that `start` and `apply`
produce. The module reads no bytes, recognizes no transport frame, and performs no IO: the caller
parses each payload with `Json.parse`, decodes it with `decodeInitial` or `decodeSubsequent`, and
hands the result to the merge.

Decoding is strict about what the merge relies on. A missing `hasNext` defaults to `false`;
absent `data`, `errors`, and `extensions` are empty; every incremental entry must carry a
well-formed `path`; and a stream entry must carry `items`. A malformed payload is reported as
`MergeError.malformedPayload` with a message naming the offending member, and error entries are
decoded through `GraphQL.Response.decodeError`, so an entry keeps its string and integer path
segments.

`apply` walks the `incremental` array in order. A defer entry whose `data` is present merges that
value into the document at the entry's path: two objects merge key by key, keeping every member
the new object omits and merging the members both carry, while any other pair replaces the
existing value. An empty path merges at the document root, a field segment merges into an object
member (adding it when the object lacks it), and an index segment merges into an array element. A
stream entry appends its `items`, in order, to the array the path names. The payload's
top-level errors append first, then each entry's errors in array order, all retaining their
decoded paths; an `extensions` value replaces the retained one when present; and `hasNext`
follows the payload. Every step is deterministic and pure.

A refused step returns a `MergeError` and no partially merged state. `apply` reports
`afterCompletion` once the accumulated state has `hasNext = false`, `noSuchPath` when a path
cannot be walked to its target, `cannotSet` when the target's container has the wrong shape for
its final segment, `notAnArray` when a stream's target is not an array, and `malformedPayload`
when a payload does not decode.
-/
namespace GraphQL.Incremental

open Lean (Json)
open GraphQL.Response

/-! ## Payload model -/

/-- Why an incremental payload could not be decoded, or why a merge step was refused. -/
inductive MergeError where
  /-- The payload is not the JSON object the protocol requires, or a member is malformed. -/
  | malformedPayload (message : String)
  /-- A subsequent payload arrived after the accumulated state reported `hasNext = false`. -/
  | afterCompletion
  /-- The path cannot be walked: a member or element is missing, or the path leaves the
  document. -/
  | noSuchPath
  /-- A stream entry's target is not an array. -/
  | notAnArray
  /-- The target of a defer or stream entry cannot receive the write: its final container is
  neither the object nor the array its final segment addresses. -/
  | cannotSet
deriving Repr, BEq, DecidableEq, Inhabited

/-- The first payload of an incremental response: the initial document, any errors it carries,
its extensions, and whether further payloads follow. -/
structure Initial where
  /-- The state of the initial `data` member. -/
  data : Data Json := .absent
  /-- The initial payload's error entries, in order. -/
  errors : Array Error := #[]
  /-- The initial payload's `extensions` member, when it carries one. -/
  extensions : Option Json := none
  /-- Whether further payloads follow. A missing member decodes as `false`. -/
  hasNext : Bool := false
deriving BEq

/-- One entry of a subsequent payload's `incremental` array. -/
inductive Incremental where
  /-- A `@defer` result: the optional label, the path its data belongs at, the fragment's data
  when the entry carries any, and its errors and extensions. -/
  | defer (label : Option String) (path : Path) (data : Option Json)
      (errors : Array Error) (extensions : Option Json)
  /-- A `@stream` result: the optional label, the path of the array the items belong to, the
  items in delivery order, and the entry's errors and extensions. -/
  | stream (label : Option String) (path : Path) (items : Array Json)
      (errors : Array Error) (extensions : Option Json)
deriving BEq

/-- A payload after the initial one: its incremental entries, its top-level errors and
extensions, and whether further payloads follow. -/
structure Subsequent where
  /-- The payload's incremental entries, in delivery order. -/
  incremental : Array Incremental := #[]
  /-- The payload's top-level error entries, in order. -/
  errors : Array Error := #[]
  /-- The payload's `extensions` member, when it carries one. -/
  extensions : Option Json := none
  /-- Whether further payloads follow. A missing member decodes as `false`. -/
  hasNext : Bool := false
deriving BEq

/-- Everything merged so far: the accumulated document, the accumulated errors, the retained
extensions, and whether the response is still open. -/
structure MergeState where
  /-- The accumulated document. -/
  data : Data Json := .absent
  /-- The accumulated error entries, in arrival order. -/
  errors : Array Error := #[]
  /-- The most recently supplied `extensions` member, or `none` when none was supplied. -/
  extensions : Option Json := none
  /-- Whether further payloads are expected. -/
  hasNext : Bool := false
deriving BEq

/-! ## Decoding -/

/-- Render a path as a diagnostic suffix: fields joined with dots and indexes in brackets. -/
private def renderPath (path : Path) : String :=
  path.toList.foldl (fun rendered segment =>
    match segment with
    | .field name => if rendered.isEmpty then name else rendered ++ "." ++ name
    | .index i => rendered ++ s!"[{i}]") ""

/-- The value of an object member, or `none` when the member is absent or the value is not an
object. -/
private def optionalMember (json : Json) (name : String) : Option Json :=
  match json.getObjVal? name with
  | .ok value => some value
  | .error _ => none

/-- Decode the `errors` member, absent being an empty array. Each entry is decoded with
`GraphQL.Response.decodeError`, and a failure's message names both the payload location and the
decode error's own path. -/
private def decodeErrors (json : Json) (loc : String) : Except MergeError (Array Error) :=
  match optionalMember json "errors" with
  | none => .ok #[]
  | some value =>
    match value.getArr? with
    | .error _ => .error (.malformedPayload s!"{loc}.errors is not an array")
    | .ok entries =>
      entries.mapM fun entry =>
        (decodeError entry).mapError fun error =>
          let location := renderPath error.path
          let detail := if location.isEmpty then error.message else s!"{location}: {error.message}"
          .malformedPayload s!"{loc}.errors: {detail}"

/-- Decode the optional `label` member: absent is `none`, any present member must be a string. -/
private def decodeLabel (json : Json) (loc : String) : Except MergeError (Option String) :=
  match optionalMember json "label" with
  | none => .ok none
  | some value =>
    match value.getStr? with
    | .ok label => .ok (some label)
    | .error _ => .error (.malformedPayload s!"{loc}.label is not a string")

/-- Decode the `hasNext` member, whose absence default is `false`. -/
private def decodeHasNext (json : Json) (loc : String) : Except MergeError Bool :=
  match optionalMember json "hasNext" with
  | none => .ok false
  | some value =>
    match value.getBool? with
    | .ok hasNext => .ok hasNext
    | .error _ => .error (.malformedPayload s!"{loc}.hasNext is not a boolean")

/-- The `extensions` member verbatim, or `none` when absent. -/
private def decodeExtensions (json : Json) : Option Json :=
  optionalMember json "extensions"

/-- Decode the required `path` member. Every segment must be a string field name or a
nonnegative integer index, as `GraphQL.Response.decodePathSegment` reads them. -/
private def decodePath (json : Json) (loc : String) : Except MergeError Path :=
  match optionalMember json "path" with
  | none => .error (.malformedPayload s!"{loc}.path is missing")
  | some value =>
    match value.getArr? with
    | .error _ => .error (.malformedPayload s!"{loc}.path is not an array")
    | .ok segments =>
      segments.mapM fun segment =>
        match decodePathSegment segment with
        | some part => .ok part
        | none =>
          .error (.malformedPayload
            s!"{loc}.path has a segment that is neither a string nor a nonnegative integer")

/-- Decode one incremental entry. An entry carrying `items` is a stream entry and must carry no
`data`; an entry without `items` is a defer entry, with `data` optional. -/
private def decodeIncrementalAt (json : Json) (loc : String) :
    Except MergeError Incremental :=
  match json with
  | .obj _ => do
    let label ← decodeLabel json loc
    let path ← decodePath json loc
    let errors ← decodeErrors json loc
    let extensions := decodeExtensions json
    match optionalMember json "items" with
    | some itemsValue =>
      match optionalMember json "data" with
      | some _ => .error (.malformedPayload s!"{loc} carries both data and items")
      | none =>
        match itemsValue.getArr? with
        | .ok items => .ok (.stream label path items errors extensions)
        | .error _ => .error (.malformedPayload s!"{loc}.items is not an array")
    | none => .ok (.defer label path (optionalMember json "data") errors extensions)
  | _ => .error (.malformedPayload s!"{loc} is not an object")

/-- Decode the entries of an `incremental` array in order, naming each entry by its index. -/
private def decodeEntries (entries : Array Json) (loc : String) :
    Except MergeError (Array Incremental) :=
  let step : Nat × Array Incremental → Json → Except MergeError (Nat × Array Incremental) :=
    fun (state : Nat × Array Incremental) (entry : Json) =>
    match state with
    | (i, decoded) =>
      match decodeIncrementalAt entry s!"{loc}[{i}]" with
      | .error error => .error error
      | .ok incremental => .ok (i + 1, decoded.push incremental)
  (entries.toList.foldlM step (0, #[])).map (·.2)

/-- Decode one entry of a subsequent payload's `incremental` array. -/
def decodeIncremental (json : Json) : Except MergeError Incremental :=
  decodeIncrementalAt json "incremental"

/-- Decode an initial payload. A missing `data` member is `.absent`, an explicit null is
`.null`, and any other value is the document. -/
def decodeInitial (json : Json) : Except MergeError Initial :=
  match json with
  | .obj _ => do
    let data : Data Json :=
      match optionalMember json "data" with
      | none => .absent
      | some value =>
        match value with
        | .null => .null
        | _ => .value value
    let errors ← decodeErrors json "initial"
    let hasNext ← decodeHasNext json "initial"
    .ok { data := data, errors := errors
          extensions := decodeExtensions json, hasNext := hasNext }
  | _ => .error (.malformedPayload "initial payload is not an object")

/-- Decode a subsequent payload. An absent `incremental` member is an empty array. -/
def decodeSubsequent (json : Json) : Except MergeError Subsequent :=
  match json with
  | .obj _ => do
    let entries ←
      match optionalMember json "incremental" with
      | none => .ok #[]
      | some value =>
        match value.getArr? with
        | .ok entries => .ok entries
        | .error _ => .error (.malformedPayload "subsequent.incremental is not an array")
    let incremental ← decodeEntries entries "incremental"
    let errors ← decodeErrors json "subsequent"
    let hasNext ← decodeHasNext json "subsequent"
    .ok { incremental := incremental, errors := errors
          extensions := decodeExtensions json, hasNext := hasNext }
  | _ => .error (.malformedPayload "subsequent payload is not an object")

/-! ## Merge -/

/-- The document root a defer names: explicit JSON null is the null document, any other value is
a present document. -/
private def rootOf (value : Json) : Data Json :=
  match value with
  | .null => .null
  | _ => .value value

/-- Prefer `preferred` when it is present, otherwise keep `fallback`. -/
private def prefer (preferred fallback : Option Json) : Option Json :=
  match preferred with
  | some _ => preferred
  | none => fallback

/-- Merge `incoming` into `existing`: two objects merge key by key, keeping every member
`incoming` omits and merging the members both carry; any other pair, including a null, replaces
the existing value. -/
private partial def mergeValues (existing incoming : Json) : Json :=
  match existing, incoming with
  | .obj existingFields, .obj incomingFields =>
    .obj (incomingFields.foldl (fun merged key value =>
      match merged.get? key with
      | some previous => merged.insert key (mergeValues previous value)
      | none => merged.insert key value) existingFields)
  | _, incoming => incoming

/-- Merge `value` into the value at `path` inside `json`. A final field segment merges into the
member, adding it when the object lacks it; a final index segment merges into an in-bounds
element. A traversal segment must name a present object member or an in-bounds array element. A
final segment whose container has the wrong kind is `cannotSet`; a traversal that cannot be
followed is `noSuchPath`. -/
private def setIn (json : Json) : List PathSegment → Json → Except MergeError Json
  | [], value => .ok value
  | [PathSegment.field name], value =>
    match json with
    | .obj fields =>
      match fields.get? name with
      | some existing => .ok (.obj (fields.insert name (mergeValues existing value)))
      | none => .ok (.obj (fields.insert name value))
    | _ => .error .cannotSet
  | [PathSegment.index i], value =>
    match json with
    | .arr items =>
      if h : i < items.size then .ok (.arr (items.set i (mergeValues items[i] value) h))
      else .error .noSuchPath
    | _ => .error .cannotSet
  | PathSegment.field name :: rest, value =>
    match json with
    | .obj fields =>
      match fields.get? name with
      | some child =>
        (setIn child rest value).map fun updated => .obj (fields.insert name updated)
      | none => .error .noSuchPath
    | _ => .error .noSuchPath
  | PathSegment.index i :: rest, value =>
    match json with
    | .arr items =>
      if h : i < items.size then
        (setIn items[i] rest value).map fun updated => .arr (items.set i updated h)
      else .error .noSuchPath
    | _ => .error .noSuchPath

/-- Append `items` to the array at `path` inside `json`. A traversal segment must name a present
object member or an in-bounds array element; the target itself must be an array. -/
private def appendIn (json : Json) : List PathSegment → Array Json → Except MergeError Json
  | [], items =>
    match json with
    | .arr existing => .ok (.arr (existing ++ items))
    | _ => .error .notAnArray
  | PathSegment.field name :: rest, items =>
    match json with
    | .obj fields =>
      match fields.get? name with
      | some child =>
        (appendIn child rest items).map fun updated => .obj (fields.insert name updated)
      | none => .error .noSuchPath
    | _ => .error .noSuchPath
  | PathSegment.index i :: rest, items =>
    match json with
    | .arr existing =>
      if h : i < existing.size then
        (appendIn existing[i] rest items).map fun updated =>
          .arr (existing.set i updated h)
      else .error .noSuchPath
    | _ => .error .noSuchPath

/-- Merge `value` into the accumulated document at `path`. An empty path merges into the document
root, which an absent or null document takes as its new root; a nonempty path needs a present
document to walk. -/
private def setAtPath (data : Data Json) (path : Path) (value : Json) :
    Except MergeError (Data Json) :=
  if path.isEmpty then
    .ok (rootOf
      (match data with
      | .value existing => mergeValues existing value
      | .absent | .null => value))
  else
    match data with
    | .value json => (setIn json path.toList value).map .value
    | .absent => .error .noSuchPath
    | .null => .error .noSuchPath

/-- Append `items` to the array the path names in the accumulated document. An absent or null
document has no array to extend. -/
private def appendAtPath (data : Data Json) (path : Path) (items : Array Json) :
    Except MergeError (Data Json) :=
  match data with
  | .value json => (appendIn json path.toList items).map .value
  | .absent => .error .noSuchPath
  | .null => .error .noSuchPath

/-- Apply one incremental entry: append its errors and replace the extensions when it carries
any, then merge or append its data at its path. A refused write leaves no state behind. -/
private def applyEntry (state : MergeState) (entry : Incremental) :
    Except MergeError MergeState :=
  match entry with
  | .defer _ path data errors extensions =>
    let state := { state with
      errors := state.errors ++ errors
      extensions := prefer extensions state.extensions }
    match data with
    | none => .ok state
    | some value => (setAtPath state.data path value).map fun data => { state with data := data }
  | .stream _ path items errors extensions =>
    let state := { state with
      errors := state.errors ++ errors
      extensions := prefer extensions state.extensions }
    (appendAtPath state.data path items).map fun data => { state with data := data }

/-- The state an incremental response starts from: the initial payload's document, errors,
extensions, and completion flag. -/
def start (initial : Initial) : MergeState :=
  { data := initial.data
    errors := initial.errors
    extensions := initial.extensions
    hasNext := initial.hasNext }

/-- Merge one subsequent payload into the accumulated state. The payload's own errors append
before its entries' errors; the entries apply in array order; `extensions` replaces the retained
value when present; and `hasNext` follows the payload. A state whose `hasNext` is `false` accepts
no further payload and reports `afterCompletion`. -/
def apply (state : MergeState) (subsequent : Subsequent) :
    Except MergeError MergeState :=
  if state.hasNext then
    let opened := { state with errors := state.errors ++ subsequent.errors }
    match subsequent.incremental.foldlM applyEntry opened with
    | .error error => .error error
    | .ok merged =>
      .ok { merged with
        extensions := prefer subsequent.extensions merged.extensions
        hasNext := subsequent.hasNext }
  else .error .afterCompletion

end GraphQL.Incremental
