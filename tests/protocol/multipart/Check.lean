import GraphQL.Protocol.Multipart
import GraphQL.Incremental
import Http.Value
import Lean

/-!
# Multipart incremental reader behavior checks

Actor: a Lean package consumer holding an incremental GraphQL response body as `ByteArray`
pieces — the whole body or arbitrary chunks — and calling `GraphQL.Protocol.Multipart`'s public
surface.

Boundary: the module's public reader API — `Reader.initial`, `Reader.feed`, `Reader.finish`,
`Reader.partCount`, `Reader.closed`, and the `merge` fold over the returned `Payload` values —
with the typed `FrameError` constructors as the observable diagnostics. No internal reader state
is inspected.

Each case prints one result and the run exits nonzero when any case does not hold. The inputs are
inline values; no fixture, clock, network, or external service is involved.
-/

open Lean (Json)

/-! ## Shared inputs -/

/-- The boundary shared by the multipart bodies. -/
private def bodyBoundary : String := "-"

/-- The initial part: a document with one hero whose friends array is incomplete, one error with
an indexed path, and `hasNext: true`. -/
private def initialPartJson : String :=
  "{\"data\":{\"hero\":{\"name\":\"Aria\",\"friends\":[{\"name\":\"Bo\"},{\"name\":\"Cy\"}]}},\"errors\":[{\"message\":\"friends partial\",\"path\":[\"hero\",\"friends\",1]}],\"hasNext\":true}"

/-- The defer part: a defer entry adding the hero's `bio` at `hero`, one top-level error with a
decoded path, and `hasNext: true`. -/
private def deferPartJson : String :=
  "{\"incremental\":[{\"label\":\"heroDefer\",\"path\":[\"hero\"],\"data\":{\"bio\":\"archer\"}}],\"errors\":[{\"message\":\"defer failed\",\"path\":[\"hero\",\"bio\"]}],\"hasNext\":true}"

/-- The stream part: a stream entry appending one friend at `hero.friends`, one top-level error
with an indexed path, and `hasNext: false`. -/
private def streamPartJson : String :=
  "{\"incremental\":[{\"path\":[\"hero\",\"friends\"],\"items\":[{\"name\":\"Dax\"}]}],\"errors\":[{\"message\":\"stream failed\",\"path\":[\"hero\",\"friends\",2]}],\"hasNext\":false}"

/-- One MIME part: its header block, its blank separator, its payload, and the CRLF before the
next delimiter line. -/
private def partText (payload : String) : String :=
  s!"Content-Type: application/json\r\n\r\n{payload}\r\n"

/-- The MP1 body: an initial part, a defer part, a stream part, and the closing delimiter. -/
private def multipartBodyText : String :=
  s!"--{bodyBoundary}\r\n{partText initialPartJson}--{bodyBoundary}\r\n{partText deferPartJson}--{bodyBoundary}\r\n{partText streamPartJson}--{bodyBoundary}--\r\n"

/-- The document the merge of the three payloads must produce, carrying the defer data and the
stream items. -/
private def mergedDocumentJson : String :=
  "{\"hero\":{\"name\":\"Aria\",\"friends\":[{\"name\":\"Bo\"},{\"name\":\"Cy\"},{\"name\":\"Dax\"}],\"bio\":\"archer\"}}"

/-- The initial part's error with its decoded indexed path. -/
private def expectedInitialError : GraphQL.Response.Error :=
  { message := "friends partial"
    path := #[.field "hero", .field "friends", .index 1] }

/-- The defer part's error with its decoded path. -/
private def expectedDeferError : GraphQL.Response.Error :=
  { message := "defer failed"
    path := #[.field "hero", .field "bio"] }

/-- The stream part's error with its decoded indexed path. -/
private def expectedStreamError : GraphQL.Response.Error :=
  { message := "stream failed"
    path := #[.field "hero", .field "friends", .index 2] }

/-! ## Shared helpers -/

/-- Parse an inline JSON value, refusing a malformed inline fixture. -/
private def parseJsonText (label text : String) : Except String Json :=
  match Json.parse text with
  | .error message => .error s!"{label} is not valid JSON: {message}"
  | .ok json => .ok json

/-- Decode the three inline parts with the incremental decoders, the expected payload sequence
the reader must yield. -/
private def expectedPayloadsResult :
    Except String (Array GraphQL.Protocol.Multipart.Payload) := do
  let initialJson ← parseJsonText "initial part" initialPartJson
  let initial ←
    match GraphQL.Incremental.decodeInitial initialJson with
    | .ok initial => pure initial
    | .error error => throw s!"decodeInitial refused the initial part: {repr error}"
  let deferJson ← parseJsonText "defer part" deferPartJson
  let deferred ←
    match GraphQL.Incremental.decodeSubsequent deferJson with
    | .ok subsequent => pure subsequent
    | .error error => throw s!"decodeSubsequent refused the defer part: {repr error}"
  let streamJson ← parseJsonText "stream part" streamPartJson
  let streamed ←
    match GraphQL.Incremental.decodeSubsequent streamJson with
    | .ok subsequent => pure subsequent
    | .error error => throw s!"decodeSubsequent refused the stream part: {repr error}"
  pure #[.initial initial, .subsequent deferred, .subsequent streamed]

/-- The merge state the three payloads must fold into: the merged document, the errors in
arrival order with their decoded paths, no extensions, and `hasNext = false`. -/
private def expectedMergeStateResult : Except String GraphQL.Incremental.MergeState := do
  let document ← parseJsonText "merged document" mergedDocumentJson
  pure
    { data := .value document
      errors := #[expectedInitialError, expectedDeferError, expectedStreamError]
      extensions := none
      hasNext := false }

/-- Render the document state for a failure diagnostic. -/
private def describeData : GraphQL.Response.Data Json → String
  | .absent => "absent"
  | .null => "null"
  | .value json => s!"value({json.compress})"

/-- Render an optional JSON value for a failure diagnostic. -/
private def describeJsonOption : Option Json → String
  | none => "none"
  | some json => s!"some({json.compress})"

/-- Render one incremental entry for a failure diagnostic. -/
private def describeIncremental : GraphQL.Incremental.Incremental → String
  | .defer label path _ errors _ =>
    s!"defer(label={repr label}, path={repr path}, errors={repr errors})"
  | .stream label path items errors _ =>
    s!"stream(label={repr label}, path={repr path}, items={items.size}, errors={repr errors})"

/-- Render one payload for a failure diagnostic, since the incremental payload types carry no
`Repr`. -/
private def describePayload : GraphQL.Protocol.Multipart.Payload → String
  | .initial payload =>
    s!"initial(data={describeData payload.data}, errors={repr payload.errors}, hasNext={payload.hasNext})"
  | .subsequent payload =>
    s!"subsequent(incremental=[{String.intercalate ", " (payload.incremental.toList.map describeIncremental)}], errors={repr payload.errors}, hasNext={payload.hasNext})"

/-- Render a payload sequence for a failure diagnostic. -/
private def describePayloads (payloads : Array GraphQL.Protocol.Multipart.Payload) : String :=
  "[" ++ String.intercalate ", " (payloads.toList.map describePayload) ++ "]"

/-- Aggregate independently evaluated assertions, reporting every failure rather than stopping at
the first. -/
private def combineAssertions (results : List (Except String Unit)) : Except String Unit :=
  let failures := results.filterMap fun result =>
    match result with
    | .ok () => none
    | .error message => some message
  if failures.isEmpty then .ok ()
  else .error (String.intercalate "; " failures)

/-- Feed each piece to a fresh reader, close it with `finish`, and return the final reader and all
payloads in arrival order. -/
private def readPieces (boundary : String) (pieces : List ByteArray) :
    Except GraphQL.Protocol.Multipart.FrameError
      (GraphQL.Protocol.Multipart.Reader × Array GraphQL.Protocol.Multipart.Payload) := do
  let start :
      GraphQL.Protocol.Multipart.Reader × Array GraphQL.Protocol.Multipart.Payload :=
    (GraphQL.Protocol.Multipart.Reader.initial boundary, #[])
  let fed ← pieces.foldlM
    (fun (state :
        GraphQL.Protocol.Multipart.Reader × Array GraphQL.Protocol.Multipart.Payload)
      (piece : ByteArray) => do
      let (reader, accumulated) := state
      let (reader, emitted) ← GraphQL.Protocol.Multipart.Reader.feed reader piece
      pure (reader, accumulated ++ emitted)) start
  let (reader, accumulated) := fed
  let (reader, final) ← GraphQL.Protocol.Multipart.Reader.finish reader
  pure (reader, accumulated ++ final)

/-- Split a body into `count` nonempty pieces of roughly equal size. -/
private def splitInto (bytes : ByteArray) (count : Nat) : List ByteArray :=
  let size := bytes.size
  (List.range count).map fun index =>
    let start := index * size / count
    let stop := (index + 1) * size / count
    bytes.extract start stop

/-- Assert that one reader run produced the expected payload sequence, accessor state, and merge
result for the shared MP1 body. -/
private def assertParsedBody (label : String)
    (reader : GraphQL.Protocol.Multipart.Reader)
    (payloads : Array GraphQL.Protocol.Multipart.Payload) : Except String Unit := do
  let expectedPayloads ← expectedPayloadsResult
  let expectedState ← expectedMergeStateResult
  if payloads.size != 3 then
    throw s!"{label}: the reader produced {payloads.size} payloads, expected 3: {describePayloads payloads}"
  if payloads != expectedPayloads then
    throw s!"{label}: the payloads were {describePayloads payloads}, expected {describePayloads expectedPayloads}"
  let count := GraphQL.Protocol.Multipart.Reader.partCount reader
  if count != 3 then
    throw s!"{label}: partCount was {count}, expected 3"
  let closed := GraphQL.Protocol.Multipart.Reader.closed reader
  if closed != true then
    throw s!"{label}: closed was {repr closed}, expected true"
  match GraphQL.Protocol.Multipart.merge payloads with
  | .error error =>
    throw s!"{label}: merge refused the payload sequence with {repr error}"
  | .ok state =>
    if state.data != expectedState.data then
      throw s!"{label}: the merged data was {describeData state.data}, expected {describeData expectedState.data}"
    if state.errors != expectedState.errors then
      throw s!"{label}: the merged errors were {repr state.errors}, expected {repr expectedState.errors}"
    if state.extensions != expectedState.extensions then
      throw s!"{label}: the merged extensions were {describeJsonOption state.extensions}, expected {describeJsonOption expectedState.extensions}"
    if state.hasNext != false then
      throw s!"{label}: the merged hasNext was {repr state.hasNext}, expected false"

/-- Feed the given pieces through a fresh reader, close it, and assert the MP1 outcome. -/
private def checkSplitRun (label : String) (pieces : List ByteArray) : Except String Unit := do
  match readPieces bodyBoundary pieces with
  | .error error =>
    throw s!"{label}: the reader refused the body with {repr error}"
  | .ok (reader, payloads) => assertParsedBody label reader payloads

/-! ## MP1 — ordered payloads and merge from split chunks -/

/-- Actor: a Lean package consumer holding the MP1 multipart body whole and re-fed in two- and
three-way splits. Boundary: `Reader.initial`/`feed`/`finish`, `Reader.partCount`, `Reader.closed`,
and `merge`. Outcome: every run yields the initial, defer, and stream payloads in part order with
`partCount = 3` and `closed = true`, and `merge` folds them into the merged document with the
initial and subsequent errors in arrival order carrying their decoded indexed paths and
`hasNext = false`. -/
private def checkOrderedPayloadsAndMerge : Except String Unit := do
  let body : ByteArray := multipartBodyText.toUTF8
  let whole := checkSplitRun "whole body" [body]
  let twoWay := checkSplitRun "two-way split" (splitInto body 2)
  let threeWay := checkSplitRun "three-way split" (splitInto body 3)
  combineAssertions [whole, twoWay, threeWay]

/-! ## MP2 — framing diagnostics -/

/-- A body that carries no delimiter line for the boundary anywhere. -/
private def noDelimiterBody : String :=
  "Content-Type: application/json\r\n\r\n{\"data\":{\"hero\":{\"name\":\"Aria\"}},\"hasNext\":true}\r\n"

/-- A body whose part 1 header block runs into the next delimiter line without its blank line. -/
private def missingTerminatorBody : String :=
  s!"--{bodyBoundary}\r\n{partText initialPartJson}--{bodyBoundary}\r\nContent-Type: application/json\r\n--{bodyBoundary}\r\n"

/-- A body that ends inside part 1's payload, before the closing delimiter. -/
private def truncatedBody : String :=
  "--" ++ bodyBoundary ++ "\r\n" ++ partText initialPartJson ++ "--" ++ bodyBoundary ++ "\r\nContent-Type: application/json\r\n\r\n{\"incremental\":[{\"path\":[\"hero\"],\"data\":{\"bio\":\"archer\"}}],\"hasNext\":true}"

/-- The no-delimiter body is refused by `finish` with `badBoundary` naming the boundary. -/
private def checkBadBoundaryDiagnostic : Except String Unit := do
  let reader := GraphQL.Protocol.Multipart.Reader.initial bodyBoundary
  let (reader, payloads) ←
    match GraphQL.Protocol.Multipart.Reader.feed reader noDelimiterBody.toUTF8 with
    | .error error =>
      throw s!"no-delimiter body: feed refused before finish with {repr error}"
    | .ok result => pure result
  if !payloads.isEmpty then
    throw s!"no-delimiter body: feed emitted payloads {describePayloads payloads}"
  match GraphQL.Protocol.Multipart.Reader.finish reader with
  | .ok _ =>
    throw "no-delimiter body: finish accepted a body with no delimiter"
  | .error error =>
    let expected : GraphQL.Protocol.Multipart.FrameError :=
      .badBoundary s!"no delimiter for boundary '{bodyBoundary}' was found"
    if error != expected then
      throw s!"no-delimiter body: finish reported {repr error}, expected {repr expected}"

/-- The part 1 header block reaching the next delimiter line is refused with
`missingHeaderTerminator 1`. -/
private def checkMissingHeaderTerminatorDiagnostic : Except String Unit := do
  let reader := GraphQL.Protocol.Multipart.Reader.initial bodyBoundary
  match GraphQL.Protocol.Multipart.Reader.feed reader missingTerminatorBody.toUTF8 with
  | .ok _ =>
    throw "header without blank line: feed accepted a header block reaching a delimiter"
  | .error error =>
    let expected : GraphQL.Protocol.Multipart.FrameError := .missingHeaderTerminator 1
    if error != expected then
      throw s!"header without blank line: feed reported {repr error}, expected {repr expected}"

/-- A body ending inside part 1's payload is refused by `finish` with `truncated`. -/
private def checkTruncatedDiagnostic : Except String Unit := do
  let reader := GraphQL.Protocol.Multipart.Reader.initial bodyBoundary
  let (reader, _) ←
    match GraphQL.Protocol.Multipart.Reader.feed reader truncatedBody.toUTF8 with
    | .error error => throw s!"truncated body: feed refused before finish with {repr error}"
    | .ok result => pure result
  match GraphQL.Protocol.Multipart.Reader.finish reader with
  | .ok _ =>
    throw "truncated body: finish accepted a body ending inside part 1's payload"
  | .error error =>
    let expected : GraphQL.Protocol.Multipart.FrameError :=
      .truncated s!"the body ended inside part 1 before the closing delimiter for boundary '{bodyBoundary}'"
    if error != expected then
      throw s!"truncated body: finish reported {repr error}, expected {repr expected}"

/-- Actor: a Lean package consumer feeding malformed multipart framing bodies. Boundary:
`Reader.feed` and `Reader.finish` returning typed `FrameError` diagnostics. Outcome: a body with
no delimiter is `badBoundary` naming the boundary, a part header block reaching the next
delimiter without its blank line is `missingHeaderTerminator 1`, and a body ending inside part
1's payload is `truncated`. -/
private def checkFramingDiagnostics : Except String Unit :=
  combineAssertions
    [ checkBadBoundaryDiagnostic
    , checkMissingHeaderTerminatorDiagnostic
    , checkTruncatedDiagnostic ]

/-! ## MP3 — payload diagnostics -/

/-- A part payload that is not JSON. -/
private def notJsonPayload : String := "{\"data\": "

/-- A body whose initial part carries a non-JSON payload. -/
private def notJsonBody : String :=
  s!"--{bodyBoundary}\r\nContent-Type: application/json\r\n\r\n{notJsonPayload}\r\n--{bodyBoundary}--\r\n"

/-- A subsequent payload whose incremental entry carries no `path` member. -/
private def missingPathSubsequentJson : String :=
  "{\"incremental\":[{\"data\":{\"bio\":\"archer\"}}],\"hasNext\":false}"

/-- A body whose part 1 JSON does not decode as a subsequent payload. -/
private def malformedPayloadBody : String :=
  s!"--{bodyBoundary}\r\n{partText initialPartJson}--{bodyBoundary}\r\n{partText missingPathSubsequentJson}--{bodyBoundary}--\r\n"

/-- A non-JSON part payload is refused with `notJson` carrying the parse failure. -/
private def checkNotJsonDiagnostic : Except String Unit := do
  let expectedMessage ←
    match Json.parse notJsonPayload with
    | .error message => pure message
    | .ok _ => throw "the inline non-JSON payload unexpectedly parsed"
  let reader := GraphQL.Protocol.Multipart.Reader.initial bodyBoundary
  match GraphQL.Protocol.Multipart.Reader.feed reader notJsonBody.toUTF8 with
  | .ok (_, payloads) =>
    throw s!"non-JSON payload: feed accepted it and emitted {describePayloads payloads}"
  | .error error =>
    let expected : GraphQL.Protocol.Multipart.FrameError := .notJson expectedMessage
    if error != expected then
      throw s!"non-JSON payload: feed reported {repr error}, expected {repr expected}"

/-- A subsequent part whose JSON lacks a required member is refused with `malformedPayload`
carrying the decoder's message. -/
private def checkMalformedPayloadDiagnostic : Except String Unit := do
  let json ← parseJsonText "malformed subsequent part" missingPathSubsequentJson
  let expectedMessage ←
    match GraphQL.Incremental.decodeSubsequent json with
    | .error (.malformedPayload message) => pure message
    | .error error =>
      throw s!"malformed subsequent part: decodeSubsequent refused with {repr error}, expected malformedPayload"
    | .ok _ =>
      throw "malformed subsequent part: the inline JSON unexpectedly decoded"
  let reader := GraphQL.Protocol.Multipart.Reader.initial bodyBoundary
  match GraphQL.Protocol.Multipart.Reader.feed reader malformedPayloadBody.toUTF8 with
  | .ok (_, payloads) =>
    throw s!"malformed subsequent payload: feed accepted it and emitted {describePayloads payloads}"
  | .error error =>
    let expected : GraphQL.Protocol.Multipart.FrameError :=
      .malformedPayload expectedMessage
    if error != expected then
      throw s!"malformed subsequent payload: feed reported {repr error}, expected {repr expected}"

/-- Actor: a Lean package consumer feeding multipart bodies with malformed part payloads.
Boundary: `Reader.feed` returning typed `FrameError` diagnostics. Outcome: a non-JSON part payload
is `notJson` carrying the parse failure, and a subsequent payload that fails its positional
decoder is `malformedPayload` carrying the decoder's message. -/
private def checkPayloadDiagnostics : Except String Unit :=
  combineAssertions
    [ checkNotJsonDiagnostic
    , checkMalformedPayloadDiagnostic ]

/-! ## MP5 — byte-at-a-time feeding -/

/-- Actor: a Lean package consumer feeding the MP1 body one octet per `feed` call. Boundary:
`Reader.feed`, `Reader.finish`, `Reader.partCount`, `Reader.closed`, and `merge`. Outcome: the
finest chunking produces the identical payload sequence, accessor state, and merge result as the
unsplit body. -/
private def checkByteAtATime : Except String Unit := do
  let body : ByteArray := multipartBodyText.toUTF8
  let pieces : List ByteArray := body.toList.map fun byte => ByteArray.mk #[byte]
  checkSplitRun "byte-at-a-time" pieces

/-! ## Entry point -/

private def report (label : String) (result : Except String Unit) : IO Bool := do
  match result with
  | .ok () =>
    IO.println s!"ok   {label}"
    return true
  | .error message =>
    IO.println s!"FAIL {label}: {message}"
    return false

unsafe def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let orderedResult := checkOrderedPayloadsAndMerge
  let framingResult := checkFramingDiagnostics
  let payloadResult := checkPayloadDiagnostics
  let byteAtATimeResult := checkByteAtATime
  let orderedOk ← report "OrderedPayloadsAndMerge" orderedResult
  let framingOk ← report "FramingDiagnostics" framingResult
  let payloadOk ← report "PayloadDiagnostics" payloadResult
  let byteAtATimeOk ← report "ByteAtATimeFeeding" byteAtATimeResult
  if orderedOk && framingOk && payloadOk && byteAtATimeOk then
    IO.println "all multipart protocol checks passed"
  else
    IO.println "multipart protocol checks failed"
    IO.Process.exit 1
