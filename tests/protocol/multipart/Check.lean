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

/-! ## MP4 — HTTP request mapping and response classification -/

/-- An inline document naming one query operation with one variable. -/
private def mappingDocument : GraphQL.Language.Document :=
  { definitions :=
      [ .operation
          { operationType := .query
            name := some "Hero"
            variableDefinitions :=
              [ { name := "id"
                  typeRef := .nonNull (.named "ID")
                  defaultValue := none
                  directives := [] } ]
            directives := []
            selectionSet :=
              [ .field none "hero" [{ name := "id", value := .variable "id" }] [] none ] } ] }

/-- The request the consumer submits: a document plus a nonempty operation name, variables, and
extensions. -/
private def mappingRequest : GraphQL.Protocol.Http.Request :=
  { document := mappingDocument
    operationName := some "Hero"
    variables := some (Json.mkObj [("id", Json.str "42")])
    extensions := some (Json.mkObj [("trace", Json.str "abc")]) }

/-- A distinct endpoint the mapping must carry unchanged. -/
private def mappingEndpoint : _root_.Http.Url :=
  { scheme := "https", host := "api.example.test", port := some 8443, path := "/graphql" }

/-- The parsed value of the first header with the given name. -/
private def mappingHeaderValue? (headers : Array _root_.Http.Header) (name : String) :
    Option String :=
  (headers.find? fun header => header.nameEq name).bind fun header => header.textValue?

/-- Require a header parsed by name to carry the expected value. -/
private def expectMappingHeader (headers : Array _root_.Http.Header) (name expected : String) :
    Except String Unit :=
  match mappingHeaderValue? headers name with
  | none => .error s!"the multipart request carries no {name} header"
  | some value =>
    if value == expected then .ok ()
    else .error s!"the multipart {name} was {value}, expected {expected}"

/-- The multipart request carries the POST method, the endpoint unchanged, exactly the generic
POST's body bytes, and exactly two headers: `Accept` bound to the multipart media type and
`Content-Type` bound to the JSON media type, with the generic POST's `acceptPreference` absent. -/
private def checkMappingRequestAndHeaders : Except String Unit := do
  let sent := GraphQL.Protocol.Multipart.postRequest mappingEndpoint mappingRequest
  let generic := GraphQL.Protocol.Http.postRequest mappingEndpoint mappingRequest
  if sent.method != .post then
    throw s!"method was {sent.method.toString}, expected POST"
  if sent.url != mappingEndpoint then
    throw s!"url was {sent.url.render}, expected {mappingEndpoint.render}"
  if sent.body != generic.body then
    throw s!"the multipart body ({sent.body.size} bytes) was not byte-identical to the generic POST body ({generic.body.size} bytes)"
  if sent.headers.size != 2 then
    throw s!"the multipart request carries {sent.headers.size} headers, expected exactly Accept and Content-Type"
  expectMappingHeader sent.headers "Accept" "multipart/mixed"
  expectMappingHeader sent.headers "Accept" GraphQL.Protocol.Multipart.multipartMediaType
  expectMappingHeader sent.headers "Content-Type" "application/json"
  expectMappingHeader sent.headers "Content-Type" GraphQL.Protocol.Http.jsonMediaType
  if mappingHeaderValue? sent.headers "Accept" == some GraphQL.Protocol.Http.acceptPreference then
    throw "the multipart request carries the generic POST's acceptPreference Accept header"

/-- A `Content-Type: multipart/mixed; boundary="-"` response header. -/
private def quotedBoundaryContentType : _root_.Http.Header :=
  _root_.Http.Header.ofValid "Content-Type" "multipart/mixed; boundary=\"-\"" (by decide)

/-- A `Content-Type: application/json` response header. -/
private def jsonContentType : _root_.Http.Header :=
  _root_.Http.Header.ofValid "Content-Type" "application/json" (by decide)

/-- A `Content-Type: multipart/mixed` response header with no boundary parameter. -/
private def missingBoundaryContentType : _root_.Http.Header :=
  _root_.Http.Header.ofValid "Content-Type" "multipart/mixed" (by decide)

/-- A `Content-Type: multipart/mixed; boundary=""` response header. -/
private def emptyBoundaryContentType : _root_.Http.Header :=
  _root_.Http.Header.ofValid "Content-Type" "multipart/mixed; boundary=\"\"" (by decide)

/-- One response carrying the given headers and an empty body. -/
private def responseWithHeaders (headers : Array _root_.Http.Header) : _root_.Http.Response :=
  { status := { code := 200 }, headers := headers, body := .empty }

/-- A response with `Content-Type: multipart/mixed; boundary="-"` classifies as
`Classification.multipart` carrying the unquoted boundary. -/
private def checkQuotedBoundaryClassification : Except String Unit := do
  let response := responseWithHeaders #[quotedBoundaryContentType]
  match GraphQL.Protocol.Multipart.classifyResponse response with
  | .multipart boundary =>
    if boundary != "-" then
      throw s!"quoted boundary: the classification carried boundary {repr boundary}, expected \"-\""
  | .other =>
    throw "quoted boundary: the multipart response classified as other"
  | .malformed message =>
    throw s!"quoted boundary: the multipart response classified as malformed: {message}"

/-- A response with `Content-Type: application/json` or with no `Content-Type` header classifies
as `Classification.other`. -/
private def checkNonMultipartClassifications : Except String Unit := do
  let jsonResponse := responseWithHeaders #[jsonContentType]
  let jsonClassified : Except String Unit :=
    match GraphQL.Protocol.Multipart.classifyResponse jsonResponse with
    | .other => .ok ()
    | .multipart boundary =>
      .error s!"application/json response: classified as multipart with boundary {repr boundary}"
    | .malformed message =>
      .error s!"application/json response: classified as malformed: {message}"
  let absentResponse := responseWithHeaders #[]
  let absentClassified : Except String Unit :=
    match GraphQL.Protocol.Multipart.classifyResponse absentResponse with
    | .other => .ok ()
    | .multipart boundary =>
      .error s!"no Content-Type response: classified as multipart with boundary {repr boundary}"
    | .malformed message =>
      .error s!"no Content-Type response: classified as malformed: {message}"
  combineAssertions [jsonClassified, absentClassified]

/-- A `multipart/mixed` response whose `boundary` parameter is missing or empty classifies as the
`Classification.malformed` constructor. -/
private def checkMalformedClassifications : Except String Unit := do
  let missingBoundary := responseWithHeaders #[missingBoundaryContentType]
  let missingClassified : Except String Unit :=
    match GraphQL.Protocol.Multipart.classifyResponse missingBoundary with
    | .malformed _ => .ok ()
    | .other => .error "missing boundary: the multipart response classified as other"
    | .multipart boundary =>
      .error s!"missing boundary: classified as multipart with boundary {repr boundary}"
  let emptyBoundary := responseWithHeaders #[emptyBoundaryContentType]
  let emptyClassified : Except String Unit :=
    match GraphQL.Protocol.Multipart.classifyResponse emptyBoundary with
    | .malformed _ => .ok ()
    | .other => .error "empty boundary: the multipart response classified as other"
    | .multipart boundary =>
      .error s!"empty boundary: classified as multipart with boundary {repr boundary}"
  combineAssertions [missingClassified, emptyClassified]

/-- Actor: a Lean package consumer holding a `GraphQL.Protocol.Http.Request` and an `Http.Response`,
calling the multipart mapping's public surface. Boundary: `Multipart.postRequest`,
`Classification`, and `classifyResponse`. Outcome: the multipart POST advertises the multipart
media type in `Accept` while carrying the generic POST's body bytes and no `acceptPreference`
header, and a response's `Content-Type` classifies as `multipart` with the unquoted boundary,
`other` when not multipart, and `malformed` when the multipart essence names no usable
boundary. -/
private def checkMappingAndClassification : Except String Unit :=
  combineAssertions
    [ checkMappingRequestAndHeaders
    , checkQuotedBoundaryClassification
    , checkNonMultipartClassifications
    , checkMalformedClassifications ]

/-! ## MP6 — whole-body convenience and accept constant -/

/-- One response carrying the quoted-boundary multipart Content-Type and the given body bytes. -/
private def responseWithMultipartBody (body : ByteArray) : _root_.Http.Response :=
  { status := { code := 200 }, headers := #[quotedBoundaryContentType], body := body }

/-- The composition `readResponse` must equal: boundary extraction, reader initialisation, one
`feed` of the whole body, then `finish`. -/
private def readResponseByComposition (response : _root_.Http.Response) :
    Except GraphQL.Protocol.Multipart.FrameError (Array GraphQL.Protocol.Multipart.Payload) := do
  let boundary ← GraphQL.Protocol.Multipart.boundaryOf? response
  let reader := GraphQL.Protocol.Multipart.Reader.initial boundary
  let (reader, first) ← GraphQL.Protocol.Multipart.Reader.feed reader response.body
  let (_, rest) ← GraphQL.Protocol.Multipart.Reader.finish reader
  return first ++ rest

/-- `readResponse` over the MP1 response returns the composition's payload array and the same
merge state. -/
private def checkReadResponseMatchesComposition : Except String Unit := do
  let response := responseWithMultipartBody multipartBodyText.toUTF8
  let composed ←
    match readResponseByComposition response with
    | .ok payloads => pure payloads
    | .error error => throw s!"composition refused the MP1 response with {repr error}"
  let read ←
    match GraphQL.Protocol.Multipart.readResponse response with
    | .ok payloads => pure payloads
    | .error error => throw s!"readResponse refused the MP1 response with {repr error}"
  if read != composed then
    throw s!"readResponse returned {describePayloads read}, composition returned {describePayloads composed}"
  let composedState ←
    match GraphQL.Protocol.Multipart.merge composed with
    | .ok state => pure state
    | .error error => throw s!"merge of the composition refused with {repr error}"
  let readState ←
    match GraphQL.Protocol.Multipart.merge read with
    | .ok state => pure state
    | .error error => throw s!"merge of readResponse refused with {repr error}"
  if readState != composedState then
    throw "merge of readResponse produced a different state than merge of the composition"

/-- `readResponse` over the truncated MP1 response refuses with the same `FrameError` the
composition refuses with, and that error is `truncated`. -/
private def checkReadResponseTruncatedParity : Except String Unit := do
  let response := responseWithMultipartBody truncatedBody.toUTF8
  let read := GraphQL.Protocol.Multipart.readResponse response
  let composed := readResponseByComposition response
  match read, composed with
  | .error readError, .error composedError =>
    if readError != composedError then
      throw s!"readResponse refused with {repr readError}, composition refused with {repr composedError}"
    match readError with
    | .truncated _ => pure ()
    | _ => throw s!"both entry points refused with {repr readError}, expected truncated"
  | .ok readPayloads, .ok composedPayloads =>
    throw s!"both accepted the truncated body: readResponse {describePayloads readPayloads}, composition {describePayloads composedPayloads}"
  | .ok readPayloads, .error composedError =>
    throw s!"readResponse accepted the truncated body as {describePayloads readPayloads}, composition refused with {repr composedError}"
  | .error readError, .ok composedPayloads =>
    throw s!"readResponse refused the truncated body with {repr readError}, composition accepted it as {describePayloads composedPayloads}"

/-- `accept` equals `multipartMediaType` and equals the parsed `Accept` value `postRequest`
writes for the fixed mapping request. -/
private def checkAcceptBinding : Except String Unit := do
  let accepted := GraphQL.Protocol.Multipart.accept
  if accepted != GraphQL.Protocol.Multipart.multipartMediaType then
    throw s!"accept was {repr accepted}, multipartMediaType was {repr GraphQL.Protocol.Multipart.multipartMediaType}"
  let sent := GraphQL.Protocol.Multipart.postRequest mappingEndpoint mappingRequest
  match mappingHeaderValue? sent.headers "Accept" with
  | none => throw "the multipart POST carries no Accept header"
  | some wire =>
    if accepted != wire then
      throw s!"accept was {repr accepted}, the postRequest Accept header was {repr wire}"

/-- Actor: a Lean package consumer holding a complete `Http.Response` and the mapping's public
constants. Boundary: `Multipart.readResponse` and `Multipart.accept`, bound against the
`boundaryOf?` + `Reader.initial`/`feed`/`finish` composition and against the wire `Accept` value
`postRequest` writes. Outcome: `readResponse` over the MP1 response yields the composition's
payload array and merge state, refuses a truncated body with the composition's same `truncated`
`FrameError`, and `accept` equals `multipartMediaType` and the POST's parsed `Accept` value. -/
private def checkReadResponseAndAccept : Except String Unit :=
  combineAssertions
    [ checkReadResponseMatchesComposition
    , checkReadResponseTruncatedParity
    , checkAcceptBinding ]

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
  let mappingResult := checkMappingAndClassification
  let readResponseResult := checkReadResponseAndAccept
  let orderedOk ← report "OrderedPayloadsAndMerge" orderedResult
  let framingOk ← report "FramingDiagnostics" framingResult
  let payloadOk ← report "PayloadDiagnostics" payloadResult
  let byteAtATimeOk ← report "ByteAtATimeFeeding" byteAtATimeResult
  let mappingOk ← report "HttpMappingAndClassification" mappingResult
  let readResponseOk ← report "ReadResponseAndAccept" readResponseResult
  if orderedOk && framingOk && payloadOk && byteAtATimeOk && mappingOk && readResponseOk then
    IO.println "all multipart protocol checks passed"
  else
    IO.println "multipart protocol checks failed"
    IO.Process.exit 1
