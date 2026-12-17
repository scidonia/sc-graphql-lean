import Http.Value
import Lean.Data.Json
import GraphQL.Incremental
import GraphQL.Protocol.Http

/-!
# `GraphQL.Protocol.Multipart`

The multipart/mixed incremental-delivery framing core: the pure response-body reader that
extracts the boundary, parses each part's headers and JSON payload, and decodes those payloads
with the existing `GraphQL.Incremental` decoders.

Actor: a caller that receives an incremental GraphQL response body — whole, or one byte piece
at a time from a transport — and wants the decoded payload sequence. Boundary: the framing
reader and its typed `FrameError` diagnostics, the boundary extraction, the `merge`
convenience over `GraphQL.Incremental`, the multipart POST mapping, and response classification.
The module performs no IO and names no `Http.Session`, `Http.Engine`, or transport adapter: a
caller hands the body pieces to `Reader.feed` and closes the body with `Reader.finish`, or
passes a complete `Http.Response` to `readResponse`.

Framing follows RFC 2046 as the incremental-delivery profile uses it. The delimiter is CRLF
followed by `--` and the boundary, with the body's first delimiter allowed at offset 0 without a
leading CRLF. Transport padding (spaces and tabs) and the delimiter's trailing line ending are
skipped, and the close delimiter is the delimiter followed by `--`. Part headers are RFC
822-style name/value lines ended by a blank line; CRLF, LF, and lone CR all end a line. The bytes
between the header terminator and the next delimiter are the part payload, decoded as UTF-8,
parsed with `Json.parse`, and decoded with `GraphQL.Incremental.decodeInitial` for part 0 or
`GraphQL.Incremental.decodeSubsequent` for every later part. A delimiter, a header line, a UTF-8
sequence, or a JSON payload split across feed pieces parses identically to the unsplit body: the
reader keeps only the octets its state machine has not yet decided in its pending buffer.

Diagnostics are typed. A Content-Type whose essence is not `multipart/mixed` is `notMultipart`;
a missing or empty `boundary` parameter is `missingBoundary`; and a body that never frames a
first part with the named boundary is `badBoundary`. A part header block that reaches the next
delimiter without its blank line, or a body that ends inside a header block, is
`missingHeaderTerminator` carrying the part index. A body that ends inside a payload or before
the closing delimiter is `truncated`. A part payload that is not UTF-8 or not JSON is `notJson`,
and JSON that does not decode as the payload kind its position requires is `malformedPayload`
carrying the decode error's message.

`postRequest` maps a GraphQL request to the POST that opens a multipart incremental response. It
reuses `GraphQL.Protocol.Http.Request` and its JSON body, keeps the caller's endpoint exactly,
and sends `Accept: multipart/mixed`; the generic JSON `postRequest` is left unchanged.
`classifyResponse` judges a response for multipart incremental delivery by its Content-Type,
reporting a multipart response with its boundary, leaving every non-multipart response to the
JSON mapping, and reporting a multipart/mixed response without a usable boundary as malformed.
-/
namespace GraphQL.Protocol.Multipart

open Lean (Json)

/-- The multipart/mixed media type essence an incremental response is carried in. -/
def multipartMediaType : String := "multipart/mixed"

/-- The Accept field value that asks the endpoint for a multipart incremental response. -/
def accept : String := multipartMediaType

/-! ## Diagnostics -/

/-- Why a multipart response could not be framed or decoded. -/
inductive FrameError where
  /-- The response's Content-Type is not multipart/mixed; the carried value is the response's
  Content-Type field value, or the empty string when the response has no such field. -/
  | notMultipart (contentType : String)
  /-- The Content-Type names no boundary parameter, or names an empty one. -/
  | missingBoundary
  /-- The framing is wrong where a delimiter was required: the message names what was seen. -/
  | badBoundary (message : String)
  /-- Part `part`'s header block never reached its blank-line terminator. -/
  | missingHeaderTerminator (part : Nat)
  /-- The body ended before the closing delimiter. -/
  | truncated (message : String)
  /-- A part's payload is not JSON; the message carries the parse failure. -/
  | notJson (message : String)
  /-- A part's JSON does not decode as the payload kind its position requires. -/
  | malformedPayload (message : String)
deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Payloads -/

/-- One decoded part: the initial payload from part 0, a subsequent payload from every later
part, decoded with the existing `GraphQL.Incremental` decoders. -/
inductive Payload where
  /-- The initial payload carried by part 0. -/
  | initial (payload : GraphQL.Incremental.Initial)
  /-- A subsequent payload carried by any later part. -/
  | subsequent (payload : GraphQL.Incremental.Subsequent)
deriving BEq

/-- Fold decoded payloads through the existing ordered merge: `start` from the initial payload,
`apply` each subsequent in arrival order. A refused step reports its `MergeError`.

An empty sequence has no initial payload to start from, so it is refused with
`MergeError.malformedPayload`: a merge of no parts describes no document and has no payload to
name a malformed member of. A sequence whose first payload is a subsequent payload, or that
carries a second initial payload, is refused the same way. -/
def merge (payloads : Array Payload) :
    Except GraphQL.Incremental.MergeError GraphQL.Incremental.MergeState :=
  match payloads.toList with
  | [] => .error (.malformedPayload "the payload sequence has no initial payload")
  | .subsequent _ :: _ =>
    .error (.malformedPayload "the first payload is not an initial payload")
  | .initial initial :: rest =>
    rest.foldlM
      (fun state payload =>
        match payload with
        | .subsequent subsequent => GraphQL.Incremental.apply state subsequent
        | .initial _ =>
          .error (.malformedPayload "an initial payload cannot follow the first payload"))
      (GraphQL.Incremental.start initial)

/-! ## Boundary extraction -/

/-- Trim ASCII whitespace from both ends of a parameter name or value. -/
private def trimText (text : String) : String := text.trimAscii.toString

/-- Remove the surrounding double quotes from a media-type parameter value and unescape
backslash-escaped characters inside them. A value without surrounding double quotes is returned
unchanged. -/
private def unquoteParam (raw : String) : String :=
  let chars := raw.toList
  let startsQuote := chars.head? == some '"'
  let endsQuote := chars.reverse.head? == some '"'
  if chars.length >= 2 && startsQuote && endsQuote then
    let inner := (chars.drop 1).take (chars.length - 2)
    String.ofList (unescape inner)
  else raw
where
  /-- Drop the escape backslash before a quoted pair, keeping the escaped character. -/
  unescape : List Char → List Char
    | '\\' :: c :: rest => c :: unescape rest
    | ['\\'] => ['\\']
    | c :: rest => c :: unescape rest
    | [] => []

/-- One media-type parameter split at its first `=`, with the name lowercased and both sides
trimmed. A parameter without `=` is not a name/value pair. -/
private def parameterPair? (parameter : String) : Option (String × String) :=
  let chars := parameter.toList
  match chars.findIdx? (fun c => c == '=') with
  | none => none
  | some index =>
    let name := (trimText (String.ofList (chars.take index))).toLower
    let rawValue := trimText (String.ofList (chars.drop (index + 1)))
    some (name, rawValue)

/-- The first `boundary` parameter's value among the `;`-separated parameters, unquoted and
without rejecting an empty value; `none` when no parameter is named `boundary`. -/
private def extractBoundary (parameters : List String) : Option String :=
  parameters.findSome? fun parameter =>
    match parameterPair? parameter with
    | some (name, raw) => if name == "boundary" then some (unquoteParam raw) else none
    | none => none

/-- Extract the boundary parameter from a response's Content-Type: the essence must be
multipart/mixed (case-folded, parameters dropped, as `Http.responseMediaType?` compares), and a
quoted or unquoted `boundary` parameter must be present and nonempty. -/
def boundaryOf? (response : _root_.Http.Response) : Except FrameError String :=
  match response.header? "Content-Type" with
  | none => .error (.notMultipart "")
  | some value =>
    let parameters := value.splitOn ";"
    let essence := ((parameters.headD "").trimAscii.toString).toLower
    if essence != multipartMediaType then
      .error (.notMultipart value)
    else
      match extractBoundary (parameters.drop 1) with
      | some boundary =>
        if boundary.isEmpty then .error .missingBoundary else .ok boundary
      | none => .error .missingBoundary

/-! ## The reader -/

/-- Where the reader is in one multipart body. -/
private inductive Phase where
  /-- Before the first delimiter. -/
  | preamble
  /-- Reading one part's header lines until the blank line. -/
  | headers
  /-- Reading one part's payload bytes until the next delimiter. -/
  | payload
  /-- The closing delimiter has been consumed; remaining octets are epilogue. -/
  | closed
deriving BEq, DecidableEq

/-- The pull-style multipart reader. Start at `Reader.initial boundary`, pass each piece of the
response body to `Reader.feed`, and close with `Reader.finish`. A delimiter, a header line, or a
payload octet split between pieces is joined from the pending buffer exactly as `Sse.Parser`
joins lines, so arbitrary chunking parses the same as the unsplit body. The framing internals
are private to this module; the observable state is readable through `partCount` and `closed`. -/
structure Reader where
  private mk ::
  /-- The boundary whose delimiters frame the body. -/
  private boundary : String
  /-- Raw octets of the framing region the reader cannot yet decide. -/
  private pending : ByteArray := .empty
  /-- The reader's framing phase. -/
  private phase : Phase := .preamble
  /-- The current part's parsed header name/value pairs. -/
  private headers : Array (String × String) := #[]
  /-- The current part's payload bytes accumulated so far. -/
  private payloadBytes : ByteArray := .empty
  /-- The index of the current part, which is also the number of complete parts consumed. -/
  private partIndex : Nat := 0

/-- The reader at the start of a multipart body for `boundary`. -/
def Reader.initial (boundary : String) : Reader :=
  { boundary := boundary }

/-- The number of complete parts consumed so far. -/
def Reader.partCount (reader : Reader) : Nat :=
  reader.partIndex

/-- Whether the closing boundary has been consumed. -/
def Reader.closed (reader : Reader) : Bool :=
  match reader.phase with
  | .closed => true
  | _ => false

/-- The bytes of the dash-boundary: `--` followed by the boundary string. -/
private def dashBoundary (boundary : String) : ByteArray :=
  String.toUTF8 ("--" ++ boundary)

/-- The delimiter bytes inside the body: CRLF followed by the dash-boundary. -/
private def delimiterBytes (boundary : String) : ByteArray :=
  String.toUTF8 ("\r\n--" ++ boundary)

/-- Whether `bytes` carries `pattern` starting at `start`. -/
private def startsWithAt (bytes : ByteArray) (start : Nat) (pattern : ByteArray) : Bool :=
  if start + pattern.size > bytes.size then false
  else
    (List.range pattern.size).all fun i =>
      bytes.get! (start + i) == pattern.get! i

/-- Whether `byte` is horizontal transport padding: SP or HTAB. -/
private def isWSPByte (byte : UInt8) : Bool :=
  byte == 0x20 || byte == 0x09

/-- Locate the first delimiter in the preamble: the dash-boundary at absolute offset 0, or a
CRLF followed by the dash-boundary anywhere. Returns the match start and the position right
after the dash-boundary. -/
private def findPreambleDelimiter? (bytes : ByteArray) (dash : ByteArray) :
    Option (Nat × Nat) :=
  if startsWithAt bytes 0 dash then
    some (0, dash.size)
  else
    (List.range (bytes.size + 1)).findSome? fun i =>
      if i + 2 + dash.size <= bytes.size
          && bytes.get! i == 0x0D && bytes.get! (i + 1) == 0x0A
          && startsWithAt bytes (i + 2) dash then
        some (i, i + 2 + dash.size)
      else none

/-- Locate the first delimiter at or after `pos`: a CRLF followed by the dash-boundary. Returns
the position of the leading CRLF and the position right after the dash-boundary. -/
private def findPayloadDelimiter? (bytes : ByteArray) (pos : Nat) (dash : ByteArray) :
    Option (Nat × Nat) :=
  (List.range (bytes.size + 1)).findSome? fun i =>
    let startIndex := pos + i
    if startIndex + 2 + dash.size <= bytes.size
        && bytes.get! startIndex == 0x0D && bytes.get! (startIndex + 1) == 0x0A
        && startsWithAt bytes (startIndex + 2) dash then
      some (startIndex, startIndex + 2 + dash.size)
    else none

/-- The length of the longest suffix of `bytes[pos..]` that is a proper prefix of `pattern`,
which is how many octets the payload phase must keep undecided for the next piece. -/
private def suffixPrefixLength (bytes : ByteArray) (pos : Nat) (pattern : ByteArray) : Nat :=
  let available := bytes.size - pos
  let maxKeep := min available (pattern.size - 1)
  ((List.range (maxKeep + 1)).reverse.find? fun k =>
    if k == 0 then
      true
    else
      let base := bytes.size - k
      (List.range k).all fun d => bytes.get! (base + d) == pattern.get! d).getD 0

/-- Skip the horizontal transport padding at `start` and return the first non-padding position,
or `bytes.size` when the padding reaches the end. -/
private def skipWSPFrom (bytes : ByteArray) (start : Nat) : Nat :=
  go start
where
  /-- Walk from `i` past SP and HTAB octets. -/
  go (i : Nat) : Nat :=
    if h : i < bytes.size then
      if isWSPByte (bytes.get! i) then go (i + 1) else i
    else i
  termination_by bytes.size - i
  decreasing_by exact Nat.sub_lt_sub_left h (by omega)

/-- What follows a matched dash-boundary. -/
private inductive DelimiterTail where
  /-- The close delimiter `--` followed the dash-boundary. -/
  | close
  /-- An open delimiter line followed the dash-boundary; the next part starts at `next`. -/
  | open (next : Nat)
  /-- More octets are needed before the delimiter line can be classified. -/
  | needMore
  /-- The octets after the dash-boundary cannot form a delimiter line. -/
  | bad (message : String)

/-- Classify the octets right after a dash-boundary ending at `after`: either the close
delimiter's `--`, or transport padding followed by a line end (open delimiter), or a diagnostic
when the octets cannot form either. -/
private def resolveDelimiterTail (boundary : String) (bytes : ByteArray) (after : Nat) :
    DelimiterTail :=
  if after >= bytes.size then
    .needMore
  else if bytes.get! after == 0x2D then
    if after + 1 >= bytes.size then
      .needMore
    else if bytes.get! (after + 1) == 0x2D then
      .close
    else
      .bad s!"the delimiter for boundary '{boundary}' carries a single hyphen"
  else
    let j := skipWSPFrom bytes after
    if j >= bytes.size then
      .needMore
    else if bytes.get! j == 0x0D then
      if j + 1 >= bytes.size then
        .needMore
      else if bytes.get! (j + 1) == 0x0A then
        .open (j + 2)
      else
        .open (j + 1)
    else if bytes.get! j == 0x0A then
      .open (j + 1)
    else
      .bad s!"the delimiter for boundary '{boundary}' is followed by an unexpected octet"

/-- Whether `line` (without its line terminator) is a delimiter line: the dash-boundary followed
by either the close delimiter's `--` or transport padding, and then only transport padding. -/
private def isDelimiterLine (line : ByteArray) (dash : ByteArray) : Bool :=
  if line.size < dash.size then
    false
  else if !startsWithAt line 0 dash then
    false
  else
    let restSize := line.size - dash.size
    if restSize >= 2 && line.get! dash.size == 0x2D && line.get! (dash.size + 1) == 0x2D then
      (List.range (restSize - 2)).all fun i =>
        isWSPByte (line.get! (dash.size + 2 + i))
    else
      (List.range restSize).all fun i => isWSPByte (line.get! (dash.size + i))

/-- Find the end of the line at `pos`: CRLF, lone LF, or lone CR all end a line. A CR at the
very end of the available octets waits for the next piece in case the LF of a CRLF follows.
Returns the line's end offset and the position right after its terminator. -/
private def findLineEnd (bytes : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  go pos
where
  /-- Walk from `i` until a line terminator is complete. -/
  go (i : Nat) : Option (Nat × Nat) :=
    if h : i < bytes.size then
      let b := bytes.get! i
      if b == 0x0D then
        if i + 1 < bytes.size then
          if bytes.get! (i + 1) == 0x0A then some (i, i + 2)
          else some (i, i + 1)
        else none
      else if b == 0x0A then
        some (i, i + 1)
      else
        go (i + 1)
    else none
  termination_by bytes.size - i
  decreasing_by exact Nat.sub_lt_sub_left h (by omega)

/-- Decode header octets as text: valid UTF-8 decodes normally, and an invalid sequence keeps
one character per octet so header parsing never fails on non-text bytes. -/
private def decodeHeaderBytes (bytes : ByteArray) : String :=
  match String.fromUTF8? bytes with
  | some text => text
  | none => String.ofList (bytes.toList.map fun byte => Char.ofNat byte.toNat)

/-- Parse one header line into its trimmed name and value, splitting at the first colon. A line
without a colon is a name with an empty value. -/
private def parseHeaderLine (line : ByteArray) : String × String :=
  let text := decodeHeaderBytes line
  let chars := text.toList
  match chars.findIdx? (fun c => c == ':') with
  | some index =>
    let name := trimText (String.ofList (chars.take index))
    let value := trimText (String.ofList (chars.drop (index + 1)))
    (name, value)
  | none => (trimText text, "")

/-- The human-readable message of a merge error the decoders can report. -/
private def mergeErrorMessage : GraphQL.Incremental.MergeError → String
  | .malformedPayload message => message
  | .afterCompletion => "a subsequent payload arrived after the response completed"
  | .noSuchPath => "a path cannot be walked"
  | .notAnArray => "a stream entry's target is not an array"
  | .cannotSet => "a defer or stream entry cannot write at its path"

/-- Decode one part's payload octets: UTF-8, then JSON, then the payload kind its part index
requires — the initial payload from part 0 and a subsequent payload from every later part. -/
private def decodePart (partIndex : Nat) (bytes : ByteArray) : Except FrameError Payload :=
  match String.fromUTF8? bytes with
  | none => .error (.notJson "the part payload is not UTF-8")
  | some text =>
    match Json.parse text with
    | .error message => .error (.notJson message)
    | .ok json =>
      if partIndex == 0 then
        match GraphQL.Incremental.decodeInitial json with
        | .ok initial => .ok (.initial initial)
        | .error error => .error (.malformedPayload (mergeErrorMessage error))
      else
        match GraphQL.Incremental.decodeSubsequent json with
        | .ok subsequent => .ok (.subsequent subsequent)
        | .error error => .error (.malformedPayload (mergeErrorMessage error))

/-- The result of one state-machine step over the combined buffer. `parked` means the current
phase needs another piece before it can decide the octets at `pos`. -/
private structure Progress where
  reader : Reader
  pos : Nat
  emitted : Array Payload
  parked : Bool

/-- Complete the current part from `payload`: decode it, advance the part index, and either
close the reader or begin the next part's header block according to the delimiter kind. -/
private def completePart (reader : Reader) (payload : ByteArray) (emitted : Array Payload)
    (close : Bool) (nextPos : Nat) (bytes : ByteArray) : Except FrameError Progress :=
  match decodePart reader.partIndex payload with
  | .error error => .error error
  | .ok decoded =>
    let completed :=
      { reader with
        headers := #[]
        payloadBytes := .empty
        partIndex := reader.partIndex + 1 }
    let emitted := emitted.push decoded
    if close then
      .ok
        { reader := { completed with phase := .closed }
          pos := bytes.size
          emitted := emitted
          parked := true }
    else
      .ok
        { reader := { completed with phase := .headers }
          pos := nextPos
          emitted := emitted
          parked := false }

/-- Advance through the preamble until the first delimiter line. -/
private def stepPreamble (reader : Reader) (bytes : ByteArray) (pos : Nat)
    (emitted : Array Payload) : Except FrameError Progress :=
  let dash := dashBoundary reader.boundary
  match findPreambleDelimiter? bytes dash with
  | none =>
    .ok { reader := reader, pos := pos, emitted := emitted, parked := true }
  | some (_, afterDash) =>
    match resolveDelimiterTail reader.boundary bytes afterDash with
    | .needMore =>
      .ok { reader := reader, pos := pos, emitted := emitted, parked := true }
    | .bad message => .error (.badBoundary message)
    | .close =>
      .ok
        { reader := { reader with phase := .closed }
          pos := bytes.size
          emitted := emitted
          parked := true }
    | .open nextPos =>
      .ok
        { reader := { reader with phase := .headers, headers := #[], payloadBytes := .empty }
          pos := nextPos
          emitted := emitted
          parked := false }

/-- Advance through one part's header lines until the blank line that ends them. A delimiter
line reached before the blank line is a missing header terminator for the current part. -/
private def stepHeaders (reader : Reader) (bytes : ByteArray) (pos : Nat)
    (emitted : Array Payload) : Except FrameError Progress :=
  match findLineEnd bytes pos with
  | none =>
    .ok { reader := reader, pos := pos, emitted := emitted, parked := true }
  | some (lineEnd, nextPos) =>
    let line := bytes.extract pos lineEnd
    if line.isEmpty then
      .ok
        { reader := { reader with phase := .payload, payloadBytes := .empty }
          pos := nextPos
          emitted := emitted
          parked := false }
    else if isDelimiterLine line (dashBoundary reader.boundary) then
      .error (.missingHeaderTerminator reader.partIndex)
    else
      .ok
        { reader := { reader with headers := reader.headers.push (parseHeaderLine line) }
          pos := nextPos
          emitted := emitted
          parked := false }

/-- Advance through the current part's payload bytes until the next delimiter line. Bytes that
cannot yet be part of a delimiter are flushed into the payload buffer; only a suffix that could
still begin a delimiter stays in the pending buffer. -/
private def stepPayload (reader : Reader) (bytes : ByteArray) (pos : Nat)
    (emitted : Array Payload) : Except FrameError Progress :=
  let dash := dashBoundary reader.boundary
  match findPayloadDelimiter? bytes pos dash with
  | none =>
    let keep := suffixPrefixLength bytes pos (delimiterBytes reader.boundary)
    let flushStop := bytes.size - keep
    let payload := reader.payloadBytes ++ bytes.extract pos flushStop
    .ok
      { reader := { reader with payloadBytes := payload }
        pos := flushStop
        emitted := emitted
        parked := true }
  | some (matchStart, afterDash) =>
    let payload := reader.payloadBytes ++ bytes.extract pos matchStart
    match resolveDelimiterTail reader.boundary bytes afterDash with
    | .needMore =>
      .ok
        { reader := { reader with payloadBytes := payload }
          pos := matchStart
          emitted := emitted
          parked := true }
    | .bad message => .error (.badBoundary message)
    | .close =>
      completePart { reader with payloadBytes := payload } payload emitted true 0 bytes
    | .open nextPos =>
      completePart { reader with payloadBytes := payload } payload emitted false nextPos bytes

/-- Drive the state machine over `bytes` from `pos` until it either needs another piece or
reaches the closed phase, collecting the payloads each completed part produces. -/
private partial def run (reader : Reader) (bytes : ByteArray) (pos : Nat)
    (emitted : Array Payload) : Except FrameError (Reader × Nat × Array Payload) :=
  if reader.phase == .closed then
    .ok ({ reader with pending := .empty }, bytes.size, emitted)
  else
    let stepped : Except FrameError Progress :=
      match reader.phase with
      | .preamble => stepPreamble reader bytes pos emitted
      | .headers => stepHeaders reader bytes pos emitted
      | .payload => stepPayload reader bytes pos emitted
      | .closed =>
        .ok { reader := reader, pos := bytes.size, emitted := emitted, parked := true }
    match stepped with
    | .error error => .error error
    | .ok progress =>
      if progress.parked then
        .ok (progress.reader, progress.pos, progress.emitted)
      else
        run progress.reader bytes progress.pos progress.emitted

/-- Feed one piece of the response body: the reader with the payloads this piece completed, in
order. Part 0 decodes as an initial payload, every later part as a subsequent payload; a part
whose JSON is missing or of the wrong kind is a typed `FrameError`. Framing damage is a typed
`FrameError` naming the part. An empty piece changes nothing. -/
def Reader.feed (reader : Reader) (bytes : ByteArray) :
    Except FrameError (Reader × Array Payload) :=
  if bytes.isEmpty then
    .ok (reader, #[])
  else if reader.phase == .closed then
    .ok (reader, #[])
  else
    let combined := if reader.pending.isEmpty then bytes else reader.pending ++ bytes
    match run { reader with pending := .empty } combined 0 #[] with
    | .error error => .error error
    | .ok (next, pos, emitted) =>
      if next.phase == .closed then
        .ok ({ next with pending := .empty }, emitted)
      else
        .ok ({ next with pending := combined.extract pos combined.size }, emitted)

/-- Close the body: flush any final payloads and require the closing delimiter. A body that
ended in the preamble, mid-header, mid-payload, or before the closing boundary is refused with
`badBoundary`, `missingHeaderTerminator`, or `truncated`, never a silent partial read. -/
def Reader.finish (reader : Reader) : Except FrameError (Reader × Array Payload) :=
  match reader.phase with
  | .closed => .ok ({ reader with pending := .empty }, #[])
  | .preamble =>
    .error (.badBoundary s!"no delimiter for boundary '{reader.boundary}' was found")
  | .headers => .error (.missingHeaderTerminator reader.partIndex)
  | .payload =>
    .error
      (.truncated
        s!"the body ended inside part {reader.partIndex} before the closing delimiter for boundary '{reader.boundary}'")

/-- Read one whole response body in one call: `initial` from `boundaryOf?`, one `feed` of the
body, then `finish`. -/
def readResponse (response : _root_.Http.Response) : Except FrameError (Array Payload) := do
  let boundary ← boundaryOf? response
  let reader := Reader.initial boundary
  let (reader, first) ← Reader.feed reader response.body
  let (_, rest) ← Reader.finish reader
  return first ++ rest

/-! ## The multipart POST mapping -/

/-- The headers the incremental POST carries: the JSON content type the body uses and the
multipart Accept advertisement. Both values are fixed at construction, so the headers cannot
carry an injected field. -/
private def multipartHeaders : Array _root_.Http.Header :=
  #[ _root_.Http.Header.ofValid "Content-Type" GraphQL.Protocol.Http.jsonMediaType (by decide),
    _root_.Http.Header.ofValid "Accept" multipartMediaType (by decide) ]

/-- Map a GraphQL request to the POST that opens a multipart incremental response. The body is
exactly the generic POST's (`GraphQL.Protocol.Http.requestJson` compressed); only the Accept
advertisement differs. -/
def postRequest (url : _root_.Http.Url) (request : GraphQL.Protocol.Http.Request) :
    _root_.Http.Request :=
  { method := .post
    url := url
    headers := multipartHeaders
    body := (GraphQL.Protocol.Http.requestJson request).compress.toUTF8 }

/-! ## Response classification -/

/-- What an HTTP response is, judged for multipart incremental delivery. -/
inductive Classification where
  /-- A multipart/mixed response with a usable boundary; the boundary is supplied. -/
  | multipart (boundary : String)
  /-- Not a multipart response; the JSON mapping's `Http.classifyResponse` owns it. -/
  | other
  /-- A multipart/mixed essence whose boundary is missing or unusable. -/
  | malformed (message : String)
deriving Repr, BEq, DecidableEq

/-- Render a boundary-extraction refusal as the message `classifyResponse` reports. -/
private def boundaryErrorText : FrameError → String
  | .notMultipart contentType => s!"the response Content-Type '{contentType}' is not multipart/mixed"
  | .missingBoundary => "the multipart/mixed response names no boundary parameter"
  | .badBoundary message => message
  | .missingHeaderTerminator part => s!"part {part}'s header block has no terminator"
  | .truncated message => message
  | .notJson message => message
  | .malformedPayload message => message

/-- Judge a response for multipart incremental delivery by its Content-Type. A multipart/mixed
response with a usable boundary is `multipart`; every non-multipart response is `other` and is
left to `GraphQL.Protocol.Http`'s JSON classification; a multipart/mixed response whose boundary
is missing or unusable is `malformed`. -/
def classifyResponse (response : _root_.Http.Response) : Classification :=
  match boundaryOf? response with
  | .ok boundary => .multipart boundary
  | .error (.notMultipart _) => .other
  | .error error => .malformed (boundaryErrorText error)

end GraphQL.Protocol.Multipart
