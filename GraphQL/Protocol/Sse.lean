import Http.Value
import Lean.Data.Json
import GraphQL.Protocol.Http

/-!
# `GraphQL.Protocol.Sse`

The GraphQL SSE protocol core: the pure WHATWG `text/event-stream` framing, the typed subscription
events a GraphQL SSE stream carries, and the SSE-specific POST mapping.

`Parser` accepts the response body one piece at a time and yields the events each piece completes,
so a caller never holds the whole body in one place. Line termination is recognized on the raw
octets — a CRLF pair, a lone LF, and a lone CR all end a line, including when a CRLF pair is split
between two pieces — and a line is decoded only once its terminator has arrived, so a multi-byte
code point split between pieces decodes the same as the unsplit stream. A line that is not valid
UTF-8 is decoded lossily with U+FFFD replacements rather than refused. Only a CR- or LF-terminated
line is field-processed, so a final unterminated line never changes the reconnection state;
`Parser.finish` drops that line and discards an event that never met its blank line. A blank line
dispatches an event only when the block carried a data line, the event type defaults to `message`,
the block's data lines join with LF, and the event carries the reconnection state's last event ID
and retry value as they stand at dispatch.

`SubscriptionEvent` is the typed payload a GraphQL SSE stream carries: `next` with a response
envelope, `complete`, and `error` with a nonempty errors array. `encode` frames one as a
`text/event-stream` event and `decode` reads one back, refusing an unknown event type, a data
payload that is absent or not a GraphQL response, a `complete` event carrying data, and an `error`
event without errors. `Stream` is the pure state machine over those events: `Stream.step` applies
one decoded event and refuses any event after the stream has completed or failed,
`Stream.apply` decodes a framing event and steps in one call. Neither loops, and neither performs
IO.

`postRequest` maps a GraphQL request to the POST that opens an SSE stream. It reuses
`GraphQL.Protocol.Http.Request` and its JSON body, keeps the caller's endpoint exactly, and sends
`Accept: text/event-stream`; the generic JSON `postRequest` is left unchanged. There is no GET
mapping and no client: this module names no session, engine, or transport adapter, and a caller
hands the request to its own adapter, feeds the response pieces to `Parser.feed`, and decides what
to do with the reconnection state.
-/
namespace GraphQL.Protocol.Sse

open Lean (Json)

/-! ## Reconnection state -/

/-- The reconnection state a stream commits. `lastEventId` is the last event ID a terminated `id`
field set (a NUL-bearing value is ignored); a blank line does not change it. `retry` is the
reconnection time in milliseconds that a terminated numeric `retry` field named, or `none` until
the stream names one. This module never selects a default and never acts on the value. -/
structure State where
  /-- The last event ID the stream named with a terminated `id` field. -/
  lastEventId : String := ""
  /-- The reconnection time the stream named, in milliseconds. -/
  retry : Option Nat := none
deriving Repr, BEq, DecidableEq, Inhabited

/-- One dispatched event. `eventType` is the WHATWG event type; a block without an `event` field
dispatches as `message`. `data` joins the block's data lines with LF and carries no trailing LF.
`lastEventId` is the reconnection state's last event ID at dispatch, and `retry` the reconnection
time then in effect, so both an `id` line and a `retry` line round-trip through an event. -/
structure Event where
  /-- The event type, `message` when the block named none. -/
  eventType : String := "message"
  /-- The block's data lines joined with LF. -/
  data : String := ""
  /-- The reconnection state's last event ID at dispatch. -/
  lastEventId : String := ""
  /-- The reconnection time in effect at dispatch. -/
  retry : Option Nat := none
deriving Repr, BEq, DecidableEq, Inhabited

/-! ## The incremental parser -/

/-- The incremental event-stream parser. Start at `Parser.initial`, pass each piece of the
response body to `Parser.feed`, and close the stream with `Parser.finish`. The reconnection
`state` is readable and is updated by terminated `id` and `retry` lines; the block buffers stay
private because only the line and field rules in this module move them. -/
structure Parser where
  private mk ::
  /-- Raw octets of the current line while its terminator is still missing. Also holds a leading
  BOM whose three octets a piece boundary left undecided. -/
  private pending : ByteArray := .empty
  /-- Whether the stream may still begin with the leading UTF-8 BOM. -/
  private bomPending : Bool := true
  /-- Whether the last consumed octet was a CR that already ended a line, so a following LF is
  the second half of that CRLF rather than a blank line. -/
  private afterCR : Bool := false
  /-- The WHATWG data buffer, one entry per `data` field in the block. -/
  private dataLines : Array String := #[]
  /-- The WHATWG event type buffer. -/
  private eventTypeBuffer : String := ""
  /-- The reconnection state. -/
  state : State := {}

/-! ## UTF-8 decoding -/

/-- U+FFFD REPLACEMENT CHARACTER, emitted for each invalid maximal subpart. -/
private def replacementChar : Char := '\uFFFD'

/-- A continuation octet, `0x80` through `0xBF`. -/
private def isContinuationByte (b : UInt8) : Bool :=
  0x80 ≤ b && b ≤ 0xBF

/-- Decode a slice that `String.fromUTF8?` refused, replacing each invalid maximal subpart with
U+FFFD. A sequence that the slice ends in the middle of is an invalid maximal subpart and yields
one replacement, not a partial character. -/
private def decodeInvalidUTF8 (bytes : ByteArray) (start stop : Nat) : String :=
  go bytes stop start ""
where
  /-- Walk the bytes from `i`, appending each decoded character or replacement to `acc`. -/
  go (bytes : ByteArray) (stop : Nat) (i : Nat) (acc : String) : String :=
    if h : i < stop then
      let b := bytes.get! i
      if b < 0x80 then
        go bytes stop (i + 1) (acc.push (Char.ofNat b.toNat))
      else if b < 0xC2 then
        -- A stray continuation octet, or a `0xC0`/`0xC1` lead that only spells an overlong form.
        go bytes stop (i + 1) (acc.push replacementChar)
      else if b ≤ 0xDF then
        if h1 : i + 1 < stop then
          let b1 := bytes.get! (i + 1)
          if isContinuationByte b1 then
            let code := (b.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)
            go bytes stop (i + 2) (acc.push (Char.ofNat code))
          else
            -- The lead is its own maximal subpart; reprocess the refused octet.
            go bytes stop (i + 1) (acc.push replacementChar)
        else
          acc.push replacementChar
      else if b ≤ 0xEF then
        if h1 : i + 1 < stop then
          let b1 := bytes.get! (i + 1)
          if isContinuationByte b1 && !(b == 0xE0 && b1 < 0xA0) && !(b == 0xED && b1 > 0x9F) then
            if h2 : i + 2 < stop then
              let b2 := bytes.get! (i + 2)
              if isContinuationByte b2 then
                let code :=
                  (b.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)
                go bytes stop (i + 3) (acc.push (Char.ofNat code))
              else
                -- The lead and the accepted first continuation form the maximal subpart.
                go bytes stop (i + 2) (acc.push replacementChar)
            else
              acc.push replacementChar
          else
            go bytes stop (i + 1) (acc.push replacementChar)
        else
          acc.push replacementChar
      else if b ≤ 0xF4 then
        if h1 : i + 1 < stop then
          let b1 := bytes.get! (i + 1)
          if isContinuationByte b1 && !(b == 0xF0 && b1 < 0x90) && !(b == 0xF4 && b1 > 0x8F) then
            if h2 : i + 2 < stop then
              let b2 := bytes.get! (i + 2)
              if isContinuationByte b2 then
                if h3 : i + 3 < stop then
                  let b3 := bytes.get! (i + 3)
                  if isContinuationByte b3 then
                    let code :=
                      (b.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000
                        + (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)
                    go bytes stop (i + 4) (acc.push (Char.ofNat code))
                  else
                    go bytes stop (i + 3) (acc.push replacementChar)
                else
                  acc.push replacementChar
              else
                go bytes stop (i + 2) (acc.push replacementChar)
            else
              acc.push replacementChar
          else
            go bytes stop (i + 1) (acc.push replacementChar)
        else
          acc.push replacementChar
      else
        -- `0xF5` and above are not UTF-8 lead octets; each is its own maximal subpart.
        go bytes stop (i + 1) (acc.push replacementChar)
    else acc
  termination_by stop - i
  decreasing_by all_goals exact Nat.sub_lt_sub_left h (by omega)

/-- Decode `bytes[start..stop]` as UTF-8. A wholly valid slice takes the standard
`String.fromUTF8?` decode; a slice it refuses is decoded by `decodeInvalidUTF8`, which replaces
each invalid maximal subpart with U+FFFD. -/
private def decodeLine (bytes : ByteArray) (start stop : Nat) : String :=
  match String.fromUTF8? (bytes.extract start stop) with
  | some text => text
  | none => decodeInvalidUTF8 bytes start stop

/-! ## Line and field processing -/

/-- An ASCII digit, the only character a numeric `retry` value may contain. -/
private def isASCIIDigit (c : Char) : Bool :=
  '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat

/-- Interpret a `retry` field value as the integer the WHATWG rules name, or `none` when the
value is empty or carries a character outside the ASCII digits. -/
private def parseRetry (value : String) : Option Nat :=
  let digits := value.toList
  if digits.isEmpty then
    none
  else if digits.all isASCIIDigit then
    some (digits.foldl (fun total c => total * 10 + (c.toNat - '0'.toNat)) 0)
  else
    none

/-- Whether a decoded field value carries U+0000 NUL, which makes an `id` field be ignored. -/
private def containsNUL (value : String) : Bool :=
  value.toList.contains '\u0000'

/-- Apply one field name and value to the parser's block buffers and reconnection state. A field
name this module does not know, and an `id` carrying NUL, leave the parser unchanged. -/
private def processField (parser : Parser) (field value : String) : Parser × Array Event :=
  match field with
  | "data" => ({ parser with dataLines := parser.dataLines.push value }, #[])
  | "event" => ({ parser with eventTypeBuffer := value }, #[])
  | "id" =>
    if containsNUL value then
      (parser, #[])
    else
      ({ parser with state := { parser.state with lastEventId := value } }, #[])
  | "retry" =>
    match parseRetry value with
    | some time => ({ parser with state := { parser.state with retry := some time } }, #[])
    | none => (parser, #[])
  | _ => (parser, #[])

/-- Dispatch the block's buffers, as the WHATWG blank line does. A block with a data line yields
one event carrying the state's last event ID and retry value and clears both buffers; a block
without one dispatches no event. The reconnection state is not reset. -/
private def dispatch (parser : Parser) : Parser × Array Event :=
  if parser.dataLines.isEmpty then
    ({ parser with dataLines := #[], eventTypeBuffer := "" }, #[])
  else
    let event : Event :=
      { eventType := if parser.eventTypeBuffer.isEmpty then "message" else parser.eventTypeBuffer
        data := String.intercalate "\n" parser.dataLines.toList
        lastEventId := parser.state.lastEventId
        retry := parser.state.retry }
    ({ parser with dataLines := #[], eventTypeBuffer := "" }, #[event])

/-- Process one decoded line. A blank line dispatches; a line starting with a colon is a comment;
a line with a colon is a field name and a value whose single leading space is removed; any other
line is a field name with an empty value. -/
private def processLine (parser : Parser) (line : String) : Parser × Array Event :=
  if line.isEmpty then
    dispatch parser
  else if line.startsWith ":" then
    (parser, #[])
  else
    let chars := line.toList
    match chars.findIdx? (fun c => c == ':') with
    | some index =>
      let field := String.ofList (chars.take index)
      let rawValue := String.ofList (chars.drop (index + 1))
      let value := if rawValue.startsWith " " then (rawValue.drop 1).toString else rawValue
      processField parser field value
    | none => processField parser line ""

/-- Decode one line and process it, appending its event to the events already collected. -/
private def handleLine (parser : Parser) (bytes : ByteArray) (start stop : Nat)
    (events : Array Event) : Parser × Array Event :=
  let (parser, emitted) := processLine parser (decodeLine bytes start stop)
  (parser, events ++ emitted)

/-- Resolve the leading BOM at `bytes[offset..]` once enough octets are available. It returns the
position where line scanning starts, or `none` when the available octets are a proper prefix of
the BOM and more of it could arrive. -/
private def resolveBom (parser : Parser) (bytes : ByteArray) (offset : Nat) :
    Parser × Option Nat :=
  let available := bytes.size - offset
  if available == 0 then
    (parser, some offset)
  else if bytes.get! offset != 0xEF then
    ({ parser with bomPending := false }, some offset)
  else if available == 1 then
    (parser, none)
  else if bytes.get! (offset + 1) != 0xBB then
    ({ parser with bomPending := false }, some offset)
  else if available == 2 then
    (parser, none)
  else if bytes.get! (offset + 2) != 0xBF then
    ({ parser with bomPending := false }, some offset)
  else
    ({ parser with bomPending := false }, some (offset + 3))

/-- Scan `bytes` from `start`, processing each line as its terminator appears and keeping the
unterminated tail in `pending`. A CR that ends the buffer marks `afterCR`, so a following LF in
the next piece is swallowed as the second half of the same CRLF. -/
private def scanLines (parser : Parser) (bytes : ByteArray) (start : Nat) :
    Parser × Array Event :=
  go parser start start #[]
where
  /-- Walk from `i`, with `lineStart` the first octet of the line being read. -/
  go (parser : Parser) (lineStart : Nat) (i : Nat) (events : Array Event) :
      Parser × Array Event :=
    if h : i < bytes.size then
      let b := bytes.get! i
      if b == 0x0D then
        let (parser, events) := handleLine parser bytes lineStart i events
        if i + 1 < bytes.size then
          if bytes.get! (i + 1) == 0x0A then
            go parser (i + 2) (i + 2) events
          else
            go parser (i + 1) (i + 1) events
        else
          ({ parser with pending := .empty, afterCR := true }, events)
      else if b == 0x0A then
        let (parser, events) := handleLine parser bytes lineStart i events
        go parser (i + 1) (i + 1) events
      else
        go parser lineStart (i + 1) events
    else
      ({ parser with pending := bytes.extract lineStart bytes.size }, events)
  termination_by bytes.size - i
  decreasing_by all_goals exact Nat.sub_lt_sub_left h (by omega)

/-! ## The incremental parser API -/

namespace Parser

/-- The parser at the start of a stream: no bytes, empty block buffers, an empty reconnection
state, and the leading BOM still possible. -/
def initial : Parser := {}

/-- Feed one piece of the response body and return the parser with the events the piece
completed, in order. A piece that completes several events returns them in stream order. Octets
that end in the middle of a line or a BOM stay pending until the octets that complete them
arrive, and a trailing CR records that a LF at the start of the next piece belongs to the same
CRLF. An empty piece changes nothing. -/
def feed (parser : Parser) (bytes : ByteArray) : Parser × Array Event :=
  if bytes.isEmpty then
    (parser, #[])
  else
    -- A LF after a line-ending CR in the previous piece belongs to that CRLF.
    let (parser, skip) :=
      if parser.afterCR then
        if bytes.get! 0 == 0x0A then
          ({ parser with afterCR := false }, 1)
        else
          ({ parser with afterCR := false }, 0)
      else
        (parser, 0)
    -- A line split across pieces is joined from the pending octets and this piece.
    let combined := if parser.pending.isEmpty then bytes else parser.pending ++ bytes
    let offset := if parser.pending.isEmpty then skip else 0
    if parser.bomPending then
      match resolveBom parser combined offset with
      | (parser, none) =>
        ({ parser with pending := combined.extract offset combined.size }, #[])
      | (parser, some scanStart) =>
        scanLines { parser with pending := .empty } combined scanStart
    else
      scanLines parser combined offset

/-- End the stream. WHATWG discards an unterminated line and an event that lacks its blank line,
so no event is dispatched here and the reconnection state that the terminated lines set is
returned unchanged. The raw unterminated line is dropped before any decode or field processing. -/
def finish (parser : Parser) : Parser :=
  { parser with
      pending := .empty
      bomPending := false
      afterCR := false
      dataLines := #[]
      eventTypeBuffer := "" }

end Parser

/-! ## Serialization -/

/-- Serialize one event as a `text/event-stream` block: an `event:` line when the type is neither
empty nor the `message` default, an `id:` line when the event carries a last event ID, a `retry:`
line when it carries a reconnection time, one `data:` line per LF-separated line of the payload,
and the blank line that dispatches it. The precondition is a valid event: no CR or LF in the type
or id, no NUL in the id, and LF only as the payload's line separator. -/
def serialize (event : Event) : ByteArray :=
  let typeLine :=
    if event.eventType.isEmpty || event.eventType == "message" then
      ""
    else
      "event: " ++ event.eventType ++ "\n"
  let idLine :=
    if event.lastEventId.isEmpty then "" else "id: " ++ event.lastEventId ++ "\n"
  let retryLine :=
    match event.retry with
    | some time => "retry: " ++ toString time ++ "\n"
    | none => ""
  let dataLines := (event.data.splitOn "\n").map fun line => "data: " ++ line ++ "\n"
  String.toUTF8 (typeLine ++ idLine ++ retryLine ++ String.join dataLines ++ "\n")

/-! ## Typed subscription events -/

/-- The typed payload of one GraphQL SSE event. `next` carries a response envelope — partial data
together with any field errors — `complete` ends the stream, and `error` carries a response whose
errors array is nonempty. -/
inductive SubscriptionEvent where
  /-- One `next` payload: the response envelope's data, errors, and extensions. -/
  | next (response : GraphQL.Response.Response Json)
  /-- The stream completed. -/
  | complete
  /-- The stream failed, carrying the response envelope whose errors describe the failure. -/
  | error (response : GraphQL.Response.Response Json)
deriving BEq

/-- Why a framing event could not be read as a subscription event, or why the stream refused a
transition. -/
inductive SseError where
  /-- The event type is not `next`, `complete`, or `error`. -/
  | unsupportedEventType (eventType : String)
  /-- The event's data is absent, is not JSON, or does not decode as a GraphQL response. -/
  | malformedPayload (message : String)
  /-- A `complete` event carried a nonempty data payload. -/
  | completeCarriesData
  /-- An `error` event carried an empty errors array. -/
  | errorWithoutErrors
  /-- The stream already completed, so no further event is accepted. -/
  | eventAfterComplete
  /-- The stream already failed, so no further event is accepted. -/
  | eventAfterError
deriving Repr, BEq, DecidableEq

/-- Frame a subscription event. A `next` or `error` payload is the JSON response envelope; a
`complete` event carries no data. The framing event names no last event ID and no retry value, so
the stream's reconnection state is left to the caller. -/
def encode : SubscriptionEvent → Event
  | .next response =>
    { eventType := "next"
      data := (GraphQL.Protocol.Http.responseBody response).compress }
  | .complete => { eventType := "complete" }
  | .error response =>
    { eventType := "error"
      data := (GraphQL.Protocol.Http.responseBody response).compress }

/-- Read a framing event as a subscription event. The event type selects the payload: `next` and
`error` data must decode as a GraphQL response envelope, an `error` envelope must carry at least
one error, a `complete` event must carry no data, and any other event type is refused. The last
event ID and retry value the framing carried are the stream's reconnection state, not payload. -/
def decode (event : Event) : Except SseError SubscriptionEvent :=
  match event.eventType with
  | "next" =>
    match Json.parse event.data with
    | .error message => .error (.malformedPayload message)
    | .ok json =>
      match GraphQL.Response.decodeResponseJson json with
      | .error error => .error (.malformedPayload error.message)
      | .ok response => .ok (.next response)
  | "complete" =>
    if event.data.isEmpty then .ok .complete else .error .completeCarriesData
  | "error" =>
    match Json.parse event.data with
    | .error message => .error (.malformedPayload message)
    | .ok json =>
      match GraphQL.Response.decodeResponseJson json with
      | .error error => .error (.malformedPayload error.message)
      | .ok response =>
        if response.errors.isEmpty then .error .errorWithoutErrors
        else .ok (.error response)
  | other => .error (.unsupportedEventType other)

/-! ## Stream state machine -/

/-- Where a subscription stream stands: open, completed, or failed. Both `completed` and `failed`
are terminal. -/
inductive StreamState where
  /-- The stream may still deliver events. -/
  | open
  /-- The stream delivered `complete`. -/
  | completed
  /-- The stream delivered `error`. -/
  | failed
deriving Repr, BEq, DecidableEq, Inhabited

/-- The pure state of one subscription stream. -/
structure Stream where
  /-- The stream's current state. -/
  state : StreamState := .open
deriving Repr, BEq, DecidableEq, Inhabited

namespace Stream

/-- A stream that has received no event yet. -/
def initial : Stream := {}

/-- Apply one decoded event to the stream. A `next` leaves the stream open, `complete` finishes
it, and `error` fails it; any event after either terminal state is refused, so no payload is
silently accepted after the stream has ended. -/
def step (stream : Stream) (event : SubscriptionEvent) : Except SseError Stream :=
  match stream.state with
  | .completed => .error .eventAfterComplete
  | .failed => .error .eventAfterError
  | .open =>
    match event with
    | .next _ => .ok { stream with state := .open }
    | .complete => .ok { stream with state := .completed }
    | .error _ => .ok { stream with state := .failed }

/-- Decode one framing event and apply it, returning the advanced stream together with the
decoded event. The refusal names the malformed payload or the terminal transition that rejected
it. -/
def apply (stream : Stream) (event : Event) :
    Except SseError (Stream × SubscriptionEvent) := do
  let decoded ← decode event
  let advanced ← step stream decoded
  return (advanced, decoded)

end Stream

/-! ## The SSE-specific POST mapping -/

/-- The `text/event-stream` media type an SSE response is carried in, and the value this module
advertises in its `Accept` field. -/
def sseMediaType : String := "text/event-stream"

/-- The `Accept` field value that opens an SSE stream. -/
def accept : String := sseMediaType

/-- The headers a streaming POST carries: a JSON content type for the request body and an `Accept`
field naming only `text/event-stream`. Both values are fixed at construction, so the headers
cannot carry an injected field. -/
private def sseHeaders : Array _root_.Http.Header :=
  #[ _root_.Http.Header.ofValid "Content-Type" GraphQL.Protocol.Http.jsonMediaType (by decide),
    _root_.Http.Header.ofValid "Accept" sseMediaType (by decide) ]

/-- Map a GraphQL request to the POST that opens an SSE stream. The caller supplies the endpoint,
which this mapping keeps exactly, and the body is the same `GraphQL.Protocol.Http.requestJson`
compressed as the generic POST sends. The request advertises `Accept: text/event-stream`, so the
response it asks for is an event stream rather than a single JSON envelope. -/
def postRequest (url : _root_.Http.Url) (request : GraphQL.Protocol.Http.Request) :
    _root_.Http.Request :=
  { method := .post
    url := url
    headers := sseHeaders
    body := (GraphQL.Protocol.Http.requestJson request).compress.toUTF8 }

end GraphQL.Protocol.Sse
