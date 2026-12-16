import GraphQL.Incremental
import GraphQL.Protocol.Sse
import Http.Session.Pool
import Http.Sse
import TransportSse.Error

/-!
  One GraphQL SSE exchange over a caller-supplied pool.

  The pure cores own their halves of the protocol: `GraphQL.Protocol.Sse` decodes the typed
  `next`/`complete`/`error` events and steps the subscription stream, and `GraphQL.Incremental`
  decodes and merges the incremental payloads. The pinned `Http.Sse` parser owns the
  `text/event-stream` framing, and `Http.Session.Pool` owns the carrier. This module is the layer
  between them: it maps the GraphQL request onto the SSE POST, validates the response head the
  pooled route does not validate, and pulls one dispatched event at a time.

  A pull feeds the parser one line at a time, so the committed reconnection state never advances
  past the event being returned. The parser is fed only when a pull needs more input, and a piece
  that holds several events is kept whole with a position mark rather than copied. `close`
  abandons an incomplete exchange through the pooled stream handle; a stream that has already
  completed is left alone, and a close exception propagates to the caller.

  Both handles are operation-only records, like the pool's own stream: they carry the response
  head and the three operations, and no state a caller could reach around them. Every open is a
  fresh exchange. A caller that resumes passes the last event ID it read, and a caller that
  retries decides when to do so from the reconnection state the handle exposes; this module never
  sleeps, reconnects, or reads a clock.
-/
namespace TransportSse

open Lean (Json)

/-! ## The shared pull core -/

/-- The index just past the first CR or LF octet from `i`, or the end when no terminator
follows. A CRLF pair is split after its CR, so the parser observes the two octets in order and
swallows the LF as the second half of the same terminator. -/
private partial def firstLineEnd (bytes : ByteArray) (i : Nat) : Nat :=
  if i < bytes.size then
    let byte := bytes.get! i
    if byte == 0x0D || byte == 0x0A then i + 1 else firstLineEnd bytes (i + 1)
  else
    bytes.size

/-- The framing parser and the pooled exchange behind one handle, before a mode applies the
events. The parser is fed one line at a time and the current piece is kept whole with a position
mark, so a pull copies only the line it feeds. -/
private structure Pull (CarrierError : Type) where
  /-- The pooled exchange. `read?` delivers body pieces and `close` abandons the exchange. -/
  stream : Http.Session.Pool.Stream CarrierError
  /-- The event-stream parser and its committed reconnection state. -/
  parser : IO.Ref Http.Sse.Parser
  /-- The body piece currently being consumed. -/
  buffered : IO.Ref ByteArray
  /-- The first octet of `buffered` that has not been fed. -/
  position : IO.Ref Nat
  /-- Whether the exchange has completed, failed, or been closed. -/
  finished : IO.Ref Bool

/-- Read one dispatched event from the pooled stream. An event is returned as soon as the blank
line that dispatches it has been fed, so the parser's committed state is exactly the state at that
dispatch. A typed read failure is reported once and later pulls report completion; an exception
thrown by the stream propagates unchanged. A response that ends discards an unterminated line and
an event that lacks its blank line, as the parser's `finish` does. -/
private partial def Pull.nextEvent? (pull : Pull CarrierError) :
    IO (Except CarrierError (Option GraphQL.Protocol.Sse.Event)) := do
  if ← pull.finished.get then
    pure (.ok none)
  else
    let piece ← pull.buffered.get
    let start ← pull.position.get
    if start < piece.size then
      let stop := firstLineEnd piece start
      let line := piece.extract start stop
      if stop < piece.size then
        pull.position.set stop
      else
        -- The piece's last line is fed; drop the octets instead of keeping an empty tail.
        pull.buffered.set .empty
        pull.position.set 0
      let parser ← pull.parser.get
      let (parser, events) := parser.feed line
      pull.parser.set parser
      match events[0]? with
      | none => pull.nextEvent?
      | some event =>
        pure (.ok (some
          { eventType := event.eventType
            data := event.data
            lastEventId := event.lastEventId
            retry := parser.state.retry }))
    else
      match ← pull.stream.read? with
      | .error cause => do
          pull.finished.set true
          pure (.error cause)
      | .ok none => do
          pull.parser.modify (fun parser => parser.finish)
          pull.finished.set true
          pure (.ok none)
      | .ok (some (.trailers _)) => pull.nextEvent?
      | .ok (some (.data bytes)) => do
          pull.buffered.set bytes
          pull.position.set 0
          pull.nextEvent?

/-- The reconnection state the parser has committed, in the protocol core's own shape: the last
event ID a terminated `id` field set, and the reconnection time a terminated `retry` field named.
The two states carry the same two fields; this is the one conversion between them. -/
private def Pull.reconnection (pull : Pull CarrierError) :
    IO GraphQL.Protocol.Sse.State := do
  let state := (← pull.parser.get).state
  pure { lastEventId := state.lastEventId, retry := state.retry }

/-- Stop pulling. The pool's stream close abandons an incomplete exchange and is idempotent; a
completed stream is left alone. The mark is set first, so a later pull observes completion even
if the close raises. -/
private def Pull.close (pull : Pull CarrierError) : IO Unit := do
  pull.finished.set true
  pull.stream.close

/-- Stop pulling without abandoning the carrier: an incremental response ended through a
`complete` event or failed through an `error` event. The caller still closes the handle to release
the exchange. -/
private def Pull.finish (pull : Pull CarrierError) : IO Unit := do
  pull.buffered.set .empty
  pull.position.set 0
  pull.finished.set true

/-! ## Opening the exchange -/

/-- Remove leading and trailing spaces and tabs from a field value. A media type's base part is
compared after this trim; the characters are the field's optional whitespace. -/
private def trimOWS (value : String) : String :=
  let isOWS (c : Char) : Bool := c == ' ' || c == '\t'
  String.ofList ((value.toList.dropWhile isOWS).reverse.dropWhile isOWS).reverse

/-- The base media type of a Content-Type field value: the part before the first `;`, trimmed
and case-folded. Parameters such as the charset are ignored. -/
private def baseMediaType (value : String) : String :=
  match value.splitOn ";" with
  | [] => ""
  | base :: _ => (trimOWS base).toLower

/-- The response's first Content-Type value, or none when it carries no such field. -/
private def contentType? (head : Http.StreamResponse) : Option String :=
  match head.headers.find? (fun header => header.nameEq "Content-Type") with
  | none => none
  | some header => header.textValue?

/-- Refuse a response head that cannot carry a GraphQL event stream. The pooled stream route
hands back the head without interpreting it, so this check is the adapter's: a stream is opened
by a `200` response whose media type is `text/event-stream`. -/
private def checkHead (CarrierError : Type) (head : Http.StreamResponse) :
    Option (Error CarrierError) :=
  if head.status.code != 200 then
    some (.unexpectedStatus head.status)
  else
    let value := contentType? head
    if value.any (fun field => baseMediaType field == GraphQL.Protocol.Sse.sseMediaType) then
      none
    else
      some (.unexpectedContentType value)

/-- Add the caller's resume identifier to the mapped POST. A caller resumes with the last event ID
it read; the value is validated as a header, so a control character is refused rather than sent.
A response that ended without an `id` line leaves the caller passing `none`. -/
private def resumeRequest (CarrierError : Type) (request : Http.Request)
    (lastEventId : Option String) : Except (Error CarrierError) Http.Request :=
  match lastEventId with
  | none => .ok request
  | some id =>
    match Http.Request.withHeader? request "Last-Event-ID" id with
    | .ok request => .ok request
    | .error error => .error (.requestHeader error)

/-- Map the GraphQL request onto the SSE POST, optionally resumed, open one stream through the
pool, validate the head, and return the head with the shared pull core. The application headers,
including `Accept: text/event-stream`, come from `GraphQL.Protocol.Sse.postRequest`. -/
private def openPull {Connection CarrierError : Type}
    (pool : Http.Session.Pool Connection CarrierError)
    (url : Http.Url) (request : GraphQL.Protocol.Http.Request)
    (lastEventId : Option String) :
    IO (Except (Error CarrierError) (Http.StreamResponse × Pull CarrierError)) := do
  let mapped := GraphQL.Protocol.Sse.postRequest url request
  match resumeRequest CarrierError mapped lastEventId with
  | .error error => pure (.error error)
  | .ok mapped =>
    match ← Http.Session.Pool.sendStream pool mapped with
    | .error cause => pure (.error (.start cause))
    | .ok stream =>
      match checkHead CarrierError stream.head with
      | some error => do
          stream.close
          pure (.error error)
      | none => do
          let parser ← IO.mkRef Http.Sse.Parser.initial
          let buffered ← IO.mkRef (.empty : ByteArray)
          let position ← IO.mkRef 0
          let finished ← IO.mkRef false
          pure (.ok (stream.head, { stream, parser, buffered, position, finished }))

/-! ## The subscription mode -/

/-- One subscription stream: the response head and the operations a caller drives. `next?` pulls
the next typed `next`/`complete`/`error` event, `state` is the reconnection state committed at the
last pull, and `close` abandons an incomplete exchange. The operation-only record means a handle
cannot reach around the pool. -/
structure SubscriptionStream (CarrierError : Type) where
  /-- The response head, available before any body byte. -/
  head : Http.StreamResponse
  /-- Pull the next typed event: `some event` is the next dispatched event in stream order;
  `none` means the stream completed, failed, or an earlier pull returned a terminal event. A
  typed stream failure is reported once and later pulls report `none`; an exception propagates
  unchanged. -/
  next? : IO (Except (Error CarrierError)
    (Option GraphQL.Protocol.Sse.SubscriptionEvent))
  /-- The reconnection state committed by the parser. A pull that returns an event leaves the
  state at that event's dispatch, because the parser is fed one line at a time. Reading it pulls
  no byte. -/
  state : IO GraphQL.Protocol.Sse.State
  /-- Abandon an incomplete exchange. The carrier is not returned to the pool; a completed stream
  is left alone. Idempotent, and an exception propagates. -/
  close : IO Unit

/-- Open one GraphQL subscription stream over `pool`. The request is mapped with
`GraphQL.Protocol.Sse.postRequest`, so it carries `Accept: text/event-stream` and the GraphQL POST
body; a `some lastEventId` resumes a fresh exchange at that event ID. The response head is
validated here, because the pooled route hands it back uninterpreted: a status other than `200`
or a media type other than `text/event-stream` is a typed failure and no handle is returned.

The caller owns the returned handle, decides when to pull, and closes it when done. The adapter
never loops, sleeps, retries, or reconnects. -/
def openSubscription {Connection CarrierError : Type}
    (pool : Http.Session.Pool Connection CarrierError)
    (url : Http.Url) (request : GraphQL.Protocol.Http.Request)
    (lastEventId : Option String := none) :
    IO (Except (Error CarrierError) (SubscriptionStream CarrierError)) := do
  match ← openPull pool url request lastEventId with
  | .error error => pure (.error error)
  | .ok (head, pull) => do
      let stream ← IO.mkRef GraphQL.Protocol.Sse.Stream.initial
      pure (.ok {
        head
        next? := do
          match ← pull.nextEvent? with
          | .error cause => do
              pull.finish
              pure (.error (.read cause))
          | .ok none => pure (.ok none)
          | .ok (some event) =>
            match GraphQL.Protocol.Sse.Stream.apply (← stream.get) event with
            | .error error => do
                pull.finish
                pure (.error (.decode error))
            | .ok (advanced, decoded) => do
                stream.set advanced
                -- A terminal event ends the protocol stream. Stop pulling so a later pull
                -- reports completion instead of reading a finished carrier; the caller still
                -- owns the explicit close that releases it.
                match decoded with
                | .next _ => pure ()
                | .complete => pull.finish
                | .error _ => pull.finish
                pure (.ok (some decoded))
        state := pull.reconnection
        close := pull.close })

/-! ## The incremental mode -/

/-- Apply one dispatched event to the incremental state. The first `next` payload is the initial
result and starts the merge; each later `next` payload is a subsequent result and is merged in
delivery order. A `complete` event ends the stream and a peer `error` event is reported as the
failure it is; any other event type is refused. -/
private def applyIncremental (pull : Pull CarrierError)
    (merged : IO.Ref (Option GraphQL.Incremental.MergeState))
    (event : GraphQL.Protocol.Sse.Event) :
    IO (Except (Error CarrierError) (Option GraphQL.Incremental.MergeState)) := do
  match event.eventType with
  | "next" =>
    match Json.parse event.data with
    | .error message => do
        pull.finish
        pure (.error (.merge (.malformedPayload message)))
    | .ok json =>
      match ← merged.get with
      | some current =>
        match GraphQL.Incremental.decodeSubsequent json with
        | .error error => do
            pull.finish
            pure (.error (.merge error))
        | .ok subsequent =>
          match GraphQL.Incremental.apply current subsequent with
          | .error error => do
              pull.finish
              pure (.error (.merge error))
          | .ok advanced => do
              merged.set (some advanced)
              pure (.ok (some advanced))
      | none =>
        match GraphQL.Incremental.decodeInitial json with
        | .error error => do
            pull.finish
            pure (.error (.merge error))
        | .ok initial => do
            let started := GraphQL.Incremental.start initial
            merged.set (some started)
            pure (.ok (some started))
  | "complete" =>
    if event.data.isEmpty then do
      pull.finish
      pure (.ok none)
    else do
      pull.finish
      pure (.error (.decode .completeCarriesData))
  | "error" =>
    match Json.parse event.data with
    | .error message => do
        pull.finish
        pure (.error (.merge (.malformedPayload message)))
    | .ok json =>
      match GraphQL.Response.decodeResponseJson json with
      | .error error => do
          pull.finish
          pure (.error (.merge (.malformedPayload error.message)))
      | .ok response => do
          pull.finish
          pure (.error (.streamError response))
  | other => do
      pull.finish
      pure (.error (.decode (.unsupportedEventType other)))

/-- One incremental response: the response head and the operations a caller drives. `next?` pulls
the next applied merge state, `state` is the reconnection state committed at the last pull, and
`close` abandons an incomplete exchange. -/
structure IncrementalStream (CarrierError : Type) where
  /-- The response head, available before any body byte. -/
  head : Http.StreamResponse
  /-- Pull the next merge state: every payload advances it, so the returned state is the document
  with that payload applied. `none` means the stream delivered `complete`, ended, or an earlier
  pull reported a failure. -/
  next? : IO (Except (Error CarrierError)
    (Option GraphQL.Incremental.MergeState))
  /-- The reconnection state committed by the parser, at the event the last pull returned. -/
  state : IO GraphQL.Protocol.Sse.State
  /-- Abandon an incomplete exchange. A completed stream is left alone. Idempotent, and an
  exception propagates. -/
  close : IO Unit

/-- Open one GraphQL incremental response over `pool`: an ordinary GraphQL POST whose
`Accept: text/event-stream` response carries the `@defer`/`@stream` payloads. A `some lastEventId`
resumes a fresh exchange at that event ID. The head validation is the same as the subscription
mode's.

Each `next` payload is decoded with `GraphQL.Incremental.decodeInitial` for the first and
`decodeSubsequent` for the rest, then merged with `GraphQL.Incremental.apply` in delivery order,
so partial data and indexed error paths are preserved. The caller owns the handle, decides when to
pull, and closes it when done. -/
def openIncremental {Connection CarrierError : Type}
    (pool : Http.Session.Pool Connection CarrierError)
    (url : Http.Url) (request : GraphQL.Protocol.Http.Request)
    (lastEventId : Option String := none) :
    IO (Except (Error CarrierError) (IncrementalStream CarrierError)) := do
  match ← openPull pool url request lastEventId with
  | .error error => pure (.error error)
  | .ok (head, pull) => do
      let merged ← IO.mkRef (none : Option GraphQL.Incremental.MergeState)
      pure (.ok {
        head
        next? := do
          match ← pull.nextEvent? with
          | .error cause => do
              pull.finish
              pure (.error (.read cause))
          | .ok none => pure (.ok none)
          | .ok (some event) => applyIncremental pull merged event
        state := pull.reconnection
        close := pull.close })

end TransportSse
