/-
  One GraphQL SSE exchange over a caller-supplied LeanIn HTTP client.

  The pure cores own their halves of the protocol: `GraphQL.Protocol.Sse` decodes the typed
  `next`/`complete`/`error` events and steps the subscription stream, and `GraphQL.Incremental`
  decodes and merges the incremental payloads. `Http.Sse` owns the `text/event-stream` framing,
  and `TransportLeanin.Client` owns the carrier through `Client.openStream`, whose `.streaming`
  response delivers the head, body pieces, trailers, and end in order. This module is the layer
  between them: it maps the GraphQL request onto the SSE POST, validates the response head the
  streaming route does not validate, and pulls one dispatched event at a time.

  A pull feeds the parser one line at a time, so the committed reconnection state never advances
  past the event being returned. The parser is fed only when a pull needs more input, and a piece
  that holds several events is kept whole with a position mark rather than copied. `close` cancels
  the carrier stream through its handle; a stream whose protocol already completed is left open
  until the caller's explicit close releases it.

  Both handles are operation-only records, like the client's own stream handle: they carry the
  response head and the three operations, and no state a caller could reach around them. Every
  open is a fresh exchange. A caller that resumes passes the last event ID it read, and a caller
  that retries decides when to do so from the reconnection state the handle exposes; this module
  never sleeps, reconnects, or reads a clock. All operations are `LeanIn.Task.Async` and run on
  the client's owner lane.
-/
import GraphQL.Incremental
import GraphQL.Protocol.Sse
import Http.Session
import Http.Session.Transport
import Http.Sse
import LeanIn.Task.Basic
import TransportLeanin.Client
import TransportSse.Error

namespace TransportSse

open Lean (Json)

/-- A stream invariant the adapter relies on was violated; the detail says which one. The
streaming route's policy failure vocabulary carries an adapter-failure class, so an absent or
unexpected stream event is reported typed rather than as an unstructured exception. -/
private def invariantFailure (detail : String) :
    Http.Session.StreamPolicyFailure TransportLeanin.Client.Error :=
  .stream (.adapterFailure detail)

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

/-- The framing parser and the client stream behind one handle, before a mode applies the
events. The parser is fed one line at a time and the current piece is kept whole with a position
mark, so a pull copies only the line it feeds. -/
private structure Pull where
  /-- The streaming exchange. `next?` delivers head, body pieces, trailers, and end; `cancel`
  releases the exchange. -/
  stream : TransportLeanin.Client.StreamHandle
  /-- The event-stream parser and its committed reconnection state. -/
  parser : IO.Ref Http.Sse.Parser
  /-- The body piece currently being consumed. -/
  buffered : IO.Ref ByteArray
  /-- The first octet of `buffered` that has not been fed. -/
  position : IO.Ref Nat
  /-- Whether the exchange has completed, failed, or been closed. -/
  finished : IO.Ref Bool

/-- Read one dispatched event from the client stream. An event is returned as soon as the blank
line that dispatches it has been fed, so the parser's committed state is exactly the state at that
dispatch. A typed stream failure is reported once and later pulls report completion; an exception
thrown by the stream propagates unchanged. A response that ends discards an unterminated line and
an event that lacks its blank line, as the parser's `finish` does. -/
private partial def Pull.nextEvent? (pull : Pull) :
    LeanIn.Task.Async
      (Except (Http.Session.StreamPolicyFailure TransportLeanin.Client.Error)
        (Option GraphQL.Protocol.Sse.Event)) := do
  if ← LeanIn.Task.Async.ofIO pull.finished.get then
    pure (.ok none)
  else
    let piece ← LeanIn.Task.Async.ofIO pull.buffered.get
    let start ← LeanIn.Task.Async.ofIO pull.position.get
    if start < piece.size then
      let stop := firstLineEnd piece start
      let line := piece.extract start stop
      LeanIn.Task.Async.ofIO do
        if stop < piece.size then
          pull.position.set stop
        else
          -- The piece's last line is fed; drop the octets instead of keeping an empty tail.
          pull.buffered.set .empty
          pull.position.set 0
      let parser ← LeanIn.Task.Async.ofIO pull.parser.get
      let (parser, events) := parser.feed line
      LeanIn.Task.Async.ofIO (pull.parser.set parser)
      match events[0]? with
      | none => pull.nextEvent?
      | some event =>
        pure (.ok (some
          { eventType := event.eventType
            data := event.data
            lastEventId := event.lastEventId
            retry := parser.state.retry }))
    else
      match ← pull.stream.next? with
      | .error failure => do
          LeanIn.Task.Async.ofIO (pull.finished.set true)
          pure (.error failure)
      | .ok none => do
          LeanIn.Task.Async.ofIO do
            let parser ← pull.parser.get
            pull.parser.set parser.finish
            pull.finished.set true
          pure (.ok none)
      | .ok (some (.trailers _)) => pull.nextEvent?
      | .ok (some (.data bytes)) => do
          LeanIn.Task.Async.ofIO do
            pull.buffered.set bytes
            pull.position.set 0
          pull.nextEvent?
      | .ok (some (.head _)) => do
          LeanIn.Task.Async.ofIO (pull.finished.set true)
          pure (.error (invariantFailure
            "the stream delivered a response head after its first event"))
      | .ok (some (.piece _)) => do
          LeanIn.Task.Async.ofIO (pull.finished.set true)
          pure (.error (invariantFailure
            "the stream delivered a duplex piece on a streaming response"))
      | .ok (some (.message _)) => do
          LeanIn.Task.Async.ofIO (pull.finished.set true)
          pure (.error (invariantFailure
            "the stream delivered a subscription message on a streaming response"))
      | .ok (some .end) => do
          LeanIn.Task.Async.ofIO do
            let parser ← pull.parser.get
            pull.parser.set parser.finish
            pull.finished.set true
          pure (.ok none)

/-- The reconnection state the parser has committed, in the protocol core's own shape: the last
event ID a terminated `id` field set, and the reconnection time a terminated `retry` field named.
The two states carry the same two fields; this is the one conversion between them. -/
private def Pull.reconnection (pull : Pull) :
    LeanIn.Task.Async GraphQL.Protocol.Sse.State := do
  let parser ← LeanIn.Task.Async.ofIO pull.parser.get
  pure { lastEventId := parser.state.lastEventId, retry := parser.state.retry }

/-- Stop pulling without abandoning the carrier: a stream that completed, failed, or delivered a
terminal protocol event. The caller still closes the handle to release the exchange. -/
private def Pull.finish (pull : Pull) : IO Unit := do
  pull.buffered.set .empty
  pull.position.set 0
  pull.finished.set true

/-- Stop pulling and release the exchange through the stream handle's cancel. The mark is set
first, so a later pull observes completion even if the cancel fails. A settled stream's cancel is
benign and idempotent; a cancel failure is reported as `.close`. -/
private def Pull.close (pull : Pull) :
    LeanIn.Task.Async (Except Error Unit) := do
  LeanIn.Task.Async.ofIO (pull.finished.set true)
  match ← pull.stream.cancel with
  | .error failure => pure (.error (.close failure))
  | .ok () => pure (.ok ())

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

/-- Refuse a response head that cannot carry a GraphQL event stream. The streaming route hands
back the head without interpreting it, so this check is the adapter's: a stream is opened by a
`200` response whose media type is `text/event-stream`. -/
private def checkHead (head : Http.StreamResponse) : Option Error :=
  if head.status.code != 200 then
    some (.unexpectedStatus head.status)
  else
    let value := contentType? head
    if value.any (fun field => baseMediaType field == GraphQL.Protocol.Sse.sseMediaType) then
      none
    else
      some (.unexpectedContentType value)

/-- Add the caller's resume identifier to the mapped POST. A caller resumes with the last event
ID it read; the value is validated as a header, so a control character is refused rather than
sent. A response that ended without an `id` line leaves the caller passing `none`. -/
private def resumeRequest (request : Http.Request)
    (lastEventId : Option String) : Except Error Http.Request :=
  match lastEventId with
  | none => .ok request
  | some id =>
    match Http.Request.withHeader? request "Last-Event-ID" id with
    | .ok request => .ok request
    | .error error => .error (.requestHeader error)

/-- Map the GraphQL request onto the SSE POST, optionally resumed, open one streaming exchange
through the client, validate the response head, and return the head with the shared pull core.
The application headers, including `Accept: text/event-stream`, come from
`GraphQL.Protocol.Sse.postRequest`. The body is not retained by the client: the parser receives
each piece as it arrives. -/
private def openPull
    (client : TransportLeanin.Client.Client)
    (url : Http.Url) (request : GraphQL.Protocol.Http.Request)
    (lastEventId : Option String) :
    LeanIn.Task.Async (Except Error (Http.StreamResponse × Pull)) := do
  let mapped := GraphQL.Protocol.Sse.postRequest url request
  match resumeRequest mapped lastEventId with
  | .error error => pure (.error error)
  | .ok mapped =>
    match ← TransportLeanin.Client.Client.openStream client mapped .streaming
        { retainBody := false } with
    | .error failure => pure (.error (.start failure))
    | .ok handle =>
      match ← handle.next? with
      | .error failure => pure (.error (.start failure))
      | .ok none =>
        match ← handle.cancel with
        | .error failure => pure (.error (.close failure))
        | .ok () =>
          pure (.error (.start (.deliveryFailed
            "the stream delivered no response head")))
      | .ok (some event) =>
        match event with
        | .head head =>
          match checkHead head with
          | some error =>
            match ← handle.cancel with
            | .error failure => pure (.error (.close failure))
            | .ok () => pure (.error error)
          | none =>
            let parser ← LeanIn.Task.Async.ofIO (IO.mkRef Http.Sse.Parser.initial)
            let buffered ← LeanIn.Task.Async.ofIO (IO.mkRef (.empty : ByteArray))
            let position ← LeanIn.Task.Async.ofIO (IO.mkRef (0 : Nat))
            let finished ← LeanIn.Task.Async.ofIO (IO.mkRef false)
            pure (.ok (head, { stream := handle, parser, buffered, position, finished }))
        | .data _ | .trailers _ | .end | .piece _ | .message _ =>
          match ← handle.cancel with
          | .error failure => pure (.error (.close failure))
          | .ok () =>
            pure (.error (.start (invariantFailure
              "the stream delivered a body event before its response head")))

/-! ## The subscription mode -/

/-- One subscription stream: the response head and the operations a caller drives. `next?` pulls
the next typed `next`/`complete`/`error` event, `state` is the reconnection state committed at the
last pull, and `close` cancels an incomplete exchange. The operation-only record means a handle
cannot reach around the client stream. -/
structure SubscriptionStream where
  /-- The response head, available before any body byte. -/
  head : Http.StreamResponse
  /-- Pull the next typed event: `some event` is the next dispatched event in stream order;
  `none` means the stream completed, failed, or an earlier pull returned a terminal event. A
  typed stream failure is reported once and later pulls report `none`; an exception propagates
  unchanged. -/
  next? : LeanIn.Task.Async
    (Except Error (Option GraphQL.Protocol.Sse.SubscriptionEvent))
  /-- The reconnection state committed by the parser. A pull that returns an event leaves the
  state at that event's dispatch, because the parser is fed one line at a time. Reading it pulls
  no byte. -/
  state : LeanIn.Task.Async GraphQL.Protocol.Sse.State
  /-- Cancel an incomplete exchange. A stream whose protocol already completed is left open until
  this explicit close releases the carrier. Idempotent, and a cancel failure is reported as
  `.close`. -/
  close : LeanIn.Task.Async (Except Error Unit)

/-- Open one GraphQL subscription stream over `client`. The request is mapped with
`GraphQL.Protocol.Sse.postRequest`, so it carries `Accept: text/event-stream` and the GraphQL POST
body; a `some lastEventId` resumes a fresh exchange at that event ID. The exchange is opened with
`Client.openStream` using `StreamKind.streaming` and `retainBody := false`, and the response head
is validated here, because the streaming route hands it back uninterpreted: a status other than
`200` or a media type other than `text/event-stream` is a typed failure and no handle is returned.

The caller owns the returned handle, decides when to pull, and closes it when done. The adapter
never loops, sleeps, retries, or reconnects. -/
def openSubscription
    (client : TransportLeanin.Client.Client)
    (url : Http.Url) (request : GraphQL.Protocol.Http.Request)
    (lastEventId : Option String := none) :
    LeanIn.Task.Async (Except Error SubscriptionStream) := do
  match ← openPull client url request lastEventId with
  | .error error => pure (.error error)
  | .ok (head, pull) => do
      let stream ← LeanIn.Task.Async.ofIO
        (IO.mkRef GraphQL.Protocol.Sse.Stream.initial)
      pure (.ok {
        head
        next? := do
          match ← pull.nextEvent? with
          | .error failure => do
              LeanIn.Task.Async.ofIO pull.finish
              pure (.error (.read failure))
          | .ok none => pure (.ok none)
          | .ok (some event) =>
            let current ← LeanIn.Task.Async.ofIO stream.get
            match GraphQL.Protocol.Sse.Stream.apply current event with
            | .error error => do
                LeanIn.Task.Async.ofIO pull.finish
                pure (.error (.decode error))
            | .ok (advanced, decoded) => do
                LeanIn.Task.Async.ofIO (stream.set advanced)
                -- A terminal event ends the protocol stream. Stop pulling so a later pull
                -- reports completion instead of reading a finished carrier; the caller still
                -- owns the explicit close that releases it.
                match decoded with
                | .next _ => pure ()
                | .complete => LeanIn.Task.Async.ofIO pull.finish
                | .error _ => LeanIn.Task.Async.ofIO pull.finish
                pure (.ok (some decoded))
        state := pull.reconnection
        close := pull.close })

/-! ## The incremental mode -/

/-- Apply one dispatched event to the incremental state. The first `next` payload is the initial
result and starts the merge; each later `next` payload is a subsequent result and is merged in
delivery order. A `complete` event ends the stream and a peer `error` event is reported as the
failure it is; any other event type is refused. -/
private def applyIncremental (pull : Pull)
    (merged : IO.Ref (Option GraphQL.Incremental.MergeState))
    (event : GraphQL.Protocol.Sse.Event) :
    LeanIn.Task.Async
      (Except Error (Option GraphQL.Incremental.MergeState)) := do
  match event.eventType with
  | "next" =>
    match Json.parse event.data with
    | .error message => do
        LeanIn.Task.Async.ofIO pull.finish
        pure (.error (.merge (.malformedPayload message)))
    | .ok json =>
      match ← LeanIn.Task.Async.ofIO merged.get with
      | some current =>
        match GraphQL.Incremental.decodeSubsequent json with
        | .error error => do
            LeanIn.Task.Async.ofIO pull.finish
            pure (.error (.merge error))
        | .ok subsequent =>
          match GraphQL.Incremental.apply current subsequent with
          | .error error => do
              LeanIn.Task.Async.ofIO pull.finish
              pure (.error (.merge error))
          | .ok advanced => do
              LeanIn.Task.Async.ofIO (merged.set (some advanced))
              pure (.ok (some advanced))
      | none =>
        match GraphQL.Incremental.decodeInitial json with
        | .error error => do
            LeanIn.Task.Async.ofIO pull.finish
            pure (.error (.merge error))
        | .ok initial => do
            let started := GraphQL.Incremental.start initial
            LeanIn.Task.Async.ofIO (merged.set (some started))
            pure (.ok (some started))
  | "complete" =>
    if event.data.isEmpty then do
      LeanIn.Task.Async.ofIO pull.finish
      pure (.ok none)
    else do
      LeanIn.Task.Async.ofIO pull.finish
      pure (.error (.decode .completeCarriesData))
  | "error" =>
    match Json.parse event.data with
    | .error message => do
        LeanIn.Task.Async.ofIO pull.finish
        pure (.error (.merge (.malformedPayload message)))
    | .ok json =>
      match GraphQL.Response.decodeResponseJson json with
      | .error error => do
          LeanIn.Task.Async.ofIO pull.finish
          pure (.error (.merge (.malformedPayload error.message)))
      | .ok response => do
          LeanIn.Task.Async.ofIO pull.finish
          pure (.error (.streamError response))
  | other => do
      LeanIn.Task.Async.ofIO pull.finish
      pure (.error (.decode (.unsupportedEventType other)))

/-- One incremental response: the response head and the operations a caller drives. `next?` pulls
the next applied merge state, `state` is the reconnection state committed at the last pull, and
`close` cancels an incomplete exchange. -/
structure IncrementalStream where
  /-- The response head, available before any body byte. -/
  head : Http.StreamResponse
  /-- Pull the next merge state: every payload advances it, so the returned state is the document
  with that payload applied. `none` means the stream delivered `complete`, ended, or an earlier
  pull reported a failure. -/
  next? : LeanIn.Task.Async
    (Except Error (Option GraphQL.Incremental.MergeState))
  /-- The reconnection state committed by the parser, at the event the last pull returned. -/
  state : LeanIn.Task.Async GraphQL.Protocol.Sse.State
  /-- Cancel an incomplete exchange. A stream whose protocol already completed is left open until
  this explicit close releases the carrier. Idempotent, and a cancel failure is reported as
  `.close`. -/
  close : LeanIn.Task.Async (Except Error Unit)

/-- Open one GraphQL incremental response over `client`: an ordinary GraphQL POST whose
`Accept: text/event-stream` response carries the `@defer`/`@stream` payloads. A `some lastEventId`
resumes a fresh exchange at that event ID. The exchange opens with `Client.openStream` using
`StreamKind.streaming` and `retainBody := false`, and the head validation is the same as the
subscription mode's.

Each `next` payload is decoded with `GraphQL.Incremental.decodeInitial` for the first and
`decodeSubsequent` for the rest, then merged with `GraphQL.Incremental.apply` in delivery order,
so partial data and indexed error paths are preserved. The caller owns the handle, decides when to
pull, and closes it when done. -/
def openIncremental
    (client : TransportLeanin.Client.Client)
    (url : Http.Url) (request : GraphQL.Protocol.Http.Request)
    (lastEventId : Option String := none) :
    LeanIn.Task.Async (Except Error IncrementalStream) := do
  match ← openPull client url request lastEventId with
  | .error error => pure (.error error)
  | .ok (head, pull) => do
      let merged ← LeanIn.Task.Async.ofIO
        (IO.mkRef (none : Option GraphQL.Incremental.MergeState))
      pure (.ok {
        head
        next? := do
          match ← pull.nextEvent? with
          | .error failure => do
              LeanIn.Task.Async.ofIO pull.finish
              pure (.error (.read failure))
          | .ok none => pure (.ok none)
          | .ok (some event) => applyIncremental pull merged event
        state := pull.reconnection
        close := pull.close })

end TransportSse
