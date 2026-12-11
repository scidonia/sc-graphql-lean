import GraphQL.Incremental
import GraphQL.Protocol.Sse
import Lean

/-!
# SSE protocol behavior checks

Actor: a Lean package consumer importing `GraphQL.Protocol.Sse` and calling its public pure
protocol API.

Boundary: the module's public `Parser.initial`, `Parser.feed`, `Parser.finish`, `serialize`,
`encode`, `decode`, `Stream.initial`, `Stream.step`, `Stream.apply`, and `postRequest` entry
points, plus the compiler-resolved import closure of `GraphQL.Protocol.Sse`.

The incremental cases I1–I20 act at `GraphQL.Incremental`'s public boundary: the payload
decoders `decodeIncremental`, `decodeInitial`, and `decodeSubsequent`; the merge's `start` and
`apply`; their result and payload types; and that module's compiler-resolved import closure.

Each case prints one result and the run exits nonzero when any case does not hold. The inputs are
inline values; no fixture, clock, network, or external service is involved.
-/

open Lean (Json)

/-! ## Shared assertions -/

/-- The parsed value of the first header with the given name. -/
private def headerValue? (headers : Array _root_.Http.Header) (name : String) : Option String :=
  (headers.find? fun header => header.nameEq name).bind fun header => header.textValue?

/-- Require the request to carry exactly the given header value, compared byte-for-byte. -/
private def expectHeader (headers : Array _root_.Http.Header) (name expected : String) :
    Except String Unit :=
  match headerValue? headers name with
  | none => .error s!"the request carries no {name} header"
  | some value =>
    if value == expected then .ok ()
    else .error s!"{name} was {value}, expected {expected}"

/-- Require a JSON object member to equal the expected value. -/
private def expectMember (body : Json) (name : String) (expected : Json) : Except String Unit :=
  match body.getObjVal? name with
  | .error _ => .error s!"the request body has no {name} member"
  | .ok value =>
    if value == expected then .ok ()
    else .error s!"{name} was {value.compress}, expected {expected.compress}"

/-- Parse a request body as UTF-8 JSON. -/
private def parseBody (body : ByteArray) : Except String Json :=
  match String.fromUTF8? body with
  | none => .error "the request body is not UTF-8"
  | some text =>
    match Json.parse text with
    | .error message => .error s!"the request body is not JSON: {message}"
    | .ok json => .ok json

/-- Aggregate independently evaluated assertions, reporting every failure rather than stopping at
the first. -/
private def combineAssertions (results : List (Except String Unit)) : Except String Unit :=
  let failures := results.filterMap fun result =>
    match result with
    | .ok () => none
    | .error message => some message
  if failures.isEmpty then .ok ()
  else .error (String.intercalate "; " failures)

/-- Whether an event sequence carries no event. The positive control and the comment-only block
in S3 both read emptiness through this detector. -/
private def noEvents (events : Array GraphQL.Protocol.Sse.Event) : Bool :=
  events.isEmpty

/-- Render a typed subscription payload for a diagnostic. -/
private def describePayload : GraphQL.Protocol.Sse.SubscriptionEvent → String
  | .next response => "next " ++ (GraphQL.Protocol.Http.responseBody response).compress
  | .complete => "complete"
  | .error response => "error " ++ (GraphQL.Protocol.Http.responseBody response).compress

/-- Render a typed decode result for a diagnostic. -/
private def describeDecoded :
    Except GraphQL.Protocol.Sse.SseError GraphQL.Protocol.Sse.SubscriptionEvent → String
  | .ok payload => "ok (" ++ describePayload payload ++ ")"
  | .error error => "error " ++ toString (repr error)

/-- Compare two typed decode results, since `Except` carries no `BEq` instance. -/
private def decodedEqual
    (left right : Except GraphQL.Protocol.Sse.SseError
      GraphQL.Protocol.Sse.SubscriptionEvent) : Bool :=
  match left, right with
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | _, _ => false

/-- Feed each inline piece to the parser in order, concatenating the events in stream order. -/
private def feedPieces (pieces : List ByteArray) :
    GraphQL.Protocol.Sse.Parser × Array GraphQL.Protocol.Sse.Event :=
  pieces.foldl
    (fun (parser, events) piece =>
      let (parser, emitted) := GraphQL.Protocol.Sse.Parser.feed parser piece
      (parser, events ++ emitted))
    (GraphQL.Protocol.Sse.Parser.initial, #[])

/-- Encode one typed payload, serialize it, feed it to a fresh parser, and decode the one framed
event the stream produced. -/
private def roundTripDecoded (payload : GraphQL.Protocol.Sse.SubscriptionEvent) :
    Except String (Except GraphQL.Protocol.Sse.SseError
      GraphQL.Protocol.Sse.SubscriptionEvent) := do
  let framed := GraphQL.Protocol.Sse.encode payload
  let (_, events) :=
    GraphQL.Protocol.Sse.Parser.feed GraphQL.Protocol.Sse.Parser.initial
      (GraphQL.Protocol.Sse.serialize framed)
  if events.size != 1 then
    throw s!"the stream carried {events.size} events, expected exactly one"
  pure (GraphQL.Protocol.Sse.decode events[0]!)

/-! ## S1 — line endings and a CRLF split across pieces -/

/-- Actor: a Lean package consumer feeding a response body piece by piece. Boundary:
`Parser.feed`. Outcome: CRLF-, LF-, and lone-CR-terminated records dispatch as separate events,
including a CRLF pair split across two pieces, and the event sequence and payloads equal the
inline expected events. -/
private def checkLineEndingsAndSplitCRLF : Except String Unit := do
  let pieces : List ByteArray :=
    [ "data: alpha\r\n\r\n".toUTF8
    , "data: beta\n\n".toUTF8
    , "data: gamma\r\r".toUTF8
    , "data: delta\r".toUTF8
    , "\ndata: epsilon\r\n\r\n".toUTF8 ]
  let (_, events) := feedPieces pieces
  let expected : Array GraphQL.Protocol.Sse.Event :=
    #[ { data := "alpha" }, { data := "beta" }, { data := "gamma" },
       { data := "delta\nepsilon" } ]
  if events == expected then pure ()
  else throw s!"the event sequence was {repr events}, expected {repr expected}"

/-! ## S2 — BOM, comments, reconnection state, and multi-line data -/

/-- Actor: a Lean package consumer feeding a stream that begins with a BOM and a comment and
carries reconnection fields. Boundary: `Parser.feed` and the public `Parser.state` field.
Outcome: the BOM and comment are ignored, `id` and numeric `retry` update the state, and the
dispatched event carries the declared type, the data lines joined with LF, and the state values
in effect at dispatch. -/
private def checkBomCommentsStateAndMultilineData : Except String Unit := do
  let bytes : ByteArray :=
    "\uFEFF: leading comment\r\nid: 7\r\nretry: 1500\r\nevent: update\r\n\
      data: line one\r\ndata: line two\r\n\r\n".toUTF8
  let (parser, events) := GraphQL.Protocol.Sse.Parser.feed GraphQL.Protocol.Sse.Parser.initial bytes
  let expectedEvents : Array GraphQL.Protocol.Sse.Event :=
    #[ { eventType := "update"
         data := "line one\nline two"
         lastEventId := "7"
         retry := some 1500 } ]
  let expectedState : GraphQL.Protocol.Sse.State :=
    { lastEventId := "7", retry := some 1500 }
  combineAssertions
    [ if events == expectedEvents then .ok ()
      else .error s!"the events were {repr events}, expected {repr expectedEvents}"
    , if parser.state == expectedState then .ok ()
      else .error s!"the parser state was {repr parser.state}, expected {repr expectedState}" ]

/-! ## S3 — a blank line without data dispatches nothing -/

/-- Actor: a Lean package consumer feeding a positive control and then a comment-only block to the
same parser. Boundary: `Parser.feed`. Outcome: `data: present\r\n\r\n` dispatches exactly one
event whose data is `present`, and the following `: only a comment\r\n\r\n` dispatches none, with
both outcomes read through the same emptiness detector. -/
private def checkBlankLineWithoutDataDoesNotDispatch : Except String Unit := do
  let (parser, presentEvents) :=
    GraphQL.Protocol.Sse.Parser.feed GraphQL.Protocol.Sse.Parser.initial
      "data: present\r\n\r\n".toUTF8
  let expected : Array GraphQL.Protocol.Sse.Event := #[{ data := "present" }]
  if noEvents presentEvents then
    throw "the positive control emitted no event"
  if presentEvents.size != 1 || presentEvents != expected then
    throw s!"the positive control emitted {repr presentEvents}, expected exactly one \
      {repr expected}"
  let (_, commentEvents) :=
    GraphQL.Protocol.Sse.Parser.feed parser ": only a comment\r\n\r\n".toUTF8
  if noEvents commentEvents then pure ()
  else throw s!"a block without data emitted {repr commentEvents}"

/-! ## S4 — serialization and parsing round-trip an event -/

/-- The event the serialization round-trip starts from: a non-default type, multi-line data, a
last event ID, and a retry value. -/
private def serializeRoundTripEvent : GraphQL.Protocol.Sse.Event :=
  { eventType := "custom"
    data := "first line\nsecond line"
    lastEventId := "evt-42"
    retry := some 2500 }

/-- Actor: a Lean package consumer framing an event and parsing it back. Boundary:
`serialize` then `Parser.feed`. Outcome: the parser dispatches exactly the source event under
`Event` equality, and the state carries the serialized last event ID and retry value. -/
private def checkSerializeParserEventRoundTrip : Except String Unit := do
  let framed := GraphQL.Protocol.Sse.serialize serializeRoundTripEvent
  let (parser, events) :=
    GraphQL.Protocol.Sse.Parser.feed GraphQL.Protocol.Sse.Parser.initial framed
  let expectedState : GraphQL.Protocol.Sse.State :=
    { lastEventId := "evt-42", retry := some 2500 }
  combineAssertions
    [ if events == #[serializeRoundTripEvent] then .ok ()
      else
        .error s!"the parsed events were {repr events}, expected the source event \
          {repr serializeRoundTripEvent}"
    , if parser.state == expectedState then .ok ()
      else .error s!"the parser state was {repr parser.state}, expected {repr expectedState}" ]

/-! ## S5–S8 — typed payload round-trips -/

/-- A `next` response with partial data, one error, and extensions. -/
private def nextResponse : GraphQL.Response.Response Json :=
  { data := .value (Json.mkObj [("hero", Json.str "Aria")])
    errors := #[{ message := "partial hero" }]
    extensions := some (Json.mkObj [("trace", Json.str "next-roundtrip")]) }

/-- An `error` response with a nonempty errors array. -/
private def errorResponse : GraphQL.Response.Response Json :=
  { errors := #[{ message := "stream failed" }] }

/-- A valid, formatted, multi-line JSON response envelope carried as SSE data. -/
private def multilineJsonText : String :=
  String.intercalate "\n"
    [ "{"
    , "  \"data\": {"
    , "    \"hero\": {"
    , "      \"name\": \"Aria\""
    , "    }"
    , "  },"
    , "  \"errors\": ["
    , "    {"
    , "      \"message\": \"partial hero\""
    , "    }"
    , "  ]"
    , "}" ]

/-- Actor: a Lean package consumer round-tripping a typed `next` payload. Boundary: `encode`,
`serialize`, `Parser.feed`, and `decode`. Outcome: the decoded payload equals the input payload
under `SubscriptionEvent` equality. -/
private def checkNextPayloadRoundTrip : Except String Unit := do
  let payload : GraphQL.Protocol.Sse.SubscriptionEvent := .next nextResponse
  let decoded ← roundTripDecoded payload
  if decodedEqual decoded (.ok payload) then pure ()
  else
    throw s!"the decoded payload was {describeDecoded decoded}, expected \
      ok ({describePayload payload})"

/-- Actor: a Lean package consumer round-tripping a typed `complete` payload. Boundary: `encode`,
`serialize`, `Parser.feed`, and `decode`. Outcome: the decoded payload is exactly `.complete`. -/
private def checkCompleteRoundTrip : Except String Unit := do
  let payload : GraphQL.Protocol.Sse.SubscriptionEvent := .complete
  let decoded ← roundTripDecoded payload
  if decodedEqual decoded (.ok .complete) then pure ()
  else
    throw s!"the decoded payload was {describeDecoded decoded}, expected ok (complete)"

/-- Actor: a Lean package consumer round-tripping a typed `error` payload. Boundary: `encode`,
`serialize`, `Parser.feed`, and `decode`. Outcome: the decoded payload equals the input payload
under `SubscriptionEvent` equality. -/
private def checkErrorPayloadRoundTrip : Except String Unit := do
  let payload : GraphQL.Protocol.Sse.SubscriptionEvent := .error errorResponse
  let decoded ← roundTripDecoded payload
  if decodedEqual decoded (.ok payload) then pure ()
  else
    throw s!"the decoded payload was {describeDecoded decoded}, expected \
      ok ({describePayload payload})"

/-- Actor: a Lean package consumer carrying a formatted multi-line JSON response as SSE data.
Boundary: `serialize`, `Parser.feed`, and `decode`. Outcome: the decoded `next` response equals
the response represented by that JSON, proving the multi-line `data:` framing preserves the
payload's whitespace. -/
private def checkMultilineJsonPayloadRoundTrip : Except String Unit := do
  let json ←
    match Json.parse multilineJsonText with
    | .error message => throw s!"the inline JSON does not parse: {message}"
    | .ok json => pure json
  let expectedResponse ←
    match GraphQL.Response.decodeResponseJson json with
    | .error error => throw s!"the inline JSON is not a GraphQL response: {repr error}"
    | .ok response => pure response
  let event : GraphQL.Protocol.Sse.Event :=
    { eventType := "next", data := multilineJsonText }
  let (_, events) :=
    GraphQL.Protocol.Sse.Parser.feed GraphQL.Protocol.Sse.Parser.initial
      (GraphQL.Protocol.Sse.serialize event)
  if events.size != 1 then
    throw s!"the stream carried {events.size} events, expected exactly one"
  let decoded := GraphQL.Protocol.Sse.decode events[0]!
  if decodedEqual decoded (.ok (.next expectedResponse)) then pure ()
  else
    throw s!"the decoded payload was {describeDecoded decoded}, expected \
      ok ({describePayload (.next expectedResponse)})"

/-! ## S9–S12 — typed refusals -/

/-- Actor: a Lean package consumer decoding an unknown event type. Boundary: `decode`.
Outcome: the result is exactly `.error (.unsupportedEventType "ping")`. -/
private def checkUnsupportedEventType : Except String Unit :=
  let event : GraphQL.Protocol.Sse.Event := { eventType := "ping" }
  let expected : Except GraphQL.Protocol.Sse.SseError
      GraphQL.Protocol.Sse.SubscriptionEvent := .error (.unsupportedEventType "ping")
  if decodedEqual (GraphQL.Protocol.Sse.decode event) expected then .ok ()
  else
    .error s!"decode returned {describeDecoded (GraphQL.Protocol.Sse.decode event)}, expected \
      error (unsupportedEventType \"ping\")"

/-- Actor: a Lean package consumer decoding a `complete` event that carries data. Boundary:
`decode`. Outcome: the result is exactly `.error .completeCarriesData`. -/
private def checkCompleteCarriesData : Except String Unit :=
  let event : GraphQL.Protocol.Sse.Event :=
    { eventType := "complete", data := "{\"data\": {}}" }
  let expected : Except GraphQL.Protocol.Sse.SseError
      GraphQL.Protocol.Sse.SubscriptionEvent := .error .completeCarriesData
  if decodedEqual (GraphQL.Protocol.Sse.decode event) expected then .ok ()
  else
    .error s!"decode returned {describeDecoded (GraphQL.Protocol.Sse.decode event)}, expected \
      error (completeCarriesData)"

/-- Actor: a Lean package consumer decoding an `error` event whose valid response JSON has an
empty errors array. Boundary: `decode`. Outcome: the result is exactly
`.error .errorWithoutErrors`. -/
private def checkErrorWithoutErrors : Except String Unit :=
  let event : GraphQL.Protocol.Sse.Event :=
    { eventType := "error", data := "{\"errors\": []}" }
  let expected : Except GraphQL.Protocol.Sse.SseError
      GraphQL.Protocol.Sse.SubscriptionEvent := .error .errorWithoutErrors
  if decodedEqual (GraphQL.Protocol.Sse.decode event) expected then .ok ()
  else
    .error s!"decode returned {describeDecoded (GraphQL.Protocol.Sse.decode event)}, expected \
      error (errorWithoutErrors)"

/-- Actor: a Lean package consumer decoding a `next` event with malformed JSON. Boundary:
`decode`. Outcome: the result is `.error (.malformedPayload _)`, not a crash or another typed
error. -/
private def checkMalformedJsonPayload : Except String Unit :=
  let event : GraphQL.Protocol.Sse.Event := { eventType := "next", data := "{not json" }
  match GraphQL.Protocol.Sse.decode event with
  | .error (.malformedPayload _) => .ok ()
  | other =>
    .error s!"decode returned {describeDecoded other}, expected error (malformedPayload _)"

/-! ## S10 and S13 — terminal stream transitions -/

/-- Actor: a Lean package consumer applying a `complete` event and then a `next` event. Boundary:
`Stream.apply`. Outcome: the first transition is accepted as `.complete`, and the second is
refused with exactly `.eventAfterComplete`. -/
private def checkNextAfterComplete : Except String Unit := do
  match GraphQL.Protocol.Sse.Stream.apply GraphQL.Protocol.Sse.Stream.initial
      (GraphQL.Protocol.Sse.encode .complete) with
  | .error error =>
    throw s!"the first transition was refused ({repr error}), expected complete acceptance"
  | .ok (stream, payload) =>
    if payload == .complete then
      match GraphQL.Protocol.Sse.Stream.apply stream
          (GraphQL.Protocol.Sse.encode (.next nextResponse)) with
      | .error .eventAfterComplete => pure ()
      | .error error =>
        throw s!"the second transition was refused with {repr error}, expected \
          eventAfterComplete"
      | .ok (_, payload) =>
        throw s!"the second transition was accepted as {describePayload payload}, expected \
          eventAfterComplete"
    else
      throw s!"the first transition produced {describePayload payload}, expected complete"

/-- Actor: a Lean package consumer applying a terminal `error` event and then another event.
Boundary: `Stream.apply`. Outcome: the first transition is accepted as the supplied `.error`
payload with the stream failed, and the later event is refused with exactly `.eventAfterError`. -/
private def checkAnyEventAfterTerminalError : Except String Unit := do
  let failure : GraphQL.Protocol.Sse.SubscriptionEvent := .error errorResponse
  match GraphQL.Protocol.Sse.Stream.apply GraphQL.Protocol.Sse.Stream.initial
      (GraphQL.Protocol.Sse.encode failure) with
  | .error error =>
    throw s!"the first transition was refused ({repr error}), expected error acceptance"
  | .ok (stream, payload) =>
    if payload == failure then
      match GraphQL.Protocol.Sse.Stream.apply stream
          (GraphQL.Protocol.Sse.encode (.next nextResponse)) with
      | .error .eventAfterError => pure ()
      | .error error =>
        throw s!"the later transition was refused with {repr error}, expected eventAfterError"
      | .ok (_, payload) =>
        throw s!"the later transition was accepted as {describePayload payload}, expected \
          eventAfterError"
    else
      throw s!"the first transition produced {describePayload payload}, expected \
        {describePayload failure}"

/-! ## S15 — the SSE POST mapping -/

/-- An inline document naming one query operation with one variable. -/
private def ssePostDocument : GraphQL.Language.Document :=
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

/-- The request the consumer submits: a document plus an operation name, variables, and
extensions. -/
private def ssePostRequestBody : GraphQL.Protocol.Http.Request :=
  { document := ssePostDocument
    operationName := some "Hero"
    variables := some (Json.mkObj [("id", Json.str "42")])
    extensions := some (Json.mkObj [("trace", Json.str "sse")]) }

/-- A distinct endpoint the mapping must carry unchanged. -/
private def ssePostEndpoint : _root_.Http.Url :=
  { scheme := "https", host := "api.example.test", port := some 8443, path := "/graphql/stream" }

/-- Require an optional request member to be present and equal to its input value. -/
private def expectInputMember (body : Json) (name : String) (member : Option Json) :
    Except String Unit :=
  match member with
  | none => .error s!"the input request carries no {name}"
  | some value => expectMember body name value

/-- Actor: a Lean package consumer mapping a GraphQL request to the POST that opens an SSE stream.
Boundary: `postRequest` and the returned `Http.Request`. Outcome: the result is POST, carries the
supplied endpoint unchanged, attaches exact `Content-Type: application/json` and
`Accept: text/event-stream` headers, and its parsed body's `query`, `operationName`, `variables`,
and `extensions` equal the supplied request's fields. -/
private def checkSsePostRequestMapping : Except String Unit := do
  let sent := GraphQL.Protocol.Sse.postRequest ssePostEndpoint ssePostRequestBody
  let bodyResult := parseBody sent.body
  combineAssertions
    [ if sent.method == .post then .ok ()
      else .error s!"method was {sent.method.toString}, expected POST"
    , if sent.url == ssePostEndpoint then .ok ()
      else .error s!"url was {sent.url.render}, expected {ssePostEndpoint.render}"
    , expectHeader sent.headers "Content-Type" "application/json"
    , expectHeader sent.headers "Accept" "text/event-stream"
    , match bodyResult with
      | .error message => .error message
      | .ok body =>
        combineAssertions
          [ expectMember body "query"
              (Json.str (GraphQL.Language.printDocument ssePostRequestBody.document))
          , match ssePostRequestBody.operationName with
            | none => .error "the input request carries no operation name"
            | some name => expectMember body "operationName" (Json.str name)
          , expectInputMember body "variables" ssePostRequestBody.variables
          , expectInputMember body "extensions" ssePostRequestBody.extensions ] ]

/-! ## S16 — the public signatures -/

/-- The parser start value at its exact public type. -/
private def publicParserInitial : GraphQL.Protocol.Sse.Parser :=
  GraphQL.Protocol.Sse.Parser.initial

/-- The incremental feed at its exact public type. -/
private def publicParserFeed :
    GraphQL.Protocol.Sse.Parser → ByteArray →
      GraphQL.Protocol.Sse.Parser × Array GraphQL.Protocol.Sse.Event :=
  GraphQL.Protocol.Sse.Parser.feed

/-- The stream close at its exact public type. -/
private def publicParserFinish :
    GraphQL.Protocol.Sse.Parser → GraphQL.Protocol.Sse.Parser :=
  GraphQL.Protocol.Sse.Parser.finish

/-- The public reconnection state projection. -/
private def publicParserState :
    GraphQL.Protocol.Sse.Parser → GraphQL.Protocol.Sse.State :=
  fun parser => parser.state

/-- Event serialization at its exact public type. -/
private def publicSerialize : GraphQL.Protocol.Sse.Event → ByteArray :=
  GraphQL.Protocol.Sse.serialize

/-- Typed payload framing at its exact public type. -/
private def publicEncode :
    GraphQL.Protocol.Sse.SubscriptionEvent → GraphQL.Protocol.Sse.Event :=
  GraphQL.Protocol.Sse.encode

/-- Typed payload decoding at its exact public type. -/
private def publicDecode :
    GraphQL.Protocol.Sse.Event →
      Except GraphQL.Protocol.Sse.SseError GraphQL.Protocol.Sse.SubscriptionEvent :=
  GraphQL.Protocol.Sse.decode

/-- The stream start value at its exact public type. -/
private def publicStreamInitial : GraphQL.Protocol.Sse.Stream :=
  GraphQL.Protocol.Sse.Stream.initial

/-- One stream step at its exact public type. -/
private def publicStreamStep :
    GraphQL.Protocol.Sse.Stream → GraphQL.Protocol.Sse.SubscriptionEvent →
      Except GraphQL.Protocol.Sse.SseError GraphQL.Protocol.Sse.Stream :=
  GraphQL.Protocol.Sse.Stream.step

/-- Decode-and-step at its exact public type. -/
private def publicStreamApply :
    GraphQL.Protocol.Sse.Stream → GraphQL.Protocol.Sse.Event →
      Except GraphQL.Protocol.Sse.SseError
        (GraphQL.Protocol.Sse.Stream × GraphQL.Protocol.Sse.SubscriptionEvent) :=
  GraphQL.Protocol.Sse.Stream.apply

/-- The SSE POST mapping at its exact public type. -/
private def publicPostRequest :
    _root_.Http.Url → GraphQL.Protocol.Http.Request → _root_.Http.Request :=
  GraphQL.Protocol.Sse.postRequest

/-- Actor: a Lean package consumer importing `GraphQL.Protocol.Sse`. Boundary: the module's
public declarations at compile time. Outcome: the parser start, feed, finish, and state
projection; event serialization; typed encode and decode; the stream start, step, and apply; and
the SSE POST mapping all bind at their exact public types without reaching a private helper or
field. -/
private def checkSsePublicSignatures : Except String Unit := do
  let parser := publicParserInitial
  let _feed := publicParserFeed
  let _finish := publicParserFinish
  let _state := publicParserState
  let _serialize := publicSerialize
  let _encode := publicEncode
  let _decode := publicDecode
  let _stream := publicStreamInitial
  let _step := publicStreamStep
  let _apply := publicStreamApply
  let _post := publicPostRequest
  let _stateOfParser := publicParserState parser
  pure ()

/-! ## S17 — the public import closure -/

/-- A module is forbidden when it is the session or engine surface, one of their submodules, or
one of the HTTP package's transport adapter packages. -/
private def forbiddenModule (module : Lean.Name) : Bool :=
  let path := module.toString
  let within (family : String) : Bool := path == family || path.startsWith (family ++ ".")
  within "Http.Session" || within "Http.Engine"
    || within "TransportLeanin" || within "TransportStd"
    || within "WebSocketLeanin" || within "WebSocketStd"

/-- The compiler-resolved import closure of one module. -/
private unsafe def loadClosure (module : Lean.Name) : IO (Array Lean.Name) := do
  let env ← Lean.importModules #[{ module := module }] {} (loadExts := false)
  return env.header.moduleNames

/-- Actor: a Lean package consumer loading `GraphQL.Protocol.Sse`. Boundary: the module's
compiler-resolved import closure. Outcome: the closure contains `Http.Value` and no session,
engine, or transport adapter module. -/
private unsafe def checkSseImportClosure : IO (Except String Unit) := do
  let forbiddenControl : Array Lean.Name := #[`Http.Session, `Http.Engine]
  let permittedControl : Array Lean.Name := #[`Http.Value, `Http.Wire]
  if !forbiddenControl.all forbiddenModule then
    return .error "the detector does not flag every forbidden control name"
  if !permittedControl.all (fun module => !forbiddenModule module) then
    return .error "the detector rejects a permitted control name"
  let closure ← loadClosure `GraphQL.Protocol.Sse
  let mut failures : Array String := #[]
  if !closure.contains `Http.Value then
    failures := failures.push "GraphQL.Protocol.Sse's closure does not contain Http.Value"
  let offending := closure.filter forbiddenModule
  if !offending.isEmpty then
    failures := failures.push
      s!"GraphQL.Protocol.Sse's closure contains forbidden modules: \
        {String.intercalate ", " (offending.toList.map fun name => name.toString)}"
  if failures.isEmpty then
    return .ok ()
  else
    return .error (String.intercalate "; " failures.toList)

/-! ## S18–S20 — end of stream, split UTF-8, and invalid UTF-8 -/

/-- Actor: a Lean package consumer closing a response body that ends inside a block. Boundary:
`Parser.feed` and `Parser.finish`. Outcome: the terminated `data: pending` line without its blank
line and the unterminated `retry: 5` emit no event and leave the reconnection state unchanged;
`finish` discards both, and a blank line fed to the returned parser still emits no event and
leaves the state unchanged, so the discarded block is never dispatched later. -/
private def checkFinishDiscardsIncompleteAtEOF : Except String Unit := do
  let initial := GraphQL.Protocol.Sse.Parser.initial
  let (parser, events) :=
    GraphQL.Protocol.Sse.Parser.feed initial "data: pending\r\nretry: 5".toUTF8
  if !noEvents events then
    throw s!"the incomplete block emitted {repr events} before its blank line"
  if parser.state != initial.state then
    throw s!"the incomplete block changed the reconnection state to {repr parser.state}, \
      expected {repr initial.state}"
  let finished := GraphQL.Protocol.Sse.Parser.finish parser
  if finished.state != initial.state then
    throw s!"finish changed the reconnection state to {repr finished.state}, expected \
      {repr initial.state}"
  let (afterParser, laterEvents) :=
    GraphQL.Protocol.Sse.Parser.feed finished "\r\n".toUTF8
  if !noEvents laterEvents then
    throw s!"the discarded block was dispatched after finish: {repr laterEvents}"
  if afterParser.state != initial.state then
    throw s!"the blank line after finish changed the reconnection state to \
      {repr afterParser.state}, expected {repr initial.state}"

/-- Actor: a Lean package consumer receiving a multi-byte code point across a feed boundary.
Boundary: `Parser.feed`. Outcome: the valid `data: é` line, split between two pieces in the
middle of the UTF-8 encoding of `é`, parses as exactly one event whose data is `é`. -/
private def checkSplitMultibyteUtf8AcrossPieces : Except String Unit := do
  let encoded := String.toUTF8 "\u00E9"
  let firstPiece := (String.toUTF8 "data: ") ++ encoded.extract 0 1
  let secondPiece := encoded.extract 1 encoded.size ++ (String.toUTF8 "\r\n\r\n")
  let (_, events) := feedPieces [firstPiece, secondPiece]
  let expected : Array GraphQL.Protocol.Sse.Event := #[{ data := "\u00E9" }]
  if events == expected then pure ()
  else
    throw s!"the split multibyte line parsed as {repr events}, expected {repr expected}"

/-- Actor: a Lean package consumer receiving a line that is not valid UTF-8. Boundary:
`Parser.feed`. Outcome: the terminated `data:` line whose payload carries octet `0xFF` emits one
event whose data is the U+FFFD replacement character. -/
private def checkInvalidUtf8UsesReplacementCharacter : Except String Unit := do
  let bytes :=
    (String.toUTF8 "data: ") ++ ByteArray.mk #[0xFF] ++ (String.toUTF8 "\r\n\r\n")
  let (_, events) :=
    GraphQL.Protocol.Sse.Parser.feed GraphQL.Protocol.Sse.Parser.initial bytes
  let expected : Array GraphQL.Protocol.Sse.Event := #[{ data := "\uFFFD" }]
  if events == expected then pure ()
  else throw s!"the invalid UTF-8 line parsed as {repr events}, expected {repr expected}"

/-! ## I1–I15 — the incremental merge -/

/-- The public merge error at its short name. -/
private abbrev MergeError := GraphQL.Incremental.MergeError

/-- The public initial payload at its short name. -/
private abbrev Initial := GraphQL.Incremental.Initial

/-- One public incremental entry at its short name. -/
private abbrev Entry := GraphQL.Incremental.Incremental

/-- The public subsequent payload at its short name. -/
private abbrev Subsequent := GraphQL.Incremental.Subsequent

/-- The public merge state at its short name. -/
private abbrev MergeState := GraphQL.Incremental.MergeState

/-- Parse one inline JSON value. -/
private def parseJsonText (text : String) : Except String Json :=
  match Json.parse text with
  | .error message => .error s!"the inline JSON does not parse: {message}"
  | .ok json => .ok json

/-- Render a decoded data state for a diagnostic. -/
private def describeData : GraphQL.Response.Data Json → String
  | .absent => "absent"
  | .null => "null"
  | .value value => s!"value({value.compress})"

/-- Render an error array for a diagnostic. -/
private def describeErrors (errors : Array GraphQL.Response.Error) : String := reprStr errors

/-- Render an optional JSON member for a diagnostic. -/
private def describeOptionJson : Option Json → String
  | none => "none"
  | some value => s!"some({value.compress})"

/-- Render one incremental entry for a diagnostic. -/
private def describeEntry (entry : Entry) : String :=
  match entry with
  | .defer label path data errors extensions =>
    "defer(label := " ++ reprStr label ++ ", path := " ++ reprStr path
      ++ ", data := " ++ describeOptionJson data
      ++ ", errors := " ++ describeErrors errors
      ++ ", extensions := " ++ describeOptionJson extensions ++ ")"
  | .stream label path items errors extensions =>
    let renderedItems := items.toList.map fun item => item.compress
    "stream(label := " ++ reprStr label ++ ", path := " ++ reprStr path
      ++ ", items := [" ++ String.intercalate ", " renderedItems
      ++ "], errors := " ++ describeErrors errors
      ++ ", extensions := " ++ describeOptionJson extensions ++ ")"

/-- Render a decoded initial payload for a diagnostic. -/
private def describeInitial (initial : Initial) : String :=
  "{ data := " ++ describeData initial.data
    ++ ", errors := " ++ describeErrors initial.errors
    ++ ", extensions := " ++ describeOptionJson initial.extensions
    ++ ", hasNext := " ++ toString initial.hasNext ++ " }"

/-- Render a decoded subsequent payload for a diagnostic. -/
private def describeSubsequent (subsequent : Subsequent) : String :=
  "{ incremental := [" ++ String.intercalate ", "
      (subsequent.incremental.toList.map describeEntry)
    ++ "], errors := " ++ describeErrors subsequent.errors
    ++ ", extensions := " ++ describeOptionJson subsequent.extensions
    ++ ", hasNext := " ++ toString subsequent.hasNext ++ " }"

/-- Render a merge state for a diagnostic. -/
private def describeState (state : MergeState) : String :=
  "{ data := " ++ describeData state.data
    ++ ", errors := " ++ describeErrors state.errors
    ++ ", extensions := " ++ describeOptionJson state.extensions
    ++ ", hasNext := " ++ toString state.hasNext ++ " }"

/-- Render an initial decode result for a diagnostic. -/
private def describeInitialOutcome (result : Except MergeError Initial) : String :=
  match result with
  | .ok initial => "ok (" ++ describeInitial initial ++ ")"
  | .error error => "error " ++ reprStr error

/-- Render a subsequent decode result for a diagnostic. -/
private def describeSubsequentOutcome (result : Except MergeError Subsequent) : String :=
  match result with
  | .ok subsequent => "ok (" ++ describeSubsequent subsequent ++ ")"
  | .error error => "error " ++ reprStr error

/-- Render a merge result for a diagnostic. -/
private def describeMergeOutcome (result : Except MergeError MergeState) : String :=
  match result with
  | .ok state => "ok (" ++ describeState state ++ ")"
  | .error error => "error " ++ reprStr error

/-- Compare two initial decode results, since `Except` carries no `BEq` instance. -/
private def initialEqual (left right : Except MergeError Initial) : Bool :=
  match left, right with
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | _, _ => false

/-- Compare two subsequent decode results, since `Except` carries no `BEq` instance. -/
private def subsequentEqual (left right : Except MergeError Subsequent) : Bool :=
  match left, right with
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | _, _ => false

/-- Compare two merge results, since `Except` carries no `BEq` instance. -/
private def mergeEqual (left right : Except MergeError MergeState) : Bool :=
  match left, right with
  | .ok left, .ok right => left == right
  | .error left, .error right => left == right
  | _, _ => false

/-- Decode an initial payload and a subsequent payload for a merge case. -/
private def decodeMergeInputs (initialJson subsequentJson : Json) :
    Except String (Initial × Subsequent) := do
  let initial ←
    match GraphQL.Incremental.decodeInitial initialJson with
    | .error error => throw s!"the initial payload was refused with {repr error}"
    | .ok initial => pure initial
  let subsequent ←
    match GraphQL.Incremental.decodeSubsequent subsequentJson with
    | .error error => throw s!"the subsequent payload was refused with {repr error}"
    | .ok subsequent => pure subsequent
  pure (initial, subsequent)

/-- I1 — DecodeInitialPayload. Actor: a Lean package consumer parsing an initial payload.
Boundary: `decodeInitial`. Outcome: the decoded `data`, errors, extensions, and `hasNext` equal
the fields the inline JSON carries. -/
private def checkDecodeInitialPayload : Except String Unit := do
  let json ← parseJsonText <| String.intercalate ""
    [ "{\"data\":{\"hero\":{\"name\":\"Aria\"}},"
    , "\"errors\":[{\"message\":\"boom\",\"path\":[\"hero\",\"name\"],"
    , "\"locations\":[{\"line\":2,\"column\":5}]}],"
    , "\"extensions\":{\"trace\":\"t1\"},\"hasNext\":true}" ]
  let expected : Initial :=
    { data := .value (Json.mkObj [("hero", Json.mkObj [("name", Json.str "Aria")])])
      errors :=
        #[ { message := "boom"
             path := #[.field "hero", .field "name"]
             locations := #[{ line := 2, column := 5 }] } ]
      extensions := some (Json.mkObj [("trace", Json.str "t1")])
      hasNext := true }
  let actual := GraphQL.Incremental.decodeInitial json
  if initialEqual actual (.ok expected) then pure ()
  else
    throw s!"decodeInitial returned {describeInitialOutcome actual}, expected \
      ok ({describeInitial expected})"

/-- I2 — DecodeSubsequentPayload. Actor: a Lean package consumer parsing a subsequent payload.
Boundary: `decodeSubsequent`. Outcome: the ordered defer and stream entries, the top-level
errors, the extensions, and `hasNext` equal the typed structures the inline JSON carries. -/
private def checkDecodeSubsequentPayload : Except String Unit := do
  let json ← parseJsonText <| String.intercalate ""
    [ "{\"incremental\":["
    , "{\"label\":\"d1\",\"path\":[\"hero\"],\"data\":{\"name\":\"Aria\"},"
    , "\"errors\":[{\"message\":\"partial\"}],\"extensions\":{\"x\":1}},"
    , "{\"label\":\"s1\",\"path\":[\"hero\",\"friends\"],"
    , "\"items\":[{\"name\":\"Bo\"},{\"name\":\"Cy\"}]}"
    , "],"
    , "\"errors\":[{\"message\":\"top\",\"path\":[\"items\",2]}],"
    , "\"extensions\":{\"trace\":\"t2\"},\"hasNext\":true}" ]
  let expected : Subsequent :=
    { incremental :=
        #[ .defer (some "d1") #[.field "hero"]
              (some (Json.mkObj [("name", Json.str "Aria")]))
              #[{ message := "partial" }]
              (some (Json.mkObj [("x", Json.num 1)]))
         , .stream (some "s1") #[.field "hero", .field "friends"]
              #[ Json.mkObj [("name", Json.str "Bo")]
               , Json.mkObj [("name", Json.str "Cy")] ]
              #[] none ]
      errors := #[{ message := "top", path := #[.field "items", .index 2] }]
      extensions := some (Json.mkObj [("trace", Json.str "t2")])
      hasNext := true }
  let actual := GraphQL.Incremental.decodeSubsequent json
  if subsequentEqual actual (.ok expected) then pure ()
  else
    throw s!"decodeSubsequent returned {describeSubsequentOutcome actual}, expected \
      ok ({describeSubsequent expected})"

/-- I3 — MissingHasNextDefaultsFalse. Actor: a Lean package consumer parsing payloads that omit
`hasNext`. Boundary: `decodeInitial` and `decodeSubsequent`. Outcome: both decoded payloads
carry `hasNext = false`. -/
private def checkMissingHasNextDefaultsFalse : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{}}"
  let subsequentJson ← parseJsonText "{\"incremental\":[]}"
  match GraphQL.Incremental.decodeInitial initialJson with
  | .error error => throw s!"decodeInitial was refused with {repr error}"
  | .ok initial =>
    match GraphQL.Incremental.decodeSubsequent subsequentJson with
    | .error error => throw s!"decodeSubsequent was refused with {repr error}"
    | .ok subsequent =>
      if initial.hasNext == false && subsequent.hasNext == false then pure ()
      else
        throw s!"decodeInitial.hasNext = {initial.hasNext} and decodeSubsequent.hasNext = \
          {subsequent.hasNext}, expected false and false"

/-- I4 — OrderedDeferAndStreamMerge. Actor: a Lean package consumer applying a defer that adds a
nested collection, a stream that appends to it, and a defer that updates one appended item.
Boundary: `start` then `apply`. Outcome: the exact accumulated document preserves the initial
`user.id` and `user.name`, adds the deferred `friends` array, appends the streamed item in
order, and merges the later defer into the appended item, retaining its `id` while updating
`name` and adding `age`; the returned state reports `hasNext = false`. -/
private def checkOrderedDeferAndStreamMerge : Except String Unit := do
  let initialJson ← parseJsonText
    "{\"data\":{\"user\":{\"id\":\"u1\",\"name\":\"Aria\"}},\"hasNext\":true}"
  let subsequentJson ← parseJsonText <| String.intercalate ""
    [ "{\"incremental\":["
    , "{\"path\":[\"user\"],\"data\":{\"friends\":[{\"id\":1,\"name\":\"Bo\"}]}},"
    , "{\"path\":[\"user\",\"friends\"],\"items\":[{\"id\":2,\"name\":\"Cy\"}]},"
    , "{\"path\":[\"user\",\"friends\",1],\"data\":{\"name\":\"Cyrus\",\"age\":8}}"
    , "],\"hasNext\":false}" ]
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  match GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent with
  | .error error => throw s!"the merge was refused with {repr error}"
  | .ok state =>
    let expected : Json :=
      Json.mkObj
        [ ("user",
            Json.mkObj
              [ ("id", Json.str "u1")
              , ("name", Json.str "Aria")
              , ("friends", Json.arr
                  #[ Json.mkObj [("id", Json.num 1), ("name", Json.str "Bo")]
                   , Json.mkObj
                       [ ("id", Json.num 2)
                       , ("name", Json.str "Cyrus")
                       , ("age", Json.num 8) ] ]) ]) ]
    combineAssertions
      [ if state.data == .value expected then .ok ()
        else
          .error s!"the merged document was {describeData state.data}, expected \
            value({expected.compress})"
      , if state.hasNext then
          .error "the returned state reported hasNext = true, expected false"
        else .ok () ]

/-- I5 — EmptyPathMergesObjectRoot. Actor: a Lean package consumer applying a defer whose path
is empty and whose data is an object. Boundary: `apply`. Outcome: the exact resulting document
contains both the prior root's member and the supplied one. -/
private def checkEmptyPathMergesObjectRoot : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{\"a\":1},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[],\"data\":{\"b\":2}}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  match GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent with
  | .error error => throw s!"the merge was refused with {repr error}"
  | .ok state =>
    let expected : Json := Json.mkObj [("a", Json.num 1), ("b", Json.num 2)]
    if state.data == .value expected then pure ()
    else
      throw s!"the merged document was {describeData state.data}, expected \
        value({expected.compress})"

/-- I6 — ErrorPathsAndArrivalOrder. Actor: a Lean package consumer merging an initial error and
a subsequent payload whose top-level and entry errors carry paths. Boundary: `apply`. Outcome:
the accumulated errors equal the arrival order, with the decoded `["items", 2]` path bound as
`#[.field "items", .index 2]`. -/
private def checkErrorPathsAndArrivalOrder : Except String Unit := do
  let initialJson ← parseJsonText <| String.intercalate ""
    [ "{\"data\":{\"hero\":{\"name\":\"Aria\"}},"
    , "\"errors\":[{\"message\":\"initial\"}],\"hasNext\":true}" ]
  let subsequentJson ← parseJsonText <| String.intercalate ""
    [ "{\"incremental\":[{\"path\":[\"hero\"],"
    , "\"errors\":[{\"message\":\"entry-one\",\"path\":[\"hero\",\"name\"]}]}],"
    , "\"errors\":[{\"message\":\"top\",\"path\":[\"items\",2]}],\"hasNext\":false}" ]
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  match GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent with
  | .error error => throw s!"the merge was refused with {repr error}"
  | .ok state =>
    let expected : Array GraphQL.Response.Error :=
      #[ { message := "initial" }
       , { message := "top", path := #[.field "items", .index 2] }
       , { message := "entry-one", path := #[.field "hero", .field "name"] } ]
    let expectedBoundPath : GraphQL.Response.Path := #[.field "items", .index 2]
    let decodedTopPath : GraphQL.Response.Path :=
      match subsequent.errors[0]? with
      | some error => error.path
      | none => #[]
    combineAssertions
      [ if state.errors == expected then .ok ()
        else
          .error s!"the accumulated errors were {repr state.errors}, expected \
            {repr expected}"
      , if decodedTopPath == expectedBoundPath then .ok ()
        else
          .error s!"the decoded top-level path was {repr decodedTopPath}, expected \
            {repr expectedBoundPath}" ]

/-- I7 — ApplyAfterCompletion. Actor: a Lean package consumer applying a subsequent payload to a
state that reported `hasNext = false`. Boundary: `apply`. Outcome: the result is exactly
`.error .afterCompletion`. -/
private def checkApplyAfterCompletion : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{},\"hasNext\":false}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[\"items\"],\"items\":[1]}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  let actual := GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent
  if mergeEqual actual (.error .afterCompletion) then pure ()
  else
    throw s!"apply returned {describeMergeOutcome actual}, expected error (afterCompletion)"

/-- I8 — MissingPath. Actor: a Lean package consumer applying a defer whose traversal path names
a missing member. Boundary: `apply`. Outcome: the result is exactly `.error .noSuchPath`. -/
private def checkMissingPath : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{\"hero\":{\"name\":\"Aria\"}},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[\"villain\",\"name\"],\"data\":\"Nobody\"}],\
      \"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  let actual := GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent
  if mergeEqual actual (.error .noSuchPath) then pure ()
  else
    throw s!"apply returned {describeMergeOutcome actual}, expected error (noSuchPath)"

/-- I9 — StreamTargetNotArray. Actor: a Lean package consumer applying a stream entry whose path
resolves to a non-array value. Boundary: `apply`. Outcome: the result is exactly
`.error .notAnArray`. -/
private def checkStreamTargetNotArray : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{\"hero\":{\"name\":\"Aria\"}},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[\"hero\"],\"items\":[1]}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  let actual := GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent
  if mergeEqual actual (.error .notAnArray) then pure ()
  else
    throw s!"apply returned {describeMergeOutcome actual}, expected error (notAnArray)"

/-- I10 — WrongFinalContainer. Actor: a Lean package consumer applying a defer whose final field
segment is reached at a non-object container. Boundary: `apply`. Outcome: the result is exactly
`.error .cannotSet`. -/
private def checkWrongFinalContainer : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{\"hero\":\"Aria\"},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[\"hero\",\"name\"],\"data\":\"Aria\"}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  let actual := GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent
  if mergeEqual actual (.error .cannotSet) then pure ()
  else
    throw s!"apply returned {describeMergeOutcome actual}, expected error (cannotSet)"

/-- I11 — MalformedPath. Actor: a Lean package consumer decoding an entry whose path holds an
invalid segment. Boundary: `decodeSubsequent`. Outcome: the result is
`.error (.malformedPayload _)`. -/
private def checkMalformedPath : Except String Unit := do
  let json ← parseJsonText
    "{\"incremental\":[{\"path\":[\"items\",true],\"data\":[]}]}"
  match GraphQL.Incremental.decodeSubsequent json with
  | .error (.malformedPayload _) => pure ()
  | other =>
    .error s!"decodeSubsequent returned {describeSubsequentOutcome other}, expected \
      error (malformedPayload _)"

/-- I12 — MalformedHasNext. Actor: a Lean package consumer decoding a payload whose `hasNext`
is not a boolean. Boundary: `decodeInitial`. Outcome: the result is
`.error (.malformedPayload _)`. -/
private def checkMalformedHasNext : Except String Unit := do
  let json ← parseJsonText "{\"data\":{},\"hasNext\":\"yes\"}"
  match GraphQL.Incremental.decodeInitial json with
  | .error (.malformedPayload _) => pure ()
  | other =>
    .error s!"decodeInitial returned {describeInitialOutcome other}, expected \
      error (malformedPayload _)"

/-- I13 — DataAndItemsTogether. Actor: a Lean package consumer decoding an entry carrying both
`data` and `items`. Boundary: `decodeSubsequent`. Outcome: the result is
`.error (.malformedPayload _)`. -/
private def checkDataAndItemsTogether : Except String Unit := do
  let json ← parseJsonText
    "{\"incremental\":[{\"path\":[\"items\"],\"data\":{},\"items\":[]}]}"
  match GraphQL.Incremental.decodeSubsequent json with
  | .error (.malformedPayload _) => pure ()
  | other =>
    .error s!"decodeSubsequent returned {describeSubsequentOutcome other}, expected \
      error (malformedPayload _)"

/-- I14 — RefusedMergeHasNoPartialResult. Actor: a Lean package consumer applying a payload whose
first entry would update the document and whose later entry addresses a missing path. Boundary:
`apply`. Outcome: the result is exactly `.error .noSuchPath`, not an accepted state, so no
partially merged document is returned. -/
private def checkRefusedMergeHasNoPartialResult : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{\"hero\":{}},\"hasNext\":true}"
  let subsequentJson ← parseJsonText <| String.intercalate ""
    [ "{\"incremental\":["
    , "{\"path\":[\"hero\"],\"data\":{\"name\":\"Aria\"}},"
    , "{\"path\":[\"villain\",\"name\"],\"data\":\"Nobody\"}"
    , "],\"hasNext\":false}" ]
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  let state := GraphQL.Incremental.start initial
  let actual := GraphQL.Incremental.apply state subsequent
  match actual with
  | .error .noSuchPath => pure ()
  | other =>
    .error s!"apply returned {describeMergeOutcome other}, expected \
      error (noSuchPath) with no merged state"

/-- I16 — EmptyPathNullReplacesRoot. Actor: a Lean package consumer applying a defer whose path
is empty and whose data is null. Boundary: `apply`. Outcome: the final document is exactly
`Data.null`, replacing the prior root. -/
private def checkEmptyPathNullReplacesRoot : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{\"a\":1},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[],\"data\":null}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  match GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent with
  | .error error => throw s!"the merge was refused with {repr error}"
  | .ok state =>
    if state.data == .null then pure ()
    else throw s!"the merged document was {describeData state.data}, expected null"

/-- I17 — NestedObjectDeferMergesRecursively. Actor: a Lean package consumer applying object
defer data to an existing nested object. Boundary: `apply`. Outcome: the exact final document
preserves the omitted sibling keys at each level, updates the supplied nested key, and adds the
previously absent field. -/
private def checkNestedObjectDeferMergesRecursively : Except String Unit := do
  let initialJson ← parseJsonText
    "{\"data\":{\"profile\":{\"id\":\"p1\",\"settings\":{\"theme\":\"light\",\
      \"locale\":\"en\"}}},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[\"profile\"],\"data\":{\"settings\":{\"theme\":\"dark\"},\
      \"nickname\":\"Nia\"}}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  match GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent with
  | .error error => throw s!"the merge was refused with {repr error}"
  | .ok state =>
    let expected : Json :=
      Json.mkObj
        [ ("profile",
            Json.mkObj
              [ ("id", Json.str "p1")
              , ("settings",
                  Json.mkObj [("theme", Json.str "dark"), ("locale", Json.str "en")])
              , ("nickname", Json.str "Nia") ]) ]
    if state.data == .value expected then pure ()
    else
      throw s!"the merged document was {describeData state.data}, expected \
        value({expected.compress})"

/-- I18 — ArrayDeferReplacesArray. Actor: a Lean package consumer applying array defer data at an
existing field. Boundary: `apply`. Outcome: the exact final document carries the supplied array,
replacing the prior array rather than concatenating with it. -/
private def checkArrayDeferReplacesArray : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{\"tags\":[\"old\"]},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[\"tags\"],\"data\":[\"new\"]}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  match GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent with
  | .error error => throw s!"the merge was refused with {repr error}"
  | .ok state =>
    let expected : Json := Json.mkObj [("tags", Json.arr #[Json.str "new"])]
    if state.data == .value expected then pure ()
    else
      throw s!"the merged document was {describeData state.data}, expected \
        value({expected.compress})"

/-- I19 — ScalarDeferReplacesValue. Actor: a Lean package consumer applying scalar defer data to
an existing object-valued field. Boundary: `apply`. Outcome: the exact final document carries
the supplied scalar at that field. -/
private def checkScalarDeferReplacesValue : Except String Unit := do
  let initialJson ← parseJsonText "{\"data\":{\"score\":{\"value\":1}},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[\"score\"],\"data\":7}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  match GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent with
  | .error error => throw s!"the merge was refused with {repr error}"
  | .ok state =>
    let expected : Json := Json.mkObj [("score", Json.num 7)]
    if state.data == .value expected then pure ()
    else
      throw s!"the merged document was {describeData state.data}, expected \
        value({expected.compress})"

/-- I20 — NullDeferSetsNull. Actor: a Lean package consumer applying null defer data at a
nonempty path. Boundary: `apply`. Outcome: the exact final document carries null at that path. -/
private def checkNullDeferSetsNull : Except String Unit := do
  let initialJson ← parseJsonText
    "{\"data\":{\"user\":{\"nickname\":\"Nia\"}},\"hasNext\":true}"
  let subsequentJson ← parseJsonText
    "{\"incremental\":[{\"path\":[\"user\",\"nickname\"],\"data\":null}],\"hasNext\":false}"
  let (initial, subsequent) ← decodeMergeInputs initialJson subsequentJson
  match GraphQL.Incremental.apply (GraphQL.Incremental.start initial) subsequent with
  | .error error => throw s!"the merge was refused with {repr error}"
  | .ok state =>
    let expected : Json := Json.mkObj [("user", Json.mkObj [("nickname", Json.null)])]
    if state.data == .value expected then pure ()
    else
      throw s!"the merged document was {describeData state.data}, expected \
        value({expected.compress})"

/-- The entry decoder at its exact public type. -/
private def publicDecodeIncremental :
    Json → Except GraphQL.Incremental.MergeError GraphQL.Incremental.Incremental :=
  GraphQL.Incremental.decodeIncremental

/-- The initial decoder at its exact public type. -/
private def publicDecodeInitial :
    Json → Except GraphQL.Incremental.MergeError GraphQL.Incremental.Initial :=
  GraphQL.Incremental.decodeInitial

/-- The subsequent decoder at its exact public type. -/
private def publicDecodeSubsequent :
    Json → Except GraphQL.Incremental.MergeError GraphQL.Incremental.Subsequent :=
  GraphQL.Incremental.decodeSubsequent

/-- The merge start at its exact public type. -/
private def publicIncrementalStart :
    GraphQL.Incremental.Initial → GraphQL.Incremental.MergeState :=
  GraphQL.Incremental.start

/-- The merge step at its exact public type. -/
private def publicIncrementalApply :
    GraphQL.Incremental.MergeState → GraphQL.Incremental.Subsequent →
      Except GraphQL.Incremental.MergeError GraphQL.Incremental.MergeState :=
  GraphQL.Incremental.apply

/-- The public incremental signature bindings. -/
private def checkIncrementalPublicSignatures : Except String Unit := do
  let _decodeIncremental := publicDecodeIncremental
  let _decodeInitial := publicDecodeInitial
  let _decodeSubsequent := publicDecodeSubsequent
  let _start := publicIncrementalStart
  let _apply := publicIncrementalApply
  pure ()

/-- Actor: a Lean package consumer loading `GraphQL.Incremental`. Boundary: the module's
compiler-resolved import closure. Outcome: the closure contains `GraphQL.Response`, excludes
`Http.Sse`, and contains no session, engine, or transport adapter module. -/
private unsafe def checkIncrementalImportClosure : IO (Except String Unit) := do
  let forbiddenControl : Array Lean.Name := #[`Http.Session, `Http.Engine]
  if !forbiddenControl.all forbiddenModule then
    return .error "the detector does not flag every forbidden control name"
  let closure ← loadClosure `GraphQL.Incremental
  let mut failures : Array String := #[]
  if !closure.contains `GraphQL.Response then
    failures := failures.push
      "GraphQL.Incremental's closure does not contain GraphQL.Response"
  if closure.contains `Http.Sse then
    failures := failures.push
      "GraphQL.Incremental's closure contains Http.Sse; the incremental merge must not import \
        the SSE transport module"
  let offending := closure.filter forbiddenModule
  if !offending.isEmpty then
    failures := failures.push
      s!"GraphQL.Incremental's closure contains forbidden modules: \
        {String.intercalate ", " (offending.toList.map fun name => name.toString)}"
  if failures.isEmpty then
    return .ok ()
  else
    return .error (String.intercalate "; " failures.toList)

/-- I15 — IncrementalPublicSignaturesAndImportClosure. Actor: a Lean package consumer importing
`GraphQL.Incremental`. Boundary: the decoders and merge bind at their exact public types, and
the module's compiler-resolved import closure excludes `Http.Sse`, the session and engine
modules, and the transport adapter modules. Outcome: both structural conditions hold. -/
private unsafe def checkIncrementalPublicSignaturesAndImportClosure :
    IO (Except String Unit) := do
  let signatures := checkIncrementalPublicSignatures
  let closure ← checkIncrementalImportClosure
  let combined : Except String Unit :=
    match signatures, closure with
    | .ok (), .ok () => .ok ()
    | .error message, .ok () => .error message
    | .ok (), .error message => .error message
    | .error left, .error right => .error s!"{left}; {right}"
  return combined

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
  let lineEndingsResult := checkLineEndingsAndSplitCRLF
  let bomCommentsResult := checkBomCommentsStateAndMultilineData
  let blankLineResult := checkBlankLineWithoutDataDoesNotDispatch
  let serializeRoundTripResult := checkSerializeParserEventRoundTrip
  let nextRoundTripResult := checkNextPayloadRoundTrip
  let completeRoundTripResult := checkCompleteRoundTrip
  let errorRoundTripResult := checkErrorPayloadRoundTrip
  let multilineJsonResult := checkMultilineJsonPayloadRoundTrip
  let unsupportedTypeResult := checkUnsupportedEventType
  let nextAfterCompleteResult := checkNextAfterComplete
  let completeCarriesDataResult := checkCompleteCarriesData
  let errorWithoutErrorsResult := checkErrorWithoutErrors
  let eventAfterErrorResult := checkAnyEventAfterTerminalError
  let malformedJsonResult := checkMalformedJsonPayload
  let postMappingResult := checkSsePostRequestMapping
  let publicSignaturesResult := checkSsePublicSignatures
  let closureResult ← checkSseImportClosure
  let finishDiscardResult := checkFinishDiscardsIncompleteAtEOF
  let splitMultibyteResult := checkSplitMultibyteUtf8AcrossPieces
  let invalidUtf8Result := checkInvalidUtf8UsesReplacementCharacter
  let decodeInitialResult := checkDecodeInitialPayload
  let decodeSubsequentResult := checkDecodeSubsequentPayload
  let missingHasNextResult := checkMissingHasNextDefaultsFalse
  let orderedMergeResult := checkOrderedDeferAndStreamMerge
  let emptyPathResult := checkEmptyPathMergesObjectRoot
  let errorOrderResult := checkErrorPathsAndArrivalOrder
  let afterCompletionResult := checkApplyAfterCompletion
  let missingPathResult := checkMissingPath
  let notAnArrayResult := checkStreamTargetNotArray
  let cannotSetResult := checkWrongFinalContainer
  let malformedPathResult := checkMalformedPath
  let malformedHasNextResult := checkMalformedHasNext
  let dataAndItemsResult := checkDataAndItemsTogether
  let refusedMergeResult := checkRefusedMergeHasNoPartialResult
  let emptyPathNullResult := checkEmptyPathNullReplacesRoot
  let nestedMergeResult := checkNestedObjectDeferMergesRecursively
  let arrayReplacementResult := checkArrayDeferReplacesArray
  let scalarReplacementResult := checkScalarDeferReplacesValue
  let nullValueResult := checkNullDeferSetsNull
  let incrementalClosureResult ← checkIncrementalPublicSignaturesAndImportClosure
  let lineEndingsOk ← report "LineEndingsAndSplitCRLF" lineEndingsResult
  let bomCommentsOk ← report "BomCommentsStateAndMultilineData" bomCommentsResult
  let blankLineOk ← report "BlankLineWithoutDataDoesNotDispatch" blankLineResult
  let serializeRoundTripOk ←
    report "SerializeParserEventRoundTrip" serializeRoundTripResult
  let nextRoundTripOk ← report "NextPayloadRoundTrip" nextRoundTripResult
  let completeRoundTripOk ← report "CompleteRoundTrip" completeRoundTripResult
  let errorRoundTripOk ← report "ErrorPayloadRoundTrip" errorRoundTripResult
  let multilineJsonOk ← report "MultilineJsonPayloadRoundTrip" multilineJsonResult
  let unsupportedTypeOk ← report "UnsupportedEventType" unsupportedTypeResult
  let nextAfterCompleteOk ← report "NextAfterComplete" nextAfterCompleteResult
  let completeCarriesDataOk ← report "CompleteCarriesData" completeCarriesDataResult
  let errorWithoutErrorsOk ← report "ErrorWithoutErrors" errorWithoutErrorsResult
  let eventAfterErrorOk ← report "AnyEventAfterTerminalError" eventAfterErrorResult
  let malformedJsonOk ← report "MalformedJsonPayload" malformedJsonResult
  let postMappingOk ← report "SsePostRequestMapping" postMappingResult
  let publicSignaturesOk ← report "SsePublicSignatures" publicSignaturesResult
  let closureOk ← report "SseImportClosure" closureResult
  let finishDiscardOk ← report "FinishDiscardsIncompleteAtEOF" finishDiscardResult
  let splitMultibyteOk ← report "SplitMultibyteUtf8AcrossPieces" splitMultibyteResult
  let invalidUtf8Ok ← report "InvalidUtf8UsesReplacementCharacter" invalidUtf8Result
  let decodeInitialOk ← report "DecodeInitialPayload" decodeInitialResult
  let decodeSubsequentOk ← report "DecodeSubsequentPayload" decodeSubsequentResult
  let missingHasNextOk ← report "MissingHasNextDefaultsFalse" missingHasNextResult
  let orderedMergeOk ← report "OrderedDeferAndStreamMerge" orderedMergeResult
  let emptyPathOk ← report "EmptyPathMergesObjectRoot" emptyPathResult
  let errorOrderOk ← report "ErrorPathsAndArrivalOrder" errorOrderResult
  let afterCompletionOk ← report "ApplyAfterCompletion" afterCompletionResult
  let missingPathOk ← report "MissingPath" missingPathResult
  let notAnArrayOk ← report "StreamTargetNotArray" notAnArrayResult
  let cannotSetOk ← report "WrongFinalContainer" cannotSetResult
  let malformedPathOk ← report "MalformedPath" malformedPathResult
  let malformedHasNextOk ← report "MalformedHasNext" malformedHasNextResult
  let dataAndItemsOk ← report "DataAndItemsTogether" dataAndItemsResult
  let refusedMergeOk ← report "RefusedMergeHasNoPartialResult" refusedMergeResult
  let emptyPathNullOk ← report "EmptyPathNullReplacesRoot" emptyPathNullResult
  let nestedMergeOk ← report "NestedObjectDeferMergesRecursively" nestedMergeResult
  let arrayReplacementOk ← report "ArrayDeferReplacesArray" arrayReplacementResult
  let scalarReplacementOk ← report "ScalarDeferReplacesValue" scalarReplacementResult
  let nullValueOk ← report "NullDeferSetsNull" nullValueResult
  let incrementalClosureOk ←
    report "IncrementalPublicSignaturesAndImportClosure" incrementalClosureResult
  if lineEndingsOk && bomCommentsOk && blankLineOk && serializeRoundTripOk && nextRoundTripOk
      && completeRoundTripOk && errorRoundTripOk && multilineJsonOk && unsupportedTypeOk
      && nextAfterCompleteOk && completeCarriesDataOk && errorWithoutErrorsOk
      && eventAfterErrorOk && malformedJsonOk && postMappingOk && publicSignaturesOk
      && closureOk && finishDiscardOk && splitMultibyteOk && invalidUtf8Ok
      && decodeInitialOk && decodeSubsequentOk && missingHasNextOk
      && orderedMergeOk && emptyPathOk && errorOrderOk && afterCompletionOk && missingPathOk
      && notAnArrayOk && cannotSetOk && malformedPathOk && malformedHasNextOk
      && dataAndItemsOk && refusedMergeOk && emptyPathNullOk && nestedMergeOk
      && arrayReplacementOk && scalarReplacementOk && nullValueOk
      && incrementalClosureOk then
    IO.println "all SSE protocol checks passed"
  else
    IO.println "SSE protocol checks failed"
    IO.Process.exit 1
