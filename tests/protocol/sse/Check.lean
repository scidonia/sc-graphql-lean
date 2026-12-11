import GraphQL.Protocol.Sse
import Lean

/-!
# SSE protocol behavior checks

Actor: a Lean package consumer importing `GraphQL.Protocol.Sse` and calling its public pure
protocol API.

Boundary: the module's public `Parser.initial`, `Parser.feed`, `Parser.finish`, `serialize`,
`encode`, `decode`, `Stream.initial`, `Stream.step`, `Stream.apply`, and `postRequest` entry
points, plus the compiler-resolved import closure of `GraphQL.Protocol.Sse`.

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

/-- Actor: a Lean package consumer feeding a comment-only block. Boundary: `Parser.feed`.
Outcome: the block's blank line dispatches no event at all. -/
private def checkBlankLineWithoutDataDoesNotDispatch : Except String Unit := do
  let (_, events) :=
    GraphQL.Protocol.Sse.Parser.feed GraphQL.Protocol.Sse.Parser.initial
      ": only a comment\r\n\r\n".toUTF8
  if events.isEmpty then pure ()
  else throw s!"a block without data emitted {repr events}"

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
  if lineEndingsOk && bomCommentsOk && blankLineOk && serializeRoundTripOk && nextRoundTripOk
      && completeRoundTripOk && errorRoundTripOk && multilineJsonOk && unsupportedTypeOk
      && nextAfterCompleteOk && completeCarriesDataOk && errorWithoutErrorsOk
      && eventAfterErrorOk && malformedJsonOk && postMappingOk && publicSignaturesOk
      && closureOk then
    IO.println "all SSE protocol checks passed"
  else
    IO.println "SSE protocol checks failed"
    IO.Process.exit 1
