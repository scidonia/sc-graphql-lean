import GraphQL.Incremental
import GraphQL.Protocol.Sse
import GraphQL.Response
import Http.Session.Transport
import Http.Value
import TransportLeanin.Client.Error

/-!
  Why one adapter operation did not complete.

  Each effectful boundary keeps its typed cause. The stream's policy failure keeps the client's
  error unchanged, so the caller can tell its own carrier's phases apart, and the open, read, and
  close phases stay distinct; an invalid resume header keeps the header constructor's refusal;
  and the two protocol refusals keep the pure cores' types, so a malformed subscription event and
  a refused incremental merge stay distinguishable. A response that is not an event stream is
  refused before any event is pulled: the streaming route validates neither the status nor the
  media type, so the adapter checks them itself. A peer's GraphQL `error` event is reported with
  the response envelope it carried, because the stream failed while still speaking the protocol.
-/

namespace TransportSse

/-- Why one adapter operation did not complete. -/
inductive Error where
  /-- The exchange could not be opened, or its response head was not delivered; the failure is
  the client stream's own typed policy or delivery failure. -/
  | start (failure : Http.Session.StreamPolicyFailure TransportLeanin.Client.Error)
  /-- A body read failed; the failure is the client stream's own typed policy or delivery
  failure. -/
  | read (failure : Http.Session.StreamPolicyFailure TransportLeanin.Client.Error)
  /-- Releasing the stream failed; the failure is the client stream's own typed policy or
  delivery failure. -/
  | close (failure : Http.Session.StreamPolicyFailure TransportLeanin.Client.Error)
  /-- The resume identifier cannot be a header value: it carries a control character, including
  CR, LF, or NUL. -/
  | requestHeader (error : Http.HeaderError)
  /-- A framing event or its subscription payload was refused by the pure SSE core. -/
  | decode (error : GraphQL.Protocol.Sse.SseError)
  /-- An incremental payload was malformed, or the merge refused it. -/
  | merge (error : GraphQL.Incremental.MergeError)
  /-- The peer sent a GraphQL `error` event; the response envelope carries its errors. -/
  | streamError (response : GraphQL.Response.Response Lean.Json)
  /-- The response status is not `200`. An event stream is opened by a successful response. -/
  | unexpectedStatus (status : Http.Status)
  /-- The response media type is not `text/event-stream`; `value` is the field's first value, or
  `none` when the response carried none. Parameters are ignored when the base type is compared. -/
  | unexpectedContentType (value : Option String)

/-- Render one client stream failure as one line, keeping the underlying typed cause visible. -/
private def describeStreamFailure
    (failure : Http.Session.StreamFailure TransportLeanin.Client.Error) : String :=
  match failure with
  | .transport error => toString error
  | .unsupported => "the transport does not serve this kind of stream"
  | .invalidRetryBudget => "the retry policy permits no first attempt"
  | .cancelled => "the stream was cancelled"
  | .deadline => "the stream deadline expired"
  | .adapterFailure detail => "the adapter failed: " ++ detail

/-- Render one client stream policy failure as one line, naming its class and detail. -/
private def describePolicyFailure
    (failure : Http.Session.StreamPolicyFailure TransportLeanin.Client.Error) : String :=
  match failure with
  | .stream inner => describeStreamFailure inner
  | .refusal refusal =>
    match refusal with
    | .wrongWorker => "the owner lane belongs to a different worker"
    | .unboundContext => "no owner-lane context is available"
    | .bodyTooLarge limit => s!"the response body exceeded {limit} octets"
    | .unsupportedLocation value => s!"unsupported redirect location: {value}"
    | .unsupportedKind kind => s!"unsupported stream kind: {reprStr kind}"
  | .deliveryFailed detail => "stream delivery failed: " ++ detail

/-- The failure as one line, keeping the underlying typed cause visible. -/
def Error.toString : Error → String
  | .start failure => "start: " ++ describePolicyFailure failure
  | .read failure => "read: " ++ describePolicyFailure failure
  | .close failure => "close: " ++ describePolicyFailure failure
  | .requestHeader error => s!"invalid resume identifier: {repr error}"
  | .decode error => s!"decode: {repr error}"
  | .merge error => s!"merge: {repr error}"
  | .streamError response =>
    "stream error: " ++ (GraphQL.Protocol.Http.responseBody response).compress
  | .unexpectedStatus status =>
    s!"the response status is {status.code}, but an event stream is opened by 200"
  | .unexpectedContentType value =>
    let rendered :=
      match value with
      | some field => field
      | none => "(no Content-Type field)"
    s!"the response media type is {rendered}, not text/event-stream"

instance : ToString Error := ⟨Error.toString⟩

end TransportSse
