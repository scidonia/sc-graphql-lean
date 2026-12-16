import GraphQL.Incremental
import GraphQL.Protocol.Sse
import GraphQL.Response
import Http.Value

/-!
  Why one adapter operation did not complete.

  Each effectful boundary keeps its typed cause. A carrier failure keeps the pool's error
  unchanged, so the caller can tell its own carrier's phases apart; an invalid resume header keeps
  the header constructor's refusal; and the two protocol refusals keep the pure cores' types, so a
  malformed subscription event and a refused incremental merge stay distinguishable. A response
  that is not an event stream is refused before any event is pulled: the pooled stream route
  validates neither the status nor the media type, so the adapter checks them itself. A peer's
  GraphQL `error` event is reported with the response envelope it carried, because the stream
  failed while still speaking the protocol.
-/
namespace TransportSse

/-- Why one adapter operation did not complete. -/
inductive Error (CarrierError : Type) where
  /-- The exchange could not be opened; `cause` is the pool's own failure. -/
  | start (cause : CarrierError)
  /-- A body read failed; `cause` is the pool's own failure. -/
  | read (cause : CarrierError)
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

/-- The failure as one line, keeping the underlying typed cause visible. -/
def Error.toString [inst : ToString CarrierError] : Error CarrierError → String
  | .start cause => "start: " ++ inst.toString cause
  | .read cause => "read: " ++ inst.toString cause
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

instance [ToString CarrierError] : ToString (Error CarrierError) := ⟨Error.toString⟩

end TransportSse
