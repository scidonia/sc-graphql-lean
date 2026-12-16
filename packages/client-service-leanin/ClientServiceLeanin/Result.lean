/-
  The public request and result values of the service.

  An operation is the pure GraphQL-over-HTTP request: the executable document together with its
  optional `operationName`, `variables`, and `extensions`. The response mapping that carries it is
  `GraphQL.Protocol.Http.postRequest`, and this package adds no request field of its own.

  A result is either the protocol mapping's classification of the response — a GraphQL envelope
  with its status and media type, an HTTP or intermediary failure, or a malformed body — the typed
  refusal of a request that selects a subscription, which this HTTP exchange does not carry, or
  the typed failure of the carrier exchange. Keeping these apart means a caller cannot mistake a
  failed exchange for an HTTP failure the peer sent, and the carrier failure keeps the adapter's
  own constructors instead of being flattened to text.
-/
import GraphQL.Protocol.Http
import TransportLeanin.Error

namespace ClientServiceLeanin

/-- One operation the service exchanges: a GraphQL-over-HTTP request over the configured endpoint.
The service publishes the response it receives; it does not decode the document or bind variables
itself, because the pure mapping already carries them. -/
abbrev Operation := GraphQL.Protocol.Http.Request

/-- What one accepted operation produced: the classified response, the refusal of a subscription,
or the exchange's typed failure. -/
inductive Result where
  /-- The response the peer sent, judged jointly by its media type and status. -/
  | classified (classification : GraphQL.Protocol.Http.ResponseClassification)
  /-- The request selects a subscription, which this HTTP exchange does not carry; no exchange was
  attempted and no carrier was contacted. -/
  | unsupportedSubscription
  /-- The exchange did not carry a response; the carrier adapter's own cause is retained. -/
  | transportError (error : TransportLeanin.Error)
deriving BEq

end ClientServiceLeanin
