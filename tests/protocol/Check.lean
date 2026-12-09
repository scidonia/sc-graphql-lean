import GraphQL.Protocol.Http
import GraphQL.Language.Parser
import Lean

/-!
# Protocol behavior checks

Actor: a Lean package consumer preparing a GraphQL HTTP request, or loading the protocol's public
modules.

Boundary: `GraphQL.Protocol.Http.postRequest` for the POST mapping,
`GraphQL.Protocol.Http.getRequest` for the GET mapping and its mutation refusal, and the
compiler-resolved import closures of `GraphQL.Protocol` and `GraphQL.Protocol.Http` for the
dependency boundary.

Each case prints one result and the run exits nonzero when any case does not hold. The inputs are
inline values; no fixture, clock, network, or external service is involved.
-/

open Lean (Json)

/-! ## POST request encoding -/

/-- An inline document naming one query operation with one variable. -/
private def postDocument : GraphQL.Language.Document :=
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
private def postRequestBody : GraphQL.Protocol.Http.Request :=
  { document := postDocument
    operationName := some "Hero"
    variables := some (Json.mkObj [("id", Json.str "42")])
    extensions := some (Json.mkObj [("trace", Json.str "abc")]) }

/-- A distinct endpoint the mapping must carry unchanged. -/
private def postEndpoint : _root_.Http.Url :=
  { scheme := "https", host := "api.example.test", port := some 8443, path := "/graphql" }

/-- The parsed value of the first header with the given name. -/
private def headerValue? (headers : Array _root_.Http.Header) (name : String) : Option String :=
  (headers.find? fun header => header.nameEq name).bind fun header => header.textValue?

private def expectHeader (headers : Array _root_.Http.Header) (name expected : String) :
    Except String Unit :=
  match headerValue? headers name with
  | none => .error s!"the request carries no {name} header"
  | some value =>
    if value == expected then .ok ()
    else .error s!"{name} was {value}, expected {expected}"

private def expectMember (body : Json) (name : String) (expected : Json) : Except String Unit :=
  match body.getObjVal? name with
  | .error _ => .error s!"the request body has no {name} member"
  | .ok value =>
    if value == expected then .ok ()
    else .error s!"{name} was {value.compress}, expected {expected.compress}"

private def parseBody (body : ByteArray) : Except String Json :=
  match String.fromUTF8? body with
  | none => .error "the request body is not UTF-8"
  | some text =>
    match Json.parse text with
    | .error message => .error s!"the request body is not JSON: {message}"
    | .ok json => .ok json

/-- Actor: a Lean package consumer preparing a POST request for a GraphQL operation.
Boundary: `GraphQL.Protocol.Http.postRequest`.
Outcome: the returned request carries POST, the supplied endpoint, a JSON content type, the
declared Accept preference, and a JSON body whose members equal the supplied request's document,
operation name, variables, and extensions. -/
private def checkPostRequestEncoding : Except String Unit := do
  let sent := GraphQL.Protocol.Http.postRequest postEndpoint postRequestBody
  if sent.method != .post then
    throw s!"method was {sent.method.toString}, expected POST"
  if sent.url != postEndpoint then
    throw s!"url was {sent.url.render}, expected {postEndpoint.render}"
  expectHeader sent.headers "Content-Type" "application/json"
  expectHeader sent.headers "Accept" GraphQL.Protocol.Http.acceptPreference
  let body ← parseBody sent.body
  expectMember body "query" (Json.str (GraphQL.Language.printDocument postRequestBody.document))
  match postRequestBody.operationName with
  | none => throw "the input request carries no operation name"
  | some name => expectMember body "operationName" (Json.str name)
  match postRequestBody.variables with
  | none => throw "the input request carries no variables"
  | some variables => expectMember body "variables" variables
  match postRequestBody.extensions with
  | none => throw "the input request carries no extensions"
  | some extensions => expectMember body "extensions" extensions

/-! ## GET request encoding -/

/-- An endpoint whose query is already encoded text with percent escapes and `+` spelling that the
mapping must carry byte-for-byte. -/
private def rawGetEndpoint : _root_.Http.Url :=
  { scheme := "http"
    host := "raw.example.test"
    port := some 8080
    path := "/graphql/raw"
    query := .raw "sig=a%2Bb+c&page.id=%E2%9C%93" }

/-- An endpoint whose query is decoded pairs the mapping must keep in their order. -/
private def paramsGetEndpoint : _root_.Http.Url :=
  { scheme := "https"
    host := "params.example.test"
    port := some 9443
    path := "/graphql/params"
    query := .params #[("page", "2"), ("lang", "nl BE")] }

/-- An endpoint with no query, so the GraphQL parameters are the only ones written. -/
private def emptyGetEndpoint : _root_.Http.Url :=
  { scheme := "https"
    host := "empty.example.test"
    port := none
    path := "/graphql/empty"
    query := .empty }

/-- The parameters a GET carries, in the order the request's members are written, each derived
from the request the consumer supplied. -/
private def expectedGetParameters (request : GraphQL.Protocol.Http.Request) :
    List (String × String) :=
  [("query", GraphQL.Language.printDocument request.document)]
    ++ (match request.operationName with
        | some name => [("operationName", name)]
        | none => [])
    ++ (match request.variables with
        | some variables => [("variables", variables.compress)]
        | none => [])
    ++ (match request.extensions with
        | some extensions => [("extensions", extensions.compress)]
        | none => [])

/-- Append the GraphQL parameters to an endpoint query with the package's own `Query.append`, so
the expected value is the endpoint's route and query followed by the request's parameters. -/
private def appendGetParameters (query : _root_.Http.Query) (pairs : List (String × String)) :
    _root_.Http.Query :=
  pairs.foldl (fun query (name, value) => query.append name value) query

/-- The GET request keeps the endpoint's scheme, host, port, and path. -/
private def expectGetRoute (endpoint : _root_.Http.Url) (sent : _root_.Http.Request) :
    Except String Unit := do
  if sent.method != .get then
    throw s!"the method was {sent.method.toString}, expected GET"
  if sent.url.scheme != endpoint.scheme then
    throw s!"the scheme was {sent.url.scheme}, expected {endpoint.scheme}"
  if sent.url.host != endpoint.host then
    throw s!"the host was {sent.url.host}, expected {endpoint.host}"
  if sent.url.port != endpoint.port then
    throw s!"the port was {repr sent.url.port}, expected {repr endpoint.port}"
  if sent.url.path != endpoint.path then
    throw s!"the path was {sent.url.path}, expected {endpoint.path}"

/-- A GET carries only the declared `Accept` preference and no body. -/
private def expectGetHeadersAndBody (sent : _root_.Http.Request) : Except String Unit := do
  if sent.headers.size != 1 then
    throw s!"the GET request carries {sent.headers.size} headers, expected only Accept"
  expectHeader sent.headers "Accept" GraphQL.Protocol.Http.acceptPreference
  if sent.body != .empty then
    throw "the GET request carries a body"

/-- Actor: a Lean package consumer constructing a GET request from an endpoint and a GraphQL
request. Boundary: `GraphQL.Protocol.Http.getRequest`. Outcome: the result is a GET carrying the
endpoint's route unchanged, the endpoint's own query preserved, then the request's parameters
appended, with only the Accept preference header and no body. -/
private def checkGetEncoding (endpoint : _root_.Http.Url)
    (request : GraphQL.Protocol.Http.Request) (label : String) : Except String Unit := do
  match GraphQL.Protocol.Http.getRequest endpoint request with
  | .error error => throw s!"{label}: the mapping refused the request ({repr error})"
  | .ok sent =>
    let checked : Except String Unit := do
      expectGetRoute endpoint sent
      expectGetHeadersAndBody sent
      let expected := appendGetParameters endpoint.query (expectedGetParameters request)
      if sent.url.query != expected then
        throw s!"the query was {sent.url.query.render}, expected {expected.render}"
    match checked with
    | .ok () => pure ()
    | .error message => throw s!"{label}: {message}"

/-- Actor: a Lean package consumer constructing a GET request. Boundary:
`GraphQL.Protocol.Http.getRequest`. Outcome: for a raw, a decoded-pairs, and a no-query endpoint,
the encoded request preserves the endpoint's query and route and appends the request's own
parameters bound to its document, operation name, variables, and extensions. -/
private def checkGetRequestEncoding : Except String Unit := do
  let endpoints : List (String × _root_.Http.Url) :=
    [ ("Query.raw endpoint", rawGetEndpoint)
    , ("Query.params endpoint", paramsGetEndpoint)
    , ("no-query endpoint", emptyGetEndpoint) ]
  let failures := endpoints.foldl
    (fun failures (label, endpoint) =>
      match checkGetEncoding endpoint postRequestBody label with
      | .ok () => failures
      | .error message => failures.push message)
    (#[] : Array String)
  if failures.isEmpty then .ok ()
  else .error (String.intercalate "; " failures.toList)

/-! ## GET mutation refusal -/

/-- One operation definition naming the run's single field selection. -/
private def operationDefinition (operationType : GraphQL.Language.OperationType) (name : String) :
    GraphQL.Language.Definition :=
  .operation
    { operationType := operationType
      name := some name
      variableDefinitions := []
      directives := []
      selectionSet := [.field none "hero" [] [] none] }

/-- A fragment definition, which names no operation. -/
private def heroFragment : GraphQL.Language.Definition :=
  .fragment
    { name := "HeroFields"
      typeCondition := "Hero"
      directives := []
      selectionSet := [.field none "name" [] [] none] }

/-- A document with a named query and a named mutation. -/
private def namedOperationsDocument : GraphQL.Language.Document :=
  { definitions :=
      [ operationDefinition .query "Hero"
      , operationDefinition .mutation "SetHero" ] }

/-- A document whose only operation is a mutation. -/
private def soleMutationDocument : GraphQL.Language.Document :=
  { definitions := [operationDefinition .mutation "SetHero"] }

/-- A sole mutation alongside a fragment; the fragment does not count as an operation. -/
private def soleMutationWithFragmentDocument : GraphQL.Language.Document :=
  { definitions := [operationDefinition .mutation "SetHero", heroFragment] }

/-- Two operations with the same exact name, the mutation written first. -/
private def duplicateNameDocument : GraphQL.Language.Document :=
  { definitions :=
      [ operationDefinition .mutation "Shared"
      , operationDefinition .query "Shared" ] }

/-- A document holding only a fragment definition, so it has no operation to select at all. -/
private def fragmentsOnlyDocument : GraphQL.Language.Document :=
  { definitions := [heroFragment] }

/-- A named query and a named subscription, so a selected subscription is distinguishable. -/
private def subscriptionDocument : GraphQL.Language.Document :=
  { definitions :=
      [ operationDefinition .query "Hero"
      , operationDefinition .subscription "Watch" ] }

/-- An inline request naming an operation of the given document. -/
private def getRequestFor (document : GraphQL.Language.Document)
    (operationName : Option String := none) : GraphQL.Protocol.Http.Request :=
  { document := document, operationName := operationName }

/-- A uniquely selected mutation is refused with `.mutationOverGet` and no request is produced. -/
private def checkMutationRefused (request : GraphQL.Protocol.Http.Request) (label : String) :
    Except String Unit := do
  match GraphQL.Protocol.Http.getRequest emptyGetEndpoint request with
  | .error .mutationOverGet => pure ()
  | .ok sent =>
    throw s!"{label}: the mapping produced a {sent.method.toString} request for a selected mutation"

/-- Actor: a Lean package consumer constructing a GET request. Boundary:
`GraphQL.Protocol.Http.getRequest`. Outcome: a selected mutation is refused with
`GetRequestError.mutationOverGet`; a selected query or subscription is encoded as a GET request;
and a document with no uniquely selected operation is encoded unchanged for the caller's
validation rather than refused. -/
private def checkGetMutationRefusal : Except String Unit := do
  let refusals : List (String × GraphQL.Protocol.Http.Request) :=
    [ ("named mutation selected", getRequestFor namedOperationsDocument (some "SetHero"))
    , ("sole mutation without a name", getRequestFor soleMutationDocument)
    , ("sole mutation with a fragment without a name",
        getRequestFor soleMutationWithFragmentDocument) ]
  let encodings : List (String × GraphQL.Protocol.Http.Request) :=
    [ ("named query selected", getRequestFor namedOperationsDocument (some "Hero"))
    , ("selected subscription", getRequestFor subscriptionDocument (some "Watch"))
    , ("multi-operation document without a name", getRequestFor namedOperationsDocument)
    , ("duplicate exact operation names", getRequestFor duplicateNameDocument (some "Shared"))
    , ("fragments-only document without a name", getRequestFor fragmentsOnlyDocument)
    , ("case-mismatched operation name", getRequestFor namedOperationsDocument (some "sethero"))
    , ("unmatched operation name", getRequestFor namedOperationsDocument (some "Missing")) ]
  let refusalFailures := refusals.foldl
    (fun failures (label, request) =>
      match checkMutationRefused request label with
      | .ok () => failures
      | .error message => failures.push message)
    (#[] : Array String)
  let encodingFailures := encodings.foldl
    (fun failures (label, request) =>
      match checkGetEncoding emptyGetEndpoint request label with
      | .ok () => failures
      | .error message => failures.push message)
    (#[] : Array String)
  let failures := refusalFailures ++ encodingFailures
  if failures.isEmpty then .ok ()
  else .error (String.intercalate "; " failures.toList)

/-! ## Public import closure -/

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

/-- Actor: a Lean package consumer loading the GraphQL protocol's public modules.
Boundary: the compiler-resolved import closures of `GraphQL.Protocol` and
`GraphQL.Protocol.Http`.
Outcome: the shared detector flags `Http.Session` and `Http.Engine` and accepts `Http.Value` and
`Http.Wire`; each public closure contains `Http.Value` and no forbidden module. -/
private unsafe def checkProtocolImportClosure : IO (Except String Unit) := do
  let forbiddenControl : Array Lean.Name := #[`Http.Session, `Http.Engine]
  let permittedControl : Array Lean.Name := #[`Http.Value, `Http.Wire]
  if !forbiddenControl.all forbiddenModule then
    return .error "the detector does not flag every forbidden control name"
  if !permittedControl.all (fun module => !forbiddenModule module) then
    return .error "the detector rejects a permitted control name"
  let mut failures : Array String := #[]
  for module in #[`GraphQL.Protocol, `GraphQL.Protocol.Http] do
    let closure ← loadClosure module
    if !closure.contains `Http.Value then
      failures := failures.push s!"{module.toString}'s closure does not contain Http.Value"
    let offending := closure.filter forbiddenModule
    if !offending.isEmpty then
      failures := failures.push
        s!"{module.toString}'s closure contains forbidden modules: \
          {String.intercalate ", " (offending.toList.map fun name => name.toString)}"
  if failures.isEmpty then
    return .ok ()
  else
    return .error (String.intercalate "; " failures.toList)

/-! ## Response media-type negotiation -/

/-- One inline GraphQL response envelope the negotiation cases render. -/
private def negotiationEnvelope : GraphQL.Response.Response Json :=
  { data := .value (Json.mkObj [("hero", Json.str "Luke")]) }

/-- The `Content-Type` text a response carries, when it has one. -/
private def responseContentType? (response : _root_.Http.Response) : Option String :=
  headerValue? response.headers "Content-Type"

/-- Negotiate one `Accept` value and, when a media type is expected, render the envelope through
`responseFor` and check the written `Content-Type` is the selected type's essence. When no media
type is acceptable, check `responseFor` reports the typed error carrying the input field. -/
private def checkAcceptValue (label accept : String)
    (expected : Option GraphQL.Protocol.Http.ResponseMediaType) : Except String Unit := do
  let negotiated := GraphQL.Protocol.Http.negotiateResponseMediaType accept
  if negotiated != expected then
    throw s!"{label}: negotiated {repr negotiated}, expected {repr expected}"
  match expected with
  | none =>
    match GraphQL.Protocol.Http.responseFor accept { code := 200 } negotiationEnvelope with
    | .error (.noAcceptableMediaType reported) =>
      if reported != accept then
        throw s!"{label}: the rejection named {reported}, expected {accept}"
    | .ok _ =>
      throw s!"{label}: responseFor produced a response for an unacceptable field"
  | some mediaType =>
    match GraphQL.Protocol.Http.responseFor accept { code := 200 } negotiationEnvelope with
    | .error error => throw s!"{label}: responseFor refused the field ({repr error})"
    | .ok sent =>
      match responseContentType? sent with
      | none => throw s!"{label}: the response carries no Content-Type"
      | some value =>
        if value != mediaType.essence then
          throw s!"{label}: Content-Type was {value}, expected {mediaType.essence}"

/-- One C4 edge input's independent `responseFor` assertion: the result must be successful and its
parsed `Content-Type` must be the literal `application/json`, whether or not negotiation selected
that type. -/
private def checkLegacyJsonResponse (label accept : String) : Except String Unit :=
  match GraphQL.Protocol.Http.responseFor accept { code := 200 } negotiationEnvelope with
  | .error error =>
    .error s!"{label}: responseFor returned {repr error}, expected a response with \
      Content-Type application/json"
  | .ok sent =>
    match responseContentType? sent with
    | none => .error s!"{label}: the response carries no Content-Type, expected application/json"
    | some value =>
      if value == "application/json" then .ok ()
      else .error s!"{label}: Content-Type was {value}, expected application/json"

/-- Actor: a server-adapter consumer constructing a GraphQL HTTP response for an incoming
request's `Accept` preference. Boundary: `GraphQL.Protocol.Http.negotiateResponseMediaType` and
`GraphQL.Protocol.Http.responseFor`. Outcome: the empty field takes the package preference, exact
ranges select their type, wildcards admit both with the package preference tie-break, the highest
quality wins, a more specific exact range overrides a wildcard (including `q=0` exclusion), and an
unsupported field yields no media type and the typed error. -/
private def checkAcceptNegotiation : Except String Unit := do
  let cases : List (String × String × Option GraphQL.Protocol.Http.ResponseMediaType) :=
    [ ("empty field", "", some .graphqlResponse)
    , ("whitespace field", "   ", some .graphqlResponse)
    , ("exact GraphQL media type", "application/graphql-response+json", some .graphqlResponse)
    , ("exact legacy JSON", "application/json", some .legacyJson)
    , ("application wildcard", "application/*", some .graphqlResponse)
    , ("universal wildcard", "*/*", some .graphqlResponse)
    , ("legacy JSON preferred by quality",
        "application/graphql-response+json;q=0.5, application/json;q=0.9", some .legacyJson)
    , ("GraphQL media type preferred by quality",
        "application/graphql-response+json;q=0.9, application/json;q=0.5", some .graphqlResponse)
    , ("more specific exact quality overrides a wildcard",
        "application/graphql-response+json;q=0.1, */*;q=0.9", some .legacyJson)
    , ("exact quality zero excludes despite a wildcard",
        "application/graphql-response+json;q=0, */*;q=1", some .legacyJson)
    , ("empty fraction zero quality beside a wildcard",
        "application/graphql-response+json;q=0., */*;q=1", some .legacyJson)
    , ("empty fraction unit quality", "application/json;q=1.", some .legacyJson)
    , ("unsupported media type", "image/png", none) ]
  let failures := cases.foldl
    (fun failures (label, accept, expected) =>
      match checkAcceptValue label accept expected with
      | .ok () => failures
      | .error message => failures.push message)
    (#[] : Array String)
  let responseChecks : List (String × String) :=
    [ ("empty fraction zero quality beside a wildcard",
        "application/graphql-response+json;q=0., */*;q=1")
    , ("empty fraction unit quality", "application/json;q=1.") ]
  let responseFailures := responseChecks.foldl
    (fun failures (label, accept) =>
      match checkLegacyJsonResponse label accept with
      | .ok () => failures
      | .error message => failures.push message)
    (#[] : Array String)
  let failures := failures ++ responseFailures
  if failures.isEmpty then .ok ()
  else .error (String.intercalate "; " failures.toList)

/-! ## Response classification -/

/-- The `Content-Type` header naming the GraphQL response media type. -/
private def graphqlContentType : _root_.Http.Header :=
  _root_.Http.Header.ofValid "Content-Type" "application/graphql-response+json" (by decide)

/-- The `Content-Type` header naming the legacy JSON media type. -/
private def legacyJsonContentType : _root_.Http.Header :=
  _root_.Http.Header.ofValid "Content-Type" "application/json" (by decide)

/-- A `Content-Type` header that names no GraphQL response media type. -/
private def plainTextContentType : _root_.Http.Header :=
  _root_.Http.Header.ofValid "Content-Type" "text/plain" (by decide)

/-- One inline HTTP response with a status, headers, and a JSON text body. -/
private def responseWith (status : Nat) (headers : Array _root_.Http.Header)
    (body : String) : _root_.Http.Response :=
  { status := { code := status }, headers := headers, body := body.toUTF8 }

/-- The request-error envelope the legacy JSON cases and their controls share byte-for-byte. -/
private def legacyRequestBody : String :=
  "{\"errors\":[{\"message\":\"legacy JSON body\"}]}"

/-- A JSON array body, which is not a GraphQL response envelope. -/
private def nonEnvelopeBody : String := "[\"not an envelope\"]"

/-- Classify a response and require it to be an HTTP failure with the given status and media
type. -/
private def requireHttpFailure (label : String) (sent : _root_.Http.Response)
    (expectedStatus : Nat)
    (expectedMediaType : Option GraphQL.Protocol.Http.ResponseMediaType) : Except String Unit :=
  match GraphQL.Protocol.Http.classifyResponse sent with
  | .httpFailure status mediaType =>
    if status.code != expectedStatus then
      throw s!"{label}: status was {status.code}, expected {expectedStatus}"
    else if mediaType != expectedMediaType then
      throw s!"{label}: media type was {repr mediaType}, expected {repr expectedMediaType}"
    else .ok ()
  | .graphql status mediaType _ =>
    throw s!"{label}: classified as a GraphQL result {status.code} {repr mediaType}"
  | .malformed status mediaType message =>
    throw s!"{label}: classified as malformed {status.code} {repr mediaType}: {message}"

/-- Classify a response and require it to be malformed with the given status and media type and a
nonempty diagnostic. -/
private def requireMalformed (label : String) (sent : _root_.Http.Response)
    (expectedStatus : Nat) (expectedMediaType : GraphQL.Protocol.Http.ResponseMediaType) :
    Except String Unit :=
  match GraphQL.Protocol.Http.classifyResponse sent with
  | .malformed status mediaType message =>
    if status.code != expectedStatus then
      throw s!"{label}: status was {status.code}, expected {expectedStatus}"
    else if mediaType != expectedMediaType then
      throw s!"{label}: media type was {repr mediaType}, expected {repr expectedMediaType}"
    else if message.isEmpty then
      throw s!"{label}: the malformed diagnostic is empty"
    else .ok ()
  | .graphql status mediaType _ =>
    throw s!"{label}: classified as a GraphQL result {status.code} {repr mediaType}"
  | .httpFailure status mediaType =>
    throw s!"{label}: classified as an HTTP failure {status.code} {repr mediaType}"

/-- Require the envelope's `data` member to be the given value. -/
private def requireData (label : String) (envelope : GraphQL.Response.Response Json)
    (expected : Json) : Except String Unit :=
  match envelope.data with
  | .value value =>
    if value == expected then .ok ()
    else throw s!"{label}: data was {value.compress}, expected {expected.compress}"
  | .absent => throw s!"{label}: the envelope carries no data"
  | .null => throw s!"{label}: data was null"

/-- Require the envelope's error messages, in order. -/
private def requireErrorMessages (label : String) (envelope : GraphQL.Response.Response Json)
    (expected : List String) : Except String Unit :=
  let messages := envelope.errors.toList.map fun error => error.message
  if messages == expected then .ok ()
  else throw s!"{label}: error messages were {repr messages}, expected {repr expected}"

/-- Aggregate independently evaluated assertions, reporting every failure rather than stopping at
the first. -/
private def combineAssertions (results : List (Except String Unit)) : Except String Unit :=
  let failures := results.filterMap fun result =>
    match result with
    | .ok () => none
    | .error message => some message
  if failures.isEmpty then .ok ()
  else .error (String.intercalate "; " failures)

/-- Require the classification to be a GraphQL result, without inspecting its fields. -/
private def classificationVariant (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification) : Except String Unit :=
  match classification with
  | .graphql _ _ _ => .ok ()
  | .httpFailure status mediaType =>
    throw s!"{label}: classified as an HTTP failure {status.code} {repr mediaType}"
  | .malformed status mediaType message =>
    throw s!"{label}: classified as malformed {status.code} {repr mediaType}: {message}"

/-- Require a GraphQL result's status to be the given status. -/
private def classificationStatus (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification) (expected : Nat) :
    Except String Unit :=
  match classification with
  | .graphql status _ _ =>
    if status.code == expected then .ok ()
    else throw s!"{label}: status was {status.code}, expected {expected}"
  | _ => throw s!"{label}: the classification is not a GraphQL result"

/-- Require a GraphQL result's media type to be the given media type. -/
private def classificationMediaType (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification)
    (expected : GraphQL.Protocol.Http.ResponseMediaType) : Except String Unit :=
  match classification with
  | .graphql _ mediaType _ =>
    if mediaType == expected then .ok ()
    else throw s!"{label}: media type was {repr mediaType}, expected {repr expected}"
  | _ => throw s!"{label}: the classification is not a GraphQL result"

/-- Require a GraphQL result's envelope to carry the given `data` value. -/
private def envelopeData (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification) (expected : Json) :
    Except String Unit :=
  match classification with
  | .graphql _ _ envelope => requireData label envelope expected
  | _ => throw s!"{label}: the classification is not a GraphQL result"

/-- Require a GraphQL result's envelope to carry no `data` member. -/
private def envelopeDataAbsent (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification) : Except String Unit :=
  match classification with
  | .graphql _ _ envelope =>
    if envelope.data == .absent then .ok ()
    else throw s!"{label}: the errors-only envelope carries data"
  | _ => throw s!"{label}: the classification is not a GraphQL result"

/-- Require a GraphQL result's envelope to carry the given error messages, in order. -/
private def envelopeErrors (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification) (expected : List String) :
    Except String Unit :=
  match classification with
  | .graphql _ _ envelope => requireErrorMessages label envelope expected
  | _ => throw s!"{label}: the classification is not a GraphQL result"

/-- Actor: a GraphQL HTTP client-adapter consumer classifying a received response. Boundary:
`GraphQL.Protocol.Http.classifyResponse`. Outcome: a `294` response and a `200` response with a
GraphQL response media type are both `.graphql` with their input status and media type, and each
envelope is bound to its own body. The variant, status, media type, and envelope assertions are
evaluated independently, so a wrong status does not hide the envelope controls. -/
private def checkStatus294 : Except String Unit :=
  let dataValue := Json.mkObj [("hero", Json.str "Luke")]
  let status294 := responseWith 294 #[graphqlContentType] "{\"data\":{\"hero\":\"Luke\"}}"
  let status200 :=
    responseWith 200 #[graphqlContentType]
      "{\"data\":{\"hero\":\"Luke\"},\"errors\":[{\"message\":\"partial\"}]}"
  let classification294 := GraphQL.Protocol.Http.classifyResponse status294
  let classification200 := GraphQL.Protocol.Http.classifyResponse status200
  combineAssertions
    [ classificationVariant "status 294" classification294
    , classificationStatus "status 294" classification294 294
    , classificationMediaType "status 294" classification294 .graphqlResponse
    , envelopeData "status 294" classification294 dataValue
    , envelopeErrors "status 294" classification294 []
    , classificationVariant "status 200 control" classification200
    , classificationStatus "status 200 control" classification200 200
    , classificationMediaType "status 200 control" classification200 .graphqlResponse
    , envelopeData "status 200 control" classification200 dataValue
    , envelopeErrors "status 200 control" classification200 ["partial"] ]

/-- Actor: a GraphQL HTTP client-adapter consumer classifying a response with a request error.
Boundary: `GraphQL.Protocol.Http.classifyResponse`. Outcome: a valid `422` request-error envelope
under the GraphQL response media type is `.graphql` with its status and errors preserved, and a
non-envelope body under the same declared media type is `.malformed` with a nonempty diagnostic.
The valid-envelope assertions and the malformed control are evaluated independently. -/
private def checkGraphqlMediaTypeAt4xx : Except String Unit :=
  let status422 :=
    responseWith 422 #[graphqlContentType] "{\"errors\":[{\"message\":\"bad input\"}]}"
  let nonEnvelope := responseWith 200 #[graphqlContentType] nonEnvelopeBody
  let classification422 := GraphQL.Protocol.Http.classifyResponse status422
  combineAssertions
    [ classificationVariant "422 GraphQL media type" classification422
    , classificationStatus "422 GraphQL media type" classification422 422
    , classificationMediaType "422 GraphQL media type" classification422 .graphqlResponse
    , envelopeDataAbsent "422 GraphQL media type" classification422
    , envelopeErrors "422 GraphQL media type" classification422 ["bad input"]
    , requireMalformed "non-envelope body under the GraphQL media type" nonEnvelope 200
        .graphqlResponse ]

/-- Actor: a GraphQL HTTP client-adapter consumer receiving a legacy JSON response. Boundary:
`GraphQL.Protocol.Http.classifyResponse`. Outcome: a valid `200` legacy JSON request-error
envelope's `.graphql` classification, status, and media type are the standalone positive marker,
its error message is preserved, and a non-envelope legacy JSON body is `.malformed` with a
nonempty diagnostic. The classification marker, envelope preservation, and malformed control are
evaluated independently; C8 and C10 rely on this case's marker rather than duplicating a 200
assertion. -/
private def checkLegacyJsonAt200 : Except String Unit :=
  let valid := responseWith 200 #[legacyJsonContentType] legacyRequestBody
  let nonEnvelope := responseWith 200 #[legacyJsonContentType] nonEnvelopeBody
  let classificationValid := GraphQL.Protocol.Http.classifyResponse valid
  combineAssertions
    [ classificationVariant "valid legacy JSON at 200" classificationValid
    , classificationStatus "valid legacy JSON at 200" classificationValid 200
    , classificationMediaType "valid legacy JSON at 200" classificationValid .legacyJson
    , envelopeErrors "valid legacy JSON at 200" classificationValid ["legacy JSON body"]
    , requireMalformed "non-envelope legacy JSON body" nonEnvelope 200 .legacyJson ]

/-- Actor: a GraphQL HTTP client-adapter consumer classifying a non-200 legacy JSON response.
Boundary: `GraphQL.Protocol.Http.classifyResponse`. Outcome: a `503` legacy JSON response carrying
the same request-error envelope bytes as the C7 case is `.httpFailure` with status 503 and the
legacy media type; the full run's separate `LegacyJsonAt200` case supplies the positive marker,
and this case makes no duplicate 200 assertion. -/
private def checkNon2xxJson : Except String Unit :=
  let status503 := responseWith 503 #[legacyJsonContentType] legacyRequestBody
  requireHttpFailure "503 legacy JSON" status503 503 (some .legacyJson)

/-- Actor: a GraphQL HTTP client-adapter consumer classifying an intermediary response. Boundary:
`GraphQL.Protocol.Http.classifyResponse`. Outcome: a `503` response with an unsupported media type
and a GraphQL-shaped body is `.httpFailure` with no supported media type; the same run's
`GraphQLMediaTypeAt4xx` and `LegacyJsonAt200` cases affirm that declared GraphQL media types are
recognized. -/
private def checkNon2xxWithoutGraphqlMediaType : Except String Unit := do
  let status503 := responseWith 503 #[plainTextContentType] legacyRequestBody
  requireHttpFailure "503 without a GraphQL media type" status503 503 none

/-- Actor: a GraphQL HTTP client-adapter consumer classifying a response without `Content-Type`.
Boundary: `GraphQL.Protocol.Http.classifyResponse`. Outcome: a `200` response with no supported
media type is `.httpFailure` with status 200 even though its body is a valid GraphQL-shaped
envelope; the full run's separate `LegacyJsonAt200` case supplies the positive marker, and this
case makes no duplicate 200 assertion. -/
private def checkMissingResponseMediaTypeAt200 : Except String Unit :=
  let noType := responseWith 200 #[] legacyRequestBody
  requireHttpFailure "200 without Content-Type" noType 200 none

/-! ## Request round-trip -/

/-- The round-trip request: the inline named query, no operation name, and both optional JSON
members, so each body member binds to the request field it came from. -/
private def roundTripRequest : GraphQL.Protocol.Http.Request :=
  { document := postDocument
    operationName := none
    variables := some (Json.mkObj [("id", Json.str "rt-42")])
    extensions := some (Json.mkObj [("trace", Json.str "request-roundtrip")]) }

/-- Require the body to carry no member of the given name. -/
private def expectAbsentMember (body : Json) (name : String) : Except String Unit :=
  match body.getObjVal? name with
  | .error _ => .ok ()
  | .ok value => .error s!"the request body carries {name} = {value.compress}"

/-- Require the body's `query` text to parse back to the given document. -/
private def expectQueryDocument (body : Json) (expected : GraphQL.Language.Document) :
    Except String Unit := do
  let text ←
    match body.getObjVal? "query" with
    | .error _ => throw "the request body has no query member"
    | .ok value =>
      match value.getStr? with
      | .error _ => throw s!"the query member is not a string: {value.compress}"
      | .ok text => pure text
  match GraphQL.Language.parse text with
  | .error error => throw s!"the query member does not parse: {repr error}"
  | .ok document =>
    if document == expected then pure ()
    else throw "the parsed query does not equal the supplied document"

/-- Require an optional request member to be present and equal to its input value. -/
private def expectInputMember (body : Json) (name : String) (member : Option Json) :
    Except String Unit :=
  match member with
  | none => .error s!"the input request carries no {name}"
  | some value => expectMember body name value

/-- Actor: a GraphQL HTTP client-adapter consumer mapping a request through
`GraphQL.Protocol.Http.postRequest` and reading the result back. Boundary: the returned public
`Http.Request` and its body. Outcome: the body's parsed `query` reparses to the supplied document,
`operationName` is absent, and `variables` and `extensions` equal their input JSON values, over the
POST method, the supplied endpoint, and the fixed headers. -/
private def checkRequestRoundTrip : Except String Unit := do
  let sent := GraphQL.Protocol.Http.postRequest postEndpoint roundTripRequest
  let body ← parseBody sent.body
  combineAssertions
    [ if sent.method == .post then .ok ()
      else .error s!"method was {sent.method.toString}, expected POST"
    , if sent.url == postEndpoint then .ok ()
      else .error s!"url was {sent.url.render}, expected {postEndpoint.render}"
    , expectHeader sent.headers "Content-Type" "application/json"
    , expectHeader sent.headers "Accept"
        "application/graphql-response+json, application/json;q=0.9"
    , expectQueryDocument body roundTripRequest.document
    , expectAbsentMember body "operationName"
    , expectInputMember body "variables" roundTripRequest.variables
    , expectInputMember body "extensions" roundTripRequest.extensions ]

/-! ## Response round-trip -/

/-- The round-trip `Accept` field: exactly the modern GraphQL response media type. -/
private def responseRoundTripAccept : String :=
  "application/graphql-response+json"

/-- The round-trip envelope: partial data, one located and pathed error, and top-level
extensions. -/
private def responseRoundTripEnvelope : GraphQL.Response.Response Json :=
  { data := .value (Json.mkObj [("hero", Json.str "Aria")])
    errors :=
      #[ { message := "partial response"
           path := #[.field "hero"]
           locations := #[{ line := 1, column := 2 }] } ]
    extensions := some (Json.mkObj [("trace", Json.str "response-roundtrip")]) }

/-- Render a data member for a diagnostic: its JSON value, or its absent/null state. -/
private def describeData : GraphQL.Response.Data Json → String
  | .absent => "absent"
  | .null => "null"
  | .value value => value.compress

/-- Render an optional JSON member for a diagnostic. -/
private def describeJsonOption : Option Json → String
  | none => "absent"
  | some value => value.compress

/-- Require a GraphQL result's envelope `data` to equal the given input data value. -/
private def envelopeDataEqual (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification)
    (expected : GraphQL.Response.Data Json) : Except String Unit :=
  match classification with
  | .graphql _ _ envelope =>
    if envelope.data == expected then .ok ()
    else
      .error s!"{label}: data was {describeData envelope.data}, expected {describeData expected}"
  | _ => .error s!"{label}: the classification is not a GraphQL result"

/-- Require a GraphQL result's error paths, in order, to equal the input paths. -/
private def envelopeErrorPaths (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification)
    (expected : Array GraphQL.Response.Path) : Except String Unit :=
  match classification with
  | .graphql _ _ envelope =>
    let paths := envelope.errors.map fun error => error.path
    if paths == expected then .ok ()
    else .error s!"{label}: error paths were {repr paths}, expected {repr expected}"
  | _ => .error s!"{label}: the classification is not a GraphQL result"

/-- Require a GraphQL result's error locations, in order, to equal the input locations. -/
private def envelopeErrorLocations (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification)
    (expected : Array (Array GraphQL.Response.Location)) : Except String Unit :=
  match classification with
  | .graphql _ _ envelope =>
    let locations := envelope.errors.map fun error => error.locations
    if locations == expected then .ok ()
    else .error s!"{label}: error locations were {repr locations}, expected {repr expected}"
  | _ => .error s!"{label}: the classification is not a GraphQL result"

/-- Require a GraphQL result's top-level `extensions` to equal the input extensions. -/
private def envelopeExtensions (label : String)
    (classification : GraphQL.Protocol.Http.ResponseClassification)
    (expected : Option Json) : Except String Unit :=
  match classification with
  | .graphql _ _ envelope =>
    if envelope.extensions == expected then .ok ()
    else
      .error s!"{label}: extensions were {describeJsonOption envelope.extensions}, \
        expected {describeJsonOption expected}"
  | _ => .error s!"{label}: the classification is not a GraphQL result"

/-- Actor: a GraphQL server/client-adapter consumer mapping a response through
`GraphQL.Protocol.Http.responseFor` and classifying the resulting public `Http.Response`.
Boundary: the returned `Http.Response`, its public `responseMediaType?`, and
`classifyResponse`. Outcome: the status, exact modern response media type, and parsed envelope
`data`, ordered error message/path/locations, and extensions all equal the supplied inputs. -/
private def checkResponseRoundTrip : Except String Unit := do
  let sent ←
    match GraphQL.Protocol.Http.responseFor responseRoundTripAccept { code := 422 }
        responseRoundTripEnvelope with
    | .error error => throw s!"responseFor refused the Accept field ({repr error})"
    | .ok sent => pure sent
  let classification := GraphQL.Protocol.Http.classifyResponse sent
  combineAssertions
    [ if sent.status.code == 422 then .ok ()
      else .error s!"status was {sent.status.code}, expected 422"
    , match responseContentType? sent with
      | none => .error "the response carries no Content-Type"
      | some value =>
        if value == "application/graphql-response+json" then .ok ()
        else
          .error s!"Content-Type was {value}, expected application/graphql-response+json"
    , match GraphQL.Protocol.Http.responseMediaType? sent with
      | some .graphqlResponse => .ok ()
      | actual => .error s!"responseMediaType? was {repr actual}, expected some .graphqlResponse"
    , classificationVariant "response round-trip" classification
    , classificationStatus "response round-trip" classification 422
    , classificationMediaType "response round-trip" classification .graphqlResponse
    , envelopeDataEqual "response round-trip" classification responseRoundTripEnvelope.data
    , envelopeErrors "response round-trip" classification
        (responseRoundTripEnvelope.errors.toList.map fun error => error.message)
    , envelopeErrorPaths "response round-trip" classification
        (responseRoundTripEnvelope.errors.map fun error => error.path)
    , envelopeErrorLocations "response round-trip" classification
        (responseRoundTripEnvelope.errors.map fun error => error.locations)
    , envelopeExtensions "response round-trip" classification
        responseRoundTripEnvelope.extensions ]

/-! ## Proof-facing public interface -/

/-- The public response-media-type helper at its exact total type. -/
private def publicResponseMediaType :
    _root_.Http.Response → Option GraphQL.Protocol.Http.ResponseMediaType :=
  GraphQL.Protocol.Http.responseMediaType?

/-- The public response-body decoder at its exact total type. -/
private def publicDecodeResponseBody :
    _root_.Http.Response → Except String (GraphQL.Response.Response Json) :=
  GraphQL.Protocol.Http.decodeResponseBody

/-- The existing public classifier at its exact type. -/
private def publicClassifyResponse :
    _root_.Http.Response → GraphQL.Protocol.Http.ResponseClassification :=
  GraphQL.Protocol.Http.classifyResponse

/-- The existing public GET mapping at its exact type. -/
private def publicGetRequest :
    _root_.Http.Url → GraphQL.Protocol.Http.Request →
      Except GraphQL.Protocol.Http.GetRequestError _root_.Http.Request :=
  GraphQL.Protocol.Http.getRequest

/-- Actor: a downstream Lean proof module consuming the L5 response helpers. Boundary: the public
declarations of `GraphQL.Protocol.Http` at compile time. Outcome: `responseMediaType?` and
`decodeResponseBody` are accessible at their exact total types, and `classifyResponse`,
`ResponseClassification`, and `getRequest` remain public. -/
private def checkProofFacingPublicInterface : Except String Unit := do
  let _mediaType := publicResponseMediaType
  let _decode := publicDecodeResponseBody
  let _classify := publicClassifyResponse
  let _get := publicGetRequest
  pure ()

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
  let postResult := checkPostRequestEncoding
  let closureResult ← checkProtocolImportClosure
  let getEncodingResult := checkGetRequestEncoding
  let mutationRefusalResult := checkGetMutationRefusal
  let acceptNegotiationResult := checkAcceptNegotiation
  let status294Result := checkStatus294
  let graphql4xxResult := checkGraphqlMediaTypeAt4xx
  let legacyJsonResult := checkLegacyJsonAt200
  let non2xxJsonResult := checkNon2xxJson
  let non2xxWithoutTypeResult := checkNon2xxWithoutGraphqlMediaType
  let missingTypeResult := checkMissingResponseMediaTypeAt200
  let requestRoundTripResult := checkRequestRoundTrip
  let responseRoundTripResult := checkResponseRoundTrip
  let proofFacingResult := checkProofFacingPublicInterface
  let postOk ← report "PostRequestEncoding" postResult
  let closureOk ← report "ProtocolImportClosure" closureResult
  let getEncodingOk ← report "GetRequestEncoding" getEncodingResult
  let mutationRefusalOk ← report "GetMutationRefusal" mutationRefusalResult
  let acceptNegotiationOk ← report "AcceptNegotiation" acceptNegotiationResult
  let status294Ok ← report "Status294" status294Result
  let graphql4xxOk ← report "GraphQLMediaTypeAt4xx" graphql4xxResult
  let legacyJsonOk ← report "LegacyJsonAt200" legacyJsonResult
  let non2xxJsonOk ← report "Non2xxJson" non2xxJsonResult
  let non2xxWithoutTypeOk ←
    report "Non2xxWithoutGraphqlMediaType" non2xxWithoutTypeResult
  let missingTypeOk ← report "MissingResponseMediaTypeAt200" missingTypeResult
  let requestRoundTripOk ← report "RequestRoundTrip" requestRoundTripResult
  let responseRoundTripOk ← report "ResponseRoundTrip" responseRoundTripResult
  let proofFacingOk ← report "ProofFacingPublicInterface" proofFacingResult
  if postOk && closureOk && getEncodingOk && mutationRefusalOk && acceptNegotiationOk
      && status294Ok && graphql4xxOk && legacyJsonOk && non2xxJsonOk
      && non2xxWithoutTypeOk && missingTypeOk && requestRoundTripOk && responseRoundTripOk
      && proofFacingOk then
    IO.println "all protocol checks passed"
  else
    IO.println "protocol checks failed"
    IO.Process.exit 1
