import GraphQL.Protocol.Http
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
  let postOk ← report "PostRequestEncoding" postResult
  let closureOk ← report "ProtocolImportClosure" closureResult
  let getEncodingOk ← report "GetRequestEncoding" getEncodingResult
  let mutationRefusalOk ← report "GetMutationRefusal" mutationRefusalResult
  if postOk && closureOk && getEncodingOk && mutationRefusalOk then
    IO.println "all protocol checks passed"
  else
    IO.println "protocol checks failed"
    IO.Process.exit 1
