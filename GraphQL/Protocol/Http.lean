import Http.Value
import Lean.Data.Json
import GraphQL.Language.Ast
import GraphQL.Language.Printer

/-!
# `GraphQL.Protocol.Http`

The GraphQL-over-HTTP request mapping, over the pure `Http.Value` exchange types.

A GraphQL-over-HTTP request is an executable document together with its optional `operationName`,
`variables`, and `extensions` members. `postRequest` maps one to an `Http.Request`: the POST
method, the endpoint the caller supplies, a JSON content type, an `Accept` preference naming the
response media types this package reads, and a JSON body whose `query` is the printed document and
whose remaining members are the request's own.

`getRequest` carries the same members as form-encoded parameters in the URL's query, appending
them to any query the endpoint already carries and leaving its routing data unchanged. A GET whose
selected operation is a mutation is refused with `GetRequestError.mutationOverGet` before a
request is built, so the caller can answer the protocol's status for a mutation requested over GET
(405); a selected query is encoded.

The mappings are pure. They name no session, engine, or transport adapter: an adapter hands them
the endpoint and sends the `Http.Request` they produce.
-/
namespace GraphQL.Protocol.Http

open Lean (Json)
open GraphQL.Language

/-- The GraphQL response media type. -/
def graphqlResponseMediaType : String := "application/graphql-response+json"

/-- The legacy JSON media type, which this package also reads as a GraphQL response. -/
def jsonMediaType : String := "application/json"

/-- The response media types a request advertises it can read, in preference order: the GraphQL
response media type first, then the legacy JSON media type at a lower quality. -/
def acceptPreference : String :=
  graphqlResponseMediaType ++ ", " ++ jsonMediaType ++ ";q=0.9"

/-- A GraphQL-over-HTTP request: the executable document and the request's optional members.
`variables` and `extensions` are carried verbatim as JSON, so the mapping neither interprets nor
re-spells them. -/
structure Request where
  /-- The executable document, as the language layer represents it. -/
  document : Document
  /-- The operation the request selects, when it names one. -/
  operationName : Option String := none
  /-- The variable values, when the request carries any. -/
  variables : Option Json := none
  /-- The request's extensions, when it carries any. -/
  extensions : Option Json := none
deriving BEq

/-- The request body as JSON: the printed document under `query`, plus each optional member the
request carries. An absent member is omitted rather than written as `null`, so a body built here
spells the request exactly as it was described. -/
def requestJson (request : Request) : Json :=
  Json.mkObj <|
    [("query", Json.str (printDocument request.document))]
    ++ (match request.operationName with
        | some name => [("operationName", Json.str name)]
        | none => [])
    ++ (match request.variables with
        | some variables => [("variables", variables)]
        | none => [])
    ++ (match request.extensions with
        | some extensions => [("extensions", extensions)]
        | none => [])

/-- The `Accept` preference a request carries: the response media types it can read, in
preference order. The value is fixed at construction, so the header cannot carry an injected
field. -/
private def acceptHeaders : Array _root_.Http.Header :=
  #[ _root_.Http.Header.ofValid "Accept" acceptPreference (by decide) ]

/-- The headers a POST request carries: its JSON content type and the response media types it
accepts. Both values are fixed at construction, so the headers cannot carry an injected field. -/
private def requestHeaders : Array _root_.Http.Header :=
  #[ _root_.Http.Header.ofValid "Content-Type" jsonMediaType (by decide) ]
    ++ acceptHeaders

/-- Map a GraphQL request to a POST `Http.Request`. The caller supplies the endpoint, which this
mapping does not choose or rewrite, and the body is `requestJson` rendered as compact JSON. -/
def postRequest (url : _root_.Http.Url) (request : Request) : _root_.Http.Request :=
  { method := .post
    url := url
    headers := requestHeaders
    body := (requestJson request).compress.toUTF8 }

/-! ## GET

A GET carries the request's members form-encoded in the URL's query instead of in a body. The
endpoint's own query is kept — raw bytes byte-for-byte, decoded pairs in their order — and the
request parameters are appended to it, so the adapter owns routing and this mapping does not
re-spell what the endpoint already carried. -/

/-- Why a GET request was not produced. A selected mutation is refused before a request is built;
the caller answers the protocol's status for a mutation requested over GET (405). -/
inductive GetRequestError where
  /-- The request's selected operation is a mutation, which a GET must not execute. -/
  | mutationOverGet
deriving Repr, BEq, DecidableEq

/-- The operation a request selects: the unique operation its `operationName` names, or the
document's sole operation when it names none. Fragment definitions do not select an operation, and
a request that selects no unique operation yields `none`; this mapping does not guess at one, and
the caller's validation reports the invalid selection. -/
private def selectedOperation (request : Request) : Option OperationDefinition :=
  let operations := request.document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none
  match request.operationName with
  | some name =>
    match operations.filter (fun operation => operation.name == some name) with
    | [operation] => some operation
    | _ => none
  | none =>
    match operations with
    | [operation] => some operation
    | _ => none

/-- The request's parameters as name/value pairs, in the order the members are written: the printed
document under `query`, then each optional member the request carries. -/
private def requestParameters (request : Request) : List (String × String) :=
  [("query", printDocument request.document)]
    ++ (match request.operationName with
        | some name => [("operationName", name)]
        | none => [])
    ++ (match request.variables with
        | some variables => [("variables", variables.compress)]
        | none => [])
    ++ (match request.extensions with
        | some extensions => [("extensions", extensions.compress)]
        | none => [])

/-- The endpoint URL with the request parameters appended to its query. `Query.append` keeps an
already-raw query byte-for-byte and `Query.params` pairs in their order, and writes only the
request parameters when the endpoint carries none; the endpoint's scheme, authority, and path are
unchanged. -/
private def getUrl (url : _root_.Http.Url) (request : Request) : _root_.Http.Url :=
  { url with
    query := (requestParameters request).foldl
      (fun query (name, value) => query.append name value) url.query }

/-- The GET request value for a request that may be sent: the GET method, the endpoint carrying the
parameters in its raw query, the `Accept` preference, and no body. -/
private def buildGet (url : _root_.Http.Url) (request : Request) : _root_.Http.Request :=
  { method := .get
    url := getUrl url request
    headers := acceptHeaders
    body := .empty }

/-- Map a GraphQL request to a GET `Http.Request`. The caller supplies the endpoint; this mapping
keeps its routing data and carries the request's members form-encoded in the URL's raw query,
which is where a GET carries its parameters. A GET has no body, so it carries only the `Accept`
preference.

The selected operation is honored: when it is a mutation, the request is refused with
`GetRequestError.mutationOverGet` before any `Http.Request` is built, so the caller can answer 405
instead of executing it. No other operation type is refused here. -/
def getRequest (url : _root_.Http.Url) (request : Request) :
    Except GetRequestError _root_.Http.Request :=
  match selectedOperation request with
  | some operation =>
    match operation.operationType with
    | .mutation => .error .mutationOverGet
    | _ => .ok (buildGet url request)
  | none => .ok (buildGet url request)

end GraphQL.Protocol.Http
