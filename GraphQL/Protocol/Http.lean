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

The mapping is pure and total. It names no session, engine, or transport adapter: an adapter
hands it the endpoint and sends the `Http.Request` it returns.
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

/-- The headers a POST request carries: its JSON content type and the response media types it
accepts, in preference order. Both values are fixed at construction, so the headers cannot carry
an injected field. -/
private def requestHeaders : Array _root_.Http.Header :=
  #[ _root_.Http.Header.ofValid "Content-Type" jsonMediaType (by decide)
   , _root_.Http.Header.ofValid "Accept" acceptPreference (by decide) ]

/-- Map a GraphQL request to a POST `Http.Request`. The caller supplies the endpoint, which this
mapping does not choose or rewrite, and the body is `requestJson` rendered as compact JSON. -/
def postRequest (url : _root_.Http.Url) (request : Request) : _root_.Http.Request :=
  { method := .post
    url := url
    headers := requestHeaders
    body := (requestJson request).compress.toUTF8 }

end GraphQL.Protocol.Http
