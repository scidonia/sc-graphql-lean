import Http.Value
import Lean.Data.Json
import GraphQL.Language.Ast
import GraphQL.Language.Printer
import GraphQL.Response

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

The response mappings close the same loop. `responseFor` negotiates the response media type from
the caller's `Accept` field and renders a GraphQL response envelope as an `Http.Response`, while
`classifyResponse` reads an `Http.Response` back, jointly by media type and status.

The mappings are pure. They name no session, engine, or transport adapter: an adapter hands them
the endpoint and sends the `Http.Request` they produce, or hands them the `Http.Response` it
received.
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

/-! ## Response media types

A response is read as GraphQL only when its media type says so. This package reads
`application/graphql-response+json` and, as the legacy spelling, `application/json`; a response
whose `Content-Type` names neither is not decoded as GraphQL, even when its body parses as JSON. -/

/-- A response media type this package reads as a GraphQL response. -/
inductive ResponseMediaType where
  /-- `application/graphql-response+json`, the modern GraphQL response media type. -/
  | graphqlResponse
  /-- `application/json`, the legacy media type, which this package also reads. -/
  | legacyJson
deriving Repr, BEq, DecidableEq

namespace ResponseMediaType

/-- The media type's essence, without parameters. -/
def essence : ResponseMediaType → String
  | .graphqlResponse => graphqlResponseMediaType
  | .legacyJson => jsonMediaType

/-- The `Content-Type` header naming this media type. -/
def contentTypeHeader : ResponseMediaType → _root_.Http.Header
  | .graphqlResponse =>
    _root_.Http.Header.ofValid "Content-Type" graphqlResponseMediaType (by decide)
  | .legacyJson =>
    _root_.Http.Header.ofValid "Content-Type" jsonMediaType (by decide)

end ResponseMediaType

/-- The response media types this package reads, in preference order: the GraphQL response media
type first, then the legacy JSON media type. -/
def supportedResponseMediaTypes : List ResponseMediaType := [.graphqlResponse, .legacyJson]

/-- A media range's specificity for one media type essence: `0` for `*/*`, `1` for a
`type/*` range naming the same type, `2` for the exact media type. Any other range does not
match, so it yields `none`. -/
private def mediaRangeSpecificity (range essence : String) : Option Nat :=
  if range == "*/*" then some 0
  else
    match range.splitOn "/" with
    | [rangeType, rangeSubtype] =>
      match essence.splitOn "/" with
      | [essenceType, essenceSubtype] =>
        if rangeType != essenceType then none
        else if rangeSubtype == "*" then some 1
        else if rangeSubtype == essenceSubtype then some 2
        else none
      | _ => none
    | _ => none

/-- A decimal quality in thousandths, as RFC 9110 spells it: `0` through `1` with at most three
fraction digits. Absent or malformed text is not a quality. -/
private def parseQuality? (text : String) : Option Nat :=
  match text.splitOn "." with
  | [whole] =>
    if whole == "0" then some 0
    else if whole == "1" then some 1000
    else none
  | [whole, fraction] =>
    if fraction.isEmpty || fraction.length > 3
        || !fraction.toList.all (fun char => '0' ≤ char && char ≤ '9') then
      none
    else
      let padded := fraction ++ String.ofList (List.replicate (3 - fraction.length) '0')
      match padded.toNat? with
      | none => none
      | some thousandths =>
        if whole == "0" then some thousandths
        else if whole == "1" && thousandths == 0 then some 1000
        else none
  | _ => none

/-- One item of an `Accept` field: its lowercased media range and its quality. Parameters other
than `q` are not consulted, and an item without a well-formed `q` carries the default quality
`1000`. -/
private def acceptItem? (item : String) : Option (String × Nat) :=
  match (item.trimAscii.toString).splitOn ";" with
  | [] => none
  | essence :: parameters =>
    let range := essence.trimAscii.toString.toLower
    if range.isEmpty then none
    else
      let quality := parameters.foldl
        (fun quality parameter =>
          match (parameter.trimAscii.toString).splitOn "=" with
          | name :: value :: _ =>
            if name.trimAscii.toString.toLower == "q" then
              parseQuality? value.trimAscii.toString
            else
              quality
          | _ => quality)
        (some 1000)
      match quality with
      | none => none
      | some quality => some (range, quality)

/-- The quality of the most specific `Accept` media range matching one media type essence, or
`none` when no range matches it. A more specific range overrides a more general one, so an exact
`q=0` excludes a media type even where a wildcard would admit it. -/
private def mediaMatch? (ranges : List (String × Nat)) (essence : String) :
    Option (Nat × Nat) :=
  ranges.foldl
    (fun best (range, quality) =>
      match mediaRangeSpecificity range essence with
      | none => best
      | some specificity =>
        match best with
        | none => some (specificity, quality)
        | some (bestSpecificity, _) =>
          if specificity > bestSpecificity then some (specificity, quality) else best)
    none

/-- The supported media type with the highest accepted quality, breaking a tie by the package's
preference order. A media type no `Accept` range matches, or one whose most specific range carries
quality `0`, is not a candidate. -/
private def bestNegotiated :
    List ResponseMediaType → Nat → List (String × Nat) →
      Option (Nat × Nat × ResponseMediaType)
  | [], _, _ => none
  | mediaType :: rest, rank, ranges =>
    match mediaMatch? ranges mediaType.essence with
    | none => bestNegotiated rest (rank + 1) ranges
    | some (_, quality) =>
      if quality == 0 then bestNegotiated rest (rank + 1) ranges
      else
        match bestNegotiated rest (rank + 1) ranges with
        | none => some (quality, rank, mediaType)
        | some (bestQuality, bestRank, bestMediaType) =>
          if quality > bestQuality || (quality == bestQuality && rank < bestRank) then
            some (quality, rank, mediaType)
          else
            some (bestQuality, bestRank, bestMediaType)

/-- Select the response media type the caller's `Accept` field prefers among the media types this
package reads. An absent or empty field takes the package's own preference, the GraphQL response
media type first. Otherwise a media range matches by exact media type, by `type/*`, or by `*/*`;
the most specific matching range supplies the quality, a quality of `0` excludes the media type,
and the highest quality wins, with ties going to the package's preference order. `none` means the
field admits none of the supported media types, so the caller cannot answer with a GraphQL
response it would accept. -/
def negotiateResponseMediaType (accept : String) : Option ResponseMediaType :=
  if accept.trimAscii.toString.isEmpty then some .graphqlResponse
  else
    let ranges := (accept.splitOn ",").filterMap acceptItem?
    match bestNegotiated supportedResponseMediaTypes 0 ranges with
    | none => none
    | some (_, _, mediaType) => some mediaType

/-- A response envelope as JSON: the `data` member it carries, its `errors` when it has any, and
its `extensions` when they are retained. An absent `data` member stays absent rather than being
written as `null`. -/
private def encodeError (error : GraphQL.Response.Error) : Json :=
  Json.mkObj <|
    [("message", Json.str error.message)]
    ++ (if error.path.isEmpty then []
        else
          [("path", Json.arr (error.path.map fun segment =>
            match segment with
            | .field name => Json.str name
            | .index index => Json.num index))])
    ++ (if error.locations.isEmpty then []
        else
          [("locations", Json.arr (error.locations.map fun location =>
            Json.mkObj
              [("line", Json.num location.line), ("column", Json.num location.column)]))])

/-- A GraphQL response envelope rendered as the JSON body of an HTTP response. -/
def responseBody (response : GraphQL.Response.Response Json) : Json :=
  Json.mkObj <|
    (match response.data with
      | .absent => []
      | .null => [("data", Json.null)]
      | .value value => [("data", value)])
    ++ (if response.errors.isEmpty then []
        else [("errors", Json.arr (response.errors.map encodeError))])
    ++ (match response.extensions with
      | none => []
      | some extensions => [("extensions", extensions)])

/-- Why a response could not be produced. -/
inductive ResponseError where
  /-- The caller's `Accept` field admits none of the response media types this package reads. -/
  | noAcceptableMediaType (accept : String)
deriving Repr, BEq, DecidableEq

/-- Map a GraphQL response envelope to the `Http.Response` that carries it. The caller supplies the
status it means to send; this mapping does not choose one. The response media type is negotiated
from the caller's `Accept` field and written as the `Content-Type` header, and the body is the
envelope rendered as JSON. When the field admits none of the supported media types, no response is
produced, so the caller can answer `406 Not Acceptable` rather than sending a media type the caller
cannot read. -/
def responseFor (accept : String) (status : _root_.Http.Status)
    (response : GraphQL.Response.Response Json) :
    Except ResponseError _root_.Http.Response :=
  match negotiateResponseMediaType accept with
  | none => .error (.noAcceptableMediaType accept)
  | some mediaType =>
    .ok
      { status := status
        headers := #[mediaType.contentTypeHeader]
        body := (responseBody response).compress.toUTF8 }

/-- The supported media type a response's `Content-Type` names, if any. The media type compared is
the field's essence with its parameters dropped and its case folded, so `application/json;
charset=utf-8` is the legacy JSON media type. -/
def responseMediaType? (response : _root_.Http.Response) : Option ResponseMediaType :=
  match response.header? "Content-Type" with
  | none => none
  | some value =>
    let essence := (value.splitOn ";").headD "" |>.trimAscii.toString.toLower
    if essence == graphqlResponseMediaType then some .graphqlResponse
    else if essence == jsonMediaType then some .legacyJson
    else none

/-- The envelope a response body carries, or why it carries none. -/
def decodeResponseBody (response : _root_.Http.Response) :
    Except String (GraphQL.Response.Response Json) :=
  match String.fromUTF8? response.body with
  | none => .error "the response body is not UTF-8"
  | some text =>
    match Json.parse text with
    | .error message => .error s!"the response body is not JSON: {message}"
    | .ok json =>
      match GraphQL.Response.decodeResponseJson json with
      | .error error =>
        let path := error.path.toList.map fun segment =>
          match segment with
          | .field name => name
          | .index index => s!"[{index}]"
        let location :=
          if path.isEmpty then "the response envelope"
          else String.intercalate "." path
        .error s!"the response body is not a GraphQL response ({location}: {error.message})"
      | .ok envelope => .ok envelope

/-- What an HTTP response is, judged by its media type and status together rather than by status
alone. -/
inductive ResponseClassification where
  /-- A GraphQL result: the response's media type names a GraphQL response media type, or it is a
  `200` legacy `application/json` response, and its body decodes as a GraphQL response envelope.
  The status is retained as the caller's status-table case, and the envelope alone says whether
  the data is partial. -/
  | graphql (status : _root_.Http.Status) (mediaType : ResponseMediaType)
      (envelope : GraphQL.Response.Response Json)
  /-- An HTTP or intermediary failure, not a GraphQL result. `mediaType` is the supported media
  type the response named, when it named one. -/
  | httpFailure (status : _root_.Http.Status) (mediaType : Option ResponseMediaType)
  /-- The response named a GraphQL response media type but its body is not a GraphQL response
  envelope. -/
  | malformed (status : _root_.Http.Status) (mediaType : ResponseMediaType) (message : String)
deriving BEq

/-- Classify an HTTP response jointly by media type and status.

A GraphQL response media type is a GraphQL result at any status, so a request-error envelope at
`4xx` is retained instead of being discarded as an HTTP failure, and `294` is read through that
same status-table case rather than being taken as proof of partial data. A `200` legacy
`application/json` response is inspected for the same reason, while any other non-`200`
`application/json` response is an HTTP or intermediary failure. A response whose `Content-Type`
names neither media type is a failure as well: a body that parses as JSON is not guessed into a
GraphQL result. A declared GraphQL media type whose body is not an envelope is reported as
malformed. -/
def classifyResponse (response : _root_.Http.Response) : ResponseClassification :=
  match responseMediaType? response with
  | some .graphqlResponse =>
    match decodeResponseBody response with
    | .ok envelope => .graphql response.status .graphqlResponse envelope
    | .error message => .malformed response.status .graphqlResponse message
  | some .legacyJson =>
    if response.status.code == 200 then
      match decodeResponseBody response with
      | .ok envelope => .graphql response.status .legacyJson envelope
      | .error message => .malformed response.status .legacyJson message
    else
      .httpFailure response.status (some .legacyJson)
  | none => .httpFailure response.status none

end GraphQL.Protocol.Http
