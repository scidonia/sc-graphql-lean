import Lean.Data.Json

/-!
# `GraphQL.Protocol.Ws`

The `graphql-transport-ws` message model and its JSON codec.

The sub-protocol carries a connection handshake, per-operation execution messages, and
liveness probes over one WebSocket connection. This module names those messages as values and
reads and writes their JSON form. It is pure: it imports only Lean's JSON value type, opens no
socket, invokes no `IO` action, and runs no receive loop. A transport adapter hands it decoded
text and sends the text it renders.

Every message carries a `type` member; the operation messages also carry the `id` that links a
response to the request that started it. The payload is carried as JSON: a consumer reads the
members it needs, and this codec does not interpret a GraphQL execution result. Optional
payloads distinguish absence from an explicit `null`; a subscribing request keeps its operation
name, variables, and extensions, and a null `variables` or `extensions` member stays distinct
from an absent one.

The codec accepts the message shapes the protocol defines. A member the protocol does not
name is ignored, and a message whose `type`, required `id`, or payload has the wrong shape is
rejected with a typed `DecodeError` so the caller can answer with the protocol's invalid-message
close.
-/

namespace GraphQL.Protocol.Ws

open Lean (Json)

/-- The payload of a `subscribe` message: the operation to execute and the request's optional
members. `operationName` selects the operation by name, with null meaning no selection;
`variables` and `extensions` are carried verbatim, and a present-but-null member stays distinct
from an absent one. -/
structure SubscribePayload where
  /-- The GraphQL document to execute. -/
  query : String
  /-- The operation the document selects, when it names one. -/
  operationName : Option String := none
  /-- The variable values, when the request carries any. -/
  variables : Option Json := none
  /-- The request's extensions, when it carries any. -/
  extensions : Option Json := none
deriving BEq

/-- One `graphql-transport-ws` message.

The constructors name the protocol's message types, not a direction: `complete`, `ping`, and
`pong` are bidirectional and each is one constructor, while `connection_init`, `subscribe`,
`connection_ack`, `next`, and `error` belong to the side the protocol assigns them. A state
machine decides which messages each side may send or receive, and this value says nothing about
that decision.

An optional payload is `none` when the message carries no `payload` member and `some .null` when
it carries an explicit JSON null; any other present payload is carried as it was supplied. -/
inductive Message where
  /-- The client asks to establish the protocol connection. -/
  | connectionInit (payload : Option Json)
  /-- The server accepts the protocol connection. -/
  | connectionAck (payload : Option Json)
  /-- The client requests execution of a document under an operation id. -/
  | subscribe (id : String) (payload : SubscribePayload)
  /-- The server delivers one execution result for an operation. -/
  | next (id : String) (payload : Json)
  /-- The server terminates an operation with one or more execution errors. -/
  | error (id : String) (payload : Array Json)
  /-- A party completes an operation. -/
  | complete (id : String)
  /-- A party probes the connection. -/
  | ping (payload : Option Json)
  /-- A party answers a probe. -/
  | pong (payload : Option Json)
deriving BEq

/-- Why a JSON value is not a protocol message. The constructor names the message type and the
member that failed, so a caller can report the protocol's invalid-message close with the cause. -/
inductive DecodeError where
  /-- The text is not JSON. -/
  | invalidJson (reason : String)
  /-- The value is not a JSON object. -/
  | notAnObject
  /-- The object has no `type` member. -/
  | missingType
  /-- The `type` member is not a string; the value is its rendered JSON. -/
  | invalidType (value : String)
  /-- The `type` member names no message in this protocol. -/
  | unknownType (messageType : String)
  /-- An operation message has no `id` member. -/
  | missingId (messageType : String)
  /-- An operation message's `id` member is not a string; the value is its rendered JSON. -/
  | invalidId (messageType value : String)
  /-- A message that requires a payload has no `payload` member. -/
  | missingPayload (messageType : String)
  /-- A message's `payload` member has the wrong JSON kind; the value is its rendered JSON. -/
  | invalidPayload (messageType value : String)
  /-- A required payload member is absent. -/
  | missingField (messageType field : String)
  /-- A payload member has the wrong JSON kind; the value is its rendered JSON. -/
  | invalidField (messageType field value : String)
deriving Repr, BEq, DecidableEq

namespace Message

/-- The value of an object member, if the value is a JSON object and has that member. -/
private def member? (json : Json) (name : String) : Option Json :=
  (json.getObjVal? name).toOption

/-- The members of an optional value: nothing when absent, and the member when present, including
an explicit JSON null. -/
private def optionalMember (name : String) : Option Json → List (String × Json)
  | none => []
  | some value => [(name, value)]

/-- Read the optional `payload` member of a message whose payload may be a JSON object or an
explicit null. An absent member is `none`, and a present null or object is `some`. -/
private def optionalPayload (messageType : String) (json : Json) :
    Except DecodeError (Option Json) :=
  match member? json "payload" with
  | none => .ok none
  | some value =>
    match value with
    | Json.null => .ok (some Json.null)
    | Json.obj _ => .ok (some value)
    | _ => .error (.invalidPayload messageType value.compress)

/-- Read the string `id` member of an operation message. -/
private def requireId (messageType : String) (json : Json) : Except DecodeError String :=
  match member? json "id" with
  | none => .error (.missingId messageType)
  | some value =>
    match value with
    | Json.str id => .ok id
    | _ => .error (.invalidId messageType value.compress)

/-- Read an optional string member. An absent member and an explicit null both mean no value. -/
private def optionalString (messageType field : String) (json : Json) :
    Except DecodeError (Option String) :=
  match member? json field with
  | none => .ok none
  | some value =>
    match value with
    | Json.null => .ok none
    | Json.str text => .ok (some text)
    | _ => .error (.invalidField messageType field value.compress)

/-- Read an optional object member. An explicit null is retained as `some Json.null`, so a
present null is distinguishable from an absent member. -/
private def optionalObject (messageType field : String) (json : Json) :
    Except DecodeError (Option Json) :=
  match member? json field with
  | none => .ok none
  | some value =>
    match value with
    | Json.null => .ok (some Json.null)
    | Json.obj _ => .ok (some value)
    | _ => .error (.invalidField messageType field value.compress)

/-- Decode a `subscribe` payload. `query` is required and must be a string; `operationName` may be
a string or null; `variables` and `extensions` may be objects or null. -/
private def decodeSubscribePayload (json : Json) : Except DecodeError SubscribePayload :=
  match json with
  | Json.obj _ => do
    let query ←
      match member? json "query" with
      | none => .error (.missingField "subscribe" "query")
      | some value =>
        match value with
        | Json.str text => .ok text
        | _ => .error (.invalidField "subscribe" "query" value.compress)
    let operationName ← optionalString "subscribe" "operationName" json
    let variables ← optionalObject "subscribe" "variables" json
    let extensions ← optionalObject "subscribe" "extensions" json
    .ok
      { query := query
        operationName := operationName
        variables := variables
        extensions := extensions }
  | _ => .error (.invalidPayload "subscribe" json.compress)

/-- Read the required `payload` member of a `next` message. A `next` payload is a GraphQL
execution result and must be a JSON object; it is retained verbatim. -/
private def decodeNextPayload (json : Json) : Except DecodeError Json :=
  match member? json "payload" with
  | none => .error (.missingPayload "next")
  | some value =>
    match value with
    | Json.obj _ => .ok value
    | _ => .error (.invalidPayload "next" value.compress)

/-- Read the required `payload` member of an `error` message. An error payload is an array of
GraphQL error values; the entries are retained verbatim. -/
private def decodeErrorPayload (json : Json) : Except DecodeError (Array Json) :=
  match member? json "payload" with
  | none => .error (.missingPayload "error")
  | some value =>
    match value with
    | Json.arr entries => .ok entries
    | _ => .error (.invalidPayload "error" value.compress)

/-- Encode a `subscribe` payload. Only the members the caller supplied are written, so an absent
member stays absent and an explicitly null `variables` or `extensions` value stays null. -/
def encodeSubscribePayload (payload : SubscribePayload) : Json :=
  Json.mkObj <|
    [("query", Json.str payload.query)]
      ++ (match payload.operationName with
          | some name => [("operationName", Json.str name)]
          | none => [])
      ++ (match payload.variables with
          | some variables => [("variables", variables)]
          | none => [])
      ++ (match payload.extensions with
          | some extensions => [("extensions", extensions)]
          | none => [])

/-- Render the payload as JSON for diagnostics. -/
instance : Repr SubscribePayload where
  reprPrec payload _ := repr ((encodeSubscribePayload payload).compress)

/-- Encode a message as the JSON object the protocol sends. -/
def encode : Message → Json
  | .connectionInit payload =>
    Json.mkObj ([("type", Json.str "connection_init")] ++ optionalMember "payload" payload)
  | .connectionAck payload =>
    Json.mkObj ([("type", Json.str "connection_ack")] ++ optionalMember "payload" payload)
  | .subscribe id payload =>
    Json.mkObj
      [ ("type", Json.str "subscribe")
      , ("id", Json.str id)
      , ("payload", encodeSubscribePayload payload) ]
  | .next id payload =>
    Json.mkObj [("type", Json.str "next"), ("id", Json.str id), ("payload", payload)]
  | .error id payload =>
    Json.mkObj
      [ ("type", Json.str "error")
      , ("id", Json.str id)
      , ("payload", Json.arr payload) ]
  | .complete id =>
    Json.mkObj [("type", Json.str "complete"), ("id", Json.str id)]
  | .ping payload =>
    Json.mkObj ([("type", Json.str "ping")] ++ optionalMember "payload" payload)
  | .pong payload =>
    Json.mkObj ([("type", Json.str "pong")] ++ optionalMember "payload" payload)

/-- Decode a protocol message. Unknown members are ignored; a missing or non-string `type`, an
operation message without a string `id`, and a payload of the wrong JSON kind are rejected. -/
def decode (json : Json) : Except DecodeError Message :=
  match json with
  | Json.obj _ =>
    match member? json "type" with
    | none => .error .missingType
    | some value =>
      match value with
      | Json.str messageType =>
        match messageType with
        | "connection_init" =>
          (optionalPayload "connection_init" json).map Message.connectionInit
        | "connection_ack" =>
          (optionalPayload "connection_ack" json).map Message.connectionAck
        | "subscribe" => do
          let id ← requireId "subscribe" json
          let payload ←
            match member? json "payload" with
            | none => .error (.missingPayload "subscribe")
            | some payload =>
              match payload with
              | Json.obj _ => decodeSubscribePayload payload
              | _ => .error (.invalidPayload "subscribe" payload.compress)
          .ok (.subscribe id payload)
        | "next" => do
          let id ← requireId "next" json
          let payload ← decodeNextPayload json
          .ok (.next id payload)
        | "error" => do
          let id ← requireId "error" json
          let payload ← decodeErrorPayload json
          .ok (.error id payload)
        | "complete" => do
          let id ← requireId "complete" json
          .ok (.complete id)
        | "ping" => (optionalPayload "ping" json).map Message.ping
        | "pong" => (optionalPayload "pong" json).map Message.pong
        | _ => .error (.unknownType messageType)
      | _ => .error (.invalidType value.compress)
  | _ => .error .notAnObject

/-- Render a message as the text the protocol sends. -/
def render (message : Message) : String :=
  (encode message).compress

/-- Render the message as its JSON text for diagnostics. -/
instance : Repr Message where
  reprPrec message _ := repr (render message)

/-- Parse a rendered protocol message. -/
def parse (text : String) : Except DecodeError Message :=
  match Json.parse text with
  | .error reason => .error (.invalidJson reason)
  | .ok json => decode json

/-- The protocol `type` value of a message. -/
def type : Message → String
  | .connectionInit _ => "connection_init"
  | .connectionAck _ => "connection_ack"
  | .subscribe _ _ => "subscribe"
  | .next _ _ => "next"
  | .error _ _ => "error"
  | .complete _ => "complete"
  | .ping _ => "ping"
  | .pong _ => "pong"

/-- The operation id an operation message carries. Handshake and liveness messages carry none. -/
def id? : Message → Option String
  | .subscribe id _ => some id
  | .next id _ => some id
  | .error id _ => some id
  | .complete id => some id
  | .connectionInit _ => none
  | .connectionAck _ => none
  | .ping _ => none
  | .pong _ => none

end Message

end GraphQL.Protocol.Ws
