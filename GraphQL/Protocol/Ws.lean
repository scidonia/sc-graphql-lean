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

The transitions are pure as well. `Connection` records the side a machine speaks for, the
handshake phase, and the operations the connection has seen. `Connection.send` applies a message
this side transmits and `Connection.receive` one the peer sent; each returns the next state with
any replies the protocol requires, or a `Refusal` naming the invalid transition. A closed
connection is its own terminal state, and finishing an operation leaves the connection usable,
so the two endings stay distinguishable. `SubscriptionHandle` carries one operation id through
its lifecycle: it delivers a result addressed to that id, ends once through the protocol's
`complete` or `error`, and can be closed locally. None of these functions opens a socket, reads
a clock, or owns a loop: the caller feeds them decoded messages and sends what they return.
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

/-! ## Connection and operation transitions -/

/-- The side of the protocol connection a state machine speaks for. -/
inductive Role where
  /-- The side that opens the connection and subscribes to operations. -/
  | client
  /-- The side that accepts the connection and executes operations. -/
  | server
deriving Repr, BEq, DecidableEq

/-- The handshake phase of a protocol connection. `acknowledging` covers both sides of the
exchange: the client has sent `connection_init` and awaits the ack, and the server has received
the init and owes it. -/
inductive Phase where
  /-- Nothing has been exchanged. -/
  | starting
  /-- `connection_init` has been exchanged and `connection_ack` is pending. -/
  | acknowledging
  /-- The handshake completed and operations may run. -/
  | ready
  /-- The connection closed. -/
  | closed
deriving Repr, BEq, DecidableEq

/-- The lifecycle of one operation. Finishing an operation leaves the connection in service. -/
inductive OperationState where
  /-- The operation is executing and may still deliver results. -/
  | running
  /-- The operation terminated through `complete` or `error`. -/
  | finished
deriving Repr, BEq, DecidableEq

/-- An operation the connection has seen, by the id that links its messages. A finished
operation is kept, so a later message for its id is refused as finished rather than unknown. -/
structure Operation where
  /-- The operation id shared by its `subscribe`, result, and completion messages. -/
  id : String
  /-- Whether the operation is still running. -/
  state : OperationState := .running
deriving Repr, BEq, DecidableEq

/-- Why a transition is refused. A refusal names the condition the message violated, so the
caller can answer with the protocol's close code or diagnostic. -/
inductive Refusal where
  /-- The connection has closed; no further message is accepted. -/
  | connectionClosed
  /-- A `connection_init` was applied after the handshake had started. -/
  | duplicateConnectionInit
  /-- A `connection_ack` was applied when the handshake was not waiting for it. -/
  | misplacedConnectionAck
  /-- An operation message was applied before the handshake completed. -/
  | connectionNotReady
  /-- A `subscribe` reused an operation id that a running operation still owns. -/
  | duplicateOperationId (id : String)
  /-- An operation message named an id the connection had never seen. -/
  | unknownOperationId (id : String)
  /-- An operation message named an operation that had already finished. -/
  | operationFinished (id : String)
  /-- The message kind belongs to the other side of the protocol. -/
  | unexpectedMessage (messageType : String)
deriving Repr, BEq, DecidableEq

/-- A protocol connection. `operations` keeps one record per operation id the connection has
seen, in the order the operations were subscribed; a finished operation stays recorded until its
id is reused, and reuse replaces that record rather than adding a second one. -/
structure Connection where
  /-- The side this machine speaks for. -/
  role : Role
  /-- The handshake phase. -/
  phase : Phase := .starting
  /-- The operations seen under this connection. -/
  operations : Array Operation := #[]
deriving Repr, BEq

/-- The result of applying one message. A refusal leaves the connection unchanged, so the caller
may continue from the state it passed in. -/
inductive Outcome where
  /-- The message advanced the connection; `effects` are the messages the protocol requires this
  side to send in response. -/
  | accepted (connection : Connection) (effects : Array Message)
  /-- The message was refused, the connection is unchanged, and `reason` names the condition. -/
  | refused (connection : Connection) (reason : Refusal)
deriving Repr, BEq

namespace Outcome

/-- The connection a step produced, whether it accepted or refused the message. -/
def connection : Outcome → Connection
  | .accepted connection _ => connection
  | .refused connection _ => connection

/-- The refusal a step produced, when it refused the message. -/
def refusal? : Outcome → Option Refusal
  | .accepted _ _ => none
  | .refused _ reason => some reason

end Outcome

namespace Connection

/-- A connection that has exchanged nothing yet, speaking for `role`. -/
def start (role : Role) : Connection :=
  { role := role }

/-- Close the connection. Closing is idempotent and keeps the operations as they were, so a
finished operation stays distinguishable from one that was still running at close. -/
def close (connection : Connection) : Connection :=
  { connection with phase := .closed }

/-- The operation recorded under an id, if the connection has seen it. -/
def operation? (connection : Connection) (id : String) : Option Operation :=
  connection.operations.findSome? fun operation =>
    if operation.id == id then some operation else none

/-- Replace one operation's state, leaving the rest in place. -/
private def withOperationState (connection : Connection) (id : String)
    (state : OperationState) : Connection :=
  { connection with
    operations :=
      connection.operations.map fun operation =>
        if operation.id == id then { operation with state := state } else operation }

/-- Check that an operation message may address `id`: the handshake completed and the operation
is still running. -/
private def checkOperation (connection : Connection) (id : String) : Except Refusal Unit :=
  match connection.phase with
  | .ready =>
    match connection.operation? id with
    | none => .error (.unknownOperationId id)
    | some operation =>
      match operation.state with
      | .running => .ok ()
      | .finished => .error (.operationFinished id)
  | _ => .error .connectionNotReady

/-- Accept a result delivered for a running operation. -/
private def deliver (connection : Connection) (id : String) : Outcome :=
  match checkOperation connection id with
  | .ok _ => .accepted connection #[]
  | .error reason => .refused connection reason

/-- Terminate an operation through `complete` or `error`. Only the named operation finishes. -/
private def finishOperation (connection : Connection) (id : String) : Outcome :=
  match checkOperation connection id with
  | .ok _ => .accepted (withOperationState connection id .finished) #[]
  | .error reason => .refused connection reason

/-- Apply a `connection_init`: the first one starts the handshake, a later one is a duplicate. -/
private def beginHandshake (connection : Connection) : Outcome :=
  match connection.phase with
  | .starting => .accepted ({ connection with phase := .acknowledging }) #[]
  | _ => .refused connection .duplicateConnectionInit

/-- Apply a `connection_ack`: it completes the handshake only while one is pending. The ack
payload is the sender's to choose, so the machine does not synthesize it. -/
private def acknowledge (connection : Connection) : Outcome :=
  match connection.phase with
  | .acknowledging => .accepted ({ connection with phase := .ready }) #[]
  | _ => .refused connection .misplacedConnectionAck

/-- Apply a `subscribe` for an operation id. Only an id a running operation still owns is a
duplicate; once the operation has finished, the id may be reused, and the new running operation
replaces the finished record so lookup resolves the id to it. -/
private def subscribeOperation (connection : Connection) (id : String) : Outcome :=
  match connection.phase with
  | .ready =>
    match connection.operation? id with
    | some operation =>
      match operation.state with
      | .running => .refused connection (.duplicateOperationId id)
      | .finished => .accepted (withOperationState connection id .running) #[]
    | none =>
      .accepted
        ({ connection with
          operations := connection.operations.push { id := id } }) #[]
  | _ => .refused connection .connectionNotReady

/-- Apply a message the local side sends. `connection.role` decides which message kinds that side
may transmit, and an operation message must address a running operation. A send produces no
reply of its own: the peer's answer arrives through `receive`. -/
def send (connection : Connection) (message : Message) : Outcome :=
  match connection.phase with
  | .closed => .refused connection .connectionClosed
  | _ =>
    match connection.role, message with
    | .client, .connectionInit _ => beginHandshake connection
    | .client, .subscribe id _ => subscribeOperation connection id
    | .client, .complete id => finishOperation connection id
    | .client, .ping _ => .accepted connection #[]
    | .client, .pong _ => .accepted connection #[]
    | .client, .connectionAck _ => .refused connection (.unexpectedMessage message.type)
    | .client, .next _ _ => .refused connection (.unexpectedMessage message.type)
    | .client, .error _ _ => .refused connection (.unexpectedMessage message.type)
    | .server, .connectionAck _ => acknowledge connection
    | .server, .next id _ => deliver connection id
    | .server, .error id _ => finishOperation connection id
    | .server, .complete id => finishOperation connection id
    | .server, .ping _ => .accepted connection #[]
    | .server, .pong _ => .accepted connection #[]
    | .server, .connectionInit _ => .refused connection (.unexpectedMessage message.type)
    | .server, .subscribe _ _ => .refused connection (.unexpectedMessage message.type)

/-- Apply a message the peer sends. `connection.role` decides which message kinds the peer may
transmit, and the only reply the machine produces on its own is the `pong` that a `ping`
requires; the payload is echoed, and an unsolicited `pong` is accepted without effect. -/
def receive (connection : Connection) (message : Message) : Outcome :=
  match connection.phase with
  | .closed => .refused connection .connectionClosed
  | _ =>
    match connection.role, message with
    | .client, .connectionAck _ => acknowledge connection
    | .client, .next id _ => deliver connection id
    | .client, .error id _ => finishOperation connection id
    | .client, .complete id => finishOperation connection id
    | .client, .ping payload => .accepted connection #[Message.pong payload]
    | .client, .pong _ => .accepted connection #[]
    | .client, .connectionInit _ => .refused connection (.unexpectedMessage message.type)
    | .client, .subscribe _ _ => .refused connection (.unexpectedMessage message.type)
    | .server, .connectionInit _ => beginHandshake connection
    | .server, .subscribe id _ => subscribeOperation connection id
    | .server, .complete id => finishOperation connection id
    | .server, .ping payload => .accepted connection #[Message.pong payload]
    | .server, .pong _ => .accepted connection #[]
    | .server, .connectionAck _ => .refused connection (.unexpectedMessage message.type)
    | .server, .next _ _ => .refused connection (.unexpectedMessage message.type)
    | .server, .error _ _ => .refused connection (.unexpectedMessage message.type)

end Connection

/-! ## Subscription handle -/

/-- The lifecycle of one subscription. A subscription accepts results while active and then ends
once: through the protocol's `complete` or `error`, or through a local close. The two terminal
states stay separate, so a consumer can tell an operation the peer completed from one the local
side closed. -/
inductive SubscriptionState where
  /-- The subscription is live and may deliver results. -/
  | active
  /-- The peer ended the subscription through `complete` or `error`. -/
  | completed
  /-- The local side ended the subscription. -/
  | closed
deriving Repr, BEq, DecidableEq

/-- One subscription: the operation id its messages carry and the lifecycle it is in. The value
is a record, not a transport handle. It owns no socket, callback, timer, or queue, and it makes
no progress unless the caller applies a message that arrived. -/
structure SubscriptionHandle where
  /-- The operation id shared by the subscription's messages. -/
  id : String
  /-- The lifecycle state. -/
  state : SubscriptionState := .active
deriving Repr, BEq

/-- Why a message did not apply to the subscription. The handle is unchanged in every case. -/
inductive SubscriptionRefusal where
  /-- The message names a different operation id. -/
  | otherOperation (id : String)
  /-- The subscription already completed through `complete` or `error`. -/
  | alreadyCompleted
  /-- The subscription was closed locally. -/
  | alreadyClosed
  /-- The message is not a per-operation result or terminal message. -/
  | unexpectedMessage (messageType : String)
deriving Repr, BEq, DecidableEq

/-- What applying one inbound message did to a subscription. Each constructor carries the
resulting handle, so a caller continues from it; a refusal returns the handle unchanged. -/
inductive SubscriptionOutcome where
  /-- One execution result was delivered; the subscription stays active. -/
  | delivered (handle : SubscriptionHandle) (payload : Json)
  /-- The peer completed the subscription without an error. -/
  | completed (handle : SubscriptionHandle)
  /-- The peer terminated the subscription with one or more errors. The operation is complete;
  the errors are reported so the caller can surface them. -/
  | failed (handle : SubscriptionHandle) (errors : Array Json)
  /-- The message did not apply, and the handle is unchanged. -/
  | refused (handle : SubscriptionHandle) (reason : SubscriptionRefusal)
deriving BEq

namespace SubscriptionOutcome

/-- The handle a step produced, whether it delivered, completed, failed, or refused. -/
def handle : SubscriptionOutcome → SubscriptionHandle
  | .delivered handle _ => handle
  | .completed handle => handle
  | .failed handle _ => handle
  | .refused handle _ => handle

/-- The refusal a step produced, when it refused the message. -/
def refusal? : SubscriptionOutcome → Option SubscriptionRefusal
  | .delivered _ _ => none
  | .completed _ => none
  | .failed _ _ => none
  | .refused _ reason => some reason

end SubscriptionOutcome

namespace SubscriptionHandle

/-- A subscription for `id` that has not ended. -/
def start (id : String) : SubscriptionHandle :=
  { id := id }

/-- End the subscription locally. Closing is idempotent: a closed handle stays closed, and a
handle that already completed keeps that completion, so a local close never erases how the
operation ended. -/
def close (handle : SubscriptionHandle) : SubscriptionHandle :=
  match handle.state with
  | .completed => handle
  | _ => { handle with state := .closed }

/-- Apply one inbound protocol message to the subscription.

A `next` addressed to this handle's id while active delivers its payload and leaves the
subscription active, because a subscription may deliver many results. A `complete` for the id
completes the subscription without an error, and an `error` for the id completes it and reports
the errors it carried. A message naming another id, a result or terminal message after the
subscription ended, and any message that is not a per-operation result or terminal message are
refused with the handle unchanged. The handle never waits for a message and never fills a queue:
the caller supplies each message it received. -/
def next (handle : SubscriptionHandle) (message : Message) : SubscriptionOutcome :=
  match handle.state with
  | .completed => .refused handle .alreadyCompleted
  | .closed => .refused handle .alreadyClosed
  | .active =>
    match message with
    | .next id payload =>
      if id == handle.id then .delivered handle payload
      else .refused handle (.otherOperation id)
    | .complete id =>
      if id == handle.id then .completed { handle with state := .completed }
      else .refused handle (.otherOperation id)
    | .error id errors =>
      if id == handle.id then
        .failed { handle with state := .completed } errors
      else .refused handle (.otherOperation id)
    | _ => .refused handle (.unexpectedMessage message.type)

end SubscriptionHandle

end GraphQL.Protocol.Ws
