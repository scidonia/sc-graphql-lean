import GraphQL.Protocol.Ws
import GraphQL.Protocol.Ws.Pull
import Lean

/-!
# WebSocket protocol codec checks

Actor: a Lean package consumer constructing a `graphql-transport-ws` message, using the public
JSON and text codec, and advancing one client- or server-role protocol connection.

Boundary: `GraphQL.Protocol.Ws.Message.encode`, `Message.decode`, `Message.render`, and
`Message.parse` for the codec cases; `Connection.start`, `Connection.close`,
`Connection.send`, `Connection.receive`, `Connection.operation?`, and the returned
`Outcome`/`Refusal` for the transition cases; and the compiler-resolved import closure of
`GraphQL.Protocol.Ws` for the structure case. The queue cases use `GraphQL.Protocol.Ws.Pull`'s
`Pump.register`, `Pump.deliver`, `Pump.pull`, `Pump.cancel`, `Pump.observeConnectionClosed`, and
`Pump.activeRegister` surface.

Each case prints one result and the run exits nonzero when any case does not hold. The messages,
connections, and payloads are inline values of the shapes the protocol defines; no fixture,
clock, network, or external service is involved.
-/

open Lean (Json)
open GraphQL.Protocol.Ws
open GraphQL.Protocol.Ws.Pull

/-- The number of members of a JSON object. -/
private def memberCount (members : Std.TreeMap.Raw String Json) : Nat :=
  members.foldl (init := 0) (fun count _ _ => count + 1)

/-- The names of a JSON object's members, for a diagnostic. -/
private def memberNames (members : Std.TreeMap.Raw String Json) : String :=
  String.intercalate ", " (members.foldl (init := []) (fun names name _ => name :: names))

/-- The encoded value is a JSON object whose members are exactly the expected ones. `Json`'s own
equality compares objects by member, so a nested object matches regardless of member order. -/
private def expectFields (label : String) (encoded : Json) (expected : List (String × Json)) :
    Except String Unit :=
  match encoded with
  | .obj members =>
    if memberCount members != expected.length then
      .error s!"{label}: the encoded message has members [{memberNames members}], expected [{String.intercalate ", " (expected.map fun member => member.1)}]"
    else
      expected.foldl
        (fun result (name, value) =>
          result.bind fun _ =>
            match members.get? name with
            | none => .error s!"{label}: the encoded message has no {name} member"
            | some actual =>
              if actual == value then .ok ()
              else .error s!"{label}: {name} was {actual.compress}, expected {value.compress}")
        (.ok ())
  | _ => .error s!"{label}: the encoded message is not a JSON object: {encoded.compress}"

/-- Encode the message, assert its exact JSON shape, and confirm the JSON and text codecs recover
the same message. -/
private def checkMessage (label : String) (message : Message) (expected : List (String × Json)) :
    Except String Unit := do
  let encoded := Message.encode message
  expectFields label encoded expected
  match Message.decode encoded with
  | .error error => throw s!"{label}: decode refused the encoded message ({repr error})"
  | .ok decoded =>
    if decoded != message then
      throw s!"{label}: decode produced {repr decoded}, expected {repr message}"
  match Message.parse (Message.render message) with
  | .error error => throw s!"{label}: parse refused the rendered message ({repr error})"
  | .ok parsed =>
    if parsed != message then
      throw s!"{label}: parse produced {repr parsed}, expected {repr message}"

/-! ## Connection handshake -/

/-- The client's opening message, carrying no `payload` member. -/
private def connectionInitMessage : Message := .connectionInit none

/-- The server's acceptance message, carrying an object payload. -/
private def connectionAckMessage : Message :=
  .connectionAck (some (Json.mkObj [("version", Json.str "1")]))

/-- Case: `connection_init` encodes only its type, and both codecs recover it. -/
private def checkConnectionInit : Except String Unit :=
  checkMessage "ConnectionInit" connectionInitMessage
    [("type", Json.str "connection_init")]

/-- Case: `connection_ack` carries its object payload bound to the type. -/
private def checkConnectionAck : Except String Unit :=
  checkMessage "ConnectionAck" connectionAckMessage
    [ ("type", Json.str "connection_ack")
    , ("payload", Json.mkObj [("version", Json.str "1")]) ]

/-! ## Operation messages -/

/-- The document a subscribing request executes. -/
private def subscribeQuery : String :=
  "subscription WatchHero { heroUpdated { id name } }"

/-- A subscribing request carrying every optional member. -/
private def subscribeMessage : Message :=
  .subscribe "op-1"
    { query := subscribeQuery
      operationName := some "WatchHero"
      variables := some (Json.mkObj [("episode", Json.str "JEDI")])
      extensions := some (Json.mkObj [("trace", Json.str "t-1")]) }

/-- A subscribing request carrying only the required query. -/
private def subscribeWithoutOptionals : Message :=
  .subscribe "op-5" { query := subscribeQuery }

/-- A `subscribe` message whose payload writes an explicit null `operationName`, `variables`, and
`extensions`. -/
private def subscribeNullMembersJson : Json :=
  Json.mkObj
    [ ("type", Json.str "subscribe")
    , ("id", Json.str "op-6")
    , ("payload",
        Json.mkObj
          [ ("query", Json.str subscribeQuery)
          , ("operationName", Json.null)
          , ("variables", Json.null)
          , ("extensions", Json.null) ]) ]

/-- One execution result for the operation. -/
private def nextPayload : Json :=
  Json.mkObj
    [ ("data",
        Json.mkObj
          [ ("heroUpdated",
              Json.mkObj [("id", Json.str "1"), ("name", Json.str "R2-D2")]) ]) ]

/-- The execution result message. -/
private def nextMessage : Message := .next "op-2" nextPayload

/-- One execution error for the operation. -/
private def errorPayload : Array Json :=
  #[ Json.mkObj
       [ ("message", Json.str "hero not found")
       , ("path", Json.arr #[Json.str "hero"]) ] ]

/-- The error message carrying an array payload. -/
private def errorMessage : Message := .error "op-3" errorPayload

/-- Case: a `subscribe` carries its id and a payload object whose present members are the query,
the selected operation, the variables, and the extensions; a payload with only the query omits
the optional members; and a decoded explicit null `operationName` selects no operation while
explicit null `variables` and `extensions` stay present as null. -/
private def checkSubscribe : Except String Unit := do
  checkMessage "Subscribe" subscribeMessage
    [ ("type", Json.str "subscribe")
    , ("id", Json.str "op-1")
    , ("payload",
        Json.mkObj
          [ ("query", Json.str subscribeQuery)
          , ("operationName", Json.str "WatchHero")
          , ("variables", Json.mkObj [("episode", Json.str "JEDI")])
          , ("extensions", Json.mkObj [("trace", Json.str "t-1")]) ]) ]
  checkMessage "Subscribe (optional members absent)" subscribeWithoutOptionals
    [ ("type", Json.str "subscribe")
    , ("id", Json.str "op-5")
    , ("payload", Json.mkObj [("query", Json.str subscribeQuery)]) ]
  let nullPayload : SubscribePayload :=
    { query := subscribeQuery
      operationName := none
      variables := some Json.null
      extensions := some Json.null }
  match Message.decode subscribeNullMembersJson with
  | .error error =>
    throw s!"Subscribe: decode refused a subscribe whose operationName is null ({repr error})"
  | .ok decoded =>
    if decoded != Message.subscribe "op-6" nullPayload then
      throw s!"Subscribe: decode of an explicit null operationName produced {repr decoded}, \
        expected {repr (Message.subscribe "op-6" nullPayload)}"
    expectFields "Subscribe (operationName null)" (Message.encode decoded)
      [ ("type", Json.str "subscribe")
      , ("id", Json.str "op-6")
      , ("payload",
          Json.mkObj
            [ ("query", Json.str subscribeQuery)
            , ("variables", Json.null)
            , ("extensions", Json.null) ]) ]

/-- Case: `next` carries its id and the result payload as an object. -/
private def checkNext : Except String Unit :=
  checkMessage "Next" nextMessage
    [ ("type", Json.str "next")
    , ("id", Json.str "op-2")
    , ("payload", nextPayload) ]

/-- Case: `error` carries its id and the error payload as an array. -/
private def checkError : Except String Unit :=
  checkMessage "Error" errorMessage
    [ ("type", Json.str "error")
    , ("id", Json.str "op-3")
    , ("payload", Json.arr errorPayload) ]

/-- The completion of the operation. -/
private def completeMessage : Message := .complete "op-4"

/-- Case: `complete` carries its id and no payload. -/
private def checkComplete : Except String Unit :=
  checkMessage "Complete" completeMessage
    [ ("type", Json.str "complete")
    , ("id", Json.str "op-4") ]

/-! ## Liveness probes -/

/-- A probe carrying an explicit JSON null payload, distinct from an absent payload. -/
private def pingMessage : Message := .ping (some Json.null)

/-- The answer to a probe, carrying an object payload. -/
private def pongMessage : Message := .pong (some (Json.mkObj [("status", Json.str "ok")]))

/-- Case: `ping` keeps an explicit null payload as a present member. -/
private def checkPing : Except String Unit :=
  checkMessage "Ping" pingMessage
    [ ("type", Json.str "ping")
    , ("payload", Json.null) ]

/-- Case: `pong` carries its object payload bound to the type. -/
private def checkPong : Except String Unit :=
  checkMessage "Pong" pongMessage
    [ ("type", Json.str "pong")
    , ("payload", Json.mkObj [("status", Json.str "ok")]) ]

/-! ## Import closure -/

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

/-- Case: the protocol core's compiler-resolved import closure contains no session, engine, or
transport adapter module. -/
private unsafe def checkImportClosure : IO (Except String Unit) := do
  let closure ← loadClosure `GraphQL.Protocol.Ws
  let offending := closure.filter forbiddenModule
  if offending.isEmpty then
    return .ok ()
  else
    return .error
      s!"GraphQL.Protocol.Ws's closure contains forbidden modules: \
        {String.intercalate ", " (offending.toList.map fun name => name.toString)}"

/-! ## Connection transitions -/

/-- The payload the server's `connection_ack` carries. -/
private def acceptancePayload : Json :=
  Json.mkObj [("version", Json.str "1")]

/-- The subscribing request the transition cases send. -/
private def transitionSubscribe : SubscribePayload :=
  { query := "subscription { ping }" }

/-- One execution result delivered for an operation. -/
private def transitionNextPayload : Json :=
  Json.mkObj [("data", Json.mkObj [("ping", Json.str "pong")])]

/-- One execution error delivered for an operation. -/
private def transitionErrorPayload : Array Json :=
  #[Json.mkObj [("message", Json.str "ping failed")]]

/-- Fail unless `condition` holds, reporting `message` under `label`. -/
private def requireCondition (label : String) (condition : Bool) (message : String) :
    Except String Unit :=
  if condition then .ok () else .error s!"{label}: {message}"

/-- The step advanced the connection to exactly `expected` and produced exactly `effects`. -/
private def expectAccepted (label : String) (outcome : Outcome) (expected : Connection)
    (effects : Array Message := #[]) : Except String Unit :=
  match outcome with
  | .accepted actual actualEffects =>
    if actual != expected then
      .error s!"{label}: the accepted connection is {repr actual}, expected {repr expected}"
    else if actualEffects != effects then
      .error s!"{label}: the effects are {repr actualEffects}, expected {repr effects}"
    else if Outcome.connection outcome != expected then
      .error s!"{label}: Outcome.connection does not return the accepted connection"
    else .ok ()
  | .refused _ reason =>
    .error s!"{label}: the step was refused with {repr reason}, expected an accepted transition"

/-- The step refused the message with exactly `reason` and returned the input connection. -/
private def expectRefused (label : String) (outcome : Outcome) (expected : Connection)
    (reason : Refusal) : Except String Unit :=
  match outcome with
  | .accepted _ effects =>
    .error s!"{label}: the step was accepted with {effects.size} effects, expected the refusal {repr reason}"
  | .refused actual actualReason =>
    if actualReason != reason then
      .error s!"{label}: the refusal is {repr actualReason}, expected {repr reason}"
    else if actual != expected then
      .error s!"{label}: the refused outcome's connection is {repr actual}, expected the input {repr expected}"
    else if Outcome.connection outcome != expected then
      .error s!"{label}: Outcome.connection does not return the refused connection"
    else .ok ()

/-- The step was accepted and left the connection in exactly `phase`. -/
private def expectAcceptedPhase (label : String) (outcome : Outcome) (phase : Phase) :
    Except String Unit :=
  match outcome with
  | .accepted connection _ =>
    if connection.phase != phase then
      .error s!"{label}: the resulting phase is {repr connection.phase}, expected {repr phase}"
    else .ok ()
  | .refused _ reason =>
    .error s!"{label}: the step was refused with {repr reason}, expected an accepted transition to {repr phase}"

/-- The step produced exactly `effects`. -/
private def expectEffects (label : String) (outcome : Outcome) (effects : Array Message) :
    Except String Unit :=
  match outcome with
  | .accepted _ actual =>
    if actual != effects then
      .error s!"{label}: the effects are {repr actual}, expected {repr effects}"
    else .ok ()
  | .refused _ reason =>
    .error s!"{label}: the step was refused with {repr reason}, expected the effects {repr effects}"

/-- The connection records the operation under `id` in exactly `state`. -/
private def expectOperationState (label : String) (connection : Connection) (id : String)
    (state : OperationState) : Except String Unit :=
  match Connection.operation? connection id with
  | none => .error s!"{label}: the connection records no operation {id}"
  | some operation =>
    if operation.state != state then
      .error s!"{label}: operation {id} is {repr operation.state}, expected {repr state}"
    else .ok ()

/-- `Connection.operation?` asked for `requestedId` resolves to an operation recorded under
exactly that id and still running. -/
private def expectRunningOperationUnder (label : String) (connection : Connection)
    (requestedId : String) : Except String Unit :=
  match Connection.operation? connection requestedId with
  | none => .error s!"{label}: the connection records no operation {requestedId}"
  | some operation =>
    if operation.id != requestedId then
      .error s!"{label}: the lookup for {requestedId} returned operation {operation.id}"
    else if operation.state != .running then
      .error s!"{label}: operation {requestedId} is {repr operation.state}, expected running"
    else .ok ()

/-- The connection records no operation under `id`. -/
private def expectNoOperation (label : String) (connection : Connection) (id : String) :
    Except String Unit :=
  match Connection.operation? connection id with
  | none => .ok ()
  | some operation =>
    .error s!"{label}: the connection unexpectedly records operation {id} as {repr operation.state}"

/-- A client connection that has sent `connection_init` and awaits the ack. -/
private def clientAcknowledging (label : String) : Except String Connection :=
  match Connection.send (Connection.start .client) (.connectionInit none) with
  | .accepted connection #[] => .ok connection
  | .accepted _ effects => .error s!"{label} setup: sending the init produced {effects.size} effects"
  | .refused _ reason => .error s!"{label} setup: sending the init was refused with {repr reason}"

/-- A client connection that has completed the handshake. -/
private def clientReady (label : String) : Except String Connection :=
  match clientAcknowledging label with
  | .error message => .error message
  | .ok acking =>
    match Connection.receive acking (.connectionAck (some acceptancePayload)) with
    | .accepted connection #[] => .ok connection
    | .accepted _ effects => .error s!"{label} setup: receiving the ack produced {effects.size} effects"
    | .refused _ reason => .error s!"{label} setup: receiving the ack was refused with {repr reason}"

/-- A server connection that has completed the handshake. -/
private def serverReady (label : String) : Except String Connection :=
  match Connection.receive (Connection.start .server) (.connectionInit none) with
  | .accepted acking #[] =>
    match Connection.send acking (.connectionAck (some acceptancePayload)) with
    | .accepted connection #[] => .ok connection
    | .accepted _ effects => .error s!"{label} setup: sending the ack produced {effects.size} effects"
    | .refused _ reason => .error s!"{label} setup: sending the ack was refused with {repr reason}"
  | .accepted _ effects => .error s!"{label} setup: receiving the init produced {effects.size} effects"
  | .refused _ reason => .error s!"{label} setup: receiving the init was refused with {repr reason}"

/-- A client connection that has subscribed to each id in `ids`. -/
private def clientWithOperations (label : String) (ids : List String) :
    Except String Connection :=
  match clientReady label with
  | .error message => .error message
  | .ok ready =>
    ids.foldlM
      (fun connection id =>
        match Connection.send connection (.subscribe id transitionSubscribe) with
        | .accepted next #[] => .ok next
        | .accepted _ effects =>
          .error s!"{label} setup: subscribing {id} produced {effects.size} effects"
        | .refused _ reason =>
          .error s!"{label} setup: subscribing {id} was refused with {repr reason}")
      ready

/-- A server connection that has accepted a subscription for each id in `ids`. -/
private def serverWithOperations (label : String) (ids : List String) :
    Except String Connection :=
  match serverReady label with
  | .error message => .error message
  | .ok ready =>
    ids.foldlM
      (fun connection id =>
        match Connection.receive connection (.subscribe id transitionSubscribe) with
        | .accepted next #[] => .ok next
        | .accepted _ effects =>
          .error s!"{label} setup: receiving the subscribe for {id} produced {effects.size} effects"
        | .refused _ reason =>
          .error s!"{label} setup: receiving the subscribe for {id} was refused with {repr reason}")
      ready

/-- Apply a message this side sends and require an accepted transition with no effects. -/
private def sendAccepted (label : String) (connection : Connection) (message : Message) :
    Except String Connection :=
  match Connection.send connection message with
  | .accepted next #[] => .ok next
  | .accepted _ effects => .error s!"{label} setup: the step produced {effects.size} effects"
  | .refused _ reason => .error s!"{label} setup: the step was refused with {repr reason}"

/-! ### Handshake -/

/-- Case: the client's init moves the connection from starting to acknowledging and a received
ack moves it to ready, each with no effects and no operation records. -/
private def checkHandshakeClient : Except String Unit := do
  let start := Connection.start .client
  let acking : Connection := { start with phase := .acknowledging }
  let initOutcome := Connection.send start (.connectionInit none)
  let _ ← expectAcceptedPhase "HandshakeClient (init)" initOutcome .acknowledging
  let _ ← expectAccepted "HandshakeClient (init)" initOutcome acking #[]
  let ackOutcome := Connection.receive acking (.connectionAck (some acceptancePayload))
  let ready : Connection := { acking with phase := .ready }
  let _ ← expectAcceptedPhase "HandshakeClient (ack)" ackOutcome .ready
  let _ ← expectAccepted "HandshakeClient (ack)" ackOutcome ready #[]

/-- Case: a received init moves the server from starting to acknowledging and its sent ack moves
it to ready, each with no effects and no operation records. -/
private def checkHandshakeServer : Except String Unit := do
  let start := Connection.start .server
  let acking : Connection := { start with phase := .acknowledging }
  let initOutcome := Connection.receive start (.connectionInit none)
  let _ ← expectAcceptedPhase "HandshakeServer (init)" initOutcome .acknowledging
  let _ ← expectAccepted "HandshakeServer (init)" initOutcome acking #[]
  let ackOutcome := Connection.send acking (.connectionAck (some acceptancePayload))
  let ready : Connection := { acking with phase := .ready }
  let _ ← expectAcceptedPhase "HandshakeServer (ack)" ackOutcome .ready
  let _ ← expectAccepted "HandshakeServer (ack)" ackOutcome ready #[]

/-! ### Operation transitions -/

/-- Case: a subscribe registers the exact id as a running operation, on either side, without an
effect or a neighboring record. -/
private def checkSubscribeRunning : Except String Unit := do
  let client ← clientReady "SubscribeRunning (client)"
  let clientOutcome := Connection.send client (.subscribe "op-1" transitionSubscribe)
  let _ ← expectAcceptedPhase "SubscribeRunning (client send)" clientOutcome .ready
  let _ ← expectOperationState "SubscribeRunning (client send)"
    (Outcome.connection clientOutcome) "op-1" .running
  let _ ← expectAccepted "SubscribeRunning (client send)" clientOutcome
    { client with operations := #[{ id := "op-1", state := .running }] } #[]
  let _ ← expectNoOperation "SubscribeRunning (client send)"
    (Outcome.connection clientOutcome) "op-2"

  let server ← serverReady "SubscribeRunning (server)"
  let serverOutcome := Connection.receive server (.subscribe "op-2" transitionSubscribe)
  let _ ← expectAcceptedPhase "SubscribeRunning (server receive)" serverOutcome .ready
  let _ ← expectOperationState "SubscribeRunning (server receive)"
    (Outcome.connection serverOutcome) "op-2" .running
  let _ ← expectAccepted "SubscribeRunning (server receive)" serverOutcome
    { server with operations := #[{ id := "op-2", state := .running }] } #[]

/-- Case: a next accepted for a running operation leaves the operation running and the
connection as it was, on either side. -/
private def checkNextRunning : Except String Unit := do
  let client ← clientWithOperations "NextRunning (client)" ["op-1"]
  let clientOutcome := Connection.receive client (.next "op-1" transitionNextPayload)
  let _ ← expectAcceptedPhase "NextRunning (client receive)" clientOutcome .ready
  let _ ← expectOperationState "NextRunning (client receive)"
    (Outcome.connection clientOutcome) "op-1" .running
  let _ ← expectAccepted "NextRunning (client receive)" clientOutcome client #[]

  let server ← serverWithOperations "NextRunning (server)" ["op-1"]
  let serverOutcome := Connection.send server (.next "op-1" transitionNextPayload)
  let _ ← expectAcceptedPhase "NextRunning (server send)" serverOutcome .ready
  let _ ← expectOperationState "NextRunning (server send)"
    (Outcome.connection serverOutcome) "op-1" .running
  let _ ← expectAccepted "NextRunning (server send)" serverOutcome server #[]

/-- Case: a complete finishes only the named operation; the connection stays ready and the other
operation stays running. -/
private def checkCompleteIsolated : Except String Unit := do
  let client ← clientWithOperations "CompleteIsolated (client)" ["op-1", "op-2"]
  let clientOutcome := Connection.send client (.complete "op-1")
  let _ ← expectAcceptedPhase "CompleteIsolated (client send)" clientOutcome .ready
  let _ ← expectOperationState "CompleteIsolated (client send)"
    (Outcome.connection clientOutcome) "op-1" .finished
  let _ ← expectOperationState "CompleteIsolated (client send)"
    (Outcome.connection clientOutcome) "op-2" .running
  let _ ← expectAccepted "CompleteIsolated (client send)" clientOutcome
    { client with
      operations :=
        #[{ id := "op-1", state := .finished }, { id := "op-2", state := .running }] } #[]

  let server ← serverWithOperations "CompleteIsolated (server)" ["op-1", "op-2"]
  let serverOutcome := Connection.receive server (.complete "op-2")
  let _ ← expectAcceptedPhase "CompleteIsolated (server receive)" serverOutcome .ready
  let _ ← expectOperationState "CompleteIsolated (server receive)"
    (Outcome.connection serverOutcome) "op-2" .finished
  let _ ← expectOperationState "CompleteIsolated (server receive)"
    (Outcome.connection serverOutcome) "op-1" .running

/-- Case: an error finishes only the named operation; the connection stays ready and the other
operation stays running. -/
private def checkErrorIsolated : Except String Unit := do
  let client ← clientWithOperations "ErrorIsolated (client)" ["op-1", "op-2"]
  let clientOutcome := Connection.receive client (.error "op-1" transitionErrorPayload)
  let _ ← expectAcceptedPhase "ErrorIsolated (client receive)" clientOutcome .ready
  let _ ← expectOperationState "ErrorIsolated (client receive)"
    (Outcome.connection clientOutcome) "op-1" .finished
  let _ ← expectOperationState "ErrorIsolated (client receive)"
    (Outcome.connection clientOutcome) "op-2" .running
  let _ ← expectAccepted "ErrorIsolated (client receive)" clientOutcome
    { client with
      operations :=
        #[{ id := "op-1", state := .finished }, { id := "op-2", state := .running }] } #[]

  let server ← serverWithOperations "ErrorIsolated (server)" ["op-1", "op-2"]
  let serverOutcome := Connection.send server (.error "op-2" transitionErrorPayload)
  let _ ← expectAcceptedPhase "ErrorIsolated (server send)" serverOutcome .ready
  let _ ← expectOperationState "ErrorIsolated (server send)"
    (Outcome.connection serverOutcome) "op-2" .finished
  let _ ← expectOperationState "ErrorIsolated (server send)"
    (Outcome.connection serverOutcome) "op-1" .running

/-! ### Liveness transitions -/

/-- Case: a received ping produces exactly one pong carrying the same optional payload, and the
connection is otherwise unchanged; an absent payload stays absent. -/
private def checkPingPong : Except String Unit := do
  let probe : Option Json := some (Json.str "probe-client")
  let client ← clientReady "PingPong (client)"
  let clientOutcome := Connection.receive client (.ping probe)
  let _ ← expectAcceptedPhase "PingPong (client receive)" clientOutcome .ready
  let _ ← expectEffects "PingPong (client receive)" clientOutcome #[Message.pong probe]
  let _ ← expectAccepted "PingPong (client receive)" clientOutcome client
    #[Message.pong probe]

  let server ← serverReady "PingPong (server)"
  let serverOutcome := Connection.receive server (.ping none)
  let _ ← expectEffects "PingPong (server receive)" serverOutcome #[Message.pong none]
  let _ ← expectAccepted "PingPong (server receive)" serverOutcome server
    #[Message.pong none]

  let nullOutcome := Connection.receive client (.ping (some Json.null))
  let _ ← expectEffects "PingPong (explicit null)" nullOutcome
    #[Message.pong (some Json.null)]

/-- Case: a pong is accepted with no effect, on either side, whether or not it was solicited. -/
private def checkPongNoEffect : Except String Unit := do
  let client ← clientReady "PongNoEffect (client)"
  let receiveOutcome := Connection.receive client (.pong (some (Json.str "late")))
  let _ ← expectAcceptedPhase "PongNoEffect (client receive)" receiveOutcome .ready
  let _ ← expectAccepted "PongNoEffect (client receive)" receiveOutcome client #[]

  let sendOutcome := Connection.send client (.pong none)
  let _ ← expectAccepted "PongNoEffect (client send)" sendOutcome client #[]

  let server ← serverReady "PongNoEffect (server)"
  let serverOutcome := Connection.send server (.pong none)
  let _ ← expectAccepted "PongNoEffect (server send)" serverOutcome server #[]

/-! ### Connection close -/

/-- Case: closing is idempotent, moves the connection to closed, and preserves every operation
record and its state. -/
private def checkCloseIdempotent : Except String Unit := do
  let client ← clientWithOperations "CloseIdempotent (client)" ["op-1", "op-2"]
  let client ← sendAccepted "CloseIdempotent (client)" client (.complete "op-2")
  let closed := Connection.close client
  let _ ← requireCondition "CloseIdempotent (client)" (closed.phase == .closed)
    s!"closing left the phase {repr closed.phase}, expected closed"
  let _ ← requireCondition "CloseIdempotent (client)" (closed.role == .client)
    s!"closing changed the role to {repr closed.role}, expected client"
  let _ ← requireCondition "CloseIdempotent (client)" (closed.operations == client.operations)
    s!"closing changed the operation records to {repr closed.operations}, expected {repr client.operations}"
  let _ ← expectOperationState "CloseIdempotent (client)" closed "op-1" .running
  let _ ← expectOperationState "CloseIdempotent (client)" closed "op-2" .finished
  let closedAgain := Connection.close closed
  let _ ← requireCondition "CloseIdempotent (client)" (closedAgain == closed)
    s!"closing twice changed the connection to {repr closedAgain}, expected {repr closed}"

  let server ← serverWithOperations "CloseIdempotent (server)" ["op-3"]
  let closedServer := Connection.close server
  let _ ← requireCondition "CloseIdempotent (server)" (closedServer.phase == .closed)
    s!"closing left the phase {repr closedServer.phase}, expected closed"
  let _ ← expectOperationState "CloseIdempotent (server)" closedServer "op-3" .running

/-! ### Refusals -/

/-- Case: every message on a closed connection is refused as closed, returning the closed
connection, whatever the message kind or the phase it would have been valid in. -/
private def checkRefusalClosed : Except String Unit := do
  let client ← clientWithOperations "RefusalClosed (client)" ["op-1"]
  let closed := Connection.close client
  let _ ← expectRefused "RefusalClosed (client send)"
    (Connection.send closed (.ping none)) closed .connectionClosed
  let _ ← expectRefused "RefusalClosed (client receive ack)"
    (Connection.receive closed (.connectionAck none)) closed .connectionClosed
  let _ ← expectRefused "RefusalClosed (client receive next)"
    (Connection.receive closed (.next "op-1" transitionNextPayload)) closed .connectionClosed
  let _ ← expectRefused "RefusalClosed (client send subscribe)"
    (Connection.send closed (.subscribe "op-9" transitionSubscribe)) closed .connectionClosed

  let server ← serverWithOperations "RefusalClosed (server)" ["op-2"]
  let closedServer := Connection.close server
  let _ ← expectRefused "RefusalClosed (server receive ping)"
    (Connection.receive closedServer (.ping none)) closedServer .connectionClosed

/-- Case: a second init is refused as a duplicate while the handshake is pending and after it
completed, on either side, returning the connection unchanged. -/
private def checkRefusalDuplicateInit : Except String Unit := do
  let acking ← clientAcknowledging "RefusalDuplicateInit (client acknowledging)"
  let _ ← expectRefused "RefusalDuplicateInit (client acknowledging)"
    (Connection.send acking (.connectionInit none)) acking .duplicateConnectionInit

  let ready ← clientReady "RefusalDuplicateInit (client ready)"
  let _ ← expectRefused "RefusalDuplicateInit (client ready)"
    (Connection.send ready (.connectionInit none)) ready .duplicateConnectionInit

  let server ← serverReady "RefusalDuplicateInit (server ready)"
  let _ ← expectRefused "RefusalDuplicateInit (server ready)"
    (Connection.receive server (.connectionInit none)) server .duplicateConnectionInit

/-- Case: an ack is refused as misplaced when no ack is pending, returning the connection
unchanged. -/
private def checkRefusalMisplacedAck : Except String Unit := do
  let starting := Connection.start .client
  let _ ← expectRefused "RefusalMisplacedAck (client starting)"
    (Connection.receive starting (.connectionAck none)) starting .misplacedConnectionAck

  let ready ← clientReady "RefusalMisplacedAck (client ready)"
  let _ ← expectRefused "RefusalMisplacedAck (client ready)"
    (Connection.receive ready (.connectionAck none)) ready .misplacedConnectionAck

  let server ← serverReady "RefusalMisplacedAck (server ready)"
  let _ ← expectRefused "RefusalMisplacedAck (server ready)"
    (Connection.send server (.connectionAck none)) server .misplacedConnectionAck

/-- Case: an operation message before the handshake completed is refused as not ready,
returning the connection unchanged. -/
private def checkRefusalNotReady : Except String Unit := do
  let starting := Connection.start .client
  let _ ← expectRefused "RefusalNotReady (client subscribe)"
    (Connection.send starting (.subscribe "op-1" transitionSubscribe)) starting .connectionNotReady
  let _ ← expectRefused "RefusalNotReady (client complete)"
    (Connection.send starting (.complete "op-1")) starting .connectionNotReady

  let acking ← clientAcknowledging "RefusalNotReady (client acknowledging)"
  let _ ← expectRefused "RefusalNotReady (client next)"
    (Connection.receive acking (.next "op-1" transitionNextPayload)) acking .connectionNotReady

  let serverStarting := Connection.start .server
  let _ ← expectRefused "RefusalNotReady (server subscribe)"
    (Connection.receive serverStarting (.subscribe "op-1" transitionSubscribe))
    serverStarting .connectionNotReady

/-- Case: a subscribe reusing the id of a running operation is refused as a duplicate,
returning the connection unchanged. -/
private def checkRefusalDuplicateId : Except String Unit := do
  let client ← clientWithOperations "RefusalDuplicateId (client running)" ["op-1"]
  let _ ← expectRefused "RefusalDuplicateId (client running)"
    (Connection.send client (.subscribe "op-1" transitionSubscribe)) client
    (.duplicateOperationId "op-1")

  let server ← serverWithOperations "RefusalDuplicateId (server)" ["op-2"]
  let _ ← expectRefused "RefusalDuplicateId (server)"
    (Connection.receive server (.subscribe "op-2" transitionSubscribe)) server
    (.duplicateOperationId "op-2")

/-- Case: a client send that completes an operation frees its id, so a new subscribe under that
id is accepted, and the connection resolves the id to the new running operation with no second
running record. -/
private def checkOperationIdReuseAfterCompletionClientSend : Except String Unit := do
  let client ← clientWithOperations "OperationIdReuseAfterCompletionClientSend" ["op-1"]
  let clientFinished ← sendAccepted "OperationIdReuseAfterCompletionClientSend"
    client (.complete "op-1")
  let _ ← expectOperationState "OperationIdReuseAfterCompletionClientSend (completed operation)"
    clientFinished "op-1" .finished
  let clientReuse := Connection.send clientFinished (.subscribe "op-1" transitionSubscribe)
  let _ ← expectAcceptedPhase "OperationIdReuseAfterCompletionClientSend" clientReuse .ready
  let _ ← expectEffects "OperationIdReuseAfterCompletionClientSend" clientReuse #[]
  let _ ← expectRunningOperationUnder "OperationIdReuseAfterCompletionClientSend"
    (Outcome.connection clientReuse) "op-1"
  let _ ← requireCondition "OperationIdReuseAfterCompletionClientSend"
    (((Outcome.connection clientReuse).operations.filter fun operation =>
      operation.id == "op-1" && operation.state == .running).size == 1)
    "the connection does not record exactly one running operation under the reused id"

/-- Case: a server receive that completes an operation frees its id, so a new subscribe under
that id is accepted, and the connection resolves the id to the new running operation with no
second running record. -/
private def checkOperationIdReuseAfterCompletionServerReceive : Except String Unit := do
  let server ← serverWithOperations "OperationIdReuseAfterCompletionServerReceive" ["op-2"]
  let serverFinished ← sendAccepted "OperationIdReuseAfterCompletionServerReceive"
    server (.complete "op-2")
  let _ ← expectOperationState "OperationIdReuseAfterCompletionServerReceive (completed operation)"
    serverFinished "op-2" .finished
  let serverReuse := Connection.receive serverFinished (.subscribe "op-2" transitionSubscribe)
  let _ ← expectAcceptedPhase "OperationIdReuseAfterCompletionServerReceive" serverReuse .ready
  let _ ← expectEffects "OperationIdReuseAfterCompletionServerReceive" serverReuse #[]
  let _ ← expectRunningOperationUnder "OperationIdReuseAfterCompletionServerReceive"
    (Outcome.connection serverReuse) "op-2"
  let _ ← requireCondition "OperationIdReuseAfterCompletionServerReceive"
    (((Outcome.connection serverReuse).operations.filter fun operation =>
      operation.id == "op-2" && operation.state == .running).size == 1)
    "the connection does not record exactly one running operation under the reused id"

/-- Case: an operation message naming an id the connection never saw is refused as unknown,
returning the connection unchanged. -/
private def checkRefusalUnknownId : Except String Unit := do
  let client ← clientReady "RefusalUnknownId (client)"
  let _ ← expectRefused "RefusalUnknownId (client next)"
    (Connection.receive client (.next "op-9" transitionNextPayload)) client
    (.unknownOperationId "op-9")
  let _ ← expectRefused "RefusalUnknownId (client complete)"
    (Connection.send client (.complete "op-9")) client (.unknownOperationId "op-9")

  let server ← serverReady "RefusalUnknownId (server)"
  let _ ← expectRefused "RefusalUnknownId (server next)"
    (Connection.send server (.next "op-9" transitionNextPayload)) server
    (.unknownOperationId "op-9")
  let _ ← expectRefused "RefusalUnknownId (server complete)"
    (Connection.receive server (.complete "op-9")) server (.unknownOperationId "op-9")

/-- Case: a message for an operation that already finished is refused as finished, not unknown,
returning the connection unchanged. -/
private def checkRefusalFinished : Except String Unit := do
  let client ← clientWithOperations "RefusalFinished (client)" ["op-1", "op-2"]
  let clientFinished ← sendAccepted "RefusalFinished (client)" client (.complete "op-1")
  let _ ← expectRefused "RefusalFinished (client next)"
    (Connection.receive clientFinished (.next "op-1" transitionNextPayload)) clientFinished
    (.operationFinished "op-1")
  let _ ← expectRefused "RefusalFinished (client error)"
    (Connection.receive clientFinished (.error "op-1" transitionErrorPayload)) clientFinished
    (.operationFinished "op-1")
  let _ ← expectOperationState "RefusalFinished (client)" clientFinished "op-2" .running

  let server ← serverWithOperations "RefusalFinished (server)" ["op-1"]
  let serverFinished ← sendAccepted "RefusalFinished (server)" server (.complete "op-1")
  let _ ← expectRefused "RefusalFinished (server next)"
    (Connection.send serverFinished (.next "op-1" transitionNextPayload)) serverFinished
    (.operationFinished "op-1")

/-- Case: a message whose kind belongs to the other side is refused as unexpected, naming the
message type, returning the connection unchanged. -/
private def checkRefusalUnexpectedMessage : Except String Unit := do
  let client ← clientReady "RefusalUnexpectedMessage (client)"
  let _ ← expectRefused "RefusalUnexpectedMessage (client send ack)"
    (Connection.send client (.connectionAck none)) client (.unexpectedMessage "connection_ack")
  let _ ← expectRefused "RefusalUnexpectedMessage (client send next)"
    (Connection.send client (.next "op-1" transitionNextPayload)) client
    (.unexpectedMessage "next")
  let _ ← expectRefused "RefusalUnexpectedMessage (client send error)"
    (Connection.send client (.error "op-1" transitionErrorPayload)) client
    (.unexpectedMessage "error")

  let starting := Connection.start .client
  let _ ← expectRefused "RefusalUnexpectedMessage (client receive init)"
    (Connection.receive starting (.connectionInit none)) starting
    (.unexpectedMessage "connection_init")
  let _ ← expectRefused "RefusalUnexpectedMessage (client receive subscribe)"
    (Connection.receive starting (.subscribe "op-1" transitionSubscribe)) starting
    (.unexpectedMessage "subscribe")

  let server ← serverReady "RefusalUnexpectedMessage (server)"
  let _ ← expectRefused "RefusalUnexpectedMessage (server send init)"
    (Connection.send server (.connectionInit none)) server (.unexpectedMessage "connection_init")
  let _ ← expectRefused "RefusalUnexpectedMessage (server send subscribe)"
    (Connection.send server (.subscribe "op-1" transitionSubscribe)) server
    (.unexpectedMessage "subscribe")
  let _ ← expectRefused "RefusalUnexpectedMessage (server receive ack)"
    (Connection.receive server (.connectionAck none)) server (.unexpectedMessage "connection_ack")
  let _ ← expectRefused "RefusalUnexpectedMessage (server receive next)"
    (Connection.receive server (.next "op-1" transitionNextPayload)) server
    (.unexpectedMessage "next")
  let _ ← expectRefused "RefusalUnexpectedMessage (server receive error)"
    (Connection.receive server (.error "op-1" transitionErrorPayload)) server
    (.unexpectedMessage "error")

/-! ## Subscription handle -/

/-- The constructor name of a subscription outcome, for a diagnostic. -/
private def subscriptionOutcomeName : SubscriptionOutcome → String
  | .delivered _ _ => "delivered"
  | .completed _ => "completed"
  | .failed _ _ => "failed"
  | .refused _ _ => "refused"

/-- The outcome delivered exactly `payload` from a handle equal to `expected`, and its public
projections agree. -/
private def expectDelivered (label : String) (outcome : SubscriptionOutcome)
    (expected : SubscriptionHandle) (payload : Json) : Except String Unit :=
  match outcome with
  | .delivered handle actualPayload =>
    if handle != expected then
      .error s!"{label}: the delivered handle is {repr handle}, expected {repr expected}"
    else if actualPayload != payload then
      .error s!"{label}: the delivered payload is {actualPayload.compress}, expected {payload.compress}"
    else if SubscriptionOutcome.handle outcome != expected then
      .error s!"{label}: SubscriptionOutcome.handle does not return the delivered handle"
    else
      match SubscriptionOutcome.refusal? outcome with
      | none => .ok ()
      | some reason =>
        .error s!"{label}: a delivered outcome reports the refusal {repr reason}, expected none"
  | _ =>
    .error s!"{label}: the outcome is {subscriptionOutcomeName outcome}, expected delivered"

/-- The outcome completed the subscription at exactly `expected`, and its public projections
agree. -/
private def expectSubscriptionCompleted (label : String) (outcome : SubscriptionOutcome)
    (expected : SubscriptionHandle) : Except String Unit :=
  match outcome with
  | .completed handle =>
    if handle != expected then
      .error s!"{label}: the completed handle is {repr handle}, expected {repr expected}"
    else if SubscriptionOutcome.handle outcome != expected then
      .error s!"{label}: SubscriptionOutcome.handle does not return the completed handle"
    else
      match SubscriptionOutcome.refusal? outcome with
      | none => .ok ()
      | some reason =>
        .error s!"{label}: a completed outcome reports the refusal {repr reason}, expected none"
  | _ =>
    .error s!"{label}: the outcome is {subscriptionOutcomeName outcome}, expected completed"

/-- The outcome failed the subscription at exactly `expected`, reporting exactly `errors`, and
its public projections agree. -/
private def expectSubscriptionFailed (label : String) (outcome : SubscriptionOutcome)
    (expected : SubscriptionHandle) (errors : Array Json) : Except String Unit :=
  match outcome with
  | .failed handle actualErrors =>
    if handle != expected then
      .error s!"{label}: the failed handle is {repr handle}, expected {repr expected}"
    else if actualErrors != errors then
      .error s!"{label}: the reported errors are {repr (actualErrors.toList.map Json.compress)}, \
        expected {repr (errors.toList.map Json.compress)}"
    else if SubscriptionOutcome.handle outcome != expected then
      .error s!"{label}: SubscriptionOutcome.handle does not return the failed handle"
    else
      match SubscriptionOutcome.refusal? outcome with
      | none => .ok ()
      | some reason =>
        .error s!"{label}: a failed outcome reports the refusal {repr reason}, expected none"
  | _ =>
    .error s!"{label}: the outcome is {subscriptionOutcomeName outcome}, expected failed"

/-- The outcome refused the message with exactly `reason`, returned exactly `expected`, and its
public projections agree. -/
private def expectSubscriptionRefused (label : String) (outcome : SubscriptionOutcome)
    (expected : SubscriptionHandle) (reason : SubscriptionRefusal) : Except String Unit :=
  match outcome with
  | .refused handle actualReason =>
    if actualReason != reason then
      .error s!"{label}: the refusal is {repr actualReason}, expected {repr reason}"
    else if handle != expected then
      .error s!"{label}: the refused outcome's handle is {repr handle}, expected the input {repr expected}"
    else if SubscriptionOutcome.handle outcome != expected then
      .error s!"{label}: SubscriptionOutcome.handle does not return the refused handle"
    else
      match SubscriptionOutcome.refusal? outcome with
      | some projection =>
        if projection != reason then
          .error s!"{label}: SubscriptionOutcome.refusal? is {repr projection}, expected {repr reason}"
        else .ok ()
      | none =>
        .error s!"{label}: a refused outcome reports no refusal, expected {repr reason}"
  | _ =>
    .error s!"{label}: the outcome is {subscriptionOutcomeName outcome}, expected the refusal {repr reason}"

/-! ### Subscription delivery -/

/-- Case: a matching `next` delivers exactly the payload it carried, and the handle keeps its id
and stays active. -/
private def checkSubscriptionNextBound : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let payload : Json :=
    Json.mkObj
      [ ("data",
          Json.mkObj
            [ ("heroUpdated",
                Json.mkObj
                  [ ("id", Json.str "hero-1")
                  , ("name", Json.str "R2-D2") ]) ]) ]
  expectDelivered "SubscriptionNextBound"
    (SubscriptionHandle.next handle (.next "op-1" payload)) handle payload

/-- Case: a `next` for another operation is refused as that operation, leaving the handle as it
was. -/
private def checkSubscriptionWrongIdNext : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let payload : Json := Json.mkObj [("data", Json.mkObj [("ping", Json.str "pong")])]
  expectSubscriptionRefused "SubscriptionWrongIdNext"
    (SubscriptionHandle.next handle (.next "op-other" payload)) handle
    (.otherOperation "op-other")

/-- Case: a `complete` for another operation is refused as that operation, leaving the handle as
it was. -/
private def checkSubscriptionWrongIdComplete : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  expectSubscriptionRefused "SubscriptionWrongIdComplete"
    (SubscriptionHandle.next handle (.complete "op-other")) handle
    (.otherOperation "op-other")

/-- Case: an `error` for another operation is refused as that operation, leaving the handle as it
was. -/
private def checkSubscriptionWrongIdError : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let errors : Array Json := #[Json.mkObj [("message", Json.str "unrelated failure")]]
  expectSubscriptionRefused "SubscriptionWrongIdError"
    (SubscriptionHandle.next handle (.error "op-other" errors)) handle
    (.otherOperation "op-other")

/-! ### Subscription completion -/

/-- Case: a matching `complete` completes the subscription under its own id. -/
private def checkSubscriptionComplete : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let expected : SubscriptionHandle :=
    { SubscriptionHandle.start "op-1" with state := .completed }
  expectSubscriptionCompleted "SubscriptionComplete"
    (SubscriptionHandle.next handle (.complete "op-1")) expected

/-- Case: a matching `error` fails the subscription, completes it, and reports exactly the errors
it carried. -/
private def checkSubscriptionError : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let errors : Array Json :=
    #[ Json.mkObj
         [ ("message", Json.str "hero not found")
         , ("path", Json.arr #[Json.str "hero"]) ]
     , Json.mkObj [("message", Json.str "subscription timed out")] ]
  let expected : SubscriptionHandle :=
    { SubscriptionHandle.start "op-1" with state := .completed }
  expectSubscriptionFailed "SubscriptionError"
    (SubscriptionHandle.next handle (.error "op-1" errors)) expected errors

/-! ### Unexpected subscription messages -/

/-- Case: a connection init does not apply to an active subscription. -/
private def checkSubscriptionUnexpectedInit : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  expectSubscriptionRefused "SubscriptionUnexpectedInit"
    (SubscriptionHandle.next handle (.connectionInit none)) handle
    (.unexpectedMessage "connection_init")

/-- Case: a connection ack does not apply to an active subscription. -/
private def checkSubscriptionUnexpectedAck : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let payload : Option Json := some (Json.mkObj [("version", Json.str "1")])
  expectSubscriptionRefused "SubscriptionUnexpectedAck"
    (SubscriptionHandle.next handle (.connectionAck payload)) handle
    (.unexpectedMessage "connection_ack")

/-- Case: a subscribe does not apply to an already active subscription. -/
private def checkSubscriptionUnexpectedSubscribe : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  expectSubscriptionRefused "SubscriptionUnexpectedSubscribe"
    (SubscriptionHandle.next handle
      (.subscribe "op-1" { query := "subscription { ping }" })) handle
    (.unexpectedMessage "subscribe")

/-- Case: a ping does not apply to a subscription. -/
private def checkSubscriptionUnexpectedPing : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  expectSubscriptionRefused "SubscriptionUnexpectedPing"
    (SubscriptionHandle.next handle (.ping (some (Json.str "probe")))) handle
    (.unexpectedMessage "ping")

/-- Case: a pong does not apply to a subscription. -/
private def checkSubscriptionUnexpectedPong : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  expectSubscriptionRefused "SubscriptionUnexpectedPong"
    (SubscriptionHandle.next handle (.pong none)) handle
    (.unexpectedMessage "pong")

/-! ### Subscription terminal states -/

/-- Case: after a matching `complete`, another matching `next` is refused as already completed
and preserves the completed handle. -/
private def checkSubscriptionNextAfterComplete : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let completed :=
    SubscriptionOutcome.handle (SubscriptionHandle.next handle (.complete "op-1"))
  let payload : Json := Json.mkObj [("data", Json.mkObj [("ping", Json.str "again")])]
  expectSubscriptionRefused "SubscriptionNextAfterComplete"
    (SubscriptionHandle.next completed (.next "op-1" payload)) completed .alreadyCompleted

/-- Case: after a matching `error`, another matching `next` is refused as already completed and
preserves the completed handle. -/
private def checkSubscriptionNextAfterError : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let errors : Array Json := #[Json.mkObj [("message", Json.str "first failure")]]
  let completed :=
    SubscriptionOutcome.handle (SubscriptionHandle.next handle (.error "op-1" errors))
  let payload : Json := Json.mkObj [("data", Json.mkObj [("ping", Json.str "again")])]
  expectSubscriptionRefused "SubscriptionNextAfterError"
    (SubscriptionHandle.next completed (.next "op-1" payload)) completed .alreadyCompleted

/-- Case: after a local close, a `next` is refused as already closed and preserves the closed
handle. -/
private def checkSubscriptionNextAfterClose : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let closed := SubscriptionHandle.close handle
  let payload : Json := Json.mkObj [("data", Json.mkObj [("ping", Json.str "late")])]
  expectSubscriptionRefused "SubscriptionNextAfterClose"
    (SubscriptionHandle.next closed (.next "op-1" payload)) closed .alreadyClosed

/-- Case: closing an active subscription closes it under its own id, and closing it again leaves
that same closed handle. -/
private def checkSubscriptionCloseIdempotent : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let closed := SubscriptionHandle.close handle
  let expected : SubscriptionHandle :=
    { SubscriptionHandle.start "op-1" with state := .closed }
  let _ ← requireCondition "SubscriptionCloseIdempotent"
    (closed == expected)
    s!"closing the active handle produced {repr closed}, expected {repr expected}"
  let closedAgain := SubscriptionHandle.close closed
  let _ ← requireCondition "SubscriptionCloseIdempotent (again)"
    (closedAgain == expected)
    s!"closing the closed handle produced {repr closedAgain}, expected {repr expected}"
  requireCondition "SubscriptionCloseIdempotent (id)"
    (closedAgain.id == "op-1")
    s!"closing twice changed the id to {closedAgain.id}, expected op-1"

/-- Case: after a matching `complete`, a local close returns the completed handle, so closing
does not erase the protocol ending. -/
private def checkSubscriptionCloseAfterComplete : Except String Unit := do
  let handle := SubscriptionHandle.start "op-1"
  let completed :=
    SubscriptionOutcome.handle (SubscriptionHandle.next handle (.complete "op-1"))
  let _ ← requireCondition "SubscriptionCloseAfterComplete (setup)"
    (completed.state == .completed)
    s!"the completed subscription's state is {repr completed.state}, expected completed"
  let closed := SubscriptionHandle.close completed
  let _ ← requireCondition "SubscriptionCloseAfterComplete"
    (closed == completed)
    s!"closing the completed handle produced {repr closed}, expected {repr completed}"
  requireCondition "SubscriptionCloseAfterComplete (state)"
    (closed.state == .completed)
    s!"closing the completed handle left the state {repr closed.state}, expected completed"

/-! ## Pull pump and queue -/

/-- The constructor name of a pull outcome, for a diagnostic. -/
private def pullOutcomeName : PullOutcome → String
  | .delivered _ _ => "delivered"
  | .idle _ => "idle"
  | .overflow _ => "overflow"
  | .cancelled _ => "cancelled"
  | .completed _ => "completed"
  | .failed _ _ => "failed"
  | .connectionFailed _ => "connectionFailed"
  | .unregistered _ _ => "unregistered"

/-- The constructor name of a deliver outcome, for a diagnostic. -/
private def deliverOutcomeName : DeliverOutcome → String
  | .enqueued _ _ => "enqueued"
  | .completed _ _ => "completed"
  | .failed _ _ _ => "failed"
  | .overflow _ _ => "overflow"
  | .refused _ _ => "refused"

/-- The delivery enqueued a result for exactly `id`, and its public pump projection agrees. -/
private def expectDeliverEnqueued (label : String) (outcome : DeliverOutcome)
    (id : String) : Except String Pump :=
  match outcome with
  | .enqueued pump actualId =>
    if actualId != id then
      .error s!"{label}: the enqueued outcome names {actualId}, expected {id}"
    else if DeliverOutcome.pump outcome != pump then
      .error s!"{label}: DeliverOutcome.pump does not return the enqueued pump"
    else .ok pump
  | _ =>
    .error s!"{label}: the outcome is {deliverOutcomeName outcome}, expected enqueued for {id}"

/-- The delivery overflowed exactly `id`, and its public pump projection agrees. -/
private def expectDeliverOverflow (label : String) (outcome : DeliverOutcome)
    (id : String) : Except String Pump :=
  match outcome with
  | .overflow pump actualId =>
    if actualId != id then
      .error s!"{label}: the overflow outcome names {actualId}, expected {id}"
    else if DeliverOutcome.pump outcome != pump then
      .error s!"{label}: DeliverOutcome.pump does not return the overflow pump"
    else .ok pump
  | _ =>
    .error s!"{label}: the outcome is {deliverOutcomeName outcome}, expected overflow for {id}"

/-- The delivery was refused with exactly `reason`, left the pump equal to `expected`, and its
public pump and refusal projections agree. -/
private def expectDeliverRefused (label : String) (outcome : DeliverOutcome)
    (expected : Pump) (reason : DeliverRefusal) : Except String Unit :=
  match outcome with
  | .refused pump actualReason =>
    if actualReason != reason then
      .error s!"{label}: the refusal is {repr actualReason}, expected {repr reason}"
    else if pump != expected then
      .error s!"{label}: the refused outcome's pump differs from the input pump"
    else if DeliverOutcome.pump outcome != expected then
      .error s!"{label}: DeliverOutcome.pump does not return the refused pump"
    else
      match DeliverOutcome.refusal? outcome with
      | some projection =>
        if projection != reason then
          .error s!"{label}: DeliverOutcome.refusal? is {repr projection}, expected {repr reason}"
        else .ok ()
      | none =>
        .error s!"{label}: a refused outcome reports no refusal, expected {repr reason}"
  | _ =>
    .error s!"{label}: the outcome is {deliverOutcomeName outcome}, expected the refusal {repr reason}"

/-- The pull delivered exactly `payload`, and its public pump projection agrees. -/
private def expectPullDelivered (label : String) (outcome : PullOutcome)
    (payload : Json) : Except String Pump :=
  match outcome with
  | .delivered pump actualPayload =>
    if actualPayload != payload then
      .error s!"{label}: the delivered payload is {actualPayload.compress}, expected {payload.compress}"
    else if PullOutcome.pump outcome != pump then
      .error s!"{label}: PullOutcome.pump does not return the delivered pump"
    else .ok pump
  | _ =>
    .error s!"{label}: the outcome is {pullOutcomeName outcome}, expected delivered"

/-- The pull produced exactly `expected`, and its public pump projection agrees. -/
private def expectPull (label : String) (outcome : PullOutcome)
    (expected : PullOutcome) : Except String Unit :=
  if outcome != expected then
    .error s!"{label}: the outcome is {pullOutcomeName outcome}, expected {pullOutcomeName expected}"
  else if PullOutcome.pump outcome != PullOutcome.pump expected then
    .error s!"{label}: PullOutcome.pump does not return the outcome's pump"
  else .ok ()

/-- Case: results delivered up to the bound and after a pull refills the queue drain exactly in
FIFO order, and the active subscription then pulls idle. -/
private def checkPullFifoDelivery : Except String Unit := do
  let payload : SubscribePayload :=
    { query := "subscription WatchTicks { ticks }", operationName := some "WatchTicks" }
  let pump := Pump.register ({} : Pump) "op-1" payload 3
  let result (name : String) : Json :=
    Json.mkObj [("data", Json.mkObj [("tick", Json.str name)])]
  let first := result "one"
  let second := result "two"
  let third := result "three"
  let fourth := result "four"
  let pump ← expectDeliverEnqueued "PullFifoDelivery (deliver first)"
    (Pump.deliver pump (.next "op-1" first)) "op-1"
  let pump ← expectDeliverEnqueued "PullFifoDelivery (deliver second)"
    (Pump.deliver pump (.next "op-1" second)) "op-1"
  let pump ← expectDeliverEnqueued "PullFifoDelivery (deliver third)"
    (Pump.deliver pump (.next "op-1" third)) "op-1"
  let pump ← expectPullDelivered "PullFifoDelivery (pull first)" (Pump.pull pump "op-1") first
  let pump ← expectDeliverEnqueued "PullFifoDelivery (deliver fourth)"
    (Pump.deliver pump (.next "op-1" fourth)) "op-1"
  let pump ← expectPullDelivered "PullFifoDelivery (pull second)" (Pump.pull pump "op-1") second
  let pump ← expectPullDelivered "PullFifoDelivery (pull third)" (Pump.pull pump "op-1") third
  let pump ← expectPullDelivered "PullFifoDelivery (pull fourth)" (Pump.pull pump "op-1") fourth
  expectPull "PullFifoDelivery (idle)" (Pump.pull pump "op-1") (.idle pump)

/-- Case: a delivery beyond the capacity drops the overflowing message, removes the subscription
from the active register, and is observed as `overflow` only after the queued results drain in
FIFO order. -/
private def checkPullOverflowAfterDrain : Except String Unit := do
  let payload : SubscribePayload := { query := "subscription WatchEvents { events }" }
  let pump := Pump.register ({} : Pump) "op-1" payload 2
  let result (name : String) : Json :=
    Json.mkObj [("data", Json.mkObj [("event", Json.str name)])]
  let first := result "one"
  let second := result "two"
  let third := result "three"
  let pump ← expectDeliverEnqueued "PullOverflowAfterDrain (deliver first)"
    (Pump.deliver pump (.next "op-1" first)) "op-1"
  let pump ← expectDeliverEnqueued "PullOverflowAfterDrain (deliver second)"
    (Pump.deliver pump (.next "op-1" second)) "op-1"
  let pump ← expectDeliverOverflow "PullOverflowAfterDrain (deliver third)"
    (Pump.deliver pump (.next "op-1" third)) "op-1"
  let _ ← requireCondition "PullOverflowAfterDrain (register)"
    ((Pump.activeRegister pump).size == 0)
    s!"the overflowing subscription is still active: {repr (Pump.activeRegister pump)}"
  let pump ← expectPullDelivered "PullOverflowAfterDrain (pull first)"
    (Pump.pull pump "op-1") first
  let pump ← expectPullDelivered "PullOverflowAfterDrain (pull second)"
    (Pump.pull pump "op-1") second
  let _ ← expectPull "PullOverflowAfterDrain (overflow)" (Pump.pull pump "op-1") (.overflow pump)
  expectPull "PullOverflowAfterDrain (repeated)" (Pump.pull pump "op-1") (.overflow pump)

/-- Case: cancelling an active subscription clears its queued results, removes it from the active
register, reports `cancelled` through pull, and refuses a later delivery as inactive. -/
private def checkPullCancel : Except String Unit := do
  let payload : SubscribePayload := { query := "subscription WatchTicks { ticks }" }
  let pump := Pump.register ({} : Pump) "op-1" payload 2
  let queued := Json.mkObj [("data", Json.mkObj [("tick", Json.str "queued")])]
  let pump ← expectDeliverEnqueued "PullCancel (deliver)"
    (Pump.deliver pump (.next "op-1" queued)) "op-1"
  let cancelled := Pump.cancel pump "op-1"
  let _ ← requireCondition "PullCancel (register)"
    ((Pump.activeRegister cancelled).size == 0)
    s!"the cancelled subscription is still active: {repr (Pump.activeRegister cancelled)}"
  let _ ← expectPull "PullCancel (pull)" (Pump.pull cancelled "op-1") (.cancelled cancelled)
  expectDeliverRefused "PullCancel (deliver after cancel)"
    (Pump.deliver cancelled (.next "op-1" queued)) cancelled (.inactiveOperation "op-1")

/-- Case: pulling an active subscription with an empty queue on a live connection returns idle
and leaves the registered subscription and its queue unchanged. -/
private def checkPullIdle : Except String Unit := do
  let payload : SubscribePayload := { query := "subscription WatchTicks { ticks }" }
  let pump := Pump.register ({} : Pump) "op-1" payload 2
  let _ ← expectPull "PullIdle" (Pump.pull pump "op-1") (.idle pump)
  requireCondition "PullIdle (register)"
    ((Pump.activeRegister pump).size == 1)
    s!"the idle active subscription left the register: {repr (Pump.activeRegister pump)}"

/-- Case: a next, complete, or error delivered for an id with no subscription is refused as that
unknown operation and leaves the pump unchanged. -/
private def checkPullDeliverUnregistered : Except String Unit := do
  let pump : Pump := {}
  let payload : Json := Json.mkObj [("data", Json.mkObj [("tick", Json.str "late")])]
  let errors : Array Json := #[Json.mkObj [("message", Json.str "no such operation")]]
  let _ ← expectDeliverRefused "PullDeliverUnregistered (next)"
    (Pump.deliver pump (.next "op-9" payload)) pump (.unknownOperation "op-9")
  let _ ← expectDeliverRefused "PullDeliverUnregistered (complete)"
    (Pump.deliver pump (.complete "op-9")) pump (.unknownOperation "op-9")
  expectDeliverRefused "PullDeliverUnregistered (error)"
    (Pump.deliver pump (.error "op-9" errors)) pump (.unknownOperation "op-9")

/-- Case: the active register returns every active subscription's id and verbatim payload in
registration order, and omits a cancelled subscription. -/
private def checkPullRegisterQuery : Except String Unit := do
  let payloadB : SubscribePayload :=
    { query := "subscription WatchB { b }"
      operationName := some "WatchB"
      variables := some (Json.mkObj [("n", Json.str "1")]) }
  let payloadA : SubscribePayload := { query := "subscription WatchA { a }" }
  let payloadC : SubscribePayload :=
    { query := "subscription WatchC { c }", extensions := some Json.null }
  let pump := Pump.register ({} : Pump) "op-b" payloadB
  let pump := Pump.register pump "op-a" payloadA 16
  let pump := Pump.register pump "op-c" payloadC
  let expected : Array Registration :=
    #[ { id := "op-b", payload := payloadB }
     , { id := "op-a", payload := payloadA }
     , { id := "op-c", payload := payloadC } ]
  let actual := Pump.activeRegister pump
  let _ ← requireCondition "PullRegisterQuery"
    (actual == expected)
    s!"the active register is {repr actual}, expected {repr expected}"
  let afterCancel := Pump.cancel pump "op-b"
  let expectedAfter : Array Registration :=
    #[{ id := "op-a", payload := payloadA }, { id := "op-c", payload := payloadC }]
  requireCondition "PullRegisterQuery (after cancel)"
    (Pump.activeRegister afterCancel == expectedAfter)
    s!"the active register after cancel is {repr (Pump.activeRegister afterCancel)}, \
      expected {repr expectedAfter}"

/-- Case: observing the connection close keeps active subscriptions in the active register,
drains their queued results, then reports the connection-failure outcome through pull; an active
empty subscription on a closed connection reports that failure directly. -/
private def checkPullConnectionClosed : Except String Unit := do
  let payload : SubscribePayload := { query := "subscription WatchTicks { ticks }" }
  let pump := Pump.register ({} : Pump) "op-1" payload 2
  let result (name : String) : Json :=
    Json.mkObj [("data", Json.mkObj [("tick", Json.str name)])]
  let first := result "one"
  let second := result "two"
  let pump ← expectDeliverEnqueued "PullConnectionClosed (deliver first)"
    (Pump.deliver pump (.next "op-1" first)) "op-1"
  let pump ← expectDeliverEnqueued "PullConnectionClosed (deliver second)"
    (Pump.deliver pump (.next "op-1" second)) "op-1"
  let closed := Pump.observeConnectionClosed pump
  let _ ← requireCondition "PullConnectionClosed (register)"
    (Pump.activeRegister closed == #[{ id := "op-1", payload := payload }])
    s!"the active register after close is {repr (Pump.activeRegister closed)}, \
      expected op-1 with its payload"
  let closed ← expectPullDelivered "PullConnectionClosed (pull first)"
    (Pump.pull closed "op-1") first
  let closed ← expectPullDelivered "PullConnectionClosed (pull second)"
    (Pump.pull closed "op-1") second
  let _ ← expectPull "PullConnectionClosed (failure)"
    (Pump.pull closed "op-1") (.connectionFailed closed)
  let emptyClosed := Pump.observeConnectionClosed (Pump.register ({} : Pump) "op-2" payload 1)
  expectPull "PullConnectionClosed (empty)" (Pump.pull emptyClosed "op-2") (.connectionFailed emptyClosed)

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
  let closureResult ← checkImportClosure
  let cases : List (String × Except String Unit) :=
    [ ("ConnectionInit", checkConnectionInit)
    , ("ConnectionAck", checkConnectionAck)
    , ("Subscribe", checkSubscribe)
    , ("Next", checkNext)
    , ("Error", checkError)
    , ("Complete", checkComplete)
    , ("Ping", checkPing)
    , ("Pong", checkPong)
    , ("HandshakeClient", checkHandshakeClient)
    , ("HandshakeServer", checkHandshakeServer)
    , ("SubscribeRunning", checkSubscribeRunning)
    , ("NextRunning", checkNextRunning)
    , ("CompleteIsolated", checkCompleteIsolated)
    , ("ErrorIsolated", checkErrorIsolated)
    , ("PingPong", checkPingPong)
    , ("PongNoEffect", checkPongNoEffect)
    , ("CloseIdempotent", checkCloseIdempotent)
    , ("RefusalClosed", checkRefusalClosed)
    , ("RefusalDuplicateInit", checkRefusalDuplicateInit)
    , ("RefusalMisplacedAck", checkRefusalMisplacedAck)
    , ("RefusalNotReady", checkRefusalNotReady)
    , ("RefusalDuplicateId", checkRefusalDuplicateId)
    , ("OperationIdReuseAfterCompletionClientSend", checkOperationIdReuseAfterCompletionClientSend)
    , ("OperationIdReuseAfterCompletionServerReceive", checkOperationIdReuseAfterCompletionServerReceive)
    , ("RefusalUnknownId", checkRefusalUnknownId)
    , ("RefusalFinished", checkRefusalFinished)
    , ("RefusalUnexpectedMessage", checkRefusalUnexpectedMessage)
    , ("SubscriptionNextBound", checkSubscriptionNextBound)
    , ("SubscriptionWrongIdNext", checkSubscriptionWrongIdNext)
    , ("SubscriptionWrongIdComplete", checkSubscriptionWrongIdComplete)
    , ("SubscriptionWrongIdError", checkSubscriptionWrongIdError)
    , ("SubscriptionComplete", checkSubscriptionComplete)
    , ("SubscriptionError", checkSubscriptionError)
    , ("SubscriptionUnexpectedInit", checkSubscriptionUnexpectedInit)
    , ("SubscriptionUnexpectedAck", checkSubscriptionUnexpectedAck)
    , ("SubscriptionUnexpectedSubscribe", checkSubscriptionUnexpectedSubscribe)
    , ("SubscriptionUnexpectedPing", checkSubscriptionUnexpectedPing)
    , ("SubscriptionUnexpectedPong", checkSubscriptionUnexpectedPong)
    , ("SubscriptionNextAfterComplete", checkSubscriptionNextAfterComplete)
    , ("SubscriptionNextAfterError", checkSubscriptionNextAfterError)
    , ("SubscriptionNextAfterClose", checkSubscriptionNextAfterClose)
    , ("SubscriptionCloseIdempotent", checkSubscriptionCloseIdempotent)
    , ("SubscriptionCloseAfterComplete", checkSubscriptionCloseAfterComplete)
    , ("PullFifoDelivery", checkPullFifoDelivery)
    , ("PullOverflowAfterDrain", checkPullOverflowAfterDrain)
    , ("PullCancel", checkPullCancel)
    , ("PullIdle", checkPullIdle)
    , ("PullDeliverUnregistered", checkPullDeliverUnregistered)
    , ("PullRegisterQuery", checkPullRegisterQuery)
    , ("PullConnectionClosed", checkPullConnectionClosed) ]
  let mut allOk := true
  for (label, result) in cases do
    let ok ← report label result
    allOk := allOk && ok
  let closureOk ← report "ImportClosure" closureResult
  allOk := allOk && closureOk
  if allOk then
    IO.println "all websocket protocol checks passed"
  else
    IO.println "websocket protocol checks failed"
    IO.Process.exit 1
