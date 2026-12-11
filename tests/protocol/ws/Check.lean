import GraphQL.Protocol.Ws
import Lean

/-!
# WebSocket protocol codec checks

Actor: a Lean package consumer constructing a `graphql-transport-ws` message and using the
public JSON and text codec.

Boundary: `GraphQL.Protocol.Ws.Message.encode`, `Message.decode`, `Message.render`, and
`Message.parse` for the message cases, and the compiler-resolved import closure of
`GraphQL.Protocol.Ws` for the structure case.

Each case prints one result and the run exits nonzero when any case does not hold. The messages
are inline values of the shapes the protocol defines; no fixture, clock, network, or external
service is involved.
-/

open Lean (Json)
open GraphQL.Protocol.Ws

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
    , ("Pong", checkPong) ]
  let mut allOk := true
  for (label, result) in cases do
    let ok ← report label result
    allOk := allOk && ok
  let closureOk ← report "ImportClosure" closureResult
  allOk := allOk && closureOk
  if allOk then
    IO.println "all websocket protocol codec checks passed"
  else
    IO.println "websocket protocol codec checks failed"
    IO.Process.exit 1
