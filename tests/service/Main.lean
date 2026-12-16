import GraphQL.Language.Parser
import GraphQL.Protocol.Http
import ClientServiceLeanin
import LeanIn
import LeanIn.Async
import LeanIn.Async.Service
import LeanIn.Runtime.Basic
import LeanIn.Sched.Executor
import LeanIn.Task.Sync
import Std.Async
import Std.Async.TCP
import Std.Net
import Std.Sync.Mutex
import Std.Time

/-!
# The LeanIn service-model client's loopback checks

Actor: a Lean package consumer that submits operations through the public
`ClientServiceLeanin.Service.new` and `ClientServiceLeanin.Service.accept`, observes the results at
the public `publish` callback, and never calls the service's private handler or exchange code.

Boundary: the accepted service operation, the `GraphQL.Protocol.Http` request mapping, the
`transport-leanin` exchange to a loopback HTTP peer on `127.0.0.1`, the response classification,
and the published `ClientServiceLeanin.Result`.

The cases:

* `C1 query`: one query operation is submitted as a service request. The peer parses and records
  the POST, and the assertion binds the submitted document and `operationName` to the peer's parsed
  `query` and `operationName` members. The peer serves the tracked `fixtures/service/response.json`
  bytes, and the published value is exactly `GraphQL.Protocol.Http.classifyResponse`'s
  classification of that response.
* `C1 mutation`: the same exchange path for one mutation operation, with the peer's parsed
  `query` and `operationName` bound to the submitted document and selection and the published
  value equal to the classification of the served response.
* `C3 selected-subscription refusal`: first a query control is submitted through the same service
  and peer and its classified publication and peer record are verified, capturing the record
  count. Then a document carrying both a query and the named subscription `Watch` is submitted
  with `operationName := some "Watch"`. The service must publish `Result.unsupportedSubscription`
  and add no peer record.

The peer is a deterministic in-process listener bound to `127.0.0.1` on an ephemeral port: the
listener is bound and listening before the port is returned, so readiness is the bind and no
timeout is part of any assertion. Each case prints one result and the run exits nonzero when any
case does not hold. No public network, DNS, or external service is involved, and every fixture
read is tracked.
-/

open Lean (Json)

namespace ServiceCheck

/-! ## Reporting -/

/-- Run one case body and print exactly one `PASS` or `FAIL` row. The body stops at its own first
failed assertion, so a `FAIL` row names the assertion that did not hold. -/
private def runCase (name : String) (body : IO Unit) : IO Bool := do
  try
    body
    IO.println s!"PASS {name}"
    pure true
  catch error => do
    IO.println s!"FAIL {name}: {error}"
    pure false

/-! ## Loopback peer

The peer owns one listener bound to `127.0.0.1` on an ephemeral port. It records each complete
request and answers it with the tracked response bytes. Accepted connections are shut down after
their response; the listener API has no close operation in this revision, so the peer task is
stopped and the listener is left to the runtime finalizer, as the integration check does. -/

structure ReceivedRequest where
  method : String
  target : String
  headers : Array (String × String)
  body : ByteArray

private def findHeader? (headers : Array (String × String)) (name : String) : Option String :=
  headers.findSome? fun (headerName, value) =>
    if headerName.toLower == name.toLower then some value else none

/-- The index just past a `CRLF CRLF` terminator, when one is present. -/
private def findHeaderEnd (bytes : ByteArray) : Option Nat := Id.run do
  let mut i := 0
  while i + 3 < bytes.size do
    if bytes.get! i == 13 && bytes.get! (i + 1) == 10
        && bytes.get! (i + 2) == 13 && bytes.get! (i + 3) == 10 then
      return some (i + 4)
    i := i + 1
  return none

/-- Read one complete HTTP/1.1 request from an accepted socket. -/
private def readRequest (client : Std.Async.TCP.Socket.Client) :
    IO (Option ReceivedRequest) := do
  let mut buffer := ByteArray.empty
  let mut headEnd : Option Nat := none
  while headEnd.isNone do
    match ← Std.Async.Async.block (client.recv? 65536) with
    | none =>
      if buffer.isEmpty then
        return none
      else
        throw (IO.userError "the connection ended before a complete request head arrived")
    | some chunk =>
      buffer := buffer ++ chunk
      if buffer.size > 65536 then
        throw (IO.userError "the peer received a request head above 65536 octets")
      headEnd := findHeaderEnd buffer
  let headLength := headEnd.get!
  let headText ←
    match String.fromUTF8? (buffer.extract 0 headLength) with
    | some text => pure text
    | none => throw (IO.userError "the request head is not UTF-8")
  let lines := headText.splitOn "\r\n"
  let requestLine := lines.headD ""
  let parts := requestLine.splitOn " "
  let method := parts.headD ""
  let target := (parts.drop 1).headD ""
  let headers := ((lines.drop 1).filterMap fun line =>
    if line.isEmpty then
      none
    else
      match line.splitOn ":" with
      | name :: valueParts =>
        some (name, (String.intercalate ":" valueParts).trimAscii.toString)
      | [] => none).toArray
  let contentLength :=
    (findHeader? headers "Content-Length").bind String.toNat? |>.getD 0
  let mut bodyBytes := buffer.extract headLength buffer.size
  while bodyBytes.size < contentLength do
    match ← Std.Async.Async.block (client.recv? 65536) with
    | none => throw (IO.userError "the connection ended before the request body arrived")
    | some chunk => bodyBytes := bodyBytes ++ chunk
  pure <| some
    { method := method
      target := target
      headers := headers
      body := bodyBytes.extract 0 contentLength }

/-- One raw HTTP/1.1 response with a matching `Content-Length` and `Connection: close`. -/
private def responseBytes (statusLine : String) (headers : Array (String × String))
    (body : ByteArray) : ByteArray :=
  let head :=
    "HTTP/1.1 " ++ statusLine ++ "\r\nContent-Length: " ++ toString body.size
      ++ "\r\nConnection: close\r\n"
      ++ headers.foldl (fun accumulated (name, value) =>
            accumulated ++ name ++ ": " ++ value ++ "\r\n") ""
      ++ "\r\n"
  head.toUTF8 ++ body

private structure Peer where
  port : Nat
  requests : Std.Mutex (Array ReceivedRequest)
  stop : Std.Mutex Bool
  task : Task (Except IO.Error Unit)

/-- The requests the peer has recorded, read under the peer's lock. -/
private def Peer.records (peer : Peer) : IO (Array ReceivedRequest) :=
  peer.requests.atomically do get

private def serveClient (port : Nat) (handle : Nat → ReceivedRequest → IO ByteArray)
    (requests : Std.Mutex (Array ReceivedRequest))
    (client : Std.Async.TCP.Socket.Client) : IO Unit := do
  match ← readRequest client with
  | none => pure ()
  | some request =>
    requests.atomically do
      set ((← get).push request)
    let response ← handle port request
    Std.Async.Async.block (client.sendAll #[response])
    Std.Async.Async.block client.shutdown

private def startPeer (handle : Nat → ReceivedRequest → IO ByteArray) : IO Peer := do
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (Std.Net.SocketAddress.v4
    { addr := Std.Net.IPv4Addr.mk
        #v[(127 : UInt8), (0 : UInt8), (0 : UInt8), (1 : UInt8)]
      port := 0 })
  server.listen 8
  let port ←
    match ← server.getSockName with
    | .v4 address => pure address.port.toNat
    | .v6 _ => throw (IO.userError "the peer bound a non-IPv4 address")
  let requests ← Std.Mutex.new (#[] : Array ReceivedRequest)
  let stop ← Std.Mutex.new false
  let task ← IO.asTask (do
      while !(← stop.atomically do get) do
        match ← Std.Async.TCP.Socket.Server.tryAccept server with
        | some client =>
          serveClient port handle requests client
        | none =>
          Std.Async.Async.block
            (Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 1)))
    _root_.Task.Priority.dedicated
  pure { port, requests, stop, task }

private def stopPeer (peer : Peer) : IO Unit := do
  peer.stop.atomically do
    set true
  match peer.task.get with
  | .ok () => pure ()
  | .error error =>
    throw (IO.userError s!"the loopback peer stopped with an error: {error}")

/-- Run `body` against a freshly bound peer and always stop its task afterwards. -/
private def withPeer (handle : Nat → ReceivedRequest → IO ByteArray)
    (body : Peer → IO Unit) : IO Unit := do
  let peer ← startPeer handle
  try
    body peer
  finally
    stopPeer peer

/-- Answer every request with the tracked response fixture, as `application/graphql-response+json`. -/
private def fixtureHandler (body : ByteArray) : Nat → ReceivedRequest → IO ByteArray :=
  fun _ _ => pure (responseBytes "200 OK"
    #[("Content-Type", "application/graphql-response+json")] body)

/-! ## Request binding

The peer's recorded body is parsed as JSON, and the request's document and selection are bound to
the parsed `query` and `operationName` members rather than searched for in the body text. -/

private def parseRequestBody (request : ReceivedRequest) : IO Json := do
  let text ←
    match String.fromUTF8? request.body with
    | some text => pure text
    | none => throw (IO.userError "the peer's recorded request body is not UTF-8")
  match Json.parse text with
  | .ok json => pure json
  | .error message =>
      throw (IO.userError s!"the peer's recorded request body is not JSON: {message}")

private def bodyString? (body : Json) (member : String) : IO (Option String) :=
  match body.getObjVal? member with
  | .ok value =>
      match value with
      | .str text => pure (some text)
      | _ => throw (IO.userError s!"the request body's {member} member is not a string")
  | .error _ => pure none

/-- Why the peer's records are not exactly one POST of `document` selecting `operationName`. -/
private def requestBindingFailures (detail : String) (requests : Array ReceivedRequest)
    (document : GraphQL.Language.Document) (operationName : Option String) :
    IO (Array String) := do
  let mut failures : Array String := #[]
  if requests.size != 1 then
    failures := failures.push
      s!"{detail}: the service submitted exactly one request: expected 1, got {requests.size}"
  match requests.toList with
  | request :: _ => do
      if request.method != "POST" then
        failures := failures.push
          s!"{detail}: the request method: expected POST, got {request.method}"
      if request.target != "/graphql" then
        failures := failures.push
          s!"{detail}: the request target: expected /graphql, got {request.target}"
      let body ← parseRequestBody request
      let query ← bodyString? body "query"
      if query != some (GraphQL.Language.printDocument document) then
        failures := failures.push
          s!"{detail}: the peer's parsed query does not bind to the submitted document"
      let name ← bodyString? body "operationName"
      if name != operationName then
        failures := failures.push
          s!"{detail}: the peer's parsed operationName does not bind to the submitted selection \
            (expected {repr operationName}, got {repr name})"
  | [] => pure ()
  pure failures

/-- Why the published value is not the classification of the response the peer sent. -/
private def classificationFailure? (detail : String) (published : ClientServiceLeanin.Result)
    (expected : GraphQL.Protocol.Http.ResponseClassification) : Option String :=
  match published with
  | .classified actual =>
      if actual == expected then
        none
      else
        some s!"{detail}: the published classification is not the classification of the response \
          the peer sent"
  | .unsupportedSubscription =>
      some s!"{detail}: expected the classified response, got Result.unsupportedSubscription"
  | .transportError error =>
      some s!"{detail}: expected the classified response, got Result.transportError \
        ({toString error})"

/-! ## Published results -/

/-- The classification the peer's tracked response produces, built from the same bytes the peer
serves and the exact status and media type it sends. -/
private def expectedClassification (body : ByteArray) :
    IO GraphQL.Protocol.Http.ResponseClassification := do
  let contentType ←
    match _root_.Http.Header.of? "Content-Type" "application/graphql-response+json" with
    | .ok header => pure header
    | .error _ =>
        throw (IO.userError "the GraphQL response content type is not a valid header")
  let response : _root_.Http.Response :=
    { status := { code := 200 }, headers := #[contentType], body := body }
  pure (GraphQL.Protocol.Http.classifyResponse response)

/-! ## The service under test -/

/-- The loopback endpoint every case posts to. -/
private def endpointFor (peer : Peer) : IO _root_.Http.Url :=
  match _root_.Http.Url.parse? s!"http://127.0.0.1:{peer.port}/graphql" with
  | some url => pure url
  | none =>
      throw (IO.userError s!"the loopback endpoint for port {peer.port} did not parse")

/-- The publication computation: hand the result to the case through the channel the case reads.
A result that arrives after the channel closed is not this check's outcome, so the send is
awaited and its refusal ignored. -/
private def publishTo (publications : LeanIn.Task.Sync.Channel ClientServiceLeanin.Result) :
    ClientServiceLeanin.Result → LeanIn.Task.EAsync IO.Error Unit :=
  fun result => LeanIn.Task.EAsync.ofAsync do
    let _ ← LeanIn.Task.Sync.Channel.send publications result
    pure ()

/-- A handler or publication fault is loud: it is not one of the case outcomes. -/
private def reportFault (fault : LeanIn.Async.Service.Fault IO.Error) : IO Unit :=
  match fault with
  | .handler error => IO.eprintln s!"service handler failed: {error}"
  | .publish error => IO.eprintln s!"service publication failed: {error}"

/-- Submit one operation and fail loudly on a refusal. -/
private def acceptOperation (service : ClientServiceLeanin.Service IO.Error)
    (operation : ClientServiceLeanin.Operation) : LeanIn.Task.Async Unit := do
  match ← ClientServiceLeanin.Service.accept service operation with
  | .accepted _ => pure ()
  | .full =>
      LeanIn.Task.Async.ofIO
        (throw (IO.userError "the service refused the request: the dispatch queue is full"))
  | .closed =>
      LeanIn.Task.Async.ofIO
        (throw (IO.userError "the service refused the request: it is draining"))

/-- Await one published result. -/
private def awaitPublication
    (publications : LeanIn.Task.Sync.Channel ClientServiceLeanin.Result) :
    LeanIn.Task.Async ClientServiceLeanin.Result := do
  match ← LeanIn.Task.Sync.Channel.recv publications with
  | .value result => pure result
  | .closed =>
      LeanIn.Task.Async.ofIO
        (throw (IO.userError "the service published no result before the channel closed"))
  | .empty =>
      LeanIn.Task.Async.ofIO
        (throw (IO.userError "the service published no result"))

/-- The service pieces one case drives. -/
private structure Rig where
  peer : Peer
  service : ClientServiceLeanin.Service IO.Error
  publications : LeanIn.Task.Sync.Channel ClientServiceLeanin.Result

/-- Bind a peer, build the service over it, and run `program` on an executor and the fresh loop
the runtime creates for the call. Exactly one worker is created: the calling thread's, which
drives the whole service. -/
private def withRig (fixture : ByteArray) (program : Rig → LeanIn.Task.Async Unit) : IO Unit :=
  withPeer (fixtureHandler fixture) fun peer => do
    let endpoint ← endpointFor peer
    let config ← ClientServiceLeanin.Config.live endpoint
    let executor ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    let publications ← LeanIn.Task.Sync.Channel.new ClientServiceLeanin.Result 4
    let service ← ClientServiceLeanin.Service.new config (publishTo publications)
      reportFault (LeanIn.Runtime.sharedPush executor) 4
    LeanIn.Runtime.run executor (program { peer, service, publications })

/-- Parse one operation document in the check's own monad, before the service program starts. -/
private def parseOperation (detail : String) (source : String) :
    IO GraphQL.Language.Document := do
  match GraphQL.Language.parse source with
  | .ok document => pure document
  | .error error =>
      throw (IO.userError s!"{detail}: the operation document does not parse: {repr error}")

/-- One query or mutation through the public service: exactly one request, the peer's parsed
members bound to the submitted operation, and the published classification of the response. -/
private def exchangeCase (detail : String) (source : String) (operationName : Option String)
    (fixture : ByteArray) (expected : GraphQL.Protocol.Http.ResponseClassification) : IO Unit := do
  let document ← parseOperation detail source
  let operation : ClientServiceLeanin.Operation :=
    { document := document, operationName := operationName }
  withRig fixture fun rig => do
    acceptOperation rig.service operation
    let published ← awaitPublication rig.publications
    LeanIn.Task.Async.ofIO (do
      let mut failures ← requestBindingFailures detail (← rig.peer.records) document operationName
      match classificationFailure? detail published expected with
      | some failure => failures := failures.push failure
      | none => pure ()
      unless failures.isEmpty do
        let text := String.intercalate "; " failures.toList
        throw (IO.userError text))
    ClientServiceLeanin.Service.drain rig.service

/-- The HTTP exchange's selected-subscription refusal, with a query control in the same service
and peer. -/
private def subscriptionRefusalCase (fixture : ByteArray)
    (expected : GraphQL.Protocol.Http.ResponseClassification) : IO Unit := do
  let controlDocument ← parseOperation "C3 query control" "query Ping { ping }"
  let subscriptionDocument ←
    parseOperation "C3" "query Ping { ping } subscription Watch { events }"
  let control : ClientServiceLeanin.Operation :=
    { document := controlDocument, operationName := some "Ping" }
  let subscription : ClientServiceLeanin.Operation :=
    { document := subscriptionDocument, operationName := some "Watch" }
  withRig fixture fun rig => do
    acceptOperation rig.service control
    let controlResult ← awaitPublication rig.publications
    LeanIn.Task.Async.ofIO (do
      let records ← rig.peer.records
      let mut failures ← requestBindingFailures "C3 query control" records controlDocument (some "Ping")
      match classificationFailure? "C3 query control" controlResult expected with
      | some failure => failures := failures.push failure
      | none => pure ()
      unless failures.isEmpty do
        let text := String.intercalate "; " failures.toList
        throw (IO.userError text))
    let before ← LeanIn.Task.Async.ofIO do pure (← rig.peer.records).size
    acceptOperation rig.service subscription
    let published ← awaitPublication rig.publications
    LeanIn.Task.Async.ofIO (do
      let requests ← rig.peer.records
      let after := requests.size
      let mut failures : Array String := #[]
      match published with
      | .unsupportedSubscription => pure ()
      | .classified _ =>
          failures := failures.push
            "the selected subscription was published as a classified response instead of Result.unsupportedSubscription"
      | .transportError error =>
          failures := failures.push
            s!"the selected subscription was published as Result.transportError ({toString error}) instead of Result.unsupportedSubscription"
      if after != before then
        let detail ←
          match requests.toList.drop before with
          | extra :: _ =>
              let body ← parseRequestBody extra
              let name := (← bodyString? body "operationName").getD "none"
              pure s!" (the extra request selected operationName {name})"
          | [] => pure ""
        failures := failures.push
          s!"the selected subscription added {after - before} HTTP request(s) to the peer{detail}"
      unless failures.isEmpty do
        let detail := String.intercalate "; " failures.toList
        throw (IO.userError detail))
    ClientServiceLeanin.Service.drain rig.service

def runChecks : IO UInt32 := do
  let fixture := (← IO.FS.readFile "fixtures/service/response.json").toUTF8
  let expected ← expectedClassification fixture
  let queryOk ← runCase "C1 query"
    (exchangeCase "C1 query" "query GetUser { user { id name } }" (some "GetUser") fixture expected)
  let mutationOk ← runCase "C1 mutation"
    (exchangeCase "C1 mutation" "mutation UpdateName { updateName(name: \"Ada\") { id } }"
      (some "UpdateName") fixture expected)
  let refusalOk ← runCase "C3 selected-subscription refusal"
    (subscriptionRefusalCase fixture expected)
  if queryOk && mutationOk && refusalOk then
    return 0
  else
    return 1

end ServiceCheck

def main : IO UInt32 := ServiceCheck.runChecks
