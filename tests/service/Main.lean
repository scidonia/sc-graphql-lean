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
`ClientServiceLeanin.Service.new`, `accept`, `cancel`, `drain`, and `outstanding`, observes the
results at the public `publish` callback, and never calls the service's private handler or exchange
code.

Boundary: the accepted service operation, the `GraphQL.Protocol.Http` request mapping, the
`transport-leanin` exchange to a loopback HTTP peer on `127.0.0.1`, the response classification,
the service's stop handles and lifecycle operations, and the published `ClientServiceLeanin.Result`.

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
* `C4 cancellation`: a query control completes and publishes its classification; cancelling the
  finished control entry is refused (`false`), so the control's publication stands. A second query
  is submitted and the peer records its POST and withholds its response (reported as an explicit
  row carrying the parsed `operationName`), observing the parked state: the peer has recorded the
  request and the service reports one outstanding unit. `Service.cancel` on that entry returns
  `true`; `Service.drain` returns without waiting for the settled unit; `Service.outstanding`
  reaches 0; the cancelled entry publishes no result; and the recorded request bytes still stand.
* `C5 drain`: two query operations are submitted through the service while the peer withholds
  both responses; the peer records the first and reports its row, and the service reports two
  outstanding units. `drain` starts while both handlers are in flight; releasing the peer lets both
  exchanges finish and publish. Each publication hands its classified result to the case and then
  waits in the case's publication gate, so the case observes both units still outstanding while
  their publications are in flight. Releasing the gate lets the publications finish and `drain`
  return; `outstanding` reaches 0. A further `accept` on the drained service returns `.closed`,
  leaves `outstanding` at 0, publishes nothing, and contacts no peer.

The peer is a deterministic in-process listener bound to `127.0.0.1` on an ephemeral port: the
listener is bound and listening before the port is returned, so readiness is the bind and no
timeout is part of any assertion. It reports each recorded request on an explicit row channel
carrying the parsed `operationName` and whether the response is withheld, and a withheld response
waits for the harness's explicit release control rather than elapsed time. Each case prints one
result and the run exits nonzero when any case does not hold. No public network, DNS, or external
service is involved, and every fixture read is tracked.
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
request, reports a row on its explicit row channel naming the parsed `operationName` and whether
the response is withheld, and answers or withholds according to the case's directive. A withheld
response waits for the harness's explicit release control, never for elapsed time. Accepted
connections are shut down after their response; the listener API has no close operation in this
revision, so the peer task is stopped and the listener is left to the runtime finalizer, as the
integration check does. -/

structure ReceivedRequest where
  method : String
  target : String
  headers : Array (String × String)
  body : ByteArray

/-- The peer's recorded request body parsed as JSON. -/
private def parseRequestBody (request : ReceivedRequest) : IO Json := do
  let text ←
    match String.fromUTF8? request.body with
    | some text => pure text
    | none => throw (IO.userError "the peer's recorded request body is not UTF-8")
  match Json.parse text with
  | .ok json => pure json
  | .error message =>
      throw (IO.userError s!"the peer's recorded request body is not JSON: {message}")

/-- One string member of a parsed request body, or `none` when the member is absent. -/
private def bodyString? (body : Json) (member : String) : IO (Option String) :=
  match body.getObjVal? member with
  | .ok value =>
      match value with
      | .str text => pure (some text)
      | _ => throw (IO.userError s!"the request body's {member} member is not a string")
  | .error _ => pure none

/-- The `operationName` member the peer's recorded request body selects, parsed as JSON. -/
private def requestOperationName? (request : ReceivedRequest) : IO (Option String) := do
  let body ← parseRequestBody request
  bodyString? body "operationName"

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

/-- What the peer does with one recorded request: the response bytes it will send, and whether
it withholds that response until the harness releases the peer. -/
private structure PeerDirective where
  response : ByteArray
  withhold : Bool

/-- One row the peer reports through its explicit row protocol: a complete request has been
recorded under its parsed `operationName`, and whether its response is withheld. -/
private inductive PeerRow where
  | recorded (operationName : Option String) (withheld : Bool)
deriving Repr, BEq

private structure Peer where
  port : Nat
  requests : Std.Mutex (Array ReceivedRequest)
  rows : LeanIn.Task.Sync.Channel PeerRow
  push : LeanIn.Task.Item → BaseIO Unit
  stop : Std.Mutex Bool
  /-- Resolved by the harness's explicit release control. -/
  released : IO.Promise Unit
  task : Task (Except IO.Error Unit)

/-- The requests the peer has recorded, read under the peer's lock. -/
private def Peer.records (peer : Peer) : IO (Array ReceivedRequest) :=
  peer.requests.atomically do get

/-- Await the peer's next recorded-request row. -/
private def Peer.nextRow (peer : Peer) : LeanIn.Task.Async PeerRow := do
  match ← LeanIn.Task.Sync.Channel.recv peer.rows with
  | .value row => pure row
  | .closed =>
      LeanIn.Task.Async.ofIO
        (throw (IO.userError "the peer row channel closed before the expected row arrived"))
  | .empty =>
      LeanIn.Task.Async.ofIO
        (throw (IO.userError "the peer row channel reported an unexpected empty receive"))

/-- The harness's explicit release control: let every withheld response proceed. -/
private def Peer.release (peer : Peer) : IO Unit :=
  IO.Promise.resolve () peer.released

/-- Send one response and shut the write side down, naming which recorded request failed. A
client that already received the whole response and closed its end of the `Connection: close`
exchange can make the peer's own shutdown report that the socket is no longer connected; that
is ordinary teardown after a successful send, not a peer failure. -/
private def sendResponse (detail : String) (client : Std.Async.TCP.Socket.Client)
    (response : ByteArray) : IO Unit := do
  try
    Std.Async.Async.block (client.sendAll #[response])
  catch error =>
    throw (IO.userError s!"{detail}: the peer failed to send its response: {error}")
  try
    Std.Async.Async.block client.shutdown
  catch error =>
    match error with
    | .invalidArgument none _ "socket is not connected" => pure ()
    | _ =>
        throw (IO.userError s!"{detail}: the peer failed to shut down after its response: {error}")

private def serveClient (requests : Std.Mutex (Array ReceivedRequest))
    (rows : LeanIn.Task.Sync.Channel PeerRow)
    (push : LeanIn.Task.Item → BaseIO Unit)
    (stop : Std.Mutex Bool)
    (released : IO.Promise Unit) (answer : ReceivedRequest → IO PeerDirective)
    (client : Std.Async.TCP.Socket.Client) : IO Unit := do
  let request? ←
    try
      readRequest client
    catch error =>
      throw (IO.userError s!"the peer failed to read its request: {error}")
  match request? with
  | none => pure ()
  | some request =>
    requests.atomically do
      set ((← get).push request)
    let operationName ← requestOperationName? request
    let directive ← answer request
    match ← LeanIn.Task.Sync.Channel.trySend rows
        (.recorded operationName directive.withhold) push with
    | .sent => pure ()
    | .full => throw (IO.userError "the peer row channel is full")
    | .closed => throw (IO.userError "the peer row channel is closed")
    let detail := s!"the peer's response for operationName {repr operationName}"
    if directive.withhold then
      let _ : Unit := (released.result!).get
      unless (← stop.atomically do get) do
        sendResponse detail client directive.response
    else
      sendResponse detail client directive.response

private def startPeer (push : LeanIn.Task.Item → BaseIO Unit)
    (answer : ReceivedRequest → IO PeerDirective) : IO Peer := do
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
  let rows ← LeanIn.Task.Sync.Channel.new PeerRow 16
  let stop ← Std.Mutex.new false
  let released ← IO.Promise.new
  let task ← IO.asTask (do
      while !(← stop.atomically do get) do
        match ← Std.Async.TCP.Socket.Server.tryAccept server with
        | some client =>
          serveClient requests rows push stop released answer client
        | none =>
          Std.Async.Async.block
            (Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 1)))
    _root_.Task.Priority.dedicated
  pure { port, requests, rows, push, stop, released, task }

private def stopPeer (peer : Peer) : IO Unit := do
  peer.stop.atomically do
    set true
  IO.Promise.resolve () peer.released
  match peer.task.get with
  | .ok () => pure ()
  | .error error =>
    throw (IO.userError s!"the loopback peer stopped with an error: {error}")

/-- Run `body` against a freshly bound peer and always stop its task afterwards. -/
private def withPeer (push : LeanIn.Task.Item → BaseIO Unit)
    (answer : ReceivedRequest → IO PeerDirective) (body : Peer → IO Unit) : IO Unit := do
  let peer ← startPeer push answer
  try
    body peer
  finally
    stopPeer peer

/-- One raw response for the tracked fixture, as `application/graphql-response+json`. -/
private def fixtureResponse (body : ByteArray) : ByteArray :=
  responseBytes "200 OK" #[("Content-Type", "application/graphql-response+json")] body

/-- Answer every request at once with the tracked response fixture. -/
private def fixtureAnswer (body : ByteArray) : ReceivedRequest → IO PeerDirective :=
  fun _ => pure { response := fixtureResponse body, withhold := false }

/-- Answer every request with the tracked response fixture after the harness's release control,
and at once once the peer has been released. -/
private def withholdingAnswer (body : ByteArray) : ReceivedRequest → IO PeerDirective :=
  fun _ => pure { response := fixtureResponse body, withhold := true }

/-- Answer every request at once except one selecting `withheldName`, whose response is withheld
until the harness releases the peer. -/
private def withholdingNamed (body : ByteArray) (withheldName : String) :
    ReceivedRequest → IO PeerDirective := fun request => do
  let name ← requestOperationName? request
  pure { response := fixtureResponse body, withhold := name == some withheldName }

/-! ## Request binding

The peer's recorded body is parsed as JSON, and the request's document and selection are bound to
the parsed `query` and `operationName` members rather than searched for in the body text. -/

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

/-- Why the peer's records are not one bound POST for each submitted operation: each submitted
(document, operationName) pair must have exactly one recorded POST to `/graphql` whose parsed
`query` equals the printed document, and the record count must equal the submitted count. -/
private def multiRequestBindingFailures (detail : String) (requests : Array ReceivedRequest)
    (operations : List (GraphQL.Language.Document × Option String)) :
    IO (Array String) := do
  let mut failures : Array String := #[]
  if requests.size != operations.length then
    failures := failures.push
      s!"{detail}: the peer recorded one request per accepted operation: expected \
        {operations.length}, got {requests.size}"
  for (document, operationName) in operations do
    let mut matching : Array ReceivedRequest := #[]
    for request in requests do
      if (← requestOperationName? request) == operationName then
        matching := matching.push request
    match matching.toList with
    | [request] =>
        if request.method != "POST" then
          failures := failures.push
            s!"{detail}: the request method for operationName {repr operationName}: expected POST, \
              got {request.method}"
        if request.target != "/graphql" then
          failures := failures.push
            s!"{detail}: the request target for operationName {repr operationName}: expected \
              /graphql, got {request.target}"
        let body ← parseRequestBody request
        let query ← bodyString? body "query"
        if query != some (GraphQL.Language.printDocument document) then
          failures := failures.push
            s!"{detail}: the peer's parsed query for operationName {repr operationName} does not \
              bind to the submitted document"
    | _ =>
        failures := failures.push
          s!"{detail}: expected exactly one recorded request selecting operationName \
            {repr operationName}, got {matching.size}"
  pure failures

/-- Why a peer row is not the expected recorded-request row. -/
private def rowFailure? (detail : String) (row : PeerRow)
    (operationName : Option String) (withheld : Bool) : Option String :=
  match row with
  | .recorded observedName observedWithheld =>
      if observedName == operationName && observedWithheld == withheld then
        none
      else
        some s!"{detail}: the peer row is not the expected recorded request (expected \
          operationName {repr operationName} withheld {withheld}, got operationName \
          {repr observedName} withheld {observedWithheld})"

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
When the rig holds publications, wait for one release token before returning, so the case can
observe the accepted unit still counted while its publication is in flight. A result that
arrives after the channel closed is not this check's outcome, so the send is awaited and its
refusal ignored. -/
private def publishTo
    (publications : LeanIn.Task.Sync.Channel ClientServiceLeanin.Result)
    (gate : Option (LeanIn.Task.Sync.Channel Unit)) :
    ClientServiceLeanin.Result → LeanIn.Task.EAsync IO.Error Unit :=
  fun result => LeanIn.Task.EAsync.ofAsync do
    let _ ← LeanIn.Task.Sync.Channel.send publications result
    match gate with
    | none => pure ()
    | some releases =>
        match ← LeanIn.Task.Sync.Channel.recv releases with
        | .value () => pure ()
        | .closed =>
            LeanIn.Task.Async.ofIO
              (throw (IO.userError
                "the publication gate closed before its release token arrived"))
        | .empty =>
            LeanIn.Task.Async.ofIO
              (throw (IO.userError
                "the publication gate reported an unexpected empty receive"))

/-- A handler or publication fault is loud: it is not one of the case outcomes. -/
private def reportFault (fault : LeanIn.Async.Service.Fault IO.Error) : IO Unit :=
  match fault with
  | .handler error => IO.eprintln s!"service handler failed: {error}"
  | .publish error => IO.eprintln s!"service publication failed: {error}"

/-- Submit one operation and return the accepted entry whose stop handle it carries; fail loudly
on a refusal. -/
private def acceptEntry (detail : String) (service : ClientServiceLeanin.Service IO.Error)
    (operation : ClientServiceLeanin.Operation) :
    LeanIn.Task.Async LeanIn.Async.Service.Entry := do
  match ← ClientServiceLeanin.Service.accept service operation with
  | .accepted entry => pure entry
  | .full =>
      LeanIn.Task.Async.ofIO
        (throw (IO.userError s!"{detail}: the service refused the request: the dispatch queue is full"))
  | .closed =>
      LeanIn.Task.Async.ofIO
        (throw (IO.userError s!"{detail}: the service refused the request: it is draining"))

/-- Submit one operation and fail loudly on a refusal. -/
private def acceptOperation (service : ClientServiceLeanin.Service IO.Error)
    (operation : ClientServiceLeanin.Operation) : LeanIn.Task.Async Unit := do
  let _ ← acceptEntry "operation" service operation

/-- The service pieces one case drives. `publicationGate`, when present, holds each publication
computation until the case sends one release token; `push` is the executor's shared push the case
uses for non-parking channel probes and gate tokens. -/
private structure Rig where
  peer : Peer
  service : ClientServiceLeanin.Service IO.Error
  publications : LeanIn.Task.Sync.Channel ClientServiceLeanin.Result
  publicationGate : Option (LeanIn.Task.Sync.Channel Unit)
  push : LeanIn.Task.Item → BaseIO Unit

/-- Take a queued publication without parking, or `none` when none is waiting. -/
private def tryPublication (rig : Rig) : IO (Option ClientServiceLeanin.Result) := do
  match ← LeanIn.Task.Sync.Channel.tryRecv rig.publications rig.push with
  | .value result => pure (some result)
  | .empty => pure none
  | .closed =>
      throw (IO.userError "the publication channel closed before the case read its results")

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

/-- Bind a peer with its scripted answers, build the service over it, and run `program` on an
executor and the fresh loop the runtime creates for the call. Exactly one worker is created: the
calling thread's, which drives the whole service. -/
private def withRigWith (answer : ReceivedRequest → IO PeerDirective)
    (holdPublications : Bool) (program : Rig → LeanIn.Task.Async Unit) : IO Unit := do
  let executor ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let push := LeanIn.Runtime.sharedPush executor
  withPeer push answer fun peer => do
    let endpoint ← endpointFor peer
    let config ← ClientServiceLeanin.Config.live endpoint
    let publications ← LeanIn.Task.Sync.Channel.new ClientServiceLeanin.Result 8
    let publicationGate ←
      if holdPublications then
        pure (some (← LeanIn.Task.Sync.Channel.new Unit 8))
      else
        pure none
    let service ← ClientServiceLeanin.Service.new config (publishTo publications publicationGate)
      reportFault push 4
    LeanIn.Runtime.run executor
      (program { peer, service, publications, publicationGate, push })

/-- Bind a peer that answers every request at once from the fixture, and run `program`. -/
private def withRig (fixture : ByteArray) (program : Rig → LeanIn.Task.Async Unit) : IO Unit :=
  withRigWith (fixtureAnswer fixture) false program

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

/-- A one-line description of a published result for a failure message. -/
private def describeResult : ClientServiceLeanin.Result → String
  | .classified _ => "Result.classified"
  | .unsupportedSubscription => "Result.unsupportedSubscription"
  | .transportError error => s!"Result.transportError ({toString error})"

/-- Non-blocking completion probe of a spawned task handle: `none` while the handle's cell holds
no published value (pending), `some value` once the handle has completed. It reads the handle's
own acquire-load value cell, so it neither parks nor polls. -/
private def taskCompletion? {α : Type} (handle : LeanIn.Task.Task α) : IO (Option α) :=
  LeanIn.Task.Join.value? handle.cell

/-- The HTTP exchange's cancellation through an entry's stop handle, with a completed control entry
in the same service and peer. The peer answers the control and withholds the target; the target's
recorded row observes the parked exchange before the cancel. The cancelled entry publishes
nothing, drain returns and outstanding reaches 0, and the recorded request bytes still stand. -/
private def cancellationCase (fixture : ByteArray)
    (expected : GraphQL.Protocol.Http.ResponseClassification) : IO Unit := do
  let controlDocument ← parseOperation "C4 control" "query Ping { ping }"
  let targetDocument ← parseOperation "C4 target" "query Withheld { withheld }"
  let controlName := some "Ping"
  let targetName := some "Withheld"
  let control : ClientServiceLeanin.Operation :=
    { document := controlDocument, operationName := controlName }
  let target : ClientServiceLeanin.Operation :=
    { document := targetDocument, operationName := targetName }
  withRigWith (withholdingNamed fixture "Withheld") false fun rig => do
    let controlEntry ← acceptEntry "C4 control" rig.service control
    let controlRow ← rig.peer.nextRow
    LeanIn.Task.Async.ofIO (do
      match rowFailure? "C4 control" controlRow controlName false with
      | some failure => throw (IO.userError failure)
      | none => pure ())
    let controlResult ← awaitPublication rig.publications
    LeanIn.Task.Async.ofIO (do
      match classificationFailure? "C4 control" controlResult expected with
      | some failure => throw (IO.userError failure)
      | none => pure ()
      let mut failures ←
        requestBindingFailures "C4 control" (← rig.peer.records) controlDocument controlName
      unless failures.isEmpty do
        throw (IO.userError (String.intercalate "; " failures.toList))
      unless (← ClientServiceLeanin.Service.cancel rig.service controlEntry) == false do
        throw (IO.userError "C4 control: cancelling a finished control entry did not return false"))
    let targetEntry ← acceptEntry "C4 target" rig.service target
    let targetRow ← rig.peer.nextRow
    LeanIn.Task.Async.ofIO (do
      match rowFailure? "C4 target" targetRow targetName true with
      | some failure => throw (IO.userError failure)
      | none => pure ()
      let outstanding ← ClientServiceLeanin.Service.outstanding rig.service
      unless outstanding == 1 do
        throw (IO.userError s!"C4 target: the parked accepted unit is outstanding: expected 1, \
          got {outstanding}")
      let mut failures ←
        multiRequestBindingFailures "C4 target" (← rig.peer.records)
          [(controlDocument, controlName), (targetDocument, targetName)]
      unless failures.isEmpty do
        throw (IO.userError (String.intercalate "; " failures.toList)))
    let cancelled ← LeanIn.Task.Async.ofIO
      (ClientServiceLeanin.Service.cancel rig.service targetEntry)
    LeanIn.Task.Async.ofIO (do
      unless cancelled do
        throw (IO.userError "C4 target: cancelling the parked entry did not return true"))
    ClientServiceLeanin.Service.drain rig.service
    LeanIn.Task.Async.ofIO (do
      let outstanding ← ClientServiceLeanin.Service.outstanding rig.service
      unless outstanding == 0 do
        throw (IO.userError s!"C4: outstanding after the cancelled unit and drain: expected 0, \
          got {outstanding}")
      match ← tryPublication rig with
      | some result =>
          throw (IO.userError s!"C4 target: the cancelled entry published {describeResult result}")
      | none => pure ()
      let mut failures ←
        multiRequestBindingFailures "C4 after cancel" (← rig.peer.records)
          [(controlDocument, controlName), (targetDocument, targetName)]
      unless failures.isEmpty do
        throw (IO.userError (String.intercalate "; " failures.toList)))

/-- Drain stops acceptance, waits through every accepted handler and its publication, and a
drained service refuses further accepts without leaving a counted unit behind. -/
private def drainCase (fixture : ByteArray)
    (expected : GraphQL.Protocol.Http.ResponseClassification) : IO Unit := do
  let alphaDocument ← parseOperation "C5 Alpha" "query Alpha { alpha }"
  let betaDocument ← parseOperation "C5 Beta" "query Beta { beta }"
  let gammaDocument ← parseOperation "C5 Gamma" "query Gamma { gamma }"
  let alphaName := some "Alpha"
  let betaName := some "Beta"
  let gammaName := some "Gamma"
  let alpha : ClientServiceLeanin.Operation :=
    { document := alphaDocument, operationName := alphaName }
  let beta : ClientServiceLeanin.Operation :=
    { document := betaDocument, operationName := betaName }
  let gamma : ClientServiceLeanin.Operation :=
    { document := gammaDocument, operationName := gammaName }
  withRigWith (withholdingAnswer fixture) true fun rig => do
    let _ ← acceptEntry "C5 Alpha" rig.service alpha
    let firstRow ← rig.peer.nextRow
    LeanIn.Task.Async.ofIO (do
      match rowFailure? "C5 Alpha" firstRow alphaName true with
      | some failure => throw (IO.userError failure)
      | none => pure ()
      let outstanding ← ClientServiceLeanin.Service.outstanding rig.service
      unless outstanding == 1 do
        throw (IO.userError s!"C5 drain: outstanding with the parked first operation: \
          expected 1, got {outstanding}"))
    let _ ← acceptEntry "C5 Beta" rig.service beta
    LeanIn.Task.Async.ofIO (do
      let outstanding ← ClientServiceLeanin.Service.outstanding rig.service
      unless outstanding == 2 do
        throw (IO.userError s!"C5 drain: outstanding with two accepted operations in flight: \
          expected 2, got {outstanding}"))
    let drainHandle ← LeanIn.Task.Async.spawn (ClientServiceLeanin.Service.drain rig.service)
    LeanIn.Task.Async.ofIO rig.peer.release
    let firstPublication ← awaitPublication rig.publications
    let secondPublication ← awaitPublication rig.publications
    LeanIn.Task.Async.ofIO (do
      let outstanding ← ClientServiceLeanin.Service.outstanding rig.service
      unless outstanding == 2 do
        throw (IO.userError s!"C5 drain: outstanding while both publications are held: \
          expected 2, got {outstanding}")
      match ← taskCompletion? drainHandle with
      | none => pure ()
      | some () =>
          throw (IO.userError
            "C5 drain: drain reported completed while both accepted publications were held")
      match rig.publicationGate with
      | some gate => do
          for _ in ([0, 1] : List Nat) do
            match ← LeanIn.Task.Sync.Channel.trySend gate () rig.push with
            | .sent => pure ()
            | .full => throw (IO.userError "C5 drain: the publication gate is full")
            | .closed => throw (IO.userError "C5 drain: the publication gate is closed")
      | none =>
          throw (IO.userError "C5 drain: the rig did not hold publications"))
    LeanIn.Task.Async.await drainHandle
    LeanIn.Task.Async.ofIO (do
      match ← taskCompletion? drainHandle with
      | some () => pure ()
      | none =>
          throw (IO.userError
            "C5 drain: the completed drain handle still probes as pending"))
    let secondRow ← rig.peer.nextRow
    LeanIn.Task.Async.ofIO (do
      match classificationFailure? "C5 first publication" firstPublication expected with
      | some failure => throw (IO.userError failure)
      | none => pure ()
      match classificationFailure? "C5 second publication" secondPublication expected with
      | some failure => throw (IO.userError failure)
      | none => pure ()
      let mut failures : Array String := #[]
      match rowFailure? "C5 Beta" secondRow betaName true with
      | some failure => failures := failures.push failure
      | none => pure ()
      failures := failures ++ (← multiRequestBindingFailures "C5 drain" (← rig.peer.records)
        [(alphaDocument, alphaName), (betaDocument, betaName)])
      unless failures.isEmpty do
        throw (IO.userError (String.intercalate "; " failures.toList))
      let outstanding ← ClientServiceLeanin.Service.outstanding rig.service
      unless outstanding == 0 do
        throw (IO.userError s!"C5 drain: outstanding after drain returned: expected 0, \
          got {outstanding}"))
    let refused ← ClientServiceLeanin.Service.accept rig.service gamma
    LeanIn.Task.Async.ofIO (do
      match refused with
      | .closed => pure ()
      | .accepted _ =>
          throw (IO.userError "C5 drain: the drained service accepted a further operation")
      | .full =>
          throw (IO.userError
            "C5 drain: the drained service refused the further operation as full instead of closed")
      let outstanding ← ClientServiceLeanin.Service.outstanding rig.service
      unless outstanding == 0 do
        throw (IO.userError s!"C5 drain: outstanding after the drained accept refusal: \
          expected 0, got {outstanding}")
      match ← tryPublication rig with
      | some result =>
          throw (IO.userError s!"C5 drain: the refused operation published {describeResult result}")
      | none => pure ()
      let requests ← rig.peer.records
      unless requests.size == 2 do
        throw (IO.userError s!"C5 drain: the drained service contacted the peer for the refused \
          operation: expected 2 recorded requests, got {requests.size}"))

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
  let cancellationOk ← runCase "C4 cancellation of a parked exchange"
    (cancellationCase fixture expected)
  let drainOk ← runCase "C5 drain waits through handlers and publications"
    (drainCase fixture expected)
  if queryOk && mutationOk && refusalOk && cancellationOk && drainOk then
    return 0
  else
    return 1

end ServiceCheck

def main : IO UInt32 := ServiceCheck.runChecks
