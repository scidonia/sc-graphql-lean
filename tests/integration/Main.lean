import GraphQL.Language.Parser
import GraphQL.Protocol.Http
import GraphQL.Response
import Generated
import GeneratedSchema
import Http.Client.Config
import Http.Client.Signer
import Http.Policy.Redirect
import Http.Session
import Http.Wire
import Std.Async
import Std.Sync.Mutex
import TransportStd
import TransportStd.Client

/-!
# GraphQL-over-HTTP end-to-end checks

Actor: a package consumer holding a generated `GetUser` operation, and the generated decoder it
publishes.

Boundary: the public protocol mapping `GraphQL.Protocol.Http.postRequest`, the generated variable
encoder and decoder in `Generated_GetUser`, the standalone client route
`TransportStd.Client.Client.new` → `TransportStd.Client.Client.run` over
`Http.Client.DestinationConfig` with its HTTP/1.1 protocol preference, single-attempt retry
budget, zero-hop redirect limit, and whole-response body bound, and
`GraphQL.Protocol.Http.classifyResponse`. Every exchange runs over loopback TCP against a peer this
check starts on `127.0.0.1`; no public network, DNS, or external service is involved, and every
fixture read is tracked.

Each case prints one line and the run exits nonzero when any case does not hold.
-/

open Lean (Json)
open GraphQL.Response
open GeneratedSchema
open Generated_GetUser

namespace IntegrationCheck

/-! ## Reporting -/

/-- The failed checks of the case in progress. -/
private abbrev Failures := IO.Ref (Array String)

private def fail (failures : Failures) (check detail : String) : IO Unit :=
  failures.modify fun recorded => recorded.push s!"{check}: {detail}"

private def expectTrue (failures : Failures) (check : String) (condition : Bool) : IO Bool :=
  if condition then
    pure true
  else do
    fail failures check "the condition was false"
    pure false

private def expectEq {α : Type} (failures : Failures) (check : String)
    (expected actual : α) [BEq α] [Repr α] : IO Bool :=
  if expected == actual then
    pure true
  else do
    fail failures check s!"expected {repr expected}, got {repr actual}"
    pure false

private def expectBytes (failures : Failures) (check : String)
    (expected actual : ByteArray) : IO Bool :=
  if expected == actual then
    pure true
  else do
    fail failures check
      s!"expected the {expected.size}-octet value, got {actual.size} octets"
    pure false

/-- Whether a decoded envelope's `data` member is absent, without requiring a `Repr` instance for
the decoded value. -/
private def expectDataAbsent {α : Type} (failures : Failures) (check : String)
    (data : Data α) : IO Bool :=
  match data with
  | .absent => pure true
  | .null => do
    fail failures check "data was null"
    pure false
  | .value _ => do
    fail failures check "data was present"
    pure false

/-- Run one case and print exactly one line: its name on success, or its name and the failed
checks on failure. -/
private def runCase (name : String) (body : Failures → IO Bool) : IO Bool := do
  let failures ← IO.mkRef #[]
  let ok ←
    try
      body failures
    catch error => do
      fail failures "the case completes" (toString error)
      pure false
  let recorded ← failures.get
  if ok && recorded.isEmpty then do
    IO.println s!"PASS {name}"
    pure true
  else do
    let detail :=
      if recorded.isEmpty then "the case reported a failure"
      else String.intercalate "; " recorded.toList
    IO.println s!"FAIL {name}: {detail}"
    pure false

/-! ## Request fixtures -/

private def operationFile : String := "fixtures/codegen/get_user.graphql"

private def responseFile : String := "fixtures/codegen/response.json"

private def requestErrorFile : String := "fixtures/integration/request_error.json"

/-- The tracked operation, parsed by the public language entry point. -/
private def loadGetUserDocument : IO GraphQL.Language.Document := do
  let source ← IO.FS.readFile operationFile
  match GraphQL.Language.parse source with
  | .ok document => pure document
  | .error error => throw (IO.userError s!"{operationFile} does not parse: {repr error}")

/-- The canonical text the generated operation's request must carry. -/
private def getUserQueryText : IO String := do
  let document ← loadGetUserDocument
  pure (GraphQL.Language.printDocument document)

/-- The typed variables, encoded only through the generated encoder. -/
private def getUserVariablesWith (withNickname : Bool)
    (limit : GqlPresence Int) : IO Json := do
  let variables : GqlVariables_GetUser :=
    { gql_id := "user-1"
      gql_withNickname := withNickname
      gql_limit := limit
      gql_status := .present (some "active") }
  match GqlEncodeVariables_GetUser variables with
  | .ok json => pure json
  | .error message =>
    throw (IO.userError s!"the generated variable encoder refused the check's variables: {message}")

/-- The primary wire value: `withNickname` true and the defaulted `limit` omitted. -/
private def getUserVariables : IO Json :=
  getUserVariablesWith true .omitted

/-- The generated operation's POST request, mapped only through the public protocol mapping. -/
private def getUserRequestWith (port : Nat) (withNickname : Bool)
    (limit : GqlPresence Int) : IO _root_.Http.Request := do
  let document ← loadGetUserDocument
  let variables ← getUserVariablesWith withNickname limit
  pure <| GraphQL.Protocol.Http.postRequest
    { scheme := "http", host := "127.0.0.1", port := some port, path := "/graphql" }
    { document := document, operationName := some "GetUser", variables := some variables }

private def getUserRequest (port : Nat) : IO _root_.Http.Request :=
  getUserRequestWith port true .omitted

private def parseJsonBytes (bytes : ByteArray) : Except String Json :=
  match String.fromUTF8? bytes with
  | none => .error "the value is not UTF-8"
  | some text =>
    match Json.parse text with
    | .error message => .error s!"the value is not JSON: {message}"
    | .ok json => .ok json

/-- The `variables` object of a transmitted request body. -/
private def requestVariables? (body : ByteArray) : Option Json :=
  match parseJsonBytes body with
  | .error _ => none
  | .ok json => (json.getObjVal? "variables").toOption

private def requestVariablesBool? (body : ByteArray) (name : String) : Option Bool :=
  match requestVariables? body with
  | none => none
  | some variables =>
    (variables.getObjVal? name).toOption.bind fun value => value.getBool?.toOption

/-- Decode a peer response through the generated public decoder. -/
private def decodeResponseBytes (bytes : ByteArray) :
    Except String (Response GqlObject_0) := do
  let json ← parseJsonBytes bytes
  match GqlDecode_GetUser json with
  | .ok response => pure response
  | .error error => throw s!"decode failed at {repr error.path}: {error.message}"

/-- The tracked response with only the `nickname` member removed, so the conditional selection's
omitted case comes from a fresh parsed copy rather than a different fixture. -/
private def responseWithoutNickname : IO ByteArray := do
  let text ← IO.FS.readFile responseFile
  match Json.parse text with
  | .error message => throw (IO.userError s!"{responseFile} is not JSON: {message}")
  | .ok envelope =>
    let data ←
      match envelope.getObjVal? "data" with
      | .ok data => pure data
      | .error _ => throw (IO.userError "the tracked response has no data member")
    let user ←
      match data.getObjVal? "user" with
      | .ok user => pure user
      | .error _ => throw (IO.userError "the tracked response has no data.user member")
    let members ←
      match Json.getObj? user with
      | .ok members => pure members
      | .error message => throw (IO.userError s!"the tracked data.user is not an object: {message}")
    let userWithout := Json.obj (members.erase "nickname")
    let envelopeWithout := envelope.setObjVal! "data" (data.setObjVal! "user" userWithout)
    pure envelopeWithout.compress.toUTF8

/-! ## Loopback peer

The peer owns one listener bound to `127.0.0.1` on an ephemeral port. It records each complete
request and answers it with the case's handler. Accepted connections are shut down after their
response; the listener itself has no close operation in the pinned API, so the peer task is
stopped and the listener is left to the runtime finalizer, as the adapter's own checks do. -/

structure ReceivedRequest where
  method : String
  target : String
  headers : Array (String × String)
  body : ByteArray

private def findHeader? (headers : Array (String × String)) (name : String) : Option String :=
  headers.findSome? fun (headerName, value) =>
    if headerName.toLower == name.toLower then some value else none

private def ReceivedRequest.header? (request : ReceivedRequest) (name : String) : Option String :=
  findHeader? request.headers name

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
    (body : Peer → IO Bool) : IO Bool := do
  let peer ← startPeer handle
  let result ←
    try
      body peer
    catch error => do
      stopPeer peer
      throw error
  stopPeer peer
  pure result

private def fixedHandler (statusLine : String) (headers : Array (String × String))
    (body : ByteArray) : Nat → ReceivedRequest → IO ByteArray :=
  fun _ _ => pure (responseBytes statusLine headers body)

/-- Answer the conditional-nullable case from the request's own typed variables: `withNickname`
true serves the tracked response with `nickname:null`, and false serves the fresh copy with only
`nickname` removed. -/
private def nicknameHandler (withNicknameBody omittedBody : ByteArray) :
    Nat → ReceivedRequest → IO ByteArray :=
  fun _ request =>
    match requestVariablesBool? request.body "withNickname" with
    | some true =>
      pure (responseBytes "200 OK" #[("Content-Type", "application/json")] withNicknameBody)
    | some false =>
      pure (responseBytes "200 OK" #[("Content-Type", "application/json")] omittedBody)
    | none =>
      pure (responseBytes "400 Bad Request" #[("Content-Type", "text/plain")]
        "the peer expected a parsed variables.withNickname boolean".toUTF8)

/-! ## Standalone client -/

private abbrev Client := TransportStd.Client.Client

private abbrev ClientFailure := Http.Session.Failure TransportStd.Client.Error

/-- The destination for the loopback peer: HTTP/1.1, a single attempt, the zero-hop redirect
limit, and the selected whole-response body bound. -/
private def destinationFor (peer : Peer) (maxBodyBytes : Nat := 65536) :
    IO Http.Client.DestinationConfig := do
  let url : _root_.Http.Url :=
    { scheme := "http", host := "127.0.0.1", port := some peer.port, path := "/graphql" }
  match Http.Client.DestinationConfig.ofUrl? url with
  | some destination =>
      pure { destination with
        protocol := .http1
        retry := { maxAttempts := 1 }
        redirectLimits := { maxRedirects := 0 }
        maxBodyBytes := maxBodyBytes }
  | none =>
      throw (IO.userError s!"the loopback URL {url.render} has no canonical destination")

private def newClientAt (destination : Http.Client.DestinationConfig) : IO Client := do
  let config : TransportStd.Client.Config :=
    { destination := destination
      deadline := some (Std.Time.Millisecond.Offset.ofNat 10000)
      connectTimeout := some (Std.Time.Millisecond.Offset.ofNat 5000) }
  match ← TransportStd.Client.Client.new config with
  | .ok client => pure client
  | .error error =>
      throw (IO.userError s!"the standalone client refused the loopback destination: {error}")

/-- Run `body` against one standalone client for `destination`, then close it. A close failure is
recorded as a case failure instead of being discarded. -/
private def withClientAt {α : Type} (failures : Failures)
    (destination : Http.Client.DestinationConfig) (body : Client → IO α) : IO α := do
  let client ← newClientAt destination
  let result ←
    try
      body client
    catch error => do
      let _ ← TransportStd.Client.Client.close client
      throw error
  match ← TransportStd.Client.Client.close client with
  | none => pure result
  | some error => do
    fail failures "the standalone client closes cleanly" (toString error)
    pure result

private def withClient {α : Type} (failures : Failures) (peer : Peer)
    (maxBodyBytes : Nat) (body : Client → IO α) : IO α := do
  withClientAt failures (← destinationFor peer maxBodyBytes) body

private def describeFailure (failure : ClientFailure) : String :=
  match failure with
  | .transport error => s!"transport failure: {error}"
  | .unsupportedLocation location => s!"unsupported Location: {location}"
  | .invalidRetryBudget => "the retry budget forbids the first attempt"
  | .signer error => s!"the signer refused: {Http.Client.SignerFailure.describe error}"

private def describeDecision (decision : Http.Policy.Redirect.Decision) : String :=
  match decision with
  | .follow _ => "follow"
  | .notFollowed (.notRedirect code) => s!"notFollowed notRedirect {code}"
  | .notFollowed (.unsupportedRedirectStatus code) =>
      s!"notFollowed unsupportedRedirectStatus {code}"
  | .notFollowed (.hopLimit limit) => s!"notFollowed hopLimit {limit}"

private def describeClassification
    (classification : GraphQL.Protocol.Http.ResponseClassification) : String :=
  match classification with
  | .graphql status _ _ => s!"graphql {status.code}"
  | .httpFailure status mediaType =>
    s!"httpFailure {status.code} ({repr mediaType})"
  | .malformed status _ message => s!"malformed {status.code}: {message}"

/-! ## Case helpers -/

private def expectBodyMember (failures : Failures) (body : ByteArray) (name : String)
    (expected : Json) : IO Bool :=
  match parseJsonBytes body with
  | .error message => do
    fail failures s!"the request body carries the {name} member" message
    pure false
  | .ok json =>
    match json.getObjVal? name with
    | .error _ => do
      fail failures s!"the request body carries the {name} member" s!"no {name} member was found"
      pure false
    | .ok actual =>
      if actual == expected then
        pure true
      else do
        fail failures s!"the request body's {name} member"
          s!"was {actual.compress}, expected {expected.compress}"
        pure false

private def expectRequestHeader (failures : Failures) (request : ReceivedRequest)
    (name expected : String) : IO Bool :=
  match request.header? name with
  | none => do
    fail failures s!"the request carries a {name} header" "the header was absent"
    pure false
  | some actual =>
    let check := s!"the request's {name} header"
    expectEq failures check expected actual

/-- A member of the transmitted `variables` object. -/
private def expectVariablesMember (failures : Failures) (body : ByteArray) (name : String)
    (expected : Json) : IO Bool :=
  match requestVariables? body with
  | none => do
    fail failures s!"the transmitted variables carry {name}" "the variables object was absent"
    pure false
  | some variables =>
    match variables.getObjVal? name with
    | .error _ => do
      fail failures s!"the transmitted variables carry {name}" s!"no {name} member was found"
      pure false
    | .ok actual =>
      if actual == expected then
        pure true
      else do
        fail failures s!"the transmitted variables carry {name}"
          s!"was {actual.compress}, expected {expected.compress}"
        pure false

/-- The absence of a member from the transmitted `variables` object. -/
private def expectVariablesAbsent (failures : Failures) (body : ByteArray)
    (name : String) : IO Bool :=
  match requestVariables? body with
  | none => do
    fail failures s!"the transmitted variables omit {name}" "the variables object was absent"
    pure false
  | some variables =>
    match variables.getObjVal? name with
    | .error _ => pure true
    | .ok actual => do
      fail failures s!"the transmitted variables omit {name}"
        s!"{name} was {actual.compress}"
      pure false

/-- One bounded exchange against a peer serving `recorded` for every request. -/
private def runFixedExchange (failures : Failures) (recorded : ByteArray)
    (body : Peer → _root_.Http.Request → _root_.Http.Response → IO Bool) : IO Bool :=
  withPeer (fixedHandler "200 OK" #[("Content-Type", "application/json")] recorded) fun peer => do
    let request ← getUserRequest peer.port
    withClient failures peer 65536 fun client => do
      match ← TransportStd.Client.Client.run client request with
      | .error failure => do
        fail failures "the bounded exchange returns the recorded response"
          (describeFailure failure)
        pure false
      | .ok response => body peer request response

/-- The public request mapping and the generated encoder bind the request the peer receives. -/
def checkRequestConstruction : IO Bool :=
  runCase "bounded round-trip: postRequest→query/variables" fun failures => do
    let recorded ← IO.FS.readFile responseFile
    runFixedExchange failures recorded.toUTF8 fun peer request response => do
      let expectedQuery ← getUserQueryText
      let expectedVariables ← getUserVariables
      let received ← peer.records
      let statusOk ← expectEq failures "the returned status is 200" 200 response.status.code
      let bodyOk ← expectBytes failures "the returned body is the tracked response"
        recorded.toUTF8 response.body
      let countOk ← expectEq failures "the peer received exactly one request" 1 received.size
      match received[0]? with
      | none => do
        fail failures "the peer received the generated request" "no request was recorded"
        pure (statusOk && bodyOk && countOk)
      | some sent => do
        let methodOk ← expectEq failures "the request method is POST" "POST" sent.method
        let targetOk ← expectEq failures "the request target is /graphql" "/graphql" sent.target
        let contentTypeOk ← expectRequestHeader failures sent "Content-Type" "application/json"
        let acceptOk ← expectRequestHeader failures sent "Accept"
          GraphQL.Protocol.Http.acceptPreference
        let expectedHost := s!"127.0.0.1:{peer.port}"
        let hostOk ← expectRequestHeader failures sent "Host" expectedHost
        let bytesOk ← expectBytes failures
          "the request body is the public mapping's serialized GetUser request"
          request.body sent.body
        let queryOk ← expectBodyMember failures sent.body "query" (Json.str expectedQuery)
        let variablesOk ← expectBodyMember failures sent.body "variables" expectedVariables
        let withNicknameOk ← expectVariablesMember failures sent.body "withNickname" (Json.bool true)
        pure (statusOk && bodyOk && countOk && methodOk && targetOk && contentTypeOk && acceptOk
          && hostOk && bytesOk && queryOk && variablesOk && withNicknameOk)

/-- The generated encoder omits the defaulted `limit` variable from the wire, with an affirmative
control using the same detector. -/
def checkOmittedDefaultedLimitOnWire : IO Bool :=
  runCase "omitted_defaulted_limit_on_wire" fun failures => do
    let recorded ← IO.FS.readFile responseFile
    runFixedExchange failures recorded.toUTF8 fun peer _request response => do
      let statusOk ← expectEq failures "the returned status is 200" 200 response.status.code
      let received ← peer.records
      match received[0]? with
      | none => do
        fail failures "the omitted limit is absent from the transmitted variables"
          "no request was recorded"
        pure false
      | some sent => do
        let limitAbsentOk ← expectVariablesAbsent failures sent.body "limit"
        let controlVariables ← getUserVariablesWith true (.present 10)
        let controlBody := (Json.mkObj [("variables", controlVariables)]).compress.toUTF8
        let controlOk ← expectVariablesMember failures controlBody "limit" (Json.num (10 : Int))
        pure (statusOk && limitAbsentOk && controlOk)

/-- Pure assertion helpers for the decoded envelopes. -/
private def expectPure (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

private def expectEqPure {α : Type} [BEq α] [Repr α] (expected actual : α)
    (message : String) : Except String Unit :=
  if expected == actual then
    .ok ()
  else
    .error s!"{message}: expected {repr expected}, got {repr actual}"

private def requireSome {α : Type} (value : Option α) (message : String) :
    Except String α :=
  match value with
  | some value => .ok value
  | none => .error message

private def requireValue {α : Type} : Data α → Except String α
  | .value value => .ok value
  | .absent => .error "data decoded to absent"
  | .null => .error "data decoded to null"

private def expectedPartialPath : Path :=
  #[PathSegment.field "user", PathSegment.field "friends", PathSegment.index 1]

/-- `alias_fragment_binding`: the fragment-merged alias is the response key's value, not the
unselected field-name decoy, and the merged friend keeps both of its selections. -/
private def verifyAliasBinding (envelope : Response GqlObject_0) : Except String Unit := do
  let root ← requireValue envelope.data
  let user ← requireSome root.gql_user "user decoded to null"
  expectEqPure "user-1" user.gql_id "the decoded user id"
  expectEqPure "alias-ada" user.gql_displayName "alias_fragment_binding: the aliased displayName"
  expectPure (user.gql_displayName != "schema-name-decoy")
    "alias_fragment_binding: the decoder read the name decoy instead of the aliased response key"
  let friends ← requireSome user.gql_friends "friends decoded to null"
  let firstSlot ← requireSome friends[0]? "friends[0] is absent"
  let first ← requireSome firstSlot "friends[0] decoded to null"
  expectEqPure "friend-1" first.gql_id
    "alias_fragment_binding: the merged friend retains its direct gql_id"
  expectEqPure "friend-alias" first.gql_displayName
    "alias_fragment_binding: the merged friend retains the fragment-selected gql_displayName"

/-- `partial_data_indexed_error`: the partial data is retained and the error path is the exact
typed `user.friends[1]`. -/
private def verifyPartialData (envelope : Response GqlObject_0) : Except String Unit := do
  let root ← requireValue envelope.data
  let user ← requireSome root.gql_user "partial data lost the user"
  let friends ← requireSome user.gql_friends "partial data lost the friends list"
  let firstSlot ← requireSome friends[0]? "partial data lost the first friend element"
  let _ ← requireSome firstSlot "partial data lost the first friend value"
  let error ← requireSome envelope.errors[0]? "the tracked response carries no error"
  expectEqPure expectedPartialPath error.path
    "partial_data_indexed_error: the typed error path is user.friends[1]"
  expectEqPure "friend at index 1 is unavailable" error.message
    "partial_data_indexed_error: the error message"

/-- The present-null half of `conditional_nullable_presence`. -/
private def verifyPresentNull (envelope : Response GqlObject_0) : Except String Unit := do
  let root ← requireValue envelope.data
  let user ← requireSome root.gql_user "user decoded to null"
  expectEqPure (GqlPresence.present (none : Option String)) user.gql_nickname
    "conditional_nullable_presence: true must decode the present null nickname"

/-- The omitted half of `conditional_nullable_presence`. -/
private def verifyOmitted (envelope : Response GqlObject_0) : Except String Unit := do
  let root ← requireValue envelope.data
  let user ← requireSome root.gql_user "user decoded to null"
  expectEqPure (GqlPresence.omitted : GqlPresence (Option String)) user.gql_nickname
    "conditional_nullable_presence: false must decode the omitted nickname"

private def expectExcept (failures : Failures) (check : String)
    (result : Except String Unit) : IO Bool :=
  match result with
  | .ok () => pure true
  | .error message => do
    fail failures check message
    pure false

private def expectDecoded (failures : Failures) (check : String) (bytes : ByteArray)
    (verify : Response GqlObject_0 → Except String Unit) : IO Bool :=
  match decodeResponseBytes bytes with
  | .error message => do
    fail failures check message
    pure false
  | .ok envelope => expectExcept failures check (verify envelope)

/-- `alias_fragment_binding` over the tracked response the peer returns. -/
def checkAliasFragmentBinding : IO Bool :=
  runCase "alias_fragment_binding" fun failures => do
    let recorded ← IO.FS.readFile responseFile
    runFixedExchange failures recorded.toUTF8 fun peer _request response => do
      let received ← peer.records
      let countOk ← expectEq failures "the peer received exactly one request" 1 received.size
      let decodeOk ← expectDecoded failures
        "the generated decoder accepts the tracked response and its alias" response.body
        verifyAliasBinding
      pure (countOk && decodeOk)

/-- `partial_data_indexed_error` over the tracked response the peer returns. -/
def checkPartialDataIndexedError : IO Bool :=
  runCase "partial_data_indexed_error" fun failures => do
    let recorded ← IO.FS.readFile responseFile
    runFixedExchange failures recorded.toUTF8 fun peer _request response => do
      let received ← peer.records
      let countOk ← expectEq failures "the peer received exactly one request" 1 received.size
      let decodeOk ← expectDecoded failures
        "the generated decoder retains the partial data and its indexed error" response.body
        verifyPartialData
      pure (countOk && decodeOk)

/-- `conditional_nullable_presence`: two sequential bounded calls to the same peer through one
client, whose handler parses the transmitted `variables.withNickname`. -/
def checkConditionalNullablePresence : IO Bool :=
  runCase "conditional_nullable_presence" fun failures => do
    let recorded ← IO.FS.readFile responseFile
    let omitted ← responseWithoutNickname
    withPeer (nicknameHandler recorded.toUTF8 omitted) fun peer => do
      withClient failures peer 65536 fun client => do
        let trueRequest ← getUserRequestWith peer.port true .omitted
        let trueOutcome ← TransportStd.Client.Client.run client trueRequest
        let afterTrue ← peer.records
        let trueCountOk ← expectEq failures "the withNickname=true call sends exactly one request"
          1 afterTrue.size
        let trueWireOk ←
          match afterTrue[0]? with
          | some sent => do
            let nicknameOk ← expectVariablesMember failures sent.body "withNickname" (Json.bool true)
            let limitOk ← expectVariablesAbsent failures sent.body "limit"
            pure (nicknameOk && limitOk)
          | none => do
            fail failures "the withNickname=true call transmits its typed variables"
              "no request was recorded"
            pure false
        match trueOutcome with
        | .error failure => do
          fail failures "the withNickname=true bounded call returns the tracked response"
            (describeFailure failure)
          pure false
        | .ok trueResponse => do
          let trueDecodeOk ← expectDecoded failures
            "the generated decoder reads the present null nickname" trueResponse.body
            verifyPresentNull
          let falseRequest ← getUserRequestWith peer.port false .omitted
          let falseOutcome ← TransportStd.Client.Client.run client falseRequest
          let afterFalse ← peer.records
          let falseDeltaOk ← expectEq failures
            "the withNickname=false call adds exactly one request" 2 afterFalse.size
          let falseWireOk ←
            match afterFalse[1]? with
            | some sent => do
              let nicknameOk ← expectVariablesMember failures sent.body "withNickname" (Json.bool false)
              let limitOk ← expectVariablesAbsent failures sent.body "limit"
              pure (nicknameOk && limitOk)
            | none => do
              fail failures "the withNickname=false call transmits its typed variables"
                "no second request was recorded"
              pure false
          match falseOutcome with
          | .error failure => do
            fail failures "the withNickname=false bounded call returns the nickname-omitted copy"
              (describeFailure failure)
            pure false
          | .ok falseResponse => do
            let falseDecodeOk ← expectDecoded failures
              "the generated decoder reads the omitted nickname" falseResponse.body
              verifyOmitted
            pure (trueCountOk && trueWireOk && trueDecodeOk && falseDeltaOk && falseWireOk
              && falseDecodeOk)

/-- The modern media type keeps a 4xx request-error envelope as a GraphQL result, and the
generated decoder reads its absent data and error. -/
def checkGraphqlRequestError : IO Bool :=
  runCase "classifyResponse: a modern-media-type 4xx envelope is GraphQL and decodes without data"
    fun failures => do
      let fixture ← IO.FS.readFile requestErrorFile
      let expectedMessage := "Cannot query field \"user\" on type \"Query\"."
      withPeer (fixedHandler "400 Bad Request"
          #[("Content-Type", GraphQL.Protocol.Http.graphqlResponseMediaType)] fixture.toUTF8)
        fun peer => do
          let request ← getUserRequest peer.port
          withClient failures peer 65536 fun client => do
            match ← TransportStd.Client.Client.run client request with
            | .error failure => do
              fail failures "the 4xx response is returned as a GraphQL result"
                (describeFailure failure)
              pure false
            | .ok response => do
              let statusOk ← expectEq failures "the returned status is 400" 400 response.status.code
              match GraphQL.Protocol.Http.classifyResponse response with
              | .graphql status mediaType envelope => do
                let classifiedStatusOk ← expectEq failures "the classified status is 400" 400
                  status.code
                let mediaTypeOk ← expectEq failures "the classified media type is modern GraphQL"
                  GraphQL.Protocol.Http.ResponseMediaType.graphqlResponse mediaType
                let dataOk ← expectDataAbsent failures "the classified envelope has absent data"
                  envelope.data
                let expectedErrors := envelope.errors[0]?.map fun error => error.message
                let messageOk ← expectEq failures "the classified envelope carries the error"
                  (some expectedMessage) expectedErrors
                match decodeResponseBytes response.body with
                | .error message => do
                  fail failures "the generated decoder accepts the 4xx envelope" message
                  pure false
                | .ok decoded => do
                  let decodedDataOk ← expectDataAbsent failures
                    "the generated decoder reports absent data" decoded.data
                  let decodedErrors := decoded.errors[0]?.map fun error => error.message
                  let decodedMessageOk ← expectEq failures
                    "the generated decoder reports the error" (some expectedMessage) decodedErrors
                  pure (statusOk && classifiedStatusOk && mediaTypeOk && dataOk && messageOk
                    && decodedDataOk && decodedMessageOk)
              | classification => do
                fail failures "the 4xx is a GraphQL classification, not an HTTP failure"
                  (describeClassification classification)
                pure false

private def targetUrl (port : Nat) : _root_.Http.Url :=
  { scheme := "http", host := "127.0.0.1", port := some port, path := "/target" }

/-- The peer's redirect scenario: `/graphql` answers `302 Found` with a `Location` for
`/target`, and `/target` answers `200 OK` with a detectable body. -/
private def redirectScenarioHandler : Nat → ReceivedRequest → IO ByteArray :=
  fun port request =>
    if request.target == "/target" then
      pure (responseBytes "200 OK" #[("Content-Type", "text/plain")] "target-hit".toUTF8)
    else
      pure (responseBytes "302 Found"
        #[("Location", s!"http://127.0.0.1:{port}/target")] ByteArray.empty)

/-- The peer's zero-hop destination denies the redirect: the returned response is the peer's 302
with its raw `Location`, the peer records exactly one POST to `/graphql` and no `/target`
request, the destination configures `redirectLimits := { maxRedirects := 0 }`, and the pure
`Http.Policy.Redirect.decide` on the actual request, status, and target destination reports
`.notFollowed (.hopLimit 0)`. -/
def checkRedirectNotFollowed : IO Bool :=
  runCase "redirectLimits: a 302 is not followed at the zero hop limit"
    fun failures => do
      withPeer redirectScenarioHandler fun peer => do
        let request ← getUserRequest peer.port
        let destination ← destinationFor peer
        let limitOk ← expectEq failures
          "the destination configures the zero-hop redirect limit"
          ({ maxRedirects := 0 } : Http.Policy.Redirect.Limits) destination.redirectLimits
        withClientAt failures destination fun client => do
          let outcome ← TransportStd.Client.Client.run client request
          let received ← peer.records
          match outcome with
          | .error failure => do
            fail failures "the redirect response is returned" (describeFailure failure)
            pure false
          | .ok response => do
            let statusOk ← expectEq failures "the returned status is 302" 302 response.status.code
            let expectedLocation := s!"http://127.0.0.1:{peer.port}/target"
            let locationOk ←
              match response.header? "Location" with
              | some actual =>
                expectEq failures "the returned Location is the peer's value" expectedLocation actual
              | none => do
                fail failures "the returned response carries a Location" "the header was absent"
                pure false
            let countOk ← expectEq failures "the peer received exactly one request" 1
              received.size
            let postOk ←
              match received[0]? with
              | some sent =>
                expectEq failures "the one peer request is the GetUser POST"
                  ("POST", "/graphql") (sent.method, sent.target)
              | none => do
                fail failures "the one peer request is the GetUser POST"
                  "no request was recorded"
                pure false
            let targetFreeOk ← expectTrue failures "the redirect target was not contacted"
              (!received.any fun request => request.target == "/target")
            let decision := Http.Policy.Redirect.decide
              { maxRedirects := 0 } 0 request response.status (targetUrl peer.port)
            let decisionOk ←
              match decision with
              | .notFollowed (.hopLimit limit) =>
                expectEq failures "the redirect is not followed at the zero hop limit" 0 limit
              | other => do
                fail failures "the redirect is not followed at the zero hop limit"
                  s!"the policy decided {describeDecision other}"
                pure false
            pure (statusOk && locationOk && countOk && postOk && targetFreeOk && decisionOk
              && limitOk)

/-- The positive control for the redirect case's target detector: the same peer handler and
request log record a direct request to `/target` as a real hit. -/
def checkRedirectTargetDetectorControl : IO Bool :=
  runCase "redirect target detector positive control" fun failures => do
    withPeer redirectScenarioHandler fun peer => do
      let request : _root_.Http.Request := { method := .get, url := targetUrl peer.port }
      withClient failures peer 65536 fun client => do
        let outcome ← TransportStd.Client.Client.run client request
        let received ← peer.records
        let countOk ← expectEq failures "the positive control sends exactly one request" 1
          received.size
        let targetOk ←
          match received[0]? with
          | some sent =>
            expectEq failures "the detector records the control request's target" "/target"
              sent.target
          | none => do
            fail failures "the detector records the control request's target"
              "no request was recorded"
            pure false
        match outcome with
        | .error failure => do
          fail failures "the positive control reaches the target" (describeFailure failure)
          pure false
        | .ok response => do
          let statusOk ← expectEq failures "the positive control returns 200" 200
            response.status.code
          let bodyOk ← expectBytes failures "the positive control returns the target body"
            "target-hit".toUTF8 response.body
          pure (countOk && targetOk && statusOk && bodyOk)

/-- The over-limit control: a body one octet above the selected bound is refused with the typed
bound failure naming that bound, so the same route that returned the recorded response above
really enforces its limit. -/
def checkOverLimitBody : IO Bool :=
  runCase "the bounded route refuses an over-limit response body at the selected bound"
    fun failures => do
      let limit := 512
      let oversized := ByteArray.mk (Array.replicate (limit + 1) 0x41)
      withPeer (fixedHandler "200 OK" #[("Content-Type", "application/json")] oversized)
        fun peer => do
          let request ← getUserRequest peer.port
          withClient failures peer limit fun client => do
            let outcome ← TransportStd.Client.Client.run client request
            match outcome with
            | .error (.transport (.transport (.protocolFailed (.wire (.bodyTooLarge carried))))) =>
              expectEq failures "the refusal names the selected body bound" limit carried
            | .error failure => do
              fail failures "the over-limit response is refused with the typed body bound"
                (describeFailure failure)
              pure false
            | .ok response => do
              fail failures "the over-limit response is refused with the typed body bound"
                s!"the body was accepted with {response.body.size} octets"
              pure false

end IntegrationCheck

open IntegrationCheck

def main : IO UInt32 := do
  let mut ok := true
  ok := (← checkRequestConstruction) && ok
  ok := (← checkOmittedDefaultedLimitOnWire) && ok
  ok := (← checkAliasFragmentBinding) && ok
  ok := (← checkPartialDataIndexedError) && ok
  ok := (← checkConditionalNullablePresence) && ok
  ok := (← checkGraphqlRequestError) && ok
  ok := (← checkRedirectNotFollowed) && ok
  ok := (← checkRedirectTargetDetectorControl) && ok
  ok := (← checkOverLimitBody) && ok
  pure (if ok then 0 else 1)
