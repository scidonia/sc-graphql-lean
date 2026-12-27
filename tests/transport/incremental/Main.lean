import GraphQL.Incremental
import GraphQL.Language.Parser
import GraphQL.Protocol.Http
import GraphQL.Protocol.Multipart
import GraphQL.Response
import Http.Session
import Http.Value
import Lean
import LeanIn.Runtime.Basic
import LeanIn.Runtime.Clock
import LeanIn.Runtime.Io
import LeanIn.Sched.Executor
import LeanIn.Task.Basic
import TransportLeanin
import TransportLeanin.Client

/-!
# GraphQL multipart incremental transport checks

Actor: a Lean package consumer driving the LeanIn client stream facade directly —
`TransportLeanin.Client.Client.openStream` with `.streaming` and `StreamHandle.next?` — over a
request built by `GraphQL.Protocol.Multipart.postRequest`, and feeding each response body piece
to `GraphQL.Protocol.Multipart.Reader.feed` as it arrives, then closing the body with
`Reader.finish`, classifying the response head with `Multipart.classifyResponse`, and folding the
decoded payloads with `Multipart.merge`.

Boundary: the public multipart reader, mapping, classification, and merge surface over the
caller-owned LeanIn client stream facade, driven against a loopback HTTP peer this check starts
on `127.0.0.1`. The peer is transport-only: it parses each request structurally, reports the
method, target, headers, and body it read, and serves a scripted multipart/mixed response — for
INC1 the body is written in small pieces with delays so the client delivers it as several
separate read pieces, and for INC2 the peer closes the connection after the first part without the
closing delimiter. This check parses those rows and binds its assertions to the parsed request,
never to text it merely observes passing, and it feeds every delivered `.data` piece into the
reader as it arrives.

Each case prints one result and the run exits nonzero when any case does not hold. Every case
runs on a fresh executor whose carrier threads are running for the driver's lifetime; the driver
opens one HTTP/1.1 `.streaming` exchange, drains its head, data pieces, trailers, end, and
terminal response, cancels the handle on a failed drain, and closes the client through an
unpinned task while the carriers are still running. The clock is read for the local monotonic
watchdog, by the client's own exchange bounds, and by each case's exchange-elapsed bound. The
client is configured with `connection.protocol := .http1` and a 5000 ms connect timeout, and each
exchange receives fresh controls with a 10000 ms absolute deadline and 10000 ms per-read bound, so
a stalled exchange returns its typed failure rather than holding the case; the case asserts the
whole exchange finishes inside that 10000 ms budget. The peer-row watchdog covers the compiled
peer's port row and every later reported row of the case for 60000 ms, while compilation has its
own 60000 ms bound. When the watchdog expires it stops and reaps whatever that case has started
and gives the case a bounded window to settle; a stop, reap, or temporary removal it cannot
confirm is reported, and the run stops there instead of starting another case, so a miss cannot
leave a process behind or race a later case. No public network, DNS, or external service is
involved.

Run one case with its name, or every case with no argument:
  transport-incremental-check [INC1|INC2]
-/

open Lean (Json)
open GraphQL.Protocol.Multipart

namespace TransportIncrementalCheck

abbrev CheckExecutor := LeanIn.Runtime.Executor 256

/-! ## Reporting -/

/-- The phrase every peer-output setup timeout carries, so the suite can tell an unrunnable
harness from a case whose assertion failed. -/
private def setupTimeoutMarker : String := "harness/setup timeout"

/-- A setup timeout is thrown as `IO.Error.timeExpired` and carries the marker, so `runCase`
re-raises it instead of reporting it as a case assertion failure. -/
private def isSetupTimeout (error : IO.Error) : Bool :=
  match error with
  | .timeExpired _ details => details.contains setupTimeoutMarker
  | _ => false

/-- Run one case body and print exactly one `PASS` or `FAIL` row. The body stops at its own first
failed assertion, so a `FAIL` row names the assertion that did not hold. A setup timeout is not an
assertion failure: it is re-raised so the run stops before a later case can start. -/
private def runCase (name : String) (body : IO Unit) : IO Bool := do
  try
    body
    IO.println s!"PASS {name}"
    pure true
  catch error => do
    if isSetupTimeout error then
      throw error
    IO.println s!"FAIL {name}: {error}"
    pure false

private def expectEq {α : Type} [BEq α] [Repr α] (detail : String) (expected actual : α) :
    IO Unit :=
  unless expected == actual do
    throw (IO.userError s!"{detail}: expected {repr expected}, got {repr actual}")

/-- Join a list of cleanup failures for one report line. -/
private def describeFailures (failures : Array String) : String :=
  String.intercalate "; " failures.toList

/-- Render the three states of a response's top-level data member. JSON values are rendered as
their compact text because the JSON type carries no `Repr` instance. -/
private def renderData : GraphQL.Response.Data Json → String
  | .absent => "absent"
  | .null => "null"
  | .value json => json.compress

/-- Render a merge state for a failed assertion: the document, the accumulated errors, the
retained extensions, and whether further payloads were expected. -/
private def renderState (state : GraphQL.Incremental.MergeState) : String :=
  let extensions :=
    match state.extensions with
    | some json => json.compress
    | none => "none"
  String.join
    [ "{ data := ", renderData state.data
    , ", errors := ", reprStr state.errors
    , ", extensions := ", extensions
    , ", hasNext := ", if state.hasNext then "true" else "false"
    , " }" ]

/-- Assert two parsed JSON values are the same document. -/
private def expectJson (detail : String) (expected actual : Json) : IO Unit :=
  unless expected == actual do
    throw (IO.userError s!"{detail}: expected {expected.compress}, got {actual.compress}")

/-- Assert two top-level data states are the same document. -/
private def expectData (detail : String) (expected actual : GraphQL.Response.Data Json) :
    IO Unit :=
  unless expected == actual do
    throw (IO.userError s!"{detail}: expected {renderData expected}, got {renderData actual}")

/-- Assert two merge states are the same accumulated document. -/
private def expectState (detail : String)
    (expected actual : GraphQL.Incremental.MergeState) : IO Unit :=
  unless expected == actual do
    throw (IO.userError s!"{detail}: expected {renderState expected}, got {renderState actual}")

/-- Render one decoded payload for a failed assertion, since the payload types carry no `Repr`
instance. -/
private def describePayload : Payload → String
  | .initial payload => s!"initial(hasNext={payload.hasNext}, errors={payload.errors.size})"
  | .subsequent payload =>
    s!"subsequent(entries={payload.incremental.size}, errors={payload.errors.size}, hasNext={payload.hasNext})"

/-- Render a payload sequence for a failed assertion. -/
private def describePayloads (payloads : Array Payload) : String :=
  "[" ++ String.intercalate ", " (payloads.toList.map describePayload) ++ "]"

/-- Remove a peer's temporary build directory, returning the failure instead of discarding it. -/
private def removeTempReporting (tempDir : System.FilePath) : IO (Array String) := do
  try
    IO.FS.removeDirAll tempDir
    pure #[]
  catch error =>
    pure #[s!"remove the peer's temporary directory: {error}"]

/-- Cleanup is finished only when every step is confirmed. A step that could not be confirmed is
reported and the whole run stops before any later case can start, so a leftover process or
temporary directory cannot race the next case. -/
private def requireCleanup (label : String) (failures : Array String) : IO Unit := do
  unless failures.isEmpty do
    IO.eprintln s!"{label}: cleanup could not be confirmed \
      ({describeFailures failures}); aborting the run before any later case starts"
    IO.Process.exit 1

/-! ## Process bounds -/

/-- How long a stopped process may take to exit. A correct peer exits at once. -/
private def settleBound : Nat := 10000

/-- Poll a spawned process until it exits or `deadline` passes. -/
private def awaitExit (tryWait : IO (Option UInt32)) (deadline : Nat) : IO (Option UInt32) := do
  let mut exit? : Option UInt32 := none
  while exit?.isNone do
    match ← tryWait with
    | some code => exit? := some code
    | none =>
      if (← IO.monoMsNow) ≥ deadline then
        return exit?
      else
        IO.sleep 5
  pure exit?

/-- Await a task only up to `millis`; `none` means it did not settle. -/
private def awaitTask {α : Type} (millis : Nat) (task : Task α) : IO (Option α) := do
  let deadline := (← IO.monoMsNow) + millis
  let mut finished := false
  while !finished && (← IO.monoMsNow) < deadline do
    match ← IO.getTaskState task with
    | .finished => finished := true
    | _ => IO.sleep 5
  if finished then
    pure (some (← IO.wait task))
  else
    pure none

/-- Stop a child and reap it, or report why that could not be confirmed. A child whose status
query already reported it exited is reaped and needs no signal. A failed signal is not proof the
child is gone: its status is queried again, and a status that reports an exit ends the stop without
a second wait on the same pid. Every failure to confirm the exit, stop, or reap is returned instead
of discarded. -/
private def stopAndReap {cfg : IO.Process.StdioConfig} (what : String)
    (child : IO.Process.Child cfg) : IO (Array String) := do
  let initial : Except String (Option UInt32) ←
    try
      pure (.ok (← child.tryWait))
    catch error =>
      pure (.error s!"check whether {what} had already exited: {error}")
  match initial with
  | .error failure => pure #[failure]
  | .ok (some _) => pure #[]
  | .ok none => do
    let signalFailure : Option String ←
      try
        child.kill
        pure none
      catch error =>
        pure (some s!"stop {what}: {error}")
    let reaped : Except String (Option UInt32) ←
      try
        pure (.ok (← awaitExit child.tryWait ((← IO.monoMsNow) + settleBound)))
      catch error =>
        pure (.error s!"reap {what}: {error}")
    match reaped with
    | .error failure => pure #[failure]
    | .ok (some _) => pure #[]
    | .ok none =>
      match signalFailure with
      | some failure => pure #[s!"{failure}; {what} had not exited within {settleBound} ms"]
      | none => pure #[s!"{what} had not exited within {settleBound} ms after it was stopped"]

/-! ## The loopback peer -/

/-- The tracked peer source, found from the repository root or from the check package. -/
private def locatePeerSource : IO System.FilePath := do
  let cwd ← IO.currentDir
  let candidates : Array System.FilePath := #[
    cwd / "fixtures" / "transport" / "incremental" / "peer.c",
    cwd / ".." / ".." / ".." / "fixtures" / "transport" / "incremental" / "peer.c",
    cwd / ".." / ".." / "fixtures" / "transport" / "incremental" / "peer.c",
    cwd / ".." / "fixtures" / "transport" / "incremental" / "peer.c" ]
  let mut found : Option System.FilePath := none
  for candidate in candidates do
    if found.isNone && (← System.FilePath.pathExists candidate) then
      found := some candidate
  match found with
  | some source => pure source
  | none => throw (IO.userError s!"the loopback peer source was not found from {cwd}")

/-- Read one line from a pipe one byte at a time, so a read cannot pass the newline. -/
private def readLineFrom (handle : IO.FS.Handle) (limit : Nat) : IO String := do
  let mut bytes : Array UInt8 := #[]
  let mut go := true
  while go && bytes.size < limit do
    let chunk ← handle.read 1
    if chunk.size == 0 then
      go := false
    else if chunk.get! 0 == 10 then
      go := false
    else
      bytes := bytes.push (chunk.get! 0)
  pure (String.fromUTF8? (ByteArray.mk bytes) |>.getD "")

/-- One started peer: its ephemeral port and its next reported row. -/
private structure Peer where
  port : Nat
  nextLine : IO String

/-- The peer-output watchdog budget for a case's peer rows. One deadline spans the initial `PORT`
row and every later row of that case; a correct local exchange finishes well inside it. -/
private def peerOperationMillis : Nat := 60000

/-- The distinct failure the peer-output watchdog reports. It names the confirmed peer cleanup and
the read task's settlement, and `runCase` re-raises it as a setup failure rather than a case
assertion red. -/
private def peerReadTimeout (label : String) (millis : Nat)
    (cleanup settle : String) : IO.Error :=
  .timeExpired 0 s!"{label}: {setupTimeoutMarker}: the peer-output read did not finish within \
    {millis} ms; {cleanup}; {settle}"

/-- Run one peer-output line read under a shared monotonic deadline. The read runs in a task so the
calling thread can stop the peer when the deadline expires; the task is then joined within
`settleBound`, and the setup failure reports whether the peer was stopped and reaped and whether
the blocked read settled. -/
private def boundedReadLine (label : String) (millis : Nat) (deadline : Nat)
    (stop : IO (Array String)) (onTimeout : IO Unit) (handle : IO.FS.Handle) (limit : Nat) :
    IO String := do
  let task ← IO.asTask (readLineFrom handle limit)
  let mut finished := false
  while !finished && (← IO.monoMsNow) < deadline do
    match ← IO.getTaskState task with
    | .finished => finished := true
    | _ => IO.sleep 5
  if finished then
    match ← IO.wait task with
    | .ok row => pure row
    | .error error => throw error
  else do
    onTimeout
    let failures ← stop
    let cleanup :=
      if failures.isEmpty then "the peer was stopped and reaped"
      else s!"the peer cleanup could not be confirmed ({describeFailures failures})"
    let settle ←
      match ← awaitTask settleBound task with
      | some (.ok _) => pure "the blocked read task settled"
      | some (.error error) => pure s!"the blocked read task failed: {error}"
      | none => pure s!"the blocked read task did not settle within {settleBound} ms"
    throw (peerReadTimeout label millis cleanup settle)

/-- Compile the tracked peer into a temporary directory, start it in `mode`, and run `body`. The
peer binds only `127.0.0.1`. Compilation has its own 60000 ms bound; the case's `millis` deadline
spans the `PORT` row and every later peer row the body reads. The body runs on the calling thread
and drives its own executor and carrier threads for the case. A peer-output timeout stops and
reaps the peer, settles the blocked read task within `settleBound`, and raises the distinct setup
timeout; a stop, reap, or removal that could not be confirmed aborts the run instead of racing a
later case. -/
private def withPeer (label : String) (mode : String)
    (body : Peer → IO Unit) (millis : Nat := peerOperationMillis) : IO Unit := do
  let source ← locatePeerSource
  let tempDir ← IO.FS.createTempDir
  let executable := tempDir / "graphql-incremental-peer"
  let cc ←
    try
      IO.Process.spawn {
        cmd := "cc"
        args := #["-O2", "-std=c11", "-Wall", "-Wextra",
          "-o", executable.toString, source.toString]
        stdin := .null
        stdout := .null
        stderr := .piped
        setsid := true }
    catch error => do
      requireCleanup label (← removeTempReporting tempDir)
      throw (IO.userError s!"cc could not be started for the loopback peer: {error}")
  let ccStderr ← IO.asTask cc.stderr.readToEnd
  let compileDeadline := (← IO.monoMsNow) + 60000
  let compileOutcome : Except String (Option UInt32) ←
    try
      pure (.ok (← awaitExit cc.tryWait compileDeadline))
    catch error =>
      pure (.error (toString error))
  match compileOutcome with
  | .error failure => do
      requireCleanup label ((← stopAndReap "cc" cc) ++ (← removeTempReporting tempDir))
      throw (IO.userError s!"{label}: polling the compiler's status failed: {failure}")
  | .ok none => do
      requireCleanup label ((← stopAndReap "cc" cc) ++ (← removeTempReporting tempDir))
      match ← awaitTask settleBound ccStderr with
      | none => do
          IO.eprintln s!"{label}: the compiler did not settle within {settleBound} ms; \
            aborting the run"
          IO.Process.exit 1
      | some _ => throw (IO.userError s!"{label}: the loopback peer did not compile within 60000 ms")
  | .ok (some exitCode) => do
      let stderr ←
        match ← awaitTask settleBound ccStderr with
        | some (.ok text) => pure text
        | some (.error error) => do
            requireCleanup label (← removeTempReporting tempDir)
            throw (IO.userError s!"reading the compiler's output failed: {error}")
        | none => do
            IO.eprintln s!"{label}: the compiler's output did not settle within {settleBound} ms; \
              aborting the run"
            IO.Process.exit 1
      if exitCode != 0 then do
        requireCleanup label (← removeTempReporting tempDir)
        throw (IO.userError s!"cc failed to build the loopback peer: {stderr.trimAscii.toString}")
  let child ←
    try
      IO.Process.spawn {
        cmd := executable.toString
        args := #[mode]
        stdin := .null
        stdout := .piped
        stderr := .null }
    catch error => do
      requireCleanup label (← removeTempReporting tempDir)
      throw (IO.userError s!"the loopback peer could not be started: {error}")
  let stopped ← IO.mkRef (none : Option (Array String))
  let stopPeer : IO (Array String) := do
    match ← stopped.get with
    | some failures => pure failures
    | none => do
        let failures ← stopAndReap "the peer" child
        stopped.set (some failures)
        pure failures
  let deadline := (← IO.monoMsNow) + millis
  let readRow (limit : Nat) : IO String :=
    boundedReadLine label millis deadline stopPeer (pure ()) child.stdout limit
  try
    let portRow ← readRow 128
    let text := portRow.trimAscii.toString
    let port? : Option Nat :=
      if text.startsWith "PORT " then (text.drop 5).toString.toNat? else none
    match port? with
    | none =>
        throw (IO.userError
          s!"{label}: the loopback peer printed {reprStr text} instead of a port row")
    | some port =>
        let nextLine : IO String := do
          let row ← readRow 65536
          pure row.trimAscii.toString
        body { port, nextLine }
  finally
    let failures ← stopPeer
    let removed ← removeTempReporting tempDir
    requireCleanup label (failures ++ removed)

/-! ## Reported requests -/

private def hexDigit? (character : Char) : Option Nat :=
  let value := character.toNat
  if 48 ≤ value && value ≤ 57 then
    some (value - 48)
  else if 97 ≤ value && value ≤ 102 then
    some (value - 87)
  else if 65 ≤ value && value ≤ 70 then
    some (value - 55)
  else
    none

private def decodeHex (text : String) : Option ByteArray :=
  let rec go (characters : List Char) (bytes : ByteArray) : Option ByteArray :=
    match characters with
    | [] => some bytes
    | high :: low :: rest => do
        let high ← hexDigit? high
        let low ← hexDigit? low
        go rest (bytes.push (UInt8.ofNat (high * 16 + low)))
    | _ => none
  go text.toList ByteArray.empty

/-- One request as the peer parsed it: the request line's method and target, each field line's
lowercased name with its exact text value, and the body octets. -/
private structure ObservedRequest where
  method : String
  target : String
  headers : Array (String × String)
  body : ByteArray

private def ObservedRequest.headerValues (request : ObservedRequest) (name : String) :
    Array String :=
  (request.headers.filter fun header => header.1 == name.toLower).map (·.2)

private def ObservedRequest.header? (request : ObservedRequest) (name : String) :
    Option String :=
  request.headerValues name |>.toList.head?

/-- Read the rows of one connected exchange's request on connection `conn` and parse them into
`ObservedRequest`. Every row must name this connection and be one the peer's request report
defines; anything else is the check's own failure. -/
private def readRequest (peer : Peer) (conn : Nat) : IO ObservedRequest := do
  let connText := toString conn
  let first ← peer.nextLine
  let (method, target) ←
    match first.splitOn " " with
    | ["REQUEST", observed, method, target] =>
        if observed == connText then pure (method, target)
        else throw (IO.userError
          s!"the peer reported request {observed} while the check read request {connText}")
    | _ =>
        throw (IO.userError
          s!"the peer reported {reprStr first} instead of request {connText}'s request line")
  let mut headers : Array (String × String) := #[]
  let mut body : ByteArray := .empty
  let mut done := false
  while !done do
    let row ← peer.nextLine
    match row.splitOn " " with
    | ["HEADER", observed, name, hex] =>
        if observed != connText then
          throw (IO.userError
            s!"the peer reported request {observed} while the check read request {connText}")
        let value ←
          match decodeHex hex with
          | none => throw (IO.userError s!"the peer's header value is not hexadecimal: {row}")
          | some bytes =>
              match String.fromUTF8? bytes with
              | none => throw (IO.userError s!"the peer's header value is not UTF-8: {row}")
              | some text => pure text
        headers := headers.push (name, value)
    | ["BODY", observed, hex] =>
        if observed != connText then
          throw (IO.userError
            s!"the peer reported request {observed} while the check read request {connText}")
        match decodeHex hex with
        | none => throw (IO.userError s!"the peer's body is not hexadecimal: {row}")
        | some bytes => body := bytes
    | ["BODY", observed] =>
        if observed != connText then
          throw (IO.userError
            s!"the peer reported request {observed} while the check read request {connText}")
    | ["ENDREQUEST", observed] =>
        if observed != connText then
          throw (IO.userError
            s!"the peer reported request {observed} while the check read request {connText}")
        done := true
    | _ =>
        throw (IO.userError
          s!"the peer reported {reprStr row} while the check read request {connText}")
  pure { method, target, headers, body }

/-- Parse a JSON text the check itself supplies, reporting a malformed literal as a check
failure rather than continuing with a wrong expectation. -/
private def parseJsonIO (detail text : String) : IO Json := do
  match Json.parse text with
  | .ok json => pure json
  | .error message =>
      throw (IO.userError s!"{detail} is not JSON ({message}): {reprStr text}")

/-- The peer serves every script on `/graphql`. -/
private def endpoint (peer : Peer) : Http.Url :=
  { scheme := "http", host := "127.0.0.1", port := some peer.port, path := "/graphql" }

/-- Parse one GraphQL document for the request the consumer submits. -/
private def graphqlRequest (source : String) (operationName : Option String := none)
    (variables : Option Json := none) : IO GraphQL.Protocol.Http.Request := do
  match GraphQL.Language.parse source with
  | .error error =>
      throw (IO.userError s!"the check's GraphQL document does not parse: {repr error}")
  | .ok document => pure { document, operationName, variables }

/-- The fresh controls each exchange receives: a caller-owned clock and hooks, no stop token, and
the absolute deadline and per-read bound the case states. Each exchange runs this thunk anew, so
the clock and the absolute deadline instant are computed afresh for every exchange. -/
private def exchangeControls (deadlineMs : Nat) : IO TransportLeanin.Controls := do
  let hooks ← LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.Clock.live hooks
  let controls ← TransportLeanin.Controls.withoutStop hooks clock
  let now ← clock.now
  pure { controls with
    readDeadline := some (Std.Time.Millisecond.Offset.ofNat deadlineMs)
    deadlineAt := some (now + deadlineMs * 1_000_000) }

/-- The client configuration the check opens exchanges with: HTTP/1.1 for the loopback peer and
the loopback connect timeout. -/
private def carrierConfig : TransportLeanin.Client.Config :=
  { connection :=
      { protocol := .http1
        connectTimeout := Std.Time.Millisecond.Offset.ofNat 5000 } }

/-- Await a `Task.Join` cell from the driver's `Task.Async`. -/
private def awaitJoinCell {α : Type} (cell : LeanIn.Task.Join α) : LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

/-- Run `action` in unpinned IO from the driver and await its result. The task settles the join
cell through `push`, so the driver runs on its owner lane while the action is off the worker lanes
and the client's carriers stay running to serve it. -/
private def runUnpinnedIO {α : Type} (push : LeanIn.Task.Item → BaseIO Unit)
    (action : IO α) : LeanIn.Task.Async α := do
  let cell ← LeanIn.Task.Async.ofIO (LeanIn.Task.Join.new (α := α))
  let _ ← LeanIn.Task.Async.ofIO (IO.asTask (do
    let value ← action
    LeanIn.Task.Join.resolveFirst cell push value))
  awaitJoinCell cell

/-- Render one stream event for a failed assertion. -/
private def describeStreamEvent? : Option Http.Session.StreamEvent → String
  | none => "none"
  | some (.head response) => s!"head(status={response.status.code})"
  | some (.data bytes) => s!"data({bytes.size} octets)"
  | some (.trailers fields) => s!"trailers({fields.size} fields)"
  | some .end => "end"
  | some (.piece _) => "piece"
  | some (.message _) => "message"

/-- The response head as an `Http.Response` value for classification, binding its status and
headers to the stream's delivered head. -/
private def headResponseOf (head : _root_.Http.StreamResponse) : _root_.Http.Response :=
  { version := head.version
    status := head.status
    headers := head.headers
    body := .empty }

/-- Assert the stream's response head is 200 and classifies as a multipart response with the
peer's `-` boundary, returning that boundary for `Reader.initial`. -/
private def multipartBoundaryOfHead (head : _root_.Http.StreamResponse) :
    Except String String := do
  let response := headResponseOf head
  if response.status.code != 200 then
    throw s!"the peer's response head carries status 200: got {response.status.code}"
  match classifyResponse response with
  | .multipart boundary =>
      if boundary == "-" then
        pure boundary
      else
        throw s!"the response head classifies as multipart with the peer's boundary: \
          expected \"-\", got {reprStr boundary}"
  | classification =>
      throw s!"the response head classifies as multipart with the peer's boundary: \
        got {repr classification}"

/-- Drain every event of a `.streaming` handle after its head: feed each `.data` piece into the
reader as it arrives, ignore trailers, treat `.end` as normal completion and require `none` after
it. A typed stream failure, a second head, a reader refusal, or a missing end event is reported. -/
private partial def drainMultipartEvents (handle : TransportLeanin.Client.StreamHandle)
    (boundary : String) (reader : Reader) (pieces : Nat) (payloads : Array Payload) :
    LeanIn.Task.Async (Except String (String × Reader × Nat × Array Payload)) := do
  match ← TransportLeanin.Client.StreamHandle.next? handle with
  | .error failure =>
      pure (.error s!"reading the multipart response body fails: {reprStr failure}")
  | .ok none =>
      pure (.error "the multipart stream ended without its end event")
  | .ok (some (.data bytes)) =>
      match Reader.feed reader bytes with
      | .error error =>
          pure (.error s!"the multipart reader refused a response piece: {repr error}")
      | .ok (next, emitted) =>
          drainMultipartEvents handle boundary next (pieces + 1) (payloads ++ emitted)
  | .ok (some (.trailers _)) =>
      drainMultipartEvents handle boundary reader pieces payloads
  | .ok (some .end) =>
      match ← TransportLeanin.Client.StreamHandle.next? handle with
      | .ok none => pure (.ok (boundary, reader, pieces, payloads))
      | .ok (some event) =>
          pure (.error s!"the multipart stream delivered {describeStreamEvent? (some event)} \
            after its end")
      | .error failure =>
          pure (.error s!"reading after the multipart stream end fails: {reprStr failure}")
  | .ok (some (.head _)) =>
      pure (.error "the multipart stream delivered a second response head")
  | .ok (some (.piece _)) =>
      pure (.error "the multipart stream delivered a raw piece event")
  | .ok (some (.message _)) =>
      pure (.error "the multipart stream delivered a message event")

/-- Expect the response head first and then drain the multipart body pieces through the reader. -/
private def consumeMultipartStream (handle : TransportLeanin.Client.StreamHandle) :
    LeanIn.Task.Async (Except String (String × Reader × Nat × Array Payload)) := do
  match ← TransportLeanin.Client.StreamHandle.next? handle with
  | .error failure =>
      pure (.error s!"reading the multipart response head fails: {reprStr failure}")
  | .ok none =>
      pure (.error "the multipart stream produced no response head")
  | .ok (some (.head head)) =>
      match multipartBoundaryOfHead head with
      | .error message => pure (.error message)
      | .ok boundary =>
          drainMultipartEvents handle boundary (Reader.initial boundary) 0 #[]
  | .ok (some event) =>
      pure (.error s!"the multipart stream delivered {describeStreamEvent? (some event)} \
        before its head")

/-- What one drained streaming exchange observes: the classified head boundary, the reader after
the last delivered piece, the number of `.data` pieces delivered, the payloads the pieces
completed, and the elapsed exchange time up to the end of the stream. -/
private structure StreamObservation where
  boundary : String
  reader : Reader
  pieces : Nat
  payloads : Array Payload
  elapsedMs : Nat

/-- Open one `.streaming` exchange on the driver's owner lane, drain its events, await the
terminal response with status 200, and close the client through an unpinned task while the
carriers are running. A failed drain cancels the handle before the client closes; a close failure
is reported instead of discarded. -/
private def runStreamExchange (e : CheckExecutor) (request : _root_.Http.Request)
    (deadlineMs : Nat) : LeanIn.Task.Async (Except String StreamObservation) := do
  let started ← LeanIn.Task.Async.ofIO IO.monoMsNow
  match ← LeanIn.Task.Async.ofIO
      (TransportLeanin.Client.Client.new e carrierConfig (exchangeControls deadlineMs)) with
  | .error error =>
      pure (.error s!"the multipart exchange opens: {reprStr error}")
  | .ok client => do
      let outcome ←
        match ← TransportLeanin.Client.Client.openStream client request .streaming {} with
        | .error failure =>
            pure (.error s!"the multipart exchange opens: {reprStr failure}")
        | .ok handle => do
            match ← consumeMultipartStream handle with
            | .error message => do
                let cancelNote ←
                  match ← TransportLeanin.Client.StreamHandle.cancel handle with
                  | .ok () => pure ""
                  | .error failure =>
                      pure s!" (and cancelling the stream failed: {reprStr failure})"
                pure (.error (message ++ cancelNote))
            | .ok (boundary, reader, pieces, payloads) => do
                let elapsed ← LeanIn.Task.Async.ofIO IO.monoMsNow
                let elapsedMs := elapsed - started
                match ← TransportLeanin.Client.StreamHandle.await handle with
                | .error failure =>
                    pure (.error s!"awaiting the multipart response fails: {reprStr failure}")
                | .ok response =>
                    if response.status.code != 200 then
                      pure (.error s!"the terminal response carries status 200: \
                        got {response.status.code}")
                    else
                      pure (.ok { boundary, reader, pieces, payloads, elapsedMs })
      match ← runUnpinnedIO (LeanIn.Runtime.sharedPush e)
          (TransportLeanin.Client.Client.close client) with
      | some error =>
          pure (.error s!"closing the multipart client fails: {reprStr error}")
      | none => pure outcome

/-- Parse and decode one expected initial payload for the assertion sequence. -/
private def decodeInitialIO (detail text : String) : IO GraphQL.Incremental.Initial := do
  match GraphQL.Incremental.decodeInitial (← parseJsonIO detail text) with
  | .ok initial => pure initial
  | .error error =>
      throw (IO.userError s!"{detail} does not decode as an initial payload: {repr error}")

/-- Parse and decode one expected subsequent payload for the assertion sequence. -/
private def decodeSubsequentIO (detail text : String) :
    IO GraphQL.Incremental.Subsequent := do
  match GraphQL.Incremental.decodeSubsequent (← parseJsonIO detail text) with
  | .ok subsequent => pure subsequent
  | .error error =>
      throw (IO.userError s!"{detail} does not decode as a subsequent payload: {repr error}")

/-- Assert that the peer's parsed request is the POST the multipart mapping built from `request`:
the chosen method and path, the multipart `Accept` field, the JSON `Content-Type` field, and the
mapped GraphQL body. -/
private def assertMappedRequest (peer : Peer) (request : GraphQL.Protocol.Http.Request) :
    IO Unit := do
  let observed ← readRequest peer 1
  expectEq "the peer observes a POST to the chosen path" ("POST", "/graphql")
    (observed.method, observed.target)
  expectEq "the request advertises exactly the multipart media type"
    #["multipart/mixed"] (observed.headerValues "accept")
  expectEq "the request declares the JSON content type"
    #["application/json"] (observed.headerValues "content-type")
  let bodyText ←
    match String.fromUTF8? observed.body with
    | some text => pure text
    | none => throw (IO.userError "the peer's request body is not UTF-8")
  let bodyJson ← parseJsonIO "the peer's request body" bodyText
  expectJson "the request body is the mapped GraphQL request"
    (GraphQL.Protocol.Http.requestJson request) bodyJson

/-- Read the peer's completion row and assert its scripted connection was closed. -/
private def expectPeerClosed (peer : Peer) (conn : Nat) : IO Unit := do
  let row ← peer.nextLine
  expectEq "the peer reported closing its scripted connection" s!"CLOSED {conn}" row

/-! ## Cases -/

/-- The INC1 script's initial part, matching the peer's scripted payload. -/
private def inc1InitialJson : String :=
  "{\"data\":{\"hero\":{\"name\":\"Aria\",\"friends\":[{\"name\":\"Bo\"},{\"name\":\"Cy\"}]}},\"errors\":[{\"message\":\"friends partial\",\"path\":[\"hero\",\"friends\",1]}],\"hasNext\":true}"

/-- The INC1 script's defer part, matching the peer's scripted payload. -/
private def inc1DeferJson : String :=
  "{\"incremental\":[{\"label\":\"heroDefer\",\"path\":[\"hero\"],\"data\":{\"bio\":\"archer\"}}],\"errors\":[{\"message\":\"defer failed\",\"path\":[\"hero\",\"bio\"]}],\"hasNext\":true}"

/-- The INC1 script's stream part, matching the peer's scripted payload. -/
private def inc1StreamJson : String :=
  "{\"incremental\":[{\"path\":[\"hero\",\"friends\"],\"items\":[{\"name\":\"Dax\"}]}],\"errors\":[{\"message\":\"stream failed\",\"path\":[\"hero\",\"friends\",2]}],\"hasNext\":false}"

/-- The document the INC1 merge must produce. -/
private def inc1MergedJson : String :=
  "{\"hero\":{\"name\":\"Aria\",\"friends\":[{\"name\":\"Bo\"},{\"name\":\"Cy\"},{\"name\":\"Dax\"}],\"bio\":\"archer\"}}"

/-- The INC1 errors in arrival order with their decoded paths. -/
private def inc1ExpectedErrors : Array GraphQL.Response.Error :=
  #[ { message := "friends partial",
       path := #[.field "hero", .field "friends", .index 1] },
     { message := "defer failed",
       path := #[.field "hero", .field "bio"] },
     { message := "stream failed",
       path := #[.field "hero", .field "friends", .index 2] } ]

/-- Run one streaming exchange for a case on a fresh executor with the carriers running, and
return its observation or the driver's failure message. -/
private def runCaseExchange (peer : Peer) (request : GraphQL.Protocol.Http.Request) :
    IO StreamObservation := do
  let e : CheckExecutor ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 2
  let (_, outcome) ← LeanIn.Runtime.runCarriers e 1
    (runStreamExchange e (postRequest (endpoint peer) request) 10000)
  match outcome with
  | .ok observation => pure observation
  | .error message => throw (IO.userError message)

/-- INC1: the consumer opens a multipart streaming exchange through the LeanIn client facade;
the peer observes one POST carrying the mapped multipart request and writes its multipart body in
small delayed chunks. Every delivered piece is fed to the multipart reader as it arrives, the
response head classifies as multipart with the peer's boundary, and the merged state carries the
ordered document and the errors with their decoded indexed paths. -/
private def caseInc1 : IO Unit :=
  withPeer "INC1" "inc1" fun peer => do
    let request ← graphqlRequest "query Hero { hero { name friends } }" (some "Hero")
    let observation ← runCaseExchange peer request
    let finishResult := Reader.finish observation.reader
    let (finalReader, finalPayloads) ←
      match finishResult with
      | .error error =>
          throw (IO.userError
            s!"the multipart body did not finish cleanly: {repr error}")
      | .ok (finalReader, rest) => pure (finalReader, rest)
    let allPayloads := observation.payloads ++ finalPayloads
    expectEq "the response head classifies as multipart with the peer's boundary"
      "-" observation.boundary
    unless observation.pieces > 1 do
      throw (IO.userError
        s!"the client delivered {observation.pieces} data piece(s); the split response was \
          expected to arrive as more than one piece")
    expectEq "the reader consumed three parts" 3 (Reader.partCount finalReader)
    expectEq "the reader consumed the closing boundary" true (Reader.closed finalReader)
    let initial ← decodeInitialIO "the peer's initial part" inc1InitialJson
    let defer ← decodeSubsequentIO "the peer's defer part" inc1DeferJson
    let streamPart ← decodeSubsequentIO "the peer's stream part" inc1StreamJson
    let expectedPayloads : Array Payload :=
      #[.initial initial, .subsequent defer, .subsequent streamPart]
    unless allPayloads == expectedPayloads do
      throw (IO.userError
        s!"the reader decoded {describePayloads allPayloads}, expected \
          {describePayloads expectedPayloads}")
    match merge allPayloads with
    | .error error =>
        throw (IO.userError s!"Multipart.merge refused the payload sequence: {repr error}")
    | .ok state => do
        let expectedData ← parseJsonIO "the expected merged document" inc1MergedJson
        expectData "the merged document carries the initial data with the deferred and streamed additions"
          (GraphQL.Response.Data.value expectedData) state.data
        expectEq "the merged state keeps the peer's errors in arrival order with their decoded indexed paths"
          inc1ExpectedErrors state.errors
        expectEq "the merged state keeps the error paths"
          (#[#[.field "hero", .field "friends", .index 1],
             #[.field "hero", .field "bio"],
             #[.field "hero", .field "friends", .index 2]] : Array GraphQL.Response.Path)
          (state.errors.map (·.path))
        unless state.extensions == (none : Option Json) do
          throw (IO.userError "the merged state retained extensions the response did not carry")
        expectEq "the merged state ends the incremental response" false state.hasNext
    unless observation.elapsedMs < 10000 do
      throw (IO.userError
        s!"the exchange took {observation.elapsedMs} ms, outside the 10000 ms exchange deadline")
    assertMappedRequest peer request
    expectPeerClosed peer 1

/-- INC2: the peer writes the response head and the first part, then closes the connection
without the closing delimiter. The head classifies as multipart with the peer's boundary, the
delivered pieces are fed to the reader, and `Reader.finish` reports the typed truncation
diagnostic for the part still open, all inside the exchange deadline. -/
private def caseInc2 : IO Unit :=
  withPeer "INC2" "inc2" fun peer => do
    let request ← graphqlRequest "query Hero { hero { name } }" (some "Hero")
    let observation ← runCaseExchange peer request
    expectEq "the response head classifies as multipart with the peer's boundary"
      "-" observation.boundary
    unless observation.pieces > 0 do
      throw (IO.userError "the client delivered no body piece before the truncated end")
    expectEq "the truncated body never saw a closing boundary" false
      (Reader.closed observation.reader)
    let finishResult := Reader.finish observation.reader
    match finishResult with
    | .ok _ =>
        throw (IO.userError
          "Reader.finish accepted a body that ended without the closing boundary")
    | .error error =>
        let expected : FrameError :=
          .truncated s!"the body ended inside part 0 before the closing delimiter for boundary '-'"
        expectEq
          "the truncated body reports the typed truncation diagnostic at the closing boundary"
          expected error
    unless observation.elapsedMs < 10000 do
      throw (IO.userError
        s!"the exchange took {observation.elapsedMs} ms, outside the 10000 ms exchange deadline")
    assertMappedRequest peer request
    expectPeerClosed peer 1

/-! ## Entry point -/

private def caseNames : List String :=
  ["INC1", "INC2"]

/-- Each case action runs its own executor and carrier threads for that case's driver. -/
private def caseActions : List (String × IO Bool) :=
  [ ("INC1", runCase "INC1" caseInc1)
  , ("INC2", runCase "INC2" caseInc2) ]

def runCases (args : List String) : IO UInt32 := do
  let selectedNames : Option (List String) :=
    match args with
    | [] => some caseNames
    | [name] => if caseNames.contains name then some [name] else none
    | _ => none
  match selectedNames with
  | none => do
      IO.println s!"usage: transport-incremental-check [{String.intercalate "|" caseNames}]"
      pure 1
  | some names => do
      let selected := caseActions.filter (fun entry => names.contains entry.1)
      try
        let mut allOk := true
        for (_, action) in selected do
          allOk := (← action) && allOk
        pure (if allOk then 0 else 1)
      catch error =>
        if isSetupTimeout error then
          IO.eprintln s!"HARNESS {error}"
          pure 1
        else
          throw error

end TransportIncrementalCheck

def main (args : List String) : IO UInt32 :=
  TransportIncrementalCheck.runCases args
