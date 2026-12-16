import GraphQL.Incremental
import GraphQL.Language.Parser
import GraphQL.Protocol.Http
import GraphQL.Protocol.Sse
import GraphQL.Response
import Http.Value
import Lean
import LeanIn.Runtime.Basic
import LeanIn.Runtime.Clock
import LeanIn.Runtime.Io
import LeanIn.Sched.Executor
import TransportSse
import TransportLeanin
import TransportLeanin.Pool

/-!
# GraphQL SSE adapter checks

Actor: a Lean package consumer holding the adapter's public handles — `openSubscription` returns a
`SubscriptionStream`, `openIncremental` an `IncrementalStream` — and the pure cores those handles
deliver.

Boundary: the adapter's public open operations and the handle operations (`next?`, `state`,
`close`), over a caller-supplied pooled HTTP carrier built with `TransportLeanin.pooledPool` over
a caller-owned LeanIn carrier loop, driven against a loopback HTTP/SSE peer this check starts on
`127.0.0.1`. The peer is transport-only: it parses each request structurally, reports the method,
target, headers, and body it read, and serves a scripted event-stream response. This check parses
those rows and binds its assertions to the parsed request, never to text it merely observes
passing, and it decodes the delivered events with the pure protocol core.

Each case prints one result and the run exits nonzero when any case does not hold. The clock is
read for the local monotonic watchdog, by the transport's own exchange bounds, and — for SSE5 —
by the loopback peer's monotonic clock to timestamp the close observation. No assertion other
than SSE5's promptness bound depends on elapsed time: SSE5's peer prints
`CLOSED <conn> <elapsed-ms>`, and the case asserts that parsed elapsed is under 2500 ms, strictly
under half the 5000 ms exchange deadline this case configures, so a drain-to-deadline close fails
the assertion instead of passing by a hair. The bounds are hang guards: a correct exchange
finishes well inside them. The carrier connects with a 5000 ms connect timeout, and each pool
exchange receives fresh controls with a 10000 ms absolute deadline and per-read bound (5000 ms
for the prompt-close case, 2000 ms for the request-count case), so a stalled exchange returns its
typed failure rather than holding the case. The peer-row watchdog covers the compiled peer's port
row and every later reported row of the case for 60000 ms, while compilation has its own 60000 ms
bound. When the watchdog expires it stops and reaps whatever that case has started and gives the
case a bounded window to settle; a stop, reap, or temporary removal it cannot confirm is
reported, and the run stops there instead of starting another case, so a miss cannot leave a
process behind or race a later case. No public network, DNS, or external service is involved.

Run one case with its name, or every case with no argument:
  transport-sse-check [SSE1|SSE2|SSE3|SSE4|SSE5|SSE6|SSE7|SSE8]
-/

open Lean (Json)

namespace TransportSseCheck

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
    cwd / "fixtures" / "transport" / "sse" / "peer.c",
    cwd / ".." / ".." / ".." / "fixtures" / "transport" / "sse" / "peer.c",
    cwd / ".." / ".." / "fixtures" / "transport" / "sse" / "peer.c",
    cwd / ".." / "fixtures" / "transport" / "sse" / "peer.c" ]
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
calling thread, which owns the carrier loop, can stop the peer when the deadline expires; the task
is then joined within `settleBound`, and the setup failure reports whether the peer was stopped and
reaped and whether the blocked read settled. -/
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
spans the `PORT` row and every later peer row the body reads. The body runs on the calling thread,
which is the thread that owns the carrier loop the pool operations are driven on. A peer-output
timeout stops and reaps the peer, settles the blocked read task within `settleBound`, and raises
the distinct setup timeout; a stop, reap, or removal that could not be confirmed aborts the run
instead of racing a later case. -/
private def withPeer (label : String) (mode : String)
    (body : Peer → IO Unit) (millis : Nat := peerOperationMillis) : IO Unit := do
  let source ← locatePeerSource
  let tempDir ← IO.FS.createTempDir
  let executable := tempDir / "graphql-sse-peer"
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
  let timeoutStarted ← IO.mkRef false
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
    boundedReadLine label millis deadline stopPeer (timeoutStarted.set true) child.stdout limit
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

/-- The adapter's open operations take the endpoint; the peer serves every script on `/graphql`. -/
private def endpoint (peer : Peer) : Http.Url :=
  { scheme := "http", host := "127.0.0.1", port := some peer.port, path := "/graphql" }

/-- The loopback probe endpoint the consumer reads a peer report from. -/
private def probeEndpoint (peer : Peer) (path : String) : Http.Url :=
  { scheme := "http", host := "127.0.0.1", port := some peer.port, path := path }

/-- Parse one GraphQL document for the request the consumer submits. -/
private def graphqlRequest (source : String) (operationName : Option String := none)
    (variables : Option Json := none) : IO GraphQL.Protocol.Http.Request := do
  match GraphQL.Language.parse source with
  | .error error =>
      throw (IO.userError s!"the check's GraphQL document does not parse: {repr error}")
  | .ok document => pure { document, operationName, variables }

/-- The fresh controls each pool exchange receives: a caller-owned clock and hooks, no stop token,
and the per-exchange absolute deadline and per-read bound the case states. The deadline is an
instant on the same live clock, computed afresh for every exchange, so a resumed exchange gets its
own full window. -/
private def exchangeControls (deadlineMs : Nat) : IO TransportLeanin.Controls := do
  let hooks ← LeanIn.Runtime.Hooks.new
  let clock := LeanIn.Runtime.Clock.live hooks
  let controls ← TransportLeanin.Controls.withoutStop hooks clock
  let now ← clock.now
  pure { controls with
    readDeadline := some (Std.Time.Millisecond.Offset.ofNat deadlineMs)
    deadlineAt := some (now + deadlineMs * 1_000_000) }

/-- The pooled LeanIn carrier the caller supplies to every open: no idle carrier is retained, so
each exchange owns a fresh connection and a resume is a new exchange. The pool controls factory
gives every exchange its own controls and bounds. -/
private def openPool (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (deadlineMs : Nat) :
    IO (Http.Session.Pool TransportLeanin.Connection TransportLeanin.Error) :=
  TransportLeanin.pooledPool { maxIdlePerOrigin := 0 }
    { connectTimeout := Std.Time.Millisecond.Offset.ofNat 5000
      clientKind := .pinned }
    e lp (exchangeControls deadlineMs)

/-! ## The cases -/

private def subscriptionDocument : String :=
  "subscription WatchHero { heroUpdated { id name } }"

private def describeEvent : GraphQL.Protocol.Sse.SubscriptionEvent → String
  | .next _ => "next"
  | .complete => "complete"
  | .error _ => "error"

private def pullEvent (handle : TransportSse.SubscriptionStream TransportLeanin.Error)
    (detail : String) : IO GraphQL.Protocol.Sse.SubscriptionEvent := do
  match ← handle.next? with
  | .error error => throw (IO.userError s!"{detail}: the stream failed: {error}")
  | .ok none => throw (IO.userError s!"{detail}: the stream ended before the expected event")
  | .ok (some event) => pure event

private def pullEnd (handle : TransportSse.SubscriptionStream TransportLeanin.Error)
    (detail : String) : IO Unit := do
  match ← handle.next? with
  | .error error => throw (IO.userError s!"{detail}: the stream failed: {error}")
  | .ok none => pure ()
  | .ok (some event) =>
      throw (IO.userError s!"{detail}: the stream delivered {describeEvent event}")

private def pullState (handle : TransportSse.IncrementalStream TransportLeanin.Error)
    (detail : String) : IO GraphQL.Incremental.MergeState := do
  match ← handle.next? with
  | .error error => throw (IO.userError s!"{detail}: the stream failed: {error}")
  | .ok none => throw (IO.userError s!"{detail}: the stream ended before the expected state")
  | .ok (some state) => pure state

private def pullEndState (handle : TransportSse.IncrementalStream TransportLeanin.Error)
    (detail : String) : IO Unit := do
  match ← handle.next? with
  | .error error => throw (IO.userError s!"{detail}: the stream failed: {error}")
  | .ok none => pure ()
  | .ok (some _) =>
      throw (IO.userError s!"{detail}: the stream delivered another merge state")

/-- Drain one pooled exchange to completion without interpreting its body, reporting a typed read
failure. -/
private def drainStream (stream : Http.Session.Pool.Stream TransportLeanin.Error)
    (detail : String) : IO Unit := do
  let mut done := false
  while !done do
    match ← stream.read? with
    | .error error => throw (IO.userError s!"{detail}: the exchange failed: {error}")
    | .ok none => done := true
    | .ok (some (.trailers _)) => pure ()
    | .ok (some (.data _)) => pure ()

/-- Assert that the peer's parsed request is the POST the adapter mapped from `request`: the
chosen method and path, exactly the event-stream `Accept` field, and the mapped GraphQL body. -/
private def assertMappedRequest (peer : Peer) (request : GraphQL.Protocol.Http.Request) :
    IO Unit := do
  let observed ← readRequest peer 1
  expectEq "the peer observes a POST to the chosen path" ("POST", "/graphql")
    (observed.method, observed.target)
  expectEq "the request advertises exactly the event-stream media type"
    #["text/event-stream"] (observed.headerValues "accept")
  let bodyText ←
    match String.fromUTF8? observed.body with
    | some text => pure text
    | none => throw (IO.userError "the peer's request body is not UTF-8")
  let bodyJson ← parseJsonIO "the peer's request body" bodyText
  expectJson "the request body is the mapped GraphQL request"
    (GraphQL.Protocol.Http.requestJson request) bodyJson

/-- SSE1: the consumer opens a subscription; the peer observes one POST carrying the mapped
request and answers with a `next` event holding partial data and an error, then `complete`. The
handle returns that typed event, then completion, then no event. -/
private def caseSse1 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit :=
  withPeer "SSE1" "sse1" fun peer => do
    let pool ← openPool lp e 10000
    let request ← graphqlRequest subscriptionDocument (some "WatchHero")
      (some (Json.mkObj [("episode", Json.str "JEDI")]))
    let handle ←
      match ← TransportSse.openSubscription pool (endpoint peer) request with
      | .error error =>
          throw (IO.userError s!"the adapter opens the subscription stream: {error}")
      | .ok handle => pure handle
    match ← pullEvent handle "the first subscription pull" with
    | .next response => do
        let expectedData ← parseJsonIO "the peer's partial data"
          "{\"heroUpdated\":{\"id\":\"1\",\"name\":\"R2-D2\"}}"
        let expectedErrors : Array GraphQL.Response.Error :=
          #[{ message := "name is stale",
              path := #[.field "heroUpdated", .field "name"] }]
        expectData "the first event carries the peer's partial data"
          (GraphQL.Response.Data.value expectedData) response.data
        expectEq "the first event carries the peer's error at its path"
          expectedErrors response.errors
    | other =>
        throw (IO.userError
          s!"the first subscription pull is {describeEvent other}, not next")
    match ← pullEvent handle "the completion pull" with
    | .complete => pure ()
    | other =>
        throw (IO.userError
          s!"the second subscription pull is {describeEvent other}, not complete")
    pullEnd handle "the pull after completion"
    handle.close
    assertMappedRequest peer request

/-- SSE2: the consumer opens an incremental response; the peer sends the initial payload and two
successive defer/stream payloads, the last carrying an indexed error path. Each pull is the
document with that payload applied in delivery order. -/
private def caseSse2 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit :=
  withPeer "SSE2" "sse2" fun peer => do
    let pool ← openPool lp e 10000
    let request ← graphqlRequest
      "query Hero { hero { id name friends } }" (some "Hero")
    let handle ←
      match ← TransportSse.openIncremental pool (endpoint peer) request with
      | .error error =>
          throw (IO.userError s!"the adapter opens the incremental stream: {error}")
      | .ok handle => pure handle
    let initialJson ← parseJsonIO "the peer's initial payload"
      "{\"data\":{\"hero\":{\"id\":\"1\",\"name\":\"R2-D2\",\"friends\":[]}},\"hasNext\":true}"
    let initial ←
      match GraphQL.Incremental.decodeInitial initialJson with
      | .ok initial => pure initial
      | .error error =>
          throw (IO.userError s!"the check's initial payload does not decode: {repr error}")
    let expected1 := GraphQL.Incremental.start initial
    let expected2 ←
      match GraphQL.Incremental.decodeSubsequent
          (← parseJsonIO "the peer's first subsequent payload"
            "{\"incremental\":[{\"path\":[\"hero\"],\"data\":{\"home\":\"Tatooine\"}}],\
              \"errors\":[{\"message\":\"home deferred\",\"path\":[\"hero\",\"home\"]}],\
              \"hasNext\":true}") with
      | .error error =>
          throw (IO.userError s!"the check's first subsequent payload does not decode: {repr error}")
      | .ok subsequent =>
          match GraphQL.Incremental.apply expected1 subsequent with
          | .ok advanced => pure advanced
          | .error error =>
              throw (IO.userError s!"the check's first subsequent payload does not merge: {repr error}")
    let expected3 ←
      match GraphQL.Incremental.decodeSubsequent
          (← parseJsonIO "the peer's second subsequent payload"
            "{\"incremental\":[{\"path\":[\"hero\",\"friends\"],\"items\":[\"f1\",\"f2\"]}],\
              \"errors\":[{\"message\":\"friend unavailable\",\
                \"path\":[\"hero\",\"friends\",1]}],\"hasNext\":false}") with
      | .error error =>
          throw (IO.userError s!"the check's second subsequent payload does not decode: {repr error}")
      | .ok subsequent =>
          match GraphQL.Incremental.apply expected2 subsequent with
          | .ok advanced => pure advanced
          | .error error =>
              throw (IO.userError s!"the check's second subsequent payload does not merge: {repr error}")
    expectState "the first pull is the initial document"
      expected1 (← pullState handle "the first incremental pull")
    expectState "the second pull applies the deferred fragment in delivery order"
      expected2 (← pullState handle "the second incremental pull")
    let final ← pullState handle "the third incremental pull"
    expectState "the third pull applies the streamed items in delivery order" expected3 final
    pullEndState handle "the pull after the final payload"
    expectEq "the merged state keeps the peer's indexed error paths in delivery order"
      (#[#[.field "hero", .field "home"],
          #[.field "hero", .field "friends", .index 1]] : Array GraphQL.Response.Path)
      (final.errors.map (·.path))
    let expectedData ← parseJsonIO "the merged document"
      "{\"hero\":{\"id\":\"1\",\"name\":\"R2-D2\",\"home\":\"Tatooine\",\
        \"friends\":[\"f1\",\"f2\"]}}"
    expectData "the merged document carries the initial data with the deferred and streamed additions"
      (GraphQL.Response.Data.value expectedData) final.data
    handle.close
    assertMappedRequest peer request

/-- SSE3: the peer writes one event whose JSON payload spans several `data:` lines; the consumer
observes the decoded response the joined lines spell. -/
private def caseSse3 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit :=
  withPeer "SSE3" "sse3" fun peer => do
    let pool ← openPool lp e 10000
    let request ← graphqlRequest subscriptionDocument (some "WatchHero")
    let handle ←
      match ← TransportSse.openSubscription pool (endpoint peer) request with
      | .error error =>
          throw (IO.userError s!"the adapter opens the subscription stream: {error}")
      | .ok handle => pure handle
    let expectedData ← parseJsonIO "the multiline event's data"
      "{\"heroUpdated\":{\"id\":\"1\",\"name\":\"R2-D2\"}}"
    match ← pullEvent handle "the multiline event pull" with
    | .next response =>
        expectData "the multiline event decodes to the peer's response"
          (GraphQL.Response.Data.value expectedData) response.data
    | other =>
        throw (IO.userError
          s!"the multiline subscription pull is {describeEvent other}, not next")
    match ← pullEvent handle "the completion pull" with
    | .complete => pure ()
    | other =>
        throw (IO.userError
          s!"the pull after the multiline event is {describeEvent other}, not complete")
    pullEnd handle "the pull after completion"
    handle.close
    -- Consume the peer's request report so its rows do not outlive the case's assertions.
    let _ ← readRequest peer 1

/-- SSE4: the first response names an event ID and a retry value before its events, then ends.
The consumer reads that reconnection state, closes, and explicitly opens a fresh exchange with
the state's last event ID; the peer parses the second request and reports the resumed field. -/
private def caseSse4 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit :=
  withPeer "SSE4" "sse4" fun peer => do
    let pool ← openPool lp e 10000
    let request ← graphqlRequest "subscription WatchEvents { event }" (some "WatchEvents")
    let first ←
      match ← TransportSse.openSubscription pool (endpoint peer) request with
      | .error error =>
          throw (IO.userError s!"the adapter opens the first subscription: {error}")
      | .ok handle => pure handle
    let expectedFirst ← parseJsonIO "the first event's data" "{\"event\":\"first\"}"
    match ← pullEvent first "the first pull of the first exchange" with
    | .next response =>
        expectData "the first exchange delivers its event" (.value expectedFirst) response.data
    | other =>
        throw (IO.userError s!"the first pull is {describeEvent other}, not next")
    match ← pullEvent first "the completion of the first exchange" with
    | .complete => pure ()
    | other =>
        throw (IO.userError
          s!"the second pull of the first exchange is {describeEvent other}, not complete")
    let firstRequest ← readRequest peer 1
    expectEq "the first exchange is a POST to the chosen path" ("POST", "/graphql")
      (firstRequest.method, firstRequest.target)
    let state ← first.state
    expectEq "the first exchange commits the peer's event ID and retry value"
      ({ lastEventId := "first-event", retry := some 1500 } : GraphQL.Protocol.Sse.State)
      state
    first.close
    let resumed ←
      match ← TransportSse.openSubscription pool (endpoint peer) request
          (some state.lastEventId) with
      | .error error =>
          throw (IO.userError s!"the adapter opens the resumed subscription: {error}")
      | .ok handle => pure handle
    let observed ← readRequest peer 2
    expectEq "the resumed exchange is a POST to the chosen path" ("POST", "/graphql")
      (observed.method, observed.target)
    expectEq "the resumed request carries the state's last event ID"
      (some state.lastEventId) (observed.header? "last-event-id")
    let expectedSecond ← parseJsonIO "the resumed event's data" "{\"event\":\"second\"}"
    match ← pullEvent resumed "the first pull of the resumed exchange" with
    | .next response =>
        expectData "the resumed exchange delivers its event"
          (.value expectedSecond) response.data
    | other =>
        throw (IO.userError
          s!"the first pull of the resumed exchange is {describeEvent other}, not next")
    match ← pullEvent resumed "the completion of the resumed exchange" with
    | .complete => pure ()
    | other =>
        throw (IO.userError
          s!"the second pull of the resumed exchange is {describeEvent other}, not complete")
    pullEnd resumed "the pull after the resumed exchange's completion"
    resumed.close

/-- SSE5: an explicit caller close of an OPEN close-delimited stream is observed promptly by the
loopback peer. The peer writes the event-stream head and one `next` event carrying an event ID,
then blocks reading until the client's close arrives, measuring the monotonic milliseconds
between its finished event write and the observed close (EOF or connection reset). The case pulls
that event, closes the still-open handle, and asserts the peer's parsed elapsed is under 2500 ms
— strictly under half the 5000 ms exchange deadline configured for this case — so a
drain-to-deadline close fails the assertion rather than passing by a hair. The 2500 ms bound is
an assertion input measured by the peer's monotonic clock; no watchdog timeout substitutes for
it. -/
private def caseSse5 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit :=
  withPeer "SSE5" "sse5" fun peer => do
    let pool ← openPool lp e 5000
    let request ← graphqlRequest subscriptionDocument (some "WatchHero")
    let handle ←
      match ← TransportSse.openSubscription pool (endpoint peer) request with
      | .error error =>
          throw (IO.userError s!"the adapter opens the subscription stream: {error}")
      | .ok handle => pure handle
    assertMappedRequest peer request
    let expectedData ← parseJsonIO "the peer's open-stream event"
      "{\"event\":\"open\"}"
    match ← pullEvent handle "the open-stream event pull" with
    | .next response =>
        expectData "the open stream delivers the peer's next event"
          (GraphQL.Response.Data.value expectedData) response.data
    | other =>
        throw (IO.userError
          s!"the open-stream pull is {describeEvent other}, not next")
    -- The stream is still open: the peer holds it close-delimited with no terminal event.
    handle.close
    let closedRow ← peer.nextLine
    let (closedConn, elapsedMs) ←
      match closedRow.splitOn " " with
      | ["CLOSED", connText, elapsedText] =>
          match connText.toNat?, elapsedText.toNat? with
          | some conn, some elapsed => pure (conn, elapsed)
          | _, _ =>
              throw (IO.userError
                s!"the peer's close row is not a CLOSED row: {reprStr closedRow}")
      | _ =>
          throw (IO.userError
            s!"the peer reported {reprStr closedRow} instead of a CLOSED row")
    expectEq "the peer observes the close on the same connection" 1 closedConn
    unless elapsedMs < 2500 do
      throw (IO.userError
        s!"the peer observed the close after {elapsedMs} ms; expected less than 2500 ms \
          (half the 5000 ms exchange deadline)")

/-- SSE6: a non-200 response is refused with its status before any event is pulled. -/
private def caseSse6 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit :=
  withPeer "SSE6" "sse6" fun peer => do
    let pool ← openPool lp e 10000
    let request ← graphqlRequest subscriptionDocument (some "WatchHero")
    match ← TransportSse.openSubscription pool (endpoint peer) request with
    | .error (.unexpectedStatus status) =>
        expectEq "the adapter reports the peer's non-200 status" 503 status.code
    | .error error =>
        throw (IO.userError
          s!"the non-200 response is refused as {error} instead of its status")
    | .ok _ =>
        throw (IO.userError "the adapter returned a stream for a non-200 response")

/-- SSE7: a response whose media type is not an event stream is refused with the received
value. -/
private def caseSse7 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit :=
  withPeer "SSE7" "sse7" fun peer => do
    let pool ← openPool lp e 10000
    let request ← graphqlRequest subscriptionDocument (some "WatchHero")
    match ← TransportSse.openSubscription pool (endpoint peer) request with
    | .error (.unexpectedContentType value) =>
        expectEq "the adapter reports the received media type"
          (some "application/json") value
    | .error error =>
        throw (IO.userError
          s!"the non-event-stream response is refused as {error} instead of its media type")
    | .ok _ =>
        throw (IO.userError
          "the adapter returned a stream for a non-event-stream media type")

/-- The public open's typed outcome for the resume-header case, kept comparable across the result
and the peer's count: the header constructor's refusal, or whatever else the call produced. -/
private inductive ResumeResult where
  | refused (error : Http.HeaderError)
  | other (rendered : String)
deriving BEq, Repr

/-- SSE8: a NUL-bearing resume identifier is refused with the header constructor's own cause
without adding a request beyond the caller's manual control. The peer is the same loopback
detector in its counting mode: the consumer's explicit manual control request is captured and
counted first, which proves the detector reports. The public open's typed result is collected
without short-circuiting, the peer's `GET /count` probe is always sent afterwards, and one
assertion compares the requested refusal together with the unchanged count of one, so the
detector and the no-added-request outcome are observed in the same run rather than a time-window
absence. -/
private def caseSse8 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit :=
  withPeer "SSE8" "sse8" fun peer => do
    let pool ← openPool lp e 2000
    let request ← graphqlRequest subscriptionDocument (some "WatchHero")
    let control : Http.Request :=
      { method := .post
        url := endpoint peer
        body := "control".toUTF8 }
    let controlStream ←
      match ← Http.Session.Pool.sendStream pool control with
      | .error cause => throw (IO.userError s!"the control request opens: {cause}")
      | .ok stream => pure stream
    drainStream controlStream "the control exchange"
    let captured ← readRequest peer 1
    expectEq "the peer captures the manual control request" ("POST", "/graphql")
      (captured.method, captured.target)
    let resumeId := "resume" ++ String.singleton (Char.ofNat 0x00) ++ "id"
    let resumeResult : ResumeResult ←
      match ← TransportSse.openSubscription pool (endpoint peer) request (some resumeId) with
      | .error (.requestHeader error) => pure (.refused error)
      | .error error => pure (.other (toString error))
      | .ok _ => pure (.other "opened a stream")
    let report : Http.Request :=
      { method := .get
        url := probeEndpoint peer "/count" }
    let reportStream ←
      match ← Http.Session.Pool.sendStream pool report with
      | .error cause => throw (IO.userError s!"the count probe opens: {cause}")
      | .ok stream => pure stream
    drainStream reportStream "the count probe"
    expectEq "the public resume contract refuses the identifier without adding a request beyond the manual control"
      (ResumeResult.refused (Http.HeaderError.controlInValue "Last-Event-ID"), "COUNT 1")
      (resumeResult, ← peer.nextLine)

/-! ## Entry point -/

private def caseNames : List String :=
  ["SSE1", "SSE2", "SSE3", "SSE4", "SSE5", "SSE6", "SSE7", "SSE8"]

/-- Each case action owns a carrier loop for its whole body, so every pool operation and every use
of a carrier the pool hands out runs on the loop's owner thread inside this continuation. -/
private def caseActions (e : CheckExecutor) : List (String × IO Bool) :=
  [ ("SSE1", LeanIn.Runtime.withCarrierLoop fun lp => runCase "SSE1" (caseSse1 lp e))
  , ("SSE2", LeanIn.Runtime.withCarrierLoop fun lp => runCase "SSE2" (caseSse2 lp e))
  , ("SSE3", LeanIn.Runtime.withCarrierLoop fun lp => runCase "SSE3" (caseSse3 lp e))
  , ("SSE4", LeanIn.Runtime.withCarrierLoop fun lp => runCase "SSE4" (caseSse4 lp e))
  , ("SSE5", LeanIn.Runtime.withCarrierLoop fun lp => runCase "SSE5" (caseSse5 lp e))
  , ("SSE6", LeanIn.Runtime.withCarrierLoop fun lp => runCase "SSE6" (caseSse6 lp e))
  , ("SSE7", LeanIn.Runtime.withCarrierLoop fun lp => runCase "SSE7" (caseSse7 lp e))
  , ("SSE8", LeanIn.Runtime.withCarrierLoop fun lp => runCase "SSE8" (caseSse8 lp e)) ]

def runCases (args : List String) : IO UInt32 := do
  let selectedNames : Option (List String) :=
    match args with
    | [] => some caseNames
    | [name] => if caseNames.contains name then some [name] else none
    | _ => none
  match selectedNames with
  | none => do
      IO.println s!"usage: transport-sse-check [{String.intercalate "|" caseNames}]"
      pure 1
  | some names => do
      let e : CheckExecutor ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
      let selected := (caseActions e).filter (fun entry => names.contains entry.1)
      try
        let mut allOk := true
        for (_, action) in selected do
          allOk := (← action) && allOk
        LeanIn.Runtime.Io.stop
        pure (if allOk then 0 else 1)
      catch error =>
        if isSetupTimeout error then
          IO.eprintln s!"HARNESS {error}"
          pure 1
        else
          throw error

end TransportSseCheck

def main (args : List String) : IO UInt32 :=
  TransportSseCheck.runCases args
