import GraphQL.Protocol.Ws
import GraphQL.Protocol.Ws.Pull
import Lean
import LeanIn.Runtime.Basic
import LeanIn.Runtime.Clock
import LeanIn.Runtime.Io
import LeanIn.Sched.Executor
import TransportWsLeanin

/-!
# `graphql-transport-ws` LeanIn adapter checks

Actor: a consumer of the public `TransportWsLeanin.Session` type.

Boundary: the public `Session.connect`, `Session.initiate`, `Session.subscribe`, `Session.send`,
`Session.cancel`, `Session.close`, and `Session.receive` operations and the pure
`SubscriptionHandle.next` step,
with each session operation run on a caller-owned LeanIn carrier loop, against a fresh loopback
RFC 6455 peer this check compiles from the tracked fixture and starts on `127.0.0.1`. For the
handshake cases the peer reports the subprotocol it parsed from the request head and the value it
wrote into the response head as separate fields, both bound to the actual exchange, and the check
parses each field rather than searching concatenated text. No public network, DNS, or external
service is involved.

The cases:
* `LI1`: the peer completes a valid upgrade echoing the client's actual offer, reports
  `connection_init`, and acknowledges it. The returned message is `connection_ack` with no
  payload, the session's connection phase is `ready`, and the reported request offer and response
  selection are each exactly `graphql-transport-ws` and equal to each other.
* `LI2`: against two otherwise valid upgrade responses on a fresh peer per mode — one with no
  `Sec-WebSocket-Protocol` field and one selecting `not-graphql-transport-ws` — the peer still
  reports the client's exact offer and its own selection, and `Session.connect` fails with
  `Error.connect (.protocol _)`.
* `LI3`: a ready session subscribes under `li3-op`; the peer observes that exact id and payload,
  delivers one result and completes the operation, and the operation's handle delivers the result
  while staying active and then ends completed under the same id.
* `LI4`: a ready session receives the peer's protocol ping carrying a fixed inbound payload; the
  returned message is that ping with the payload it actually carried, and the peer observes a pong
  built from that received payload.
* `LI5`: a ready session sends one protocol ping through the public `Session.send`; the peer reports
  the actual text it received and answers one fixed pong, and the public `Session.receive` returns
  that pong carrying the requested payload. The peer-observed ping and the returned pong payload
  are each compared as parsed JSON to the value the caller passed, so the wire frame and the reply
  are bound to the same input.
* `LI6`: a ready session subscribes under `li6-cancelled`; the peer reports that exact parsed id
  and payload and the returned handle is active. The caller cancels the active handle through the
  public `Session.cancel`; the peer's next parsed message is one `complete` for `li6-cancelled`,
  the returned handle keeps that id and is closed, and the returned session is still ready. Using
  that returned session, the caller subscribes under the distinct id `li6-next`; the peer's next
  parsed message is that subscribe and the new handle is active.
* `LI7`: a ready session closes through the public `Session.close` with code `4000` and reason
  `t3b-li7-local-close`; the peer reports the client's close frame and echoes it as the handshake
  reply, and `Session.close` returns `.ok` after that reply. The peer's single `CLOSE` row is
  parsed into its code and UTF-8 reason from that same row, and the pair is exactly
  `(4000, "t3b-li7-local-close")`.
* `LI8`: a ready session closes through the public `Session.close` with code `4001` and reason
  `t3b-li8-phase`; the peer reports the one client `CLOSE` row and echoes it, and the call returns
  `.ok` with the phase read from the returned session's connection exactly `closed`.
* `LI9`: after the handshake the peer initiates the WebSocket close with code `4002` and reason
  `t3b-li9-peer-close`, reports the close frame it sent, and observes the client's masked empty
  close reply. The public `Session.receive` returns `Inbound.closed` carrying that same parsed code
  and reason, and the returned session's connection phase is `closed`.
* `LI10`: after the handshake the peer shuts its write side down and closes the connection without
  sending a WebSocket close frame, reporting `CARRIER_EOF` once it has done so. The public
  `Session.receive` reports that clean carrier end as `Inbound.ended`, and the phase read from the
  same returned session's connection is `closed`.
* `LI11`: two subscriptions under `li11-mux-a` and `li11-mux-b` deliver through pulls while one
  pump loop performs every receive; each subscription pulls its own results in order and its
  completion.
* `LI12`: a subscription with capacity 2 receives three results; the two fitting results drain in
  FIFO order and the third is dropped with the typed overflow outcome through pull.
* `LI13`: cancelling an active operation sends exactly one complete, reports the typed cancelled
  outcome through pull, and leaves the connection usable for a second subscription that delivers.
* `LI14`: a caller-triggered reconnect closes the old carrier, opens a fresh connection, and
  resubscribes the active operation as a fresh subscription; the result queued on the first
  connection does not cross and the new connection's result is delivered.

The pull-handle cases (`LI11`–`LI14`) drive the exported `TransportWsLeanin.PullHandle` surface:
each `pump` call performs one receive, subscriptions deliver through bounded queues and pure pulls,
cancellation completes only the targeted operation, and a caller-triggered reconnect opens a fresh
connection and resubscribes the active operations as fresh subscriptions without carrying queued
results across.

The clock is read only by the harness's own watchdog and compile waits and by the transport's own
read bounds. A correct exchange finishes well inside the carrier reads established at connect and
inside the watchdog's peer-output budget. A peer-output read that does not finish inside its
operation's watchdog is a setup failure: the peer is stopped and reaped, the blocked read task is
joined within a bounded settle window, the temporary directory is removed, and the run stops
before any later case. Every case's peer is
stopped and reaped and its temporary directory removed, whether the case passed or failed; a
step that cannot be confirmed is reported and the run stops there instead of starting another
case, so a miss cannot leave a process behind or race a later case.

Run one case with its name, or every case with no argument:
  transport-ws-leanin-check [LI1|LI2|LI3|LI4|LI5|LI6|LI7|LI8|LI9|LI10|LI11|LI12|LI13|LI14]
-/

open Lean (Json)
open GraphQL.Protocol.Ws
open GraphQL.Protocol.Ws.Pull

namespace TransportWsLeaninCheck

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

/-- Assert two JSON values are equal, reporting each as its compact text. -/
private def expectJson (detail : String) (expected actual : Json) : IO Unit :=
  unless expected == actual do
    throw (IO.userError
      s!"{detail}: expected {expected.compress}, got {actual.compress}")

/-- Join a list of cleanup failures for one report line. -/
private def describeFailures (failures : Array String) : String :=
  String.intercalate "; " failures.toList

/-- Remove a peer's temporary build directory, returning the failure instead of discarding it. -/
private def removeTempReporting (tempDir : System.FilePath) : IO (Array String) := do
  try
    IO.FS.removeDirAll tempDir
    pure #[]
  catch error =>
    pure #[s!"remove the peer's temporary directory: {error}"]

/-- The cleanup failure the abort self-check injects, after the peer's real stop, reap, and
temporary-directory removal have run, so a failure to stop the run leaves no residue behind. -/
private def injectedCleanupFailure : String :=
  "the check injected a cleanup failure after the real cleanup steps"

/-- Cleanup is finished only when every step is confirmed. A step that could not be confirmed is
reported and the whole run stops before any later case can start, so a leftover process or
temporary directory cannot race the next case. -/
private def requireCleanup (label : String) (failures : Array String) : IO Unit := do
  unless failures.isEmpty do
    IO.eprintln s!"{label}: cleanup could not be confirmed \
      ({describeFailures failures}); aborting the run before any later case starts"
    IO.Process.exit 1

/-! ## The loopback peer -/

/-- The tracked peer source, found from the repository root or from the check package. -/
private def locatePeerSource : IO System.FilePath := do
  let cwd ← IO.currentDir
  let candidates : Array System.FilePath := #[
    cwd / "fixtures" / "transport" / "ws-leanin" / "peer.c",
    cwd / ".." / ".." / ".." / "fixtures" / "transport" / "ws-leanin" / "peer.c",
    cwd / ".." / ".." / "fixtures" / "transport" / "ws-leanin" / "peer.c",
    cwd / ".." / "fixtures" / "transport" / "ws-leanin" / "peer.c" ]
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

/-- How long the compiler's output pipe may take to settle after `cc` exits. A warm compile
writes well inside this window; an output that has not settled is reported and the run aborts
instead of racing a later case. -/
private def settleBound : Nat := 10000

/-- The most signal attempts made while a status query reports the child as running. A child
started with `setsid` can be signalled before its new process group exists, so a first signal can
fail with the child still alive; each retry is a real signal attempt, and the bound keeps that
race from turning into an unbounded loop. -/
private def maxSignalAttempts : Nat := 5

/-- Stop a child and reap it, or report why that could not be confirmed. A child already reported
as exited by `tryWait` is reaped and needs no signal; a failed signal is not proof the child is
gone, so its status is queried again within `maxSignalAttempts`. Every failure to confirm the
child's exit, stop it, or reap it is returned instead of discarded. -/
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
    let mut killed := false
    let mut reaped := false
    let mut failures : Array String := #[]
    let mut attempt : Nat := 0
    let mut lastError : String := ""
    while !(killed || reaped) && failures.isEmpty && attempt < maxSignalAttempts do
      attempt := attempt + 1
      try
        child.kill
        killed := true
      catch error =>
        lastError := toString error
        try
          match ← child.tryWait with
          | some _ => reaped := true
          | none => IO.sleep 5
        catch queryError =>
          failures := failures.push
            s!"stop {what}: {error}; confirming {what} exited after the failed stop: {queryError}"
    unless killed || reaped || !failures.isEmpty do
      failures := failures.push
        s!"stop {what}: still running after {maxSignalAttempts} signal attempts ({lastError})"
    if !failures.isEmpty then
      pure failures
    else if reaped then
      -- The status query already reaped the child; waiting on the same pid would fail with
      -- ECHILD instead of confirming anything.
      pure #[]
    else
      try
        let _ ← child.wait
        pure #[]
      catch error =>
        pure #[s!"reap {what}: {error}"]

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

/-- The peer-output watchdog budget for an ordinary check operation. One deadline spans the
initial `PORT` row and every later peer row of that operation, never resetting per byte or read;
a correct local exchange finishes well inside it. -/
private def peerOperationMillis : Nat := 10000

/-- The shorter budget the hidden timeout self-check uses, so its expected expiry is quick. -/
private def timeoutReadMillis : Nat := 2000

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

/-- Compile the tracked peer into a temporary directory, run `body` with the executable, and
remove the directory when the body is done. `cc` runs in its own process group so a stop also
terminates a stalled compiler rather than leaving it holding the stderr pipe. A compile failure
reports the compiler's own output, and a temporary directory that cannot be removed aborts the
run rather than leaving residue behind. `injectCleanupFailure` lets the abort self-check report a
failed removal after the real removal has run. -/
private def withPeerProgram (millis : Nat) (label : String)
    (body : System.FilePath → IO Unit) (injectCleanupFailure : Bool := false)
    (observeTemp : System.FilePath → IO Unit := fun _ => pure ()) : IO Unit := do
  let source ← locatePeerSource
  let tempDir ← IO.FS.createTempDir
  try
    observeTemp tempDir
  catch error => do
    requireCleanup label (← removeTempReporting tempDir)
    throw error
  let executable := tempDir / "graphql-ws-leanin-peer"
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
  let deadline := (← IO.monoMsNow) + millis
  let mut ccStatus? : Option UInt32 := none
  while ccStatus?.isNone && (← IO.monoMsNow) < deadline do
    match ← cc.tryWait with
    | some status => ccStatus? := some status
    | none => IO.sleep 5
  match ccStatus? with
  | none => do
      let stopped ← stopAndReap "cc" cc
      requireCleanup label (stopped ++ (← removeTempReporting tempDir))
      throw (IO.userError s!"cc did not finish within {millis} ms")
  | some status => do
      let stderr ←
        match ← awaitTask settleBound ccStderr with
        | some (.ok stderr) => pure stderr
        | some (.error error) => do
            requireCleanup label (← removeTempReporting tempDir)
            throw (IO.userError s!"reading the compiler's output failed: {error}")
        | none => do
            requireCleanup label (← removeTempReporting tempDir)
            IO.eprintln s!"{label}: the compiler's output did not settle within {settleBound} ms; \
              aborting the run"
            IO.Process.exit 1
      if status != 0 then do
        requireCleanup label (← removeTempReporting tempDir)
        throw (IO.userError
          s!"cc failed to build the loopback peer: {stderr.trimAscii.toString}")
      -- The body may fail; its failure is reported, but the temporary directory is removed and
      -- an unconfirmed removal aborts before any later case starts. The self-check appends its
      -- injected failure only after the real removal has run, so exercising the abort leaves no
      -- residue behind.
      let cleanup : IO Unit := do
        let removed ← removeTempReporting tempDir
        let injected ←
          if injectCleanupFailure then pure #[injectedCleanupFailure] else pure #[]
        requireCleanup label (removed ++ injected)
      try
        body executable
      finally
        cleanup

/-- One started peer: its ephemeral port and its next reported row. -/
private structure Peer where
  port : Nat
  nextLine : IO String

/-- Start one fresh peer process in `mode` for `body`, and stop and reap it when the body is
done, whether it succeeded or failed. The peer binds only `127.0.0.1`. The body runs on the
calling thread, which is the thread that owns the carrier loop the session's operations are
driven on. One `millis` watchdog deadline spans the initial `PORT` row and every later row the
body reads, so a peer that stops writing cannot hold the case open; on expiry the peer is stopped
and reaped, the blocked read task is joined within `settleBound`, and the distinct setup timeout
is raised for the suite to report after the outer temporary-directory cleanup. A stop or reap that
cannot be confirmed aborts the run instead of leaving a process behind to race a later case. -/
private def withPeer (label : String) (executable : System.FilePath)
    (mode : String) (body : Peer → IO Unit) (millis : Nat := peerOperationMillis) : IO Unit := do
  let child ←
    try
      IO.Process.spawn {
        cmd := executable.toString
        args := #[mode]
        stdin := .null
        stdout := .piped
        stderr := .null }
    catch error =>
      throw (IO.userError s!"{label}: the loopback peer could not be started: {error}")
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
    -- A timeout already stopped and reaped the peer and carries any cleanup failure in its own
    -- diagnostic; the outer finalizer must remove the temporary directory before the run aborts,
    -- so the exit-taking guard is left to that path. Every other failure keeps the established
    -- fail-closed cleanup report.
    unless (← timeoutStarted.get) do
      requireCleanup label failures

/-! ## Cleanup abort self-check -/

/-- Exercise the cleanup-failure abort: a real loopback peer body runs and returns promptly, so
the peer is really stopped and reaped and the temporary directory really removed; only then is a
cleanup failure injected. The run must report that failure and stop before any later case starts.
The process exiting is the passing observation; this function is reached only if the run wrongly
continues, and the entry point gives that case a status of its own. -/
private def cleanupFailureAbortCheck : IO Bool := do
  withPeerProgram 120000 "cleanup-failure-abort" (fun executable => do
      withPeer "cleanup-failure-abort" executable "li1" fun _ => pure ())
    (injectCleanupFailure := true)
  IO.println "FAIL cleanup-failure-abort: run continued after an unconfirmed cleanup"
  pure false

/-! ## Reported fields and frames -/

/-- One hexadecimal octet pair. -/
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

/-- Assert the next peer row reports the protocol field `label`. A bare label is an absent value.
The value is hexadecimal octets of exactly what the peer parsed from the request or wrote into the
response, decoded here rather than compared as a token. -/
private def expectProtocolRow (peer : Peer) (label detail : String) : IO (Option String) := do
  let row ← peer.nextLine
  let mismatch : String :=
    s!"{detail}: the peer reported {reprStr row} instead of a {label} field"
  match row.splitOn " " with
  | [rowLabel] =>
      if rowLabel == label then pure none else throw (IO.userError mismatch)
  | [rowLabel, hex] =>
      unless rowLabel == label do
        throw (IO.userError mismatch)
      match decodeHex hex with
      | none => throw (IO.userError s!"{detail}: the peer's {label} row is not hexadecimal: {row}")
      | some bytes =>
          match String.fromUTF8? bytes with
          | none => throw (IO.userError s!"{detail}: the peer's {label} value is not UTF-8")
          | some text => pure (some text)
  | _ => throw (IO.userError mismatch)

/-- Parse the next peer row as one `CLOSE <code> <hex reason>` row, returning the code and the
UTF-8 reason read from that same row. -/
private def parseCloseRow (peer : Peer) (detail : String) : IO (Nat × String) := do
  let row ← peer.nextLine
  match row.splitOn " " with
  | ["CLOSE", codeText, hex] => do
      let code ←
        match codeText.toNat? with
        | some code =>
            pure code
        | none =>
            throw (IO.userError s!"{detail}: the peer's CLOSE code is not a number: {row}")
      let reason ←
        match decodeHex hex with
        | none =>
            throw (IO.userError s!"{detail}: the peer's CLOSE reason is not hexadecimal: {row}")
        | some bytes =>
            match String.fromUTF8? bytes with
            | none => throw (IO.userError s!"{detail}: the peer's CLOSE reason is not UTF-8")
            | some reason => pure reason
      pure (code, reason)
  | _ =>
      throw (IO.userError
        s!"{detail}: the peer reported {reprStr row} instead of one close row")

/-- Assert the next peer row is one `CLOSE <code> <hex reason>` row. The code and the UTF-8 reason
are parsed from that same row, so a row whose fields disagree with the caller's code and reason
fails the assertion instead of passing on separate token searches. -/
private def expectCloseRow (peer : Peer) (detail : String) (expected : Nat × String) : IO Unit := do
  let parsed ← parseCloseRow peer detail
  expectEq detail expected parsed

/-- Require the peer's next row to be exactly `label`, a row that carries no value. -/
private def expectBareRow (peer : Peer) (label detail : String) : IO Unit := do
  let row ← peer.nextLine
  unless row == label do
    throw (IO.userError s!"{detail}: the peer reported {reprStr row} instead of {label}")

/-- Assert the next peer row is a text frame carrying exactly `expected`. The peer reports the
payload octets; the pure codec turns them into the message the assertion binds. -/
private def expectText (peer : Peer) (detail : String) (expected : Message) : IO Unit := do
  let row ← peer.nextLine
  let parsed ←
    match row.splitOn " " with
    | ["TEXT", hex] =>
      match decodeHex hex with
      | none => throw (IO.userError s!"{detail}: the peer's TEXT row is not hexadecimal: {row}")
      | some bytes =>
        match String.fromUTF8? bytes with
        | none => throw (IO.userError s!"{detail}: the peer sent text that is not UTF-8")
        | some text => pure text
    | _ => throw (IO.userError s!"{detail}: the peer reported {reprStr row} instead of a text frame")
  match Message.parse parsed with
  | .error error =>
    throw (IO.userError
      s!"{detail}: the peer's text is not a protocol message ({repr error}): {reprStr parsed}")
  | .ok actual => expectEq detail expected actual

/-! ## Session operations -/

/-- Run one adapter computation on the caller's carrier loop. -/
private def runEA (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) {α : Type}
    (program : TransportWsLeanin.EA α) : IO (Except TransportWsLeanin.Error α) :=
  LeanIn.Runtime.runOn lp e program

/-- Receive one decoded protocol message, reporting a transport failure, a close, or a clean end
as the reason the message did not arrive. -/
private def receiveMessage (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (session : TransportWsLeanin.Session) (detail : String) :
    IO (TransportWsLeanin.Session × Message) := do
  match ← runEA lp e (TransportWsLeanin.Session.receive session) with
  | .error error => throw (IO.userError s!"{detail}: {error}")
  | .ok (session, .message message) => pure (session, message)
  | .ok (_, .closed code reason) =>
    throw (IO.userError
      s!"{detail}: the connection closed ({repr code}, {reprStr reason}) instead")
  | .ok (_, .ended) => throw (IO.userError s!"{detail}: the carrier ended instead")

/-- The carrier bounds: a real connect and upgrade, a bounded read per receive. A correct
exchange finishes inside them. -/
private def checkConfig : TransportWsLeanin.Config :=
  { transport :=
      { connectTimeout := Std.Time.Millisecond.Offset.ofNat 5000 } }

/-- Controls over the caller's own hooks and clock, with a stop token nobody sets and a bounded
read per carrier read. -/
private def readControls : IO TransportLeanin.Controls := do
  let hooks ← LeanIn.Runtime.Hooks.new
  let controls ← TransportLeanin.Controls.withoutStop hooks (LeanIn.Runtime.Clock.live hooks)
  pure { controls with readDeadline := some (Std.Time.Millisecond.Offset.ofNat 10000) }

private def peerUrl (peer : Peer) (path : String) : String :=
  s!"ws://127.0.0.1:{peer.port}{path}"

/-- Connect and complete the init/ack handshake on a fresh session, so the caller starts from a
ready connection. -/
private def readySession (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (peer : Peer) : IO TransportWsLeanin.Session := do
  let controls ← readControls
  let session ←
    match ← runEA lp e
      (TransportWsLeanin.Session.connect checkConfig (peerUrl peer "/li3") controls) with
    | .error error => throw (IO.userError s!"the session connects: {error}")
    | .ok session => pure session
  let session ←
    match ← runEA lp e (TransportWsLeanin.Session.initiate session) with
    | .error error => throw (IO.userError s!"the session sends connection_init: {error}")
    | .ok session => pure session
  expectText peer "the peer observes the client's connection_init with no payload"
    (.connectionInit none)
  let (session, ack) ← receiveMessage lp e session "the client receives connection_ack"
  expectEq "the received message is connection_ack with no payload" (.connectionAck none) ack
  expectEq "the connection is ready after the acknowledgement"
    Phase.ready (TransportWsLeanin.Session.connection session).phase
  pure session

/-! ## Pull handle operations -/

/-- Open a pull handle on the peer's URL and observe the initial `connection_init` row, returning
the acknowledged handle. -/
private def openVerifiedHandle (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (peer : Peer) : IO TransportWsLeanin.PullHandle := do
  let controls ← readControls
  let handle ←
    match ← runEA lp e
        (TransportWsLeanin.PullHandle.open checkConfig (peerUrl peer "/graphql") controls) with
    | .error error => throw (IO.userError s!"the pull handle opens and acknowledges: {error}")
    | .ok handle => pure handle
  expectText peer "the peer observes connection_init with no payload" (.connectionInit none)
  pure handle

private def pullSubscribe (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (handle : TransportWsLeanin.PullHandle) (id : String) (payload : SubscribePayload)
    (capacity : Nat := defaultCapacity) : IO TransportWsLeanin.PullHandle := do
  match ← runEA lp e
      (TransportWsLeanin.PullHandle.subscribe handle id payload capacity) with
  | .error error => throw (IO.userError s!"the pull handle subscribes {id}: {error}")
  | .ok handle => pure handle

private def cancelPull (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (handle : TransportWsLeanin.PullHandle) (id : String) :
    IO TransportWsLeanin.PullHandle := do
  match ← runEA lp e (TransportWsLeanin.PullHandle.cancel handle id) with
  | .error error => throw (IO.userError s!"the pull handle cancels {id}: {error}")
  | .ok handle => pure handle

private def closePullHandle (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (handle : TransportWsLeanin.PullHandle) : IO Unit := do
  match ← runEA lp e (TransportWsLeanin.PullHandle.close handle) with
  | .error error => throw (IO.userError s!"the pull handle closes the connection: {error}")
  | .ok _ => pure ()

private def pumpOnce (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (handle : TransportWsLeanin.PullHandle) (detail : String) :
    IO (TransportWsLeanin.PullHandle × TransportWsLeanin.PumpStep) := do
  match ← runEA lp e (TransportWsLeanin.PullHandle.pump handle) with
  | .error error => throw (IO.userError s!"{detail}: pump ended as {error}")
  | .ok pair => pure pair

private def expectPumpEnqueued (detail : String) (id : String)
    (step : TransportWsLeanin.PumpStep) : IO Unit :=
  match step with
  | .message (.enqueued _ actual) => expectEq detail id actual
  | _ => throw (IO.userError s!"{detail}: the pump did not report an enqueued result for {id}")

private def expectPumpCompleted (detail : String) (id : String)
    (step : TransportWsLeanin.PumpStep) : IO Unit :=
  match step with
  | .message (.completed _ actual) => expectEq detail id actual
  | _ => throw (IO.userError s!"{detail}: the pump did not report completion for {id}")

private def expectPumpOverflow (detail : String) (id : String)
    (step : TransportWsLeanin.PumpStep) : IO Unit :=
  match step with
  | .message (.overflow _ actual) => expectEq detail id actual
  | _ => throw (IO.userError s!"{detail}: the pump did not report overflow for {id}")

private def pullDelivered (handle : TransportWsLeanin.PullHandle) (id : String)
    (detail : String) (expected : Json) : IO TransportWsLeanin.PullHandle := do
  let (handle, outcome) := TransportWsLeanin.PullHandle.pull handle id
  match outcome with
  | .delivered _ payload =>
    unless expected == payload do
      throw (IO.userError
        s!"{detail}: expected {expected.compress}, got {payload.compress}")
    pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not deliver a queued result")

private def pullCompleted (handle : TransportWsLeanin.PullHandle) (id : String)
    (detail : String) : IO TransportWsLeanin.PullHandle := do
  let (handle, outcome) := TransportWsLeanin.PullHandle.pull handle id
  match outcome with
  | .completed _ => pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not report completion")

private def pullOverflow (handle : TransportWsLeanin.PullHandle) (id : String)
    (detail : String) : IO TransportWsLeanin.PullHandle := do
  let (handle, outcome) := TransportWsLeanin.PullHandle.pull handle id
  match outcome with
  | .overflow _ => pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not report overflow")

private def pullCancelled (handle : TransportWsLeanin.PullHandle) (id : String)
    (detail : String) : IO TransportWsLeanin.PullHandle := do
  let (handle, outcome) := TransportWsLeanin.PullHandle.pull handle id
  match outcome with
  | .cancelled _ => pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not report cancellation")

private def pullIdle (handle : TransportWsLeanin.PullHandle) (id : String)
    (detail : String) : IO TransportWsLeanin.PullHandle := do
  let (handle, outcome) := TransportWsLeanin.PullHandle.pull handle id
  match outcome with
  | .idle _ => pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not report the queue idle")

private def expectCloseCode (peer : Peer) (code : Nat) : IO Unit := do
  let row ← peer.nextLine
  expectEq "the peer observes the close frame's code" s!"CLOSE {code}" row

/-- The distinct wrong selection the `li2-wrong` fixture mode writes. -/
private def wrongProtocol : String := "not-graphql-transport-ws"

/-- The operation id the LI3 lifecycle subscribes under. -/
private def li3OperationId : String := "li3-op"

/-- The nonempty subscription payload the LI3 lifecycle requests. -/
private def li3Payload : SubscribePayload :=
  { query := "subscription WatchHero { heroUpdated { id name } }"
    operationName := some "WatchHero"
    variables := some (Json.mkObj [("episode", Json.str "JEDI")]) }

/-- The result the `li3` fixture mode scripts for the operation. -/
private def li3NextPayload : Json :=
  Json.mkObj
    [ ("data",
        Json.mkObj
          [ ("heroUpdated",
              Json.mkObj [("id", Json.str "1"), ("name", Json.str "R2-D2")]) ]) ]

/-- The inbound ping payload the `li4` fixture mode sends. It is distinct from the liveness probe
payload the transport check uses, so the reply binding cannot pass on a shared fixture value. -/
private def li4PingPayload : Json :=
  Json.mkObj [("nonce", Json.str "t3b-li4-inbound")]

/-- The outbound ping payload the LI5 caller sends. It is distinct from the liveness probe and the
`li4` fixture payload, so the wire binding cannot pass on a shared fixture value. -/
private def li5PingPayload : Json :=
  Json.mkObj [("nonce", Json.str "t3b-li5-outbound")]

/-- The operation id the LI6 cancellation subscribes under and cancels. -/
private def li6CancelledId : String := "li6-cancelled"

/-- The distinct operation id the LI6 usability probe subscribes under after the cancellation. -/
private def li6NextId : String := "li6-next"

/-- The subscription payload the canceled LI6 operation requests. -/
private def li6Payload : SubscribePayload :=
  { query := "subscription WatchDroid { droidUpdated { id name } }"
    operationName := some "WatchDroid"
    variables := some (Json.mkObj [("episode", Json.str "PHANTOM")]) }

/-- The distinct subscription payload the LI6 follow-on subscription requests. -/
private def li6NextPayload : SubscribePayload :=
  { query := "subscription WatchStarship { starshipUpdated { id name } }"
    operationName := some "WatchStarship" }

/-- The close code the LI7 caller sends through the public close operation. -/
private def li7CloseCode : Nat := 4000

/-- The close reason the LI7 caller sends, distinct from any other case's text. -/
private def li7CloseReason : String := "t3b-li7-local-close"

/-- The close code the LI8 caller sends through the public close operation. -/
private def li8CloseCode : Nat := 4001

/-- The close reason the LI8 caller sends, distinct from any other case's text. -/
private def li8CloseReason : String := "t3b-li8-phase"

/-- The close code the LI9 peer initiates with after the handshake. -/
private def li9PeerCloseCode : Nat := 4002

/-- The close reason the LI9 peer initiates with, distinct from any other case's text. -/
private def li9PeerCloseReason : String := "t3b-li9-peer-close"

/-- The first subscription payload the LI11 multiplexed progress case requests. -/
private def li11SubscribeOne : SubscribePayload :=
  { query := "subscription Li11StreamA { li11A { id } }" }

/-- The second subscription payload the LI11 multiplexed progress case requests. -/
private def li11SubscribeTwo : SubscribePayload :=
  { query := "subscription Li11StreamB { li11B { id } }" }

/-- The subscription payload the LI12 bounded overflow case requests. -/
private def li12Subscribe : SubscribePayload :=
  { query := "subscription Li12Bounded { li12Bounded { id } }" }

/-- The subscription payload the LI13 cancellation case cancels. -/
private def li13CancelSubscribe : SubscribePayload :=
  { query := "subscription Li13Cancel { li13Cancel { id } }" }

/-- The distinct subscription payload the LI13 follow-on subscription requests. -/
private def li13SecondSubscribe : SubscribePayload :=
  { query := "subscription Li13Second { li13Second { id } }" }

/-- The subscription payload the LI14 reconnect resubscribes. -/
private def li14Subscribe : SubscribePayload :=
  { query := "subscription Li14Resub { li14Resub { id } }" }

/-- A result payload tagged with `mark`, so the pull assertions bind the delivered result to the
distinct value the peer sent rather than to a shared fixture. -/
private def taggedResult (mark : String) : Json :=
  Json.mkObj [("data", Json.mkObj [("result", Json.str mark)])]

/-! ## Cases -/

/-- The connection negotiates the exact subprotocol, the client initiates with no payload, and the
peer's acknowledgement arrives on a ready connection. The peer's reported request offer and
response selection are bound to the values it parsed and wrote, and to each other. -/
private def caseLi1 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI1" fun executable => do
    withPeer "LI1" executable "li1" fun peer => do
      let controls ← readControls
      let session ←
        match ← runEA lp e
          (TransportWsLeanin.Session.connect checkConfig (peerUrl peer "/li1") controls) with
        | .error error => throw (IO.userError s!"the session connects: {error}")
        | .ok session => pure session
      -- The peer reports the upgrade fields before the handshake frames, so they are read in the
      -- order it wrote them; the assertions on them come after the handshake below.
      let offered ← expectProtocolRow peer "OFFER"
        "the peer reports the request's offered subprotocol"
      let selected ← expectProtocolRow peer "SELECTED"
        "the peer reports the subprotocol it selected"
      let session ←
        match ← runEA lp e (TransportWsLeanin.Session.initiate session) with
        | .error error => throw (IO.userError s!"the session sends connection_init: {error}")
        | .ok session => pure session
      expectText peer "the peer observes the client's connection_init with no payload"
        (.connectionInit none)
      let (session, inbound) ←
        match ← runEA lp e (TransportWsLeanin.Session.receive session) with
        | .error error => throw (IO.userError s!"the client receives connection_ack: {error}")
        | .ok result => pure result
      match inbound with
      | .message message =>
        expectEq "the received message is connection_ack with no payload"
          (.connectionAck none) message
      | .closed code reason =>
        throw (IO.userError
          s!"the connection closed ({repr code}, {reprStr reason}) instead of acknowledging")
      | .ended =>
        throw (IO.userError "the carrier ended instead of acknowledging")
      expectEq "the connection is ready after the acknowledgement"
        Phase.ready (TransportWsLeanin.Session.connection session).phase
      expectEq "the request offers exactly graphql-transport-ws"
        (some TransportWsLeanin.subprotocol) offered
      expectEq "the response selects exactly the offered subprotocol"
        offered selected
      expectEq "the response selects exactly graphql-transport-ws"
        (some TransportWsLeanin.subprotocol) selected

/-- One otherwise valid upgrade response: the peer reports the client's exact offer and its own
selection, and the public connect fails with a protocol cause. -/
private def expectRefused (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor)
    (peer : Peer) (label : String) (expectedSelection : Option String) : IO Unit := do
  let controls ← readControls
  let result ← runEA lp e
    (TransportWsLeanin.Session.connect checkConfig (peerUrl peer "/li2") controls)
  let offered ← expectProtocolRow peer "OFFER"
    s!"{label}: the peer reports the request's offered subprotocol"
  expectEq s!"{label}: the request offers exactly graphql-transport-ws"
    (some TransportWsLeanin.subprotocol) offered
  let selected ← expectProtocolRow peer "SELECTED"
    s!"{label}: the peer reports the subprotocol it selected"
  expectEq s!"{label}: the response selects {repr expectedSelection}"
    expectedSelection selected
  match result with
  | .error (.connect (.protocol _)) => pure ()
  | .error error =>
    throw (IO.userError
      s!"{label}: the session fails with {error} instead of Error.connect (.protocol _)")
  | .ok _ =>
    throw (IO.userError
      s!"{label}: the session connects despite the peer selecting {repr expectedSelection}")

/-- Two otherwise valid upgrade responses on a fresh peer each: one with no selected-protocol
field and one selecting a distinct wrong value. Both are refused as the typed connect protocol
failure, and the request offer is the adapter's exact subprotocol in both. -/
private def caseLi2 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI2" fun executable => do
    withPeer "LI2/no-selection" executable "li2-none" fun peer =>
      expectRefused lp e peer "LI2/no-selection" none
    withPeer "LI2/wrong-selection" executable "li2-wrong" fun peer =>
      expectRefused lp e peer "LI2/wrong-selection" (some wrongProtocol)

/-- A ready session subscribes under `li3-op`; the peer observes exactly that id and payload,
delivers one result and completes the operation, and the handle delivers that result while
staying active and then ends completed under the same id. Every id and payload asserted below is
the field of the parsed peer message or the handle that message produced. -/
private def caseLi3 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI3" fun executable => do
    withPeer "LI3" executable "li3" fun peer => do
      let session ← readySession lp e peer
      let (session, handle) ←
        match ← runEA lp e
          (TransportWsLeanin.Session.subscribe session li3OperationId li3Payload) with
        | .error error => throw (IO.userError s!"the session subscribes: {error}")
        | .ok result => pure result
      expectText peer "the peer observes the subscribed operation id and payload"
        (.subscribe li3OperationId li3Payload)
      expectEq "the returned handle carries the requested operation id"
        li3OperationId handle.id
      expectEq "the returned handle is active" SubscriptionState.active handle.state
      let (session, first) ← receiveMessage lp e session "the client receives the operation result"
      let (firstId, firstPayload) ←
        match first with
        | .next id payload => pure (id, payload)
        | other =>
          throw (IO.userError s!"the client receives the operation result instead of {other.type}")
      expectEq "the result names the subscribed operation" li3OperationId firstId
      expectJson "the result carries the peer's payload" li3NextPayload firstPayload
      match handle.next first with
      | .delivered active delivered =>
        expectJson "the delivered payload is the peer's result" li3NextPayload delivered
        expectEq "the handle is active after delivering the result"
          SubscriptionState.active active.state
        expectEq "the active handle still names the subscribed operation"
          li3OperationId active.id
        let (_, second) ← receiveMessage lp e session "the client receives the operation completion"
        let secondId ←
          match second with
          | .complete id => pure id
          | other =>
            throw (IO.userError
              s!"the client receives the operation completion instead of {other.type}")
        expectEq "the completion names the subscribed operation" li3OperationId secondId
        match active.next second with
        | .completed final =>
          expectEq "the completed handle names the subscribed operation"
            li3OperationId final.id
          expectEq "the handle is completed after the peer's completion"
            SubscriptionState.completed final.state
        | .delivered _ _ =>
          throw (IO.userError "the handle delivers a result instead of completing")
        | .failed _ _ =>
          throw (IO.userError "the handle fails instead of completing")
        | .refused _ reason =>
          throw (IO.userError s!"the handle refuses the completion: {repr reason}")
      | .completed _ =>
        throw (IO.userError "the handle completes instead of delivering the result")
      | .failed _ _ =>
        throw (IO.userError "the handle fails instead of delivering the result")
      | .refused _ reason =>
        throw (IO.userError s!"the handle refuses the result: {repr reason}")

/-- A ready session receives the peer's protocol ping and answers it with a pong carrying the same
payload. The expected pong is built from the payload extracted from the received ping, so the
assertion binds the reply to the input instead of restating the fixture. -/
private def caseLi4 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI4" fun executable => do
    withPeer "LI4" executable "li4" fun peer => do
      let session ← readySession lp e peer
      let (_, ping) ← receiveMessage lp e session "the client receives the peer's protocol ping"
      let inbound? ←
        match ping with
        | .ping payload => pure payload
        | other =>
          throw (IO.userError s!"the client receives a protocol ping instead of {other.type}")
      let inbound ←
        match inbound? with
        | some payload => pure payload
        | none => throw (IO.userError "the received ping carries no payload")
      expectJson "the received ping carries the fixture's inbound payload" li4PingPayload inbound
      expectText peer "the peer observes the pong answering its ping with the received payload"
        (.pong (some inbound))

/-- A ready session sends one protocol ping through the public `Session.send`; the peer reports the
actual text it received and answers with one fixed pong, and the public `Session.receive` returns
that pong carrying the requested payload. The peer-observed ping and the returned pong payload are
each compared as parsed JSON to the value the caller passed, so the wire frame and the reply are
bound to the same input. -/
private def caseLi5 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI5" fun executable => do
    withPeer "LI5" executable "li5" fun peer => do
      let session ← readySession lp e peer
      let session ←
        match ← runEA lp e
          (TransportWsLeanin.Session.send session (.ping (some li5PingPayload))) with
        | .error error => throw (IO.userError s!"the session sends the protocol ping: {error}")
        | .ok session => pure session
      expectText peer "the peer observes the client's outbound ping with the requested payload"
        (.ping (some li5PingPayload))
      let (_, pong) ← receiveMessage lp e session "the client receives the peer's protocol pong"
      let returned? ←
        match pong with
        | .pong payload => pure payload
        | other =>
          throw (IO.userError s!"the client receives a protocol pong instead of {other.type}")
      let returned ←
        match returned? with
        | some payload => pure payload
        | none => throw (IO.userError "the received pong carries no payload")
      expectJson "the returned pong carries the requested ping payload" li5PingPayload returned

/-- A ready session subscribes under `li6-cancelled` and cancels that active handle through the
public `Session.cancel`. The peer reports every actual frame: its next parsed message must be one
complete for that id, and the following one must be the subscription the returned session sends
under the distinct `li6-next`, so a second complete in the follow-on position fails the assertion
that binds the next parsed message. The cancelled handle keeps its id and is closed, while the
returned session stays ready and accepts the follow-on subscription. -/
private def caseLi6 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI6" fun executable => do
    withPeer "LI6" executable "li6" fun peer => do
      let session ← readySession lp e peer
      let (session, handle) ←
        match ← runEA lp e
          (TransportWsLeanin.Session.subscribe session li6CancelledId li6Payload) with
        | .error error => throw (IO.userError s!"the session subscribes: {error}")
        | .ok result => pure result
      expectText peer "the peer observes the subscribed operation id and payload"
        (.subscribe li6CancelledId li6Payload)
      expectEq "the subscribed handle is active" SubscriptionState.active handle.state
      let (session, cancelled) ←
        match ← runEA lp e (TransportWsLeanin.Session.cancel session handle) with
        | .error error => throw (IO.userError s!"the session cancels li6-cancelled: {error}")
        | .ok result => pure result
      expectText peer "the peer observes one complete for the cancelled operation"
        (.complete li6CancelledId)
      expectEq "the cancelled handle keeps the operation id" li6CancelledId cancelled.id
      expectEq "the cancelled handle is closed" SubscriptionState.closed cancelled.state
      expectEq "the connection is ready after the cancellation"
        Phase.ready (TransportWsLeanin.Session.connection session).phase
      let (_, next) ←
        match ← runEA lp e
          (TransportWsLeanin.Session.subscribe session li6NextId li6NextPayload) with
        | .error error => throw (IO.userError s!"the session subscribes again: {error}")
        | .ok result => pure result
      expectText peer "the peer observes the follow-on subscription under li6-next"
        (.subscribe li6NextId li6NextPayload)
      expectEq "the follow-on handle carries the requested operation id" li6NextId next.id
      expectEq "the follow-on handle is active" SubscriptionState.active next.state

/-- A ready session closes through the public `Session.close` with code `4000` and reason
`t3b-li7-local-close`. The peer reports and echoes the close payload it actually received without
gating on its contents, so the operation returns `.ok` once the handshake completes; the single
`CLOSE` row is then parsed into its code and UTF-8 reason from that same row, and the pair must be
exactly the code and reason the caller passed. -/
private def caseLi7 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI7" fun executable => do
    withPeer "LI7" executable "li7" fun peer => do
      let session ← readySession lp e peer
      match ← runEA lp e
        (TransportWsLeanin.Session.close session (some li7CloseCode) li7CloseReason) with
      | .error error => throw (IO.userError s!"the session closes: {error}")
      | .ok _ => pure ()
      expectCloseRow peer "the peer reports the close handshake the operation completed"
        (li7CloseCode, li7CloseReason)

/-- A ready session closes through the public `Session.close` with code `4001` and reason
`t3b-li8-phase`. The peer reports the one client `CLOSE` row and echoes it without gating on its
contents, so the call returns `.ok` once the handshake completes; the phase read from the returned
session's connection must be exactly `closed`. -/
private def caseLi8 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI8" fun executable => do
    withPeer "LI8" executable "li8" fun peer => do
      let session ← readySession lp e peer
      match ← runEA lp e
        (TransportWsLeanin.Session.close session (some li8CloseCode) li8CloseReason) with
      | .error error => throw (IO.userError s!"the session closes: {error}")
      | .ok returned =>
        expectEq "the returned session carries the closed connection phase"
          Phase.closed (TransportWsLeanin.Session.connection returned).phase

/-- The close code and reason the public receive result reports, or `none` when that result is not
a close. Taking the pair from `Inbound.closed` alone lets the comparison below bind the returned
classification to the peer's actual wire frame. -/
private def reportedInbound? (inbound : TransportWsLeanin.Inbound) :
    Option (Option Nat × String) :=
  match inbound with
  | .closed code reason => some (code, reason)
  | .message _ => none
  | .ended => none

/-- After the handshake the peer initiates the close with code `4002` and reason
`t3b-li9-peer-close`, reporting the frame it sent and then requiring the client's masked empty
close reply. A public `Session.receive` returns that close as `Inbound.closed` carrying the same
parsed code and reason, and the received session's connection phase is `closed`. The final
comparison binds the peer's actual `CLOSE` row to the returned classification and phase together;
it does not inspect the frame text as separate tokens. -/
private def caseLi9 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI9" fun executable => do
    withPeer "LI9" executable "li9" fun peer => do
      let session ← readySession lp e peer
      let (returned, inbound) ←
        match ← runEA lp e (TransportWsLeanin.Session.receive session) with
        | .error error => throw (IO.userError s!"the client receives the peer's close: {error}")
        | .ok result => pure result
      let (peerCode, peerReason) ←
        parseCloseRow peer "the peer reports the close frame it sent"
      expectEq "the peer's close frame carries the requested code and reason"
        (li9PeerCloseCode, li9PeerCloseReason) (peerCode, peerReason)
      expectBareRow peer "CLIENT_CLOSE_EMPTY"
        "the peer observes the client's masked empty close reply"
      expectEq
        "the peer's close frame and the public receive agree on code, reason, and closed phase"
        (some (some peerCode, peerReason), Phase.closed)
        (reportedInbound? inbound, (TransportWsLeanin.Session.connection returned).phase)

/-- After the handshake the peer shuts its write side down and closes the connection without
sending a WebSocket close frame, reporting `CARRIER_EOF` once it has done so. A public
`Session.receive` then returns a clean end, and the phase read from that same returned session's
connection must be `closed`. The assertion compares the returned classification and the returned
phase together, so an end that leaves the protocol state unchanged fails here. -/
private def caseLi10 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI10" fun executable => do
    withPeer "LI10" executable "li10" fun peer => do
      let session ← readySession lp e peer
      let (returned, inbound) ←
        match ← runEA lp e (TransportWsLeanin.Session.receive session) with
        | .error error =>
          throw (IO.userError s!"the client receives the clean carrier end: {error}")
        | .ok result => pure result
      expectBareRow peer "CARRIER_EOF"
        "the peer reports the clean carrier end after the acknowledgement"
      expectEq
        "a clean carrier end is reported and closes the returned protocol state"
        (.ended, Phase.closed)
        (inbound, (TransportWsLeanin.Session.connection returned).phase)

/-- Two subscriptions under `li11-mux-a` and `li11-mux-b` deliver through pulls while one pump
loop performs every receive: three results and two completions are received through five pump
calls, then each subscription pulls its own results in order and its completion. -/
private def caseLi11 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI11" fun executable => do
    withPeer "LI11" executable "li11" fun peer => do
      let handle ← openVerifiedHandle lp e peer
      let handle ← pullSubscribe lp e handle "li11-mux-a" li11SubscribeOne
      expectText peer "the peer observes the li11-mux-a subscription"
        (.subscribe "li11-mux-a" li11SubscribeOne)
      let handle ← pullSubscribe lp e handle "li11-mux-b" li11SubscribeTwo
      expectText peer "the peer observes the li11-mux-b subscription"
        (.subscribe "li11-mux-b" li11SubscribeTwo)
      let (handle, first) ← pumpOnce lp e handle "the first pumped message"
      expectPumpEnqueued "the pump enqueues the first li11-mux-a result" "li11-mux-a" first
      let (handle, second) ← pumpOnce lp e handle "the second pumped message"
      expectPumpEnqueued "the pump enqueues the li11-mux-b result" "li11-mux-b" second
      let (handle, third) ← pumpOnce lp e handle "the third pumped message"
      expectPumpEnqueued "the pump enqueues the second li11-mux-a result" "li11-mux-a" third
      let (handle, fourth) ← pumpOnce lp e handle "the fourth pumped message"
      expectPumpCompleted "the pump reports completion of li11-mux-a" "li11-mux-a" fourth
      let (handle, fifth) ← pumpOnce lp e handle "the fifth pumped message"
      expectPumpCompleted "the pump reports completion of li11-mux-b" "li11-mux-b" fifth
      let handle ← pullDelivered handle "li11-mux-a" "li11-mux-a pulls its first result"
        (taggedResult "li11-a-1")
      let handle ← pullDelivered handle "li11-mux-a" "li11-mux-a pulls its second result"
        (taggedResult "li11-a-2")
      let handle ← pullCompleted handle "li11-mux-a" "li11-mux-a pulls its completion"
      let handle ← pullDelivered handle "li11-mux-b" "li11-mux-b pulls its result"
        (taggedResult "li11-b-1")
      let handle ← pullCompleted handle "li11-mux-b" "li11-mux-b pulls its completion"
      closePullHandle lp e handle

/-- A subscription with capacity 2 receives three results: the two fitting results stay queued
and drain in order, the third is dropped with the typed overflow outcome. -/
private def caseLi12 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI12" fun executable => do
    withPeer "LI12" executable "li12" fun peer => do
      let handle ← openVerifiedHandle lp e peer
      let handle ← pullSubscribe lp e handle "li12-bounded-op" li12Subscribe (capacity := 2)
      expectText peer "the peer observes the li12-bounded-op subscription"
        (.subscribe "li12-bounded-op" li12Subscribe)
      let (handle, first) ← pumpOnce lp e handle "the first pumped result"
      expectPumpEnqueued "the first result fits the two-entry queue" "li12-bounded-op" first
      let (handle, second) ← pumpOnce lp e handle "the second pumped result"
      expectPumpEnqueued "the second result fits the two-entry queue" "li12-bounded-op" second
      let (handle, third) ← pumpOnce lp e handle "the third pumped result"
      expectPumpOverflow "the third result overflows the two-entry queue" "li12-bounded-op" third
      let handle ← pullDelivered handle "li12-bounded-op" "the queue delivers its first result"
        (taggedResult "li12-bounded-1")
      let handle ← pullDelivered handle "li12-bounded-op" "the queue delivers its second result"
        (taggedResult "li12-bounded-2")
      let handle ← pullOverflow handle "li12-bounded-op"
        "the queue reports the dropped third result"
      closePullHandle lp e handle

/-- Cancelling one subscription sends exactly one complete, reports the typed cancelled outcome,
and leaves the connection usable for a second subscription that still delivers. -/
private def caseLi13 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI13" fun executable => do
    withPeer "LI13" executable "li13" fun peer => do
      let handle ← openVerifiedHandle lp e peer
      let handle ← pullSubscribe lp e handle "li13-cancel-op" li13CancelSubscribe
      expectText peer "the peer observes the li13-cancel-op subscription"
        (.subscribe "li13-cancel-op" li13CancelSubscribe)
      let handle ← cancelPull lp e handle "li13-cancel-op"
      expectText peer "the peer observes exactly one complete for the cancelled operation"
        (.complete "li13-cancel-op")
      let handle ← pullCancelled handle "li13-cancel-op"
        "the cancelled operation reports the typed cancelled outcome"
      let handle ← pullSubscribe lp e handle "li13-next-op" li13SecondSubscribe
      expectText peer "the peer observes the li13-next-op subscription on the same connection"
        (.subscribe "li13-next-op" li13SecondSubscribe)
      let (handle, step) ← pumpOnce lp e handle "the pumped follow-on operation result"
      expectPumpEnqueued "the pump enqueues the follow-on operation result" "li13-next-op" step
      let handle ← pullDelivered handle "li13-next-op"
        "the follow-on operation delivers its result" (taggedResult "li13-second-1")
      closePullHandle lp e handle

/-- A caller-triggered reconnect closes the old carrier, opens a fresh connection, handshakes,
and resubscribes the active operation as a fresh subscription; the result queued on the old
connection does not cross, and the fresh subscription delivers a new result. -/
private def caseLi14 (lp : LeanIn.Runtime.Io.CarrierLoop) (e : CheckExecutor) : IO Unit := do
  withPeerProgram 120000 "LI14" fun executable => do
    withPeer "LI14" executable "li14" fun peer => do
      let handle ← openVerifiedHandle lp e peer
      let handle ← pullSubscribe lp e handle "li14-resub-op" li14Subscribe
      expectText peer "the first connection subscribes li14-resub-op"
        (.subscribe "li14-resub-op" li14Subscribe)
      let (handle, step) ← pumpOnce lp e handle "the first connection's pumped result"
      expectPumpEnqueued "the pump enqueues li14-resub-1 on the first connection"
        "li14-resub-op" step
      let controls ← readControls
      let handle ←
        match ← runEA lp e
            (TransportWsLeanin.PullHandle.reconnect handle checkConfig
              (peerUrl peer "/graphql") controls) with
        | .error error => throw (IO.userError s!"the pull handle reconnects: {error}")
        | .ok handle => pure handle
      expectCloseCode peer 1000
      expectText peer "the second connection sends connection_init with no payload"
        (.connectionInit none)
      expectText peer "the second connection resubscribes li14-resub-op with its original payload"
        (.subscribe "li14-resub-op" li14Subscribe)
      let (handle, step) ← pumpOnce lp e handle "the new connection's pumped result"
      expectPumpEnqueued "the pump enqueues li14-resub-2 on the new connection"
        "li14-resub-op" step
      let handle ← pullDelivered handle "li14-resub-op"
        "the resubscribed operation delivers li14-resub-2 and not li14-resub-1"
        (taggedResult "li14-resub-2")
      let handle ← pullIdle handle "li14-resub-op"
        "no queued result from the old connection crosses the reconnect boundary"
      closePullHandle lp e handle
      expectCloseCode peer 1000

/-! ## Entry point -/

/-- Run a list of case actions in order. A setup timeout thrown from one action propagates here,
so no later action runs. -/
private def runActions (actions : List (String × IO Bool)) : IO Bool := do
  let mut ok := true
  for (_, action) in actions do
    ok := (← action) && ok
  pure ok

private def runSelected (cases : List (String × IO Bool)) (only? : Option String) : IO UInt32 := do
  let selected :=
    match only? with
    | none => cases
    | some name => cases.filter (fun entry => entry.1 == name)
  let ok ← runActions selected
  LeanIn.Runtime.Io.stop
  pure (if ok then 0 else 1)

/-- Deterministically exercise the peer-output watchdog. A normal `LI1` case and a later sentinel
action run first in the same invocation, so the sentinel detector is affirmative on the healthy
read path. Then a fresh `li1` peer prints `PORT` and waits for a handshake the body never begins,
so `peer.nextLine` can only end when the watchdog stops the peer. The check requires body entry
after the port row, the distinct bound diagnostic, a confirmed peer stop and reap, a settled read
task, the recorded temporary directory gone after the outer finalizer, and the later sentinel
action absent, so a passing check shows the setup abort stopped the run with no residue. -/
private def timeoutReadCheck : IO Bool := do
  let fail (detail : String) : IO Bool := do
    IO.println s!"FAIL timeout-read: {detail}"
    pure false
  let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let sentinel ← IO.mkRef false
  let sentinelAction : IO Bool :=
    runCase "timeout-read-sentinel" (sentinel.set true)
  let controlAction : IO Bool :=
    runCase "timeout-read-control"
      (LeanIn.Runtime.withCarrierLoop fun lp => caseLi1 lp e)
  let controlOk ←
    runActions [("timeout-read-control", controlAction),
      ("timeout-read-sentinel", sentinelAction)]
  if !controlOk then
    return ← fail "the normal peer-row control did not pass"
  unless (← sentinel.get) do
    return ← fail "the sentinel detector was absent in the normal peer-row control"
  sentinel.set false
  let enteredBody ← IO.mkRef false
  let tempSeen ← IO.mkRef (none : Option System.FilePath)
  let tempPresent ← IO.mkRef false
  let started ← IO.monoMsNow
  let timeoutAction : IO Bool :=
    runCase "timeout-read" do
      withPeerProgram 120000 "timeout-read" (fun executable => do
          withPeer "timeout-read" executable "li1" (fun peer => do
              enteredBody.set true
              let _ ← peer.nextLine)
            (millis := timeoutReadMillis))
        (observeTemp := fun dir => do
          tempSeen.set (some dir)
          tempPresent.set (← System.FilePath.pathExists dir))
  let outcome ←
    try
      let _ ← runActions [("timeout-read", timeoutAction),
        ("timeout-read-sentinel", sentinelAction)]
      pure none
    catch error => pure (some error)
  let elapsed := (← IO.monoMsNow) - started
  if !(← enteredBody.get) then
    return ← fail "the watchdog expired before the body read the port row"
  match outcome with
  | none => fail "the peer-output read did not report a setup timeout"
  | some error =>
      let message := toString error
      if !isSetupTimeout error then
        fail s!"the read reported {reprStr message} instead of a setup timeout"
      else if !message.contains s!"did not finish within {timeoutReadMillis} ms" then
        fail s!"the setup timeout did not report its bound: {reprStr message}"
      else if !message.contains "the peer was stopped and reaped" then
        fail s!"the setup timeout did not confirm the peer stop and reap: {reprStr message}"
      else if !message.contains "the blocked read task settled" then
        fail s!"the setup timeout did not confirm the blocked read settled: {reprStr message}"
      else if ← sentinel.get then
        fail "a later case ran after the timeout abort"
      else
        match ← tempSeen.get with
        | none => fail "the temporary directory was not observed while the peer was active"
        | some tempDir =>
            if !(← tempPresent.get) then
              fail s!"the temporary directory {tempDir} was absent while the peer was active"
            else if ← System.FilePath.pathExists tempDir then
              fail s!"the temporary directory {tempDir} survived the timeout cleanup"
            else do
              IO.println s!"PASS timeout-read: the body reached its peer row read, the watchdog \
                stopped and reaped the peer and joined the blocked read task, the outer finalizer \
                removed the temporary directory, and the later sentinel case did not run \
                ({elapsed} ms)"
              pure true

def runCases (only? : Option String) : IO UInt32 := do
  try
    match only? with
    | some "--timeout-read-check" =>
        if ← timeoutReadCheck then pure 0 else pure 1
    | some "--cleanup-failure-abort-check" =>
        -- Only reached when the run wrongly continued: the abort itself exits with a status of 1.
        if ← cleanupFailureAbortCheck then pure 0 else pure 3
    | _ => do
      let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
      let cases : List (String × IO Bool) := [
        ("LI1", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI1" (caseLi1 lp e)),
        ("LI2", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI2" (caseLi2 lp e)),
        ("LI3", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI3" (caseLi3 lp e)),
        ("LI4", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI4" (caseLi4 lp e)),
        ("LI5", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI5" (caseLi5 lp e)),
        ("LI6", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI6" (caseLi6 lp e)),
        ("LI7", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI7" (caseLi7 lp e)),
        ("LI8", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI8" (caseLi8 lp e)),
        ("LI9", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI9" (caseLi9 lp e)),
        ("LI10", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI10" (caseLi10 lp e)),
        ("LI11", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI11" (caseLi11 lp e)),
        ("LI12", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI12" (caseLi12 lp e)),
        ("LI13", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI13" (caseLi13 lp e)),
        ("LI14", LeanIn.Runtime.withCarrierLoop fun lp => runCase "LI14" (caseLi14 lp e))]
      match only? with
      | some requested =>
          if cases.any (fun entry => entry.1 == requested) then
            runSelected cases only?
          else do
            let supported := String.intercalate ", " (cases.map (fun entry => entry.1))
            IO.println s!"FAIL CASE: {reprStr requested} is not a supported case name; \
              supported names are: {supported}"
            pure 1
      | none => runSelected cases none
  catch error =>
    if isSetupTimeout error then
      IO.eprintln s!"HARNESS {error}"
      pure 1
    else
      throw error

def run (args : List String) : IO UInt32 :=
  match args with
  | [] => runCases none
  | [name] => runCases (some name)
  | _ => do
      IO.println "FAIL CASE: pass at most one case name \
        (LI1, LI2, LI3, LI4, LI5, LI6, LI7, LI8, LI9, LI10, LI11, LI12, LI13, or LI14)"
      pure 1

end TransportWsLeaninCheck

def main (args : List String) : IO UInt32 := TransportWsLeaninCheck.run args
