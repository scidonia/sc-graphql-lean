import GraphQL.Protocol.Ws
import GraphQL.Protocol.Ws.Pull
import TransportWsStd
import Lean

/-!
# `graphql-transport-ws` adapter checks

Actor: a Lean package consumer holding an exported `TransportWsStd.Session`.

Boundary: the public `TransportWsStd.Session` surface (`connect`, `initiate`, `subscribe`,
`send`, `receive`, `cancel`, `close`) over the pinned `websocket-std` client, driven against a
loopback RFC 6455 peer this check starts on `127.0.0.1`. The peer is transport-only: it prints
the exact payload octets of every frame it receives, and this check parses them with the pure
`GraphQL.Protocol.Ws.Message` codec. Each case starts a fresh peer and reads its close frame or
its carrier end when the case finishes.

Each case prints one result and the run exits nonzero when any case does not hold. The clock is
read only for the local monotonic watchdog and by the transport's own exchange bounds; it is
never protocol input, and no assertion depends on elapsed time. Those bounds are hang guards: a
correct exchange finishes well inside them. When the watchdog expires it stops and reaps whatever
that case has started and gives the case a bounded window to settle. A stop, reap, or temporary
removal it cannot confirm is reported, and the run stops there instead of starting another case;
so does a case that still has not settled, so a miss cannot leave a process behind or race a later
case. The watchdog spans the whole case: compiling the tracked peer, starting it, reading its port
row, and driving the exchange. No public network, DNS, or external service is involved.

Run one case with its name, or every case with no argument:
  transport-ws-check [WS1|WS2|WS3|WS4|WS5|WS6]
The watchdog's own cleanup can be exercised on its own:
  transport-ws-check --timeout-cleanup-check
The abort path for a case that cannot settle after its peer is stopped:
  transport-ws-check --unsettled-abort-check
The abort path for a cleanup step that cannot be confirmed:
  transport-ws-check --cleanup-failure-abort-check
The compiler status-poll failure and its confirmed-cleanup and abort paths:
  transport-ws-check --compiler-poll-check
  transport-ws-check --compiler-poll-cleanup-failure-abort-check
The compiler startup retry, exercised with an injected first signal failure:
  transport-ws-check --compiler-startup-timeout-check
The reaped status of a failed signal, exercised with a live child and an injected failure:
  transport-ws-check --compiler-reaped-child-check

The pull-handle cases (`WS9`–`WS12`) drive the exported `TransportWsStd.PullHandle` surface: one
caller-loop pump performs each single receive, subscriptions deliver through bounded queues and
pure pulls, cancellation completes only the targeted operation, and a caller-triggered reconnect
opens a fresh connection and resubscribes the active operations as fresh subscriptions without
carrying queued results across.
-/

open Lean (Json)
open GraphQL.Protocol.Ws
open GraphQL.Protocol.Ws.Pull

namespace TransportWsCheck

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

private def expectEq {α : Type} [BEq α] [Repr α] (detail : String) (expected actual : α) :
    IO Unit :=
  unless expected == actual do
    throw (IO.userError s!"{detail}: expected {repr expected}, got {repr actual}")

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

/-- Cleanup is finished only when every step is confirmed. A step that could not be confirmed is
reported and the whole run stops before any later case can start, so a leftover process or
temporary directory cannot race the next case. -/
private def requireCleanup (label : String) (failures : Array String) : IO Unit := do
  unless failures.isEmpty do
    IO.eprintln s!"{label}: cleanup could not be confirmed \
      ({describeFailures failures}); aborting the run before any later case starts"
    IO.Process.exit 1

/-- How many times a failed signal may be retried while a status query still reports the child as
running. A child started with `setsid` can be signalled before its new process group exists, so a
first signal can fail with the child still alive; each retry is a real signal attempt, and the
bound keeps that race from turning into an unbounded loop. -/
private def maxSignalAttempts : Nat := 5

/-- The outcome of one signal attempt in `stopAndReap`: a real signal was sent and the child is
expected to exit, a failed signal met a child whose status query already reaped it, a failed signal
met a child that is confirmed still running so another attempt is warranted, or the attempt failed
in a way the caller must not retry past. -/
private inductive SignalOutcome where
  | signalSent
  | reaped
  | retry
  | failed (failure : String)

/-- Stop a child and reap it, or report why that could not be confirmed. A child that `tryWait`
already reported as exited is reaped and needs no signal; a lost race with a child that exited on
its own is accepted only when reaping confirms that exit. A failed signal is not proof the child is
gone: its status is queried again, and a status query that already reaped it ends the stop without
a second wait on the same pid, while a child that is still running is signalled again within
`maxSignalAttempts`. `wait` is called only after a real signal was sent, because a status query
that returned a status has already reaped the child. Every failure to confirm the child's exit,
stop it, or reap it is returned instead of discarded, and so is an exhausted retry.
`firstSignalFault` replaces the first signal attempt with a one-shot failure, `onLiveRetry` runs
when a failed signal meets a child that is confirmed still running, and `statusHook` replaces the
status query there; all three exist so a self-check can exercise the retry and reaped paths
deterministically instead of waiting for the startup race. -/
private def stopAndReap {cfg : IO.Process.StdioConfig} (what : String)
    (child : IO.Process.Child cfg) (firstSignalFault : Option (IO Unit) := none)
    (onLiveRetry : IO Unit := pure ())
    (statusHook : Option (IO (Option UInt32)) := none) : IO (Array String) := do
  let initial : Except String (Option UInt32) ←
    try
      pure (.ok (← child.tryWait))
    catch error =>
      pure (.error s!"check whether {what} had already exited: {error}")
  match initial with
  | .error failure => pure #[failure]
  | .ok (some _) => pure #[]
  | .ok none => do
    let mut signalled := false
    let mut reaped := false
    let mut failures : Array String := #[]
    let mut attempt : Nat := 0
    let mut lastError : String := ""
    while !(signalled || reaped) && failures.isEmpty && attempt < maxSignalAttempts do
      attempt := attempt + 1
      let outcome : SignalOutcome ←
        try
          match firstSignalFault with
          | some fault =>
            if attempt == 1 then do
              fault
              throw (IO.userError "the injected first signal attempt did not fail")
            else do
              child.kill
              pure SignalOutcome.signalSent
          | none => do
            child.kill
            pure SignalOutcome.signalSent
        catch error => do
          lastError := toString error
          try
            let status ←
              match statusHook with
              | some hook => hook
              | none => child.tryWait
            match status with
            | some _ => pure .reaped
            | none => do
              onLiveRetry
              IO.sleep 5
              pure .retry
          catch queryError =>
            pure (.failed
              s!"stop {what}: {error}; confirming {what} exited after the failed stop: \
                {queryError}")
      match outcome with
      | .signalSent => signalled := true
      | .reaped => reaped := true
      | .retry => pure ()
      | .failed failure => failures := failures.push failure
    unless signalled || reaped || !failures.isEmpty do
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

/-! ## The loopback peer -/

/-- The tracked peer source, found from the repository root or from the check package. -/
private def locatePeerSource : IO System.FilePath := do
  let cwd ← IO.currentDir
  let candidates : Array System.FilePath := #[
    cwd / "fixtures" / "transport" / "ws" / "peer.c",
    cwd / ".." / ".." / ".." / "fixtures" / "transport" / "ws" / "peer.c",
    cwd / ".." / ".." / "fixtures" / "transport" / "ws" / "peer.c",
    cwd / ".." / "fixtures" / "transport" / "ws" / "peer.c" ]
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

/-- How long a timed-out case may take to settle after its peer is stopped. The transport's own
read and close bounds are shorter, so a settled case returns well inside this window; a case that
does not is reported and the run aborts instead of racing a later case. -/
private def settleBound : Nat := 10000

/-- The deadline the runtime teardown self-check gives one peer-backed run. It spans compiling and
starting the peer as well as the exchange, so it is far longer than the check's own wait: a warm
compile of the tracked peer takes a fraction of a second here, and the check asserts body entry so
an expiry during compilation fails rather than passing. -/
private def timeoutCleanupMillis : Nat := 10000

/-- The cleanup failure the abort self-check injects, after the peer's real stop, reap, and removal
have run, so a failure to stop the run leaves no residue behind. -/
private def injectedCleanupFailure : String :=
  "the check injected a failed peer stop after the real cleanup steps"

/-- The compiler status-poll failure the self-check injects after the compiler child has spawned,
so the failure branch is exercised deterministically instead of waiting for a real poll error. -/
private def injectedCompilerPollFailure : String :=
  "the check injected a compiler status-poll failure after the child was spawned"

/-- The compiler-stage cleanup failure the abort self-check injects, after the real stop, reap, and
temporary removal have run, so a failure to stop the run leaves no residue behind. -/
private def injectedCompilerCleanupFailure : String :=
  "the check injected a failed compiler cleanup after the real stop, reap, and removal"

/-- The first signal attempt the startup self-check replaces with an ESRCH-like failure while the
compiler child is confirmed still running, so the bounded retry is exercised deterministically
instead of waiting for the startup race. -/
private def injectedCompilerSignalFailure : String :=
  "the check injected a failed first signal attempt (ESRCH) while the compiler child was live"

/-- Test-only fault injection for the compiler stage. `pollError` makes the status probe throw
after the compiler child has spawned; `stall` runs a long-lived stand-in instead of `cc` so that
child is certainly live when the probe fails; `injectCleanupFailure` appends a cleanup failure
after the real stop, reap, and removal; `firstSignalFault` replaces the first signal attempt with a
one-shot failure and `onLiveRetry` reports a retry that met a child confirmed still running;
`reapOnFailedSignal` replaces the status query after that failed signal with one that confirms a
live child, kills and reaps it, and reports the reaped status; `observe` records the temporary
directory once the child exists, and `cleanup` records the failures reported by the compiler-stage
cleanup. -/
private structure CompilerProbe where
  pollError : Bool := false
  stall : Bool := false
  injectCleanupFailure : Bool := false
  firstSignalFault : Option (IO Unit) := none
  onLiveRetry : IO Unit := pure ()
  reapOnFailedSignal : Bool := false
  observe : System.FilePath → IO Unit := fun _ => pure ()
  cleanup : Array String → IO Unit := fun _ => pure ()

/-- One started peer: its ephemeral port and its next reported row. -/
private structure Peer where
  port : Nat
  nextLine : IO String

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

/-- Compile the tracked peer into a temporary directory, start it in `mode`, and run `body`, all
under one `millis` deadline that spans compilation, peer startup, the port row, and the exchange.
The peer binds only `127.0.0.1`. A timeout stops and reaps whatever exists at that stage, removes
the temporary directory, and settles the stage's tasks within `settleBound`; a stage that still has
not settled aborts the run instead of racing a later case, and so does any stop, reap, or removal
that could not be confirmed. `injectPeerCleanupFailure` lets the abort self-check report a failed
peer-cleanup step after the real stop, reap, and removal have run, and `probe` drives the
compiler-stage fault injection of the status-poll and startup-retry self-checks. -/
private def withPeer (millis : Nat) (label : String) (mode : String)
    (body : Peer → IO Unit) (injectPeerCleanupFailure : Bool := false)
    (probe : CompilerProbe := {}) : IO Unit := do
  let source ← locatePeerSource
  let tempDir ← IO.FS.createTempDir
  let executable := tempDir / "graphql-ws-peer"
  let deadline := (← IO.monoMsNow) + millis
  -- The compiler runs in its own process group so `kill` also terminates a stalled `cc1` rather
  -- than leaving it holding the stderr pipe after the driver is gone. The self-check substitutes a
  -- long-lived stand-in for `cc` so its injected status-poll failure always meets a live child.
  let ccChild ←
    try
      if probe.stall then
        IO.Process.spawn {
          cmd := "sh"
          args := #["-c",
            "marker=transport-ws-check-stalled-cc; : > \"$0\"; while :; do sleep 60; done",
            (tempDir / "stalled-cc.ready").toString]
          stdin := .null
          stdout := .null
          stderr := .piped
          setsid := true }
      else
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
  let ccStderr ← IO.asTask ccChild.stderr.readToEnd
  -- The status query the reaped-status self-check substitutes after its injected signal failure:
  -- it waits for the stalled stand-in's readiness marker, which the child writes only after its
  -- `setsid` process group exists, so the kill cannot race that group; it then confirms the child
  -- is still live, kills and reaps it, and returns the reaped status. The stop must finish from
  -- that status without waiting on the pid a second time.
  let failedSignalStatus : Option (IO (Option UInt32)) :=
    if probe.reapOnFailedSignal then
      some (do
        let readyMarker := tempDir / "stalled-cc.ready"
        let readyDeadline := (← IO.monoMsNow) + 5000
        let mut ready := false
        while !ready && (← IO.monoMsNow) < readyDeadline do
          ready ← System.FilePath.pathExists readyMarker
          unless ready do IO.sleep 2
        unless ready do
          throw (IO.userError "the stalled compiler stand-in did not start within 5000 ms")
        match ← ccChild.tryWait with
        | some _ =>
          throw (IO.userError
            "the stalled compiler stand-in was not live at the injected signal failure")
        | none => pure ()
        ccChild.kill
        match ← awaitExit ccChild.tryWait ((← IO.monoMsNow) + settleBound) with
        | some status => pure (some status)
        | none =>
          throw (IO.userError "the killed compiler stand-in was not reaped"))
    else
      none
  let stopCompiler : IO (Array String) := do
    let stopped ← stopAndReap "cc" ccChild probe.firstSignalFault probe.onLiveRetry
      failedSignalStatus
    let removed ← removeTempReporting tempDir
    let failures := stopped ++ removed
    probe.cleanup failures
    let injected ←
      if probe.injectCleanupFailure then pure #[injectedCompilerCleanupFailure] else pure #[]
    pure (failures ++ injected)
  -- A status poll can fail at any point in the wait loop. The failure is caught here so the
  -- compiler is still stopped and reaped and its temporary directory removed before the ordinary
  -- case error is reported; an unconfirmed cleanup aborts the run instead.
  let compilerPoll : IO (Option UInt32) :=
    if probe.pollError then do
      -- The stand-in writes its readiness marker after `setsid` and before it loops, so waiting
      -- for the marker rules out a `kill` that races the child's new process group.
      let readyMarker := tempDir / "stalled-cc.ready"
      let readyDeadline := (← IO.monoMsNow) + 5000
      let mut ready := false
      while !ready && (← IO.monoMsNow) < readyDeadline do
        ready ← System.FilePath.pathExists readyMarker
        unless ready do IO.sleep 2
      unless ready do
        throw (IO.userError "the stalled compiler stand-in did not start within 5000 ms")
      match ← ccChild.tryWait with
      | some _ =>
          throw (IO.userError
            "the stalled compiler stand-in exited before the injected status-poll failure")
      | none => throw (IO.userError injectedCompilerPollFailure)
    else
      ccChild.tryWait
  let compilerOutcome : Except String (Option UInt32) ←
    try
      probe.observe tempDir
      pure (.ok (← awaitExit compilerPoll deadline))
    catch error =>
      pure (.error (toString error))
  match compilerOutcome with
  | .error pollError => do
      requireCleanup label (← stopCompiler)
      match ← awaitTask settleBound ccStderr with
      | none => do
          IO.eprintln s!"{label}: the compiler's output did not settle within {settleBound} ms \
            after its status poll failed; aborting the run"
          IO.Process.exit 1
      | some _ =>
          throw (IO.userError s!"{label}: polling the compiler's status failed: {pollError}")
  | .ok none => do
      requireCleanup label (← stopCompiler)
      match ← awaitTask settleBound ccStderr with
      | none => do
          IO.eprintln s!"{label}: the compiler did not settle within {settleBound} ms after its \
            process group was stopped; aborting the run"
          IO.Process.exit 1
      | some _ => throw (IO.userError s!"{label}: did not finish within {millis} ms")
  | .ok (some exitCode) => do
      let stderr ←
        match ← awaitTask settleBound ccStderr with
        | some (.ok stderr) => pure stderr
        | some (.error error) => do
            requireCleanup label (← removeTempReporting tempDir)
            throw (IO.userError s!"reading the compiler's output failed: {error}")
        | none => do
            let failures ← removeTempReporting tempDir
            let cleanup :=
              if failures.isEmpty then "" else s!"; cleanup also failed: {describeFailures failures}"
            IO.eprintln s!"{label}: the compiler's output did not settle within {settleBound} ms; \
              aborting the run{cleanup}"
            IO.Process.exit 1
      if exitCode != 0 then do
        requireCleanup label (← removeTempReporting tempDir)
        throw (IO.userError
          s!"cc failed to build the loopback peer: {stderr.trimAscii.toString}")
      let child ←
        try
          IO.Process.spawn {
            cmd := executable.toString
            args := #[mode]
            stdin := .piped
            stdout := .piped
            stderr := .piped }
        catch error => do
          requireCleanup label (← removeTempReporting tempDir)
          throw (IO.userError s!"the loopback peer could not be started: {error}")
      let stopPeer : IO (Array String) := do
        let stopped ← stopAndReap "the peer" child
        let removed ← removeTempReporting tempDir
        let injected ←
          if injectPeerCleanupFailure then pure #[injectedCleanupFailure] else pure #[]
        pure (stopped ++ removed ++ injected)
      let exchange : IO Unit := do
        let portRow ← readLineFrom child.stdout 128
        let text := portRow.trimAscii.toString
        let port? : Option Nat :=
          if text.startsWith "PORT " then (text.drop 5).toString.toNat? else none
        match port? with
        | none =>
          throw (IO.userError
            s!"the loopback peer printed {reprStr text} instead of a port row")
        | some port =>
          let nextLine : IO String := do
            let row ← readLineFrom child.stdout 65536
            pure row.trimAscii.toString
          body { port, nextLine }
      let task ← IO.asTask exchange
      let mut finished := false
      let mut expired := false
      while !finished && !expired do
        match ← IO.getTaskState task with
        | .finished => finished := true
        | _ =>
          if (← IO.monoMsNow) ≥ deadline then
            expired := true
          else
            IO.sleep 5
      if expired then
        requireCleanup label (← stopPeer)
        -- A task blocked in carrier IO cannot be cancelled, so stopping the peer is what makes it
        -- return; bound the join so a case stuck elsewhere cannot hold the suite open or race it.
        match ← awaitTask settleBound task with
        | none => do
            IO.eprintln s!"{label}: the exchange did not settle within {settleBound} ms after \
              its peer was stopped; aborting the run"
            IO.Process.exit 1
        | some outcome =>
            let settleNote :=
              match outcome with
              | .ok () => ""
              | .error error => s!"; the case ended as {error} once its peer was stopped"
            throw (IO.userError s!"{label}: did not finish within {millis} ms{settleNote}")
      let outcome ← IO.wait task
      requireCleanup label (← stopPeer)
      match outcome with
      | .ok () => pure ()
      | .error error => throw error

/-- Exercise the watchdog's cleanup on its own. The `ws1` peer prints its port and then waits for
a client that never starts the handshake, so the case's first `nextLine` can only end when the
watchdog stops the peer. The check passes when the body was entered, the watchdog reported the
check's own bound, and the case settled. Body entry is asserted on its own because the deadline
also spans compiling and starting the peer: the marker set here, inside the body after the port
row was parsed, tells a runtime teardown apart from an expiry during compilation, and a check that
never entered the body fails rather than passing. An unconfirmed stop, reap, or removal aborts the
run before it can be reported as a pass, so a passing check has no cleanup residue. -/
private def timeoutCleanupCheck : IO Bool := do
  let enteredBody ← IO.mkRef false
  let started ← IO.monoMsNow
  let reported ←
    try
      withPeer timeoutCleanupMillis "timeout-cleanup" "ws1" fun peer => do
        enteredBody.set true
        let _ ← peer.nextLine
      pure none
    catch error => pure (some (toString error))
  let elapsed := (← IO.monoMsNow) - started
  if !(← enteredBody.get) then
    IO.println s!"FAIL timeout-cleanup: the watchdog expired during compilation or startup, so \
      the case never reached its body and no runtime teardown was exercised"
    pure false
  else
    match reported with
    | none => do
        IO.println "FAIL timeout-cleanup: the watchdog did not report a bound"
        pure false
    | some message => do
        if !message.contains s!"did not finish within {timeoutCleanupMillis} ms" then
          IO.println s!"FAIL timeout-cleanup: the watchdog reported {reprStr message}"
          pure false
        else do
          IO.println s!"PASS timeout-cleanup: the case entered its body and the watchdog cleaned \
            up its processes and temporary directory and joined the case in {elapsed} ms"
          pure true

/-- Exercise the abort path: a body that ignores the peer and sleeps, so stopping the peer cannot
settle it. The watchdog must stop the peer, wait out its settle bound, report that the case is
still unsettled, and exit the process before any later case can start. The process exiting is the
passing observation; this function is reached only if the run wrongly continues. -/
private def unsettledAbortCheck : IO Bool := do
  try
    withPeer 2000 "unsettled-abort" "ws1" fun _ => IO.sleep 60000
    IO.println "FAIL unsettled-abort: the run continued past an unsettled case"
    pure false
  catch error => do
    IO.println s!"FAIL unsettled-abort: the case settled instead of aborting ({error})"
    pure false

/-- Exercise the cleanup-failure abort: the peer's cleanup reports a failure after its real stop,
reap, and removal, so the watchdog must report it and stop the whole run before any later case
starts. The process exiting with that report is the passing observation; this function is reached
only if the run wrongly continues, and the entry point gives that case a status of its own. -/
private def cleanupFailureAbortCheck : IO Bool := do
  withPeer timeoutCleanupMillis "cleanup-failure-abort" "ws1"
    (fun _ => pure ()) (injectPeerCleanupFailure := true)
  IO.println "FAIL cleanup-failure-abort: the run continued after an unconfirmed cleanup"
  pure false

/-- Deterministically exercise the compiler-stage status-poll failure. The compiler is replaced by
a long-lived stand-in so the child is certainly live when the injected probe fails. The branch must
stop and reap that child, remove the temporary directory, and confirm the cleanup before the poll
error surfaces as an ordinary case error; the child and temporary directory must leave no residue.
-/
private def compilerPollCheck : IO Bool := do
  let observedTemp ← IO.mkRef (none : Option System.FilePath)
  let observedCleanup ← IO.mkRef (none : Option (Array String))
  let reported ←
    try
      withPeer 60000 "compiler-poll" "ws1" (fun _ => pure ())
        (probe := {
          pollError := true
          stall := true
          observe := fun dir => observedTemp.set (some dir)
          cleanup := fun failures => observedCleanup.set (some failures) })
      pure none
    catch error => pure (some (toString error))
  let fail (detail : String) : IO Bool := do
    IO.println s!"FAIL compiler-poll: {detail}"
    pure false
  match reported with
  | none => fail "the injected status-poll error did not surface"
  | some message =>
      if !message.contains injectedCompilerPollFailure then
        fail s!"the surfaced error was {reprStr message} instead of the injected poll failure"
      else
        match ← observedTemp.get with
        | none => fail "the compiler child was never observed"
        | some tempDir =>
            if ← System.FilePath.pathExists tempDir then
              fail s!"the temporary directory {tempDir} survived the status-poll failure"
            else
              match ← observedCleanup.get with
              | none =>
                  fail "stop, reap, and removal did not run before the poll error surfaced"
              | some failures =>
                  if !failures.isEmpty then
                    fail s!"the poll-failure cleanup was not confirmed: {describeFailures failures}"
                  else do
                    IO.println "PASS compiler-poll: the status-poll error surfaced only after the \
                      live compiler stand-in was stopped and reaped, its temporary directory was \
                      removed, and cleanup was confirmed"
                    pure true

/-- Deterministically exercise the compiler-stage startup race. A stalled compiler child is
started under a status deadline that has already passed, so cleanup begins at once, and the first
signal attempt is replaced by a one-shot failure while a status query confirms the child is still
running. The bounded retry must stop the child with a real signal, reap it, settle its stderr task,
remove its temporary directory, and report the ordinary deadline error rather than a cleanup
failure. The check does not await the stand-in's readiness marker: it records only the temporary
directory, and `withPeer` proceeds from spawn straight into the already-expired deadline, so this
exercises the immediate zero-deadline cleanup path. The retry is therefore what carries the real
signal through the startup window instead of an awaited marker. -/
private def compilerStartupTimeoutCheck : IO Bool := do
  let observedTemp ← IO.mkRef (none : Option System.FilePath)
  let observedCleanup ← IO.mkRef (none : Option (Array String))
  let faultFired ← IO.mkRef false
  let retriedWhileLive ← IO.mkRef false
  let reported ←
    try
      withPeer 0 "compiler-startup" "ws1" (fun _ => pure ())
        (probe := {
          stall := true
          firstSignalFault := some (do
            faultFired.set true
            throw (IO.userError injectedCompilerSignalFailure))
          onLiveRetry := retriedWhileLive.set true
          observe := fun dir => observedTemp.set (some dir)
          cleanup := fun failures => observedCleanup.set (some failures) })
      pure none
    catch error => pure (some (toString error))
  let fail (detail : String) : IO Bool := do
    IO.println s!"FAIL compiler-startup: {detail}"
    pure false
  if !(← faultFired.get) then
    fail "the first signal attempt did not run the injected failure"
  else if !(← retriedWhileLive.get) then
    fail "the injected failure did not meet a live compiler child, so no retry ran"
  else
    match ← observedTemp.get with
    | none => fail "the compiler child was never observed"
    | some tempDir =>
        if ← System.FilePath.pathExists tempDir then
          fail s!"the temporary directory {tempDir} survived the startup cleanup"
        else
          match ← observedCleanup.get with
          | none => fail "stop, reap, and removal did not run after the startup deadline"
          | some failures =>
              if !failures.isEmpty then
                fail s!"the retried startup cleanup was not confirmed: {describeFailures failures}"
              else
                match reported with
                | none => fail "the immediate deadline did not surface as a case error"
                | some message =>
                    if !message.contains "did not finish within 0 ms" then
                      fail s!"the surfaced error was {reprStr message} instead of the deadline"
                    else do
                      IO.println "PASS compiler-startup: the injected first signal failure met a \
                        live compiler child, the bounded retry stopped and reaped it for real, its \
                        stderr task settled, its temporary directory was removed, and no cleanup \
                        failure surfaced"
                      pure true

/-- Deterministically exercise the reaped-status branch of `stopAndReap`. A stalled compiler
stand-in is started under a zero deadline, so its status is confirmed live and then the deadline
expires at once. The first signal attempt is replaced by a one-shot failure, and the status query
after it is replaced by a hook that waits for the stand-in's readiness marker, confirms it is still
live, kills and reaps it, and returns the reaped `waitpid` status. The stop must treat that status
as the reap and finish without a second `wait` on the already-reaped pid, which would fail with
ECHILD; the compiler's stderr task must settle, its temporary directory must be removed, cleanup
must be confirmed, and the ordinary deadline error must surface instead of a `reap cc` failure. The
check is selected on its own, so a pass also shows that no later case ran. -/
private def compilerReapedChildCheck : IO Bool := do
  let observedTemp ← IO.mkRef (none : Option System.FilePath)
  let observedCleanup ← IO.mkRef (none : Option (Array String))
  let faultFired ← IO.mkRef false
  let reported ←
    try
      withPeer 0 "compiler-reaped-child" "ws1" (fun _ => pure ())
        (probe := {
          stall := true
          firstSignalFault := some (do
            faultFired.set true
            throw (IO.userError injectedCompilerSignalFailure))
          reapOnFailedSignal := true
          observe := fun dir => observedTemp.set (some dir)
          cleanup := fun failures => observedCleanup.set (some failures) })
      pure none
    catch error => pure (some (toString error))
  let fail (detail : String) : IO Bool := do
    IO.println s!"FAIL compiler-reaped-child: {detail}"
    pure false
  if !(← faultFired.get) then
    fail "the first signal attempt did not run the injected failure"
  else
    match ← observedTemp.get with
    | none => fail "the compiler child was never observed"
    | some tempDir =>
        if ← System.FilePath.pathExists tempDir then
          fail s!"the temporary directory {tempDir} survived the reaped-status cleanup"
        else
          match ← observedCleanup.get with
          | none => fail "stop, reap, and removal did not run after the reaped status"
          | some failures =>
              if !failures.isEmpty then
                fail s!"the reaped-status cleanup was not confirmed: {describeFailures failures}"
              else
                match reported with
                | none => fail "the immediate deadline did not surface as a case error"
                | some message =>
                    if message.contains "reap cc" then
                      fail s!"the reaped child was waited on a second time: {reprStr message}"
                    else if !message.contains "did not finish within 0 ms" then
                      fail s!"the surfaced error was {reprStr message} instead of the deadline"
                    else do
                      IO.println "PASS compiler-reaped-child: the failed first signal met a live \
                        compiler stand-in that the status hook then killed and reaped, the \
                        reaped status finished its cleanup without a second wait on the pid, \
                        the compiler's output settled, its temporary directory was removed, \
                        and the ordinary deadline error surfaced instead of a cleanup failure"
                      pure true

/-- Exercise the compiler status-poll branch's fatal cleanup boundary: after the real stop, reap,
and temporary removal, an injected cleanup failure must stop the whole run before any later case
starts. The process exiting with that report is the passing observation; this function is reached
only if the run wrongly continues, and the entry point gives that case a status of its own. The
temporary directory is announced before the abort so the caller can also confirm it was removed. -/
private def compilerPollCleanupFailureAbortCheck : IO Bool := do
  withPeer 60000 "compiler-poll-cleanup-failure-abort" "ws1" (fun _ => pure ())
    (probe := {
      pollError := true
      stall := true
      injectCleanupFailure := true
      observe := fun dir => IO.println s!"TEMP {dir}" })
  IO.println "FAIL compiler-poll-cleanup-failure-abort: the run continued after an unconfirmed \
    compiler cleanup"
  pure false

/-! ## Reported frames -/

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

/-- Assert the next peer row is the close frame carrying the requested code and reason. -/
private def expectClose (peer : Peer) (code : Nat) (reason : String) : IO Unit := do
  let row ← peer.nextLine
  let observed ←
    match row.splitOn " " with
    | ["CLOSE", codeText, reasonHex] => do
      let observedCode ←
        match codeText.toNat? with
        | some code => pure code
        | none => throw (IO.userError s!"the peer's CLOSE row has no numeric code: {row}")
      let observedReason ←
        match decodeHex reasonHex with
        | none => throw (IO.userError s!"the peer's CLOSE row is not hexadecimal: {row}")
        | some bytes =>
          match String.fromUTF8? bytes with
          | none => throw (IO.userError "the peer's close reason is not UTF-8")
          | some text => pure text
      pure (observedCode, observedReason)
    | _ => throw (IO.userError s!"the peer reported {reprStr row} instead of a close frame")
  expectEq "the peer observes the requested close code and reason" (code, reason) observed

/-! ## Session operations -/

/-- The carrier bounds: a real connect and upgrade, a bounded read per receive, and a bounded
close handshake. A correct exchange finishes inside them. -/
private def checkConfig : TransportWsStd.Config :=
  { transport :=
      { connectTimeout := some (Std.Time.Millisecond.Offset.ofNat 5000)
        deadline := some (Std.Time.Millisecond.Offset.ofNat 10000) }
    readDeadline := some (Std.Time.Millisecond.Offset.ofNat 5000)
    closeTimeout := some (Std.Time.Millisecond.Offset.ofNat 3000) }

private def connectPeer (peer : Peer) : IO TransportWsStd.Session := do
  match ← TransportWsStd.Session.connect checkConfig
      s!"ws://127.0.0.1:{peer.port}/graphql" with
  | .error error =>
    throw (IO.userError s!"the session connects over the offered subprotocol: {error}")
  | .ok session => pure session

private def initiate (session : TransportWsStd.Session) : IO TransportWsStd.Session := do
  match ← TransportWsStd.Session.initiate session with
  | .error error => throw (IO.userError s!"the session sends connection_init: {error}")
  | .ok session => pure session

private def subscribe (session : TransportWsStd.Session) (id : String)
    (payload : SubscribePayload) : IO (TransportWsStd.Session × SubscriptionHandle) := do
  match ← TransportWsStd.Session.subscribe session id payload with
  | .error error => throw (IO.userError s!"the session subscribes {id}: {error}")
  | .ok pair => pure pair

private def send (session : TransportWsStd.Session) (message : Message) :
    IO TransportWsStd.Session := do
  match ← TransportWsStd.Session.send session message with
  | .error error => throw (IO.userError s!"the session sends {message.type}: {error}")
  | .ok session => pure session

private def receiveMessage (session : TransportWsStd.Session) (detail : String) :
    IO (TransportWsStd.Session × Message) := do
  match ← TransportWsStd.Session.receive session with
  | .error error => throw (IO.userError s!"{detail}: receive ended as {error}")
  | .ok (session, .message message) => pure (session, message)
  | .ok (_, .closed code reason) =>
    throw (IO.userError s!"{detail}: the peer closed the connection ({repr code}, {reprStr reason})")
  | .ok (_, .ended) => throw (IO.userError s!"{detail}: the carrier ended")

private def closeSession (session : TransportWsStd.Session) : IO Unit := do
  match ← TransportWsStd.Session.close session with
  | .error error => throw (IO.userError s!"the session closes the connection: {error}")
  | .ok _ => pure ()

/-! ## Pull handle operations -/

/-- Open a pull handle on the peer's URL, observe the subprotocol offer and the initial
`connection_init` row, and return the acknowledged handle. -/
private def openVerifiedHandle (peer : Peer) : IO TransportWsStd.PullHandle := do
  let handle ←
    match ← TransportWsStd.PullHandle.open checkConfig
        s!"ws://127.0.0.1:{peer.port}/graphql" with
    | .error error => throw (IO.userError s!"the pull handle opens and acknowledges: {error}")
    | .ok handle => pure handle
  let protocolRow ← peer.nextLine
  expectEq "the peer observes the graphql-transport-ws subprotocol offer"
    s!"PROTOCOL {TransportWsStd.subprotocol}" protocolRow
  expectText peer "the peer observes connection_init with no payload" (.connectionInit none)
  pure handle

private def pullSubscribe (handle : TransportWsStd.PullHandle) (id : String)
    (payload : SubscribePayload) (capacity : Nat := defaultCapacity) :
    IO TransportWsStd.PullHandle := do
  match ← TransportWsStd.PullHandle.subscribe handle id payload capacity with
  | .error error => throw (IO.userError s!"the pull handle subscribes {id}: {error}")
  | .ok handle => pure handle

private def cancelPull (handle : TransportWsStd.PullHandle) (id : String) :
    IO TransportWsStd.PullHandle := do
  match ← TransportWsStd.PullHandle.cancel handle id with
  | .error error => throw (IO.userError s!"the pull handle cancels {id}: {error}")
  | .ok handle => pure handle

private def closePullHandle (handle : TransportWsStd.PullHandle) : IO Unit := do
  match ← TransportWsStd.PullHandle.close handle with
  | .error error => throw (IO.userError s!"the pull handle closes the connection: {error}")
  | .ok _ => pure ()

private def pumpOnce (handle : TransportWsStd.PullHandle) (detail : String) :
    IO (TransportWsStd.PullHandle × TransportWsStd.PumpStep) := do
  match ← TransportWsStd.PullHandle.pump handle with
  | .error error => throw (IO.userError s!"{detail}: pump ended as {error}")
  | .ok pair => pure pair

private def expectPumpEnqueued (detail : String) (id : String)
    (step : TransportWsStd.PumpStep) : IO Unit :=
  match step with
  | .message (.enqueued _ actual) => expectEq detail id actual
  | _ => throw (IO.userError s!"{detail}: the pump did not report an enqueued result for {id}")

private def expectPumpCompleted (detail : String) (id : String)
    (step : TransportWsStd.PumpStep) : IO Unit :=
  match step with
  | .message (.completed _ actual) => expectEq detail id actual
  | _ => throw (IO.userError s!"{detail}: the pump did not report completion for {id}")

private def expectPumpOverflow (detail : String) (id : String)
    (step : TransportWsStd.PumpStep) : IO Unit :=
  match step with
  | .message (.overflow _ actual) => expectEq detail id actual
  | _ => throw (IO.userError s!"{detail}: the pump did not report overflow for {id}")

private def pullDelivered (handle : TransportWsStd.PullHandle) (id : String) (detail : String)
    (expected : Json) : IO TransportWsStd.PullHandle := do
  let (handle, outcome) := TransportWsStd.PullHandle.pull handle id
  match outcome with
  | .delivered _ payload =>
    unless expected == payload do
      throw (IO.userError
        s!"{detail}: expected {expected.compress}, got {payload.compress}")
    pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not deliver a queued result")

private def pullCompleted (handle : TransportWsStd.PullHandle) (id : String) (detail : String) :
    IO TransportWsStd.PullHandle := do
  let (handle, outcome) := TransportWsStd.PullHandle.pull handle id
  match outcome with
  | .completed _ => pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not report completion")

private def pullOverflow (handle : TransportWsStd.PullHandle) (id : String) (detail : String) :
    IO TransportWsStd.PullHandle := do
  let (handle, outcome) := TransportWsStd.PullHandle.pull handle id
  match outcome with
  | .overflow _ => pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not report overflow")

private def pullCancelled (handle : TransportWsStd.PullHandle) (id : String) (detail : String) :
    IO TransportWsStd.PullHandle := do
  let (handle, outcome) := TransportWsStd.PullHandle.pull handle id
  match outcome with
  | .cancelled _ => pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not report cancellation")

private def pullIdle (handle : TransportWsStd.PullHandle) (id : String) (detail : String) :
    IO TransportWsStd.PullHandle := do
  let (handle, outcome) := TransportWsStd.PullHandle.pull handle id
  match outcome with
  | .idle _ => pure handle
  | _ => throw (IO.userError s!"{detail}: the pull did not report the queue idle")

private def expectCloseCode (peer : Peer) (code : Nat) : IO Unit := do
  let row ← peer.nextLine
  expectEq "the peer observes the close frame's code" s!"CLOSE {code}" row

/-- Connect, observe the offered subprotocol, and complete the init/ack handshake on a fresh
session. -/
private def readySession (peer : Peer) : IO TransportWsStd.Session := do
  let session ← connectPeer peer
  let protocolRow ← peer.nextLine
  expectEq "the peer observes the graphql-transport-ws subprotocol offer"
    s!"PROTOCOL {TransportWsStd.subprotocol}" protocolRow
  let session ← initiate session
  expectText peer "the peer observes connection_init with no payload" (.connectionInit none)
  let (session, ack) ← receiveMessage session "the client receives connection_ack"
  expectEq "the received message is connection_ack with no payload" (.connectionAck none) ack
  expectEq "the connection is ready after the acknowledgement" Phase.ready session.connection.phase
  pure session

/-! ## Case data -/

private def subscribeQuery : String :=
  "subscription WatchHero { heroUpdated { id name } }"

private def subscribePayload : SubscribePayload :=
  { query := subscribeQuery
    operationName := some "WatchHero"
    variables := some (Json.mkObj [("episode", Json.str "JEDI")]) }

private def secondQuery : String :=
  "subscription WatchVillain { villainUpdated { id name } }"

private def secondPayload : SubscribePayload :=
  { query := secondQuery }

private def nextPayload : Json :=
  Json.mkObj
    [ ("data",
        Json.mkObj
          [ ("heroUpdated",
              Json.mkObj [("id", Json.str "1"), ("name", Json.str "R2-D2")]) ]) ]

private def probePayload : Json :=
  Json.mkObj [("nonce", Json.str "liveness-7")]

private def muxSubscribeOne : SubscribePayload :=
  { query := "subscription MuxStreamA { muxA { id } }" }

private def muxSubscribeTwo : SubscribePayload :=
  { query := "subscription MuxStreamB { muxB { id } }" }

private def boundedSubscribe : SubscribePayload :=
  { query := "subscription BoundedStream { bounded { id } }" }

private def cancelSubscribe : SubscribePayload :=
  { query := "subscription CancelStream { cancelStream { id } }" }

private def secondSubscribe : SubscribePayload :=
  { query := "subscription SecondStream { secondStream { id } }" }

private def resubSubscribe : SubscribePayload :=
  { query := "subscription ResubStream { resubStream { id } }" }

private def taggedResult (mark : String) : Json :=
  Json.mkObj [("data", Json.mkObj [("result", Json.str mark)])]

/-! ## Cases -/

/-- The connection negotiates the exact subprotocol, the client initiates with no payload, the
peer's acknowledgement arrives, and the session is ready. -/
private def caseWs1 : IO Unit :=
  withPeer 60000 "WS1" "ws1" fun peer => do
    let session ← readySession peer
    closeSession session

/-- A ready session subscribes under `op-1`; the peer observes that id and payload, delivers one
result and completes the operation, and the returned handle ends completed. -/
private def caseWs2 : IO Unit :=
  withPeer 60000 "WS2" "ws2" fun peer => do
    let session ← readySession peer
    let (session, handle) ← subscribe session "op-1" subscribePayload
    expectText peer "the peer observes the subscribed operation id and payload"
      (.subscribe "op-1" subscribePayload)
    let (session, first) ← receiveMessage session "the client receives the operation result"
    expectEq "the delivered message is next for op-1 with the peer's payload"
      (.next "op-1" nextPayload) first
    let afterResult := handle.next first
    match afterResult with
    | .delivered _ payload =>
      unless payload == nextPayload do
        throw (IO.userError s!"the handle delivers the result for op-1: \
          expected {nextPayload.compress}, got {payload.compress}")
    | .completed _ =>
      throw (IO.userError "the handle completed instead of delivering the result for op-1")
    | .failed _ _ =>
      throw (IO.userError "the handle failed instead of delivering the result for op-1")
    | .refused _ reason =>
      throw (IO.userError s!"the handle refused the result for op-1: {repr reason}")
    let (session, second) ← receiveMessage session "the client receives the operation completion"
    expectEq "the delivered message is complete for op-1" (.complete "op-1") second
    let afterComplete := (SubscriptionOutcome.handle afterResult).next second
    match afterComplete with
    | .completed final =>
      expectEq "the subscription handle ends completed" SubscriptionState.completed final.state
    | .delivered _ _ =>
      throw (IO.userError "the handle delivered a result instead of completing")
    | .failed _ _ =>
      throw (IO.userError "the handle failed instead of completing")
    | .refused _ reason =>
      throw (IO.userError s!"the handle refused the completion: {repr reason}")
    closeSession session

/-- The peer's protocol ping is reported to the caller and a pong carrying exactly the same
payload reaches the peer. -/
private def caseWs3 : IO Unit :=
  withPeer 60000 "WS3" "ws3" fun peer => do
    let session ← readySession peer
    let (session, ping) ← receiveMessage session "the client receives the peer's protocol ping"
    expectEq "the received message is the peer's ping with its payload"
      (.ping (some probePayload)) ping
    expectText peer "the peer observes the pong answering its ping with the same payload"
      (.pong (some probePayload))
    closeSession session

/-- A client protocol ping reaches the peer with its payload, and the peer's pong is delivered to
the caller carrying that payload. -/
private def caseWs4 : IO Unit :=
  withPeer 60000 "WS4" "ws4" fun peer => do
    let session ← readySession peer
    let session ← send session (.ping (some probePayload))
    expectText peer "the peer observes the client's ping with its payload"
      (.ping (some probePayload))
    let (session, pong) ← receiveMessage session "the client receives the peer's protocol pong"
    expectEq "the received message is the peer's pong with the ping payload"
      (.pong (some probePayload)) pong
    closeSession session

/-- Cancelling one operation sends exactly one complete for its id, closes only that handle, and
leaves the socket usable for another subscription. -/
private def caseWs5 : IO Unit :=
  withPeer 60000 "WS5" "ws5" fun peer => do
    let session ← readySession peer
    let (session, handle) ← subscribe session "cancel-op" subscribePayload
    expectEq "the subscribed handle is active" SubscriptionState.active handle.state
    expectText peer "the peer observes the initial subscription under cancel-op"
      (.subscribe "cancel-op" subscribePayload)
    let (session, cancelled) ←
      match ← TransportWsStd.Session.cancel session handle with
      | .error error => throw (IO.userError s!"the session cancels cancel-op: {error}")
      | .ok pair => pure pair
    expectText peer "the peer observes one complete for the cancelled operation"
      (.complete "cancel-op")
    expectEq "the cancelled handle keeps the operation id" "cancel-op" cancelled.id
    expectEq "the cancelled handle is closed" SubscriptionState.closed cancelled.state
    let (session, _) ← subscribe session "op-2" secondPayload
    expectText peer "the peer observes the second subscription under op-2"
      (.subscribe "op-2" secondPayload)
    closeSession session

/-- Closing the connection carries the requested code and reason to the peer, which echoes the
close frame, and the returned session reports the connection closed. -/
private def caseWs6 : IO Unit :=
  withPeer 60000 "WS6" "ws6" fun peer => do
    let session ← readySession peer
    let code := 4400
    let reason := "consumer finished"
    let closedSession ←
      match ← TransportWsStd.Session.close session (some code) reason with
      | .error error => throw (IO.userError s!"the session closes the connection: {error}")
      | .ok closedSession => pure closedSession
    expectClose peer code reason
    expectEq "the returned session reports the connection closed after the close handshake"
      Phase.closed closedSession.connection.phase

/-- A finished operation's id may be reused: the first handle completes through the peer's
`complete`, and resubscribing the same id starts a new active handle whose subscribe the peer
observes with the second payload. -/
private def caseWs7 : IO Unit :=
  withPeer 60000 "WS7" "ws7" fun peer => do
    let session ← readySession peer
    let reuseId := "reuse-op"
    let (session, handle) ← subscribe session reuseId subscribePayload
    expectText peer "the peer observes the first subscription under reuse-op"
      (.subscribe reuseId subscribePayload)
    let (session, complete) ←
      receiveMessage session "the client receives complete for the first reuse-op subscription"
    expectEq "the received message is complete for reuse-op" (.complete reuseId) complete
    match handle.next complete with
    | .completed final =>
      expectEq "the first reuse-op handle ends completed"
        SubscriptionState.completed final.state
    | .delivered _ _ =>
      throw (IO.userError "the first reuse-op handle delivered a result instead of completing")
    | .failed _ _ =>
      throw (IO.userError "the first reuse-op handle failed instead of completing")
    | .refused _ reason =>
      throw (IO.userError s!"the first reuse-op handle refused the completion: {repr reason}")
    let (session, reused) ← subscribe session reuseId secondPayload
    expectEq "the reused handle is active" SubscriptionState.active reused.state
    expectText peer "the peer observes the second subscription under the reused id"
      (.subscribe reuseId secondPayload)
    expectEq "the reused handle keeps the requested id" reuseId reused.id
    closeSession session

/-- A finished operation's id refuses a later local `complete`: the public send returns the typed
`operationFinished` refusal without writing a frame, so the close frame is the peer's only
remaining report and a stray text row would fail the close assertion. -/
private def caseWs8 : IO Unit :=
  withPeer 60000 "WS8" "ws8" fun peer => do
    let session ← readySession peer
    let (session, handle) ← subscribe session "finished-op" subscribePayload
    expectText peer "the peer observes the initial subscription under finished-op"
      (.subscribe "finished-op" subscribePayload)
    let (session, complete) ←
      receiveMessage session "the client receives complete for finished-op"
    expectEq "the received message is complete for finished-op"
      (.complete "finished-op") complete
    match handle.next complete with
    | .completed final =>
      expectEq "the finished-op handle ends completed"
        SubscriptionState.completed final.state
    | .delivered _ _ =>
      throw (IO.userError "the finished-op handle delivered a result instead of completing")
    | .failed _ _ =>
      throw (IO.userError "the finished-op handle failed instead of completing")
    | .refused _ reason =>
      throw (IO.userError s!"the finished-op handle refused the completion: {repr reason}")
    match ← TransportWsStd.Session.send session (.complete "finished-op") with
    | .error (.refused (.operationFinished id)) =>
      expectEq "the refusal names the finished operation" "finished-op" id
    | .error error =>
      throw (IO.userError
        s!"the finished operation's complete is refused with the wrong cause: {error}")
    | .ok _ =>
      throw (IO.userError
        "the finished operation's complete is refused as operationFinished, not written")
    let code := 4402
    let reason := "refusal verified"
    match ← TransportWsStd.Session.close session (some code) reason with
    | .error error => throw (IO.userError s!"the session closes the connection: {error}")
    | .ok _ => pure ()
    expectClose peer code reason

/-- Two subscriptions share one pump: three results and two completions are received through
five pump calls, then each subscription pulls its own results in order and its completion. -/
private def caseWs9 : IO Unit :=
  withPeer 60000 "WS9" "ws9" fun peer => do
    let handle ← openVerifiedHandle peer
    let handle ← pullSubscribe handle "mux-a" muxSubscribeOne
    expectText peer "the peer observes the mux-a subscription"
      (.subscribe "mux-a" muxSubscribeOne)
    let handle ← pullSubscribe handle "mux-b" muxSubscribeTwo
    expectText peer "the peer observes the mux-b subscription"
      (.subscribe "mux-b" muxSubscribeTwo)
    let (handle, first) ← pumpOnce handle "the first pumped message"
    expectPumpEnqueued "the pump enqueues the first mux-a result" "mux-a" first
    let (handle, second) ← pumpOnce handle "the second pumped message"
    expectPumpEnqueued "the pump enqueues the mux-b result" "mux-b" second
    let (handle, third) ← pumpOnce handle "the third pumped message"
    expectPumpEnqueued "the pump enqueues the second mux-a result" "mux-a" third
    let (handle, fourth) ← pumpOnce handle "the fourth pumped message"
    expectPumpCompleted "the pump reports completion of mux-a" "mux-a" fourth
    let (handle, fifth) ← pumpOnce handle "the fifth pumped message"
    expectPumpCompleted "the pump reports completion of mux-b" "mux-b" fifth
    let handle ← pullDelivered handle "mux-a" "mux-a pulls its first result"
      (taggedResult "mux-a-1")
    let handle ← pullDelivered handle "mux-a" "mux-a pulls its second result"
      (taggedResult "mux-a-2")
    let handle ← pullCompleted handle "mux-a" "mux-a pulls its completion"
    let handle ← pullDelivered handle "mux-b" "mux-b pulls its result"
      (taggedResult "mux-b-1")
    let handle ← pullCompleted handle "mux-b" "mux-b pulls its completion"
    closePullHandle handle

/-- A subscription with capacity 2 receives three results: the two fitting results stay queued
and drain in order, the third is dropped with the typed overflow outcome. -/
private def caseWs10 : IO Unit :=
  withPeer 60000 "WS10" "ws10" fun peer => do
    let handle ← openVerifiedHandle peer
    let handle ← pullSubscribe handle "bounded-op" boundedSubscribe (capacity := 2)
    expectText peer "the peer observes the bounded-op subscription"
      (.subscribe "bounded-op" boundedSubscribe)
    let (handle, first) ← pumpOnce handle "the first pumped result"
    expectPumpEnqueued "the first result fits the two-entry queue" "bounded-op" first
    let (handle, second) ← pumpOnce handle "the second pumped result"
    expectPumpEnqueued "the second result fits the two-entry queue" "bounded-op" second
    let (handle, third) ← pumpOnce handle "the third pumped result"
    expectPumpOverflow "the third result overflows the two-entry queue" "bounded-op" third
    let handle ← pullDelivered handle "bounded-op" "the queue delivers its first result"
      (taggedResult "bounded-1")
    let handle ← pullDelivered handle "bounded-op" "the queue delivers its second result"
      (taggedResult "bounded-2")
    let handle ← pullOverflow handle "bounded-op" "the queue reports the dropped third result"
    closePullHandle handle

/-- Cancelling one subscription sends exactly one complete, reports the typed cancelled outcome,
and leaves the connection usable for a second subscription that still delivers. -/
private def caseWs11 : IO Unit :=
  withPeer 60000 "WS11" "ws11" fun peer => do
    let handle ← openVerifiedHandle peer
    let handle ← pullSubscribe handle "pump-cancel-op" cancelSubscribe
    expectText peer "the peer observes the pump-cancel-op subscription"
      (.subscribe "pump-cancel-op" cancelSubscribe)
    let handle ← cancelPull handle "pump-cancel-op"
    expectText peer "the peer observes exactly one complete for the cancelled operation"
      (.complete "pump-cancel-op")
    let handle ← pullCancelled handle "pump-cancel-op"
      "the cancelled operation reports the typed cancelled outcome"
    let handle ← pullSubscribe handle "pump-second-op" secondSubscribe
    expectText peer "the peer observes the pump-second-op subscription on the same connection"
      (.subscribe "pump-second-op" secondSubscribe)
    let (handle, step) ← pumpOnce handle "the pumped second operation result"
    expectPumpEnqueued "the pump enqueues the second operation result" "pump-second-op" step
    let handle ← pullDelivered handle "pump-second-op" "the second operation delivers its result"
      (taggedResult "second-1")
    closePullHandle handle

/-- A caller-triggered reconnect closes the old carrier, opens a fresh connection, handshakes,
and resubscribes the active operation as a fresh subscription; the result queued on the old
connection does not cross, and the fresh subscription delivers a new result. -/
private def caseWs12 : IO Unit :=
  withPeer 60000 "WS12" "ws12" fun peer => do
    let handle ← openVerifiedHandle peer
    let handle ← pullSubscribe handle "resub-op" resubSubscribe
    expectText peer "the first connection subscribes resub-op"
      (.subscribe "resub-op" resubSubscribe)
    let (handle, step) ← pumpOnce handle "the first connection's pumped result"
    expectPumpEnqueued "the pump enqueues resub-1 on the first connection" "resub-op" step
    let handle ←
      match ← TransportWsStd.PullHandle.reconnect handle checkConfig
          s!"ws://127.0.0.1:{peer.port}/graphql" with
      | .error error => throw (IO.userError s!"the pull handle reconnects: {error}")
      | .ok handle => pure handle
    expectCloseCode peer 1000
    let protocolRow ← peer.nextLine
    expectEq "the second connection offers the graphql-transport-ws subprotocol"
      s!"PROTOCOL {TransportWsStd.subprotocol}" protocolRow
    expectText peer "the second connection sends connection_init with no payload"
      (.connectionInit none)
    expectText peer "the second connection resubscribes resub-op with its original payload"
      (.subscribe "resub-op" resubSubscribe)
    let (handle, step) ← pumpOnce handle "the new connection's pumped result"
    expectPumpEnqueued "the pump enqueues resub-2 on the new connection" "resub-op" step
    let handle ← pullDelivered handle "resub-op"
      "the resubscribed operation delivers resub-2 and not resub-1" (taggedResult "resub-2")
    let handle ← pullIdle handle "resub-op"
      "no queued result from the old connection crosses the reconnect boundary"
    closePullHandle handle
    expectCloseCode peer 1000

/-! ## Entry point -/

private def cases : List (String × IO Unit) :=
  [ ("WS1", caseWs1)
  , ("WS2", caseWs2)
  , ("WS3", caseWs3)
  , ("WS4", caseWs4)
  , ("WS5", caseWs5)
  , ("WS6", caseWs6)
  , ("WS7", caseWs7)
  , ("WS8", caseWs8)
  , ("WS9", caseWs9)
  , ("WS10", caseWs10)
  , ("WS11", caseWs11)
  , ("WS12", caseWs12) ]

private def caseNames : List String :=
  cases.map (fun entry : String × IO Unit => entry.1)

def runCases (args : List String) : IO UInt32 := do
  match args with
  | ["--timeout-cleanup-check"] =>
    if ← timeoutCleanupCheck then pure 0 else pure 1
  | ["--unsettled-abort-check"] =>
    if ← unsettledAbortCheck then pure 0 else pure 1
  | ["--cleanup-failure-abort-check"] =>
    -- Only reached when the run wrongly continued: the abort itself exits with a status of 1.
    if ← cleanupFailureAbortCheck then pure 0 else pure 3
  | ["--compiler-poll-check"] =>
    if ← compilerPollCheck then pure 0 else pure 1
  | ["--compiler-startup-timeout-check"] =>
    if ← compilerStartupTimeoutCheck then pure 0 else pure 1
  | ["--compiler-reaped-child-check"] =>
    if ← compilerReapedChildCheck then pure 0 else pure 1
  | ["--compiler-poll-cleanup-failure-abort-check"] =>
    -- Only reached when the run wrongly continued: the abort itself exits with a status of 1.
    if ← compilerPollCleanupFailureAbortCheck then pure 0 else pure 3
  | _ => do
    let selected :=
      match args with
      | [] => some cases
      | [name] =>
        match cases.find? (fun entry : String × IO Unit => entry.1 == name) with
        | some entry => some [entry]
        | none => none
      | _ => none
    match selected with
    | none => do
      IO.println s!"usage: transport-ws-check [{String.intercalate "|" caseNames}]"
      pure 1
    | some selected => do
      let mut allOk := true
      for (name, body) in selected do
        let ok ← runCase name body
        allOk := allOk && ok
      pure (if allOk then 0 else 1)

end TransportWsCheck

def main (args : List String) : IO UInt32 :=
  TransportWsCheck.runCases args
