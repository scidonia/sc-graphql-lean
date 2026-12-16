import Lean.Data.Json

/-!
Dependency pin check.

A maintainer or CI job runs this check from the checkout root. It reads the tracked require
lines in the four lakefiles and the seven tracked lake-manifest.json files, prints one result
per case, and exits 0 only when every expected pin is present and no stale pin remains.
-/

open Lean

namespace DepsCheck

def httpTag : String := "v0.21.0"
def leaninTag : String := "v0.18.0"
def httpTagToken : String := "@\"v0.21.0\""
def leaninTagToken : String := "@\"v0.18.0\""
def staleLeaninTagToken : String := "@\"v0.12.0\""

def newHttpRev : String := "200560a858ea4deb0c24fd12185b05c1a7bdcd4b"
def newTlsRev : String := "bc212243774ad4bcb4fcc0b6ed8f3b85c75f2472"
def newLeaninRev : String := "2af42345fa5937a4d38a03994a4ae2be4d27c8e2"

def staleRevs : List String :=
  [ "2039905168e237992ff6ffc3ce7d7e66c977ed90"
  , "de0adf131e4ee262e2ec9777b2f5fe9084857970"
  , "db79d5b3d9401683cdb972e3ded2539c550648d3" ]

def manifestPaths : List String :=
  [ "lake-manifest.json"
  , "codegen/lake-manifest.json"
  , "packages/transport-ws-std/lake-manifest.json"
  , "packages/transport-ws-leanin/lake-manifest.json"
  , "tests/integration/lake-manifest.json"
  , "tests/transport/ws/lake-manifest.json"
  , "tests/transport/ws-leanin/lake-manifest.json" ]

structure Outcome where
  ok : Bool
  failures : List String

def outcomeOf (failures : List String) : Outcome :=
  if failures.isEmpty then { ok := true, failures := [] }
  else { ok := false, failures := failures }

def fail (msg : String) : Outcome := { ok := false, failures := [msg] }

def has (line needle : String) : Bool := line.contains needle

def readLines (path : String) : IO (Except String (List String)) := do
  try
    let text ← IO.FS.readFile path
    pure (.ok (text.splitOn "\n"))
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

/-- Require-line cases A1, A2 and A4: a fixed number of require lines carry the host URL and
the tag on the same line, and no line carries the stale tag. -/
def checkRequireLines (path needle : String) (expectedCount : Nat)
    (requiredToken : String) (forbiddenToken : String) : IO Outcome := do
  match ← readLines path with
  | .error e => pure (fail e)
  | .ok lines =>
    let mut failures : List String := []
    let selected := lines.filter (fun l => has l needle)
    if selected.length != expectedCount then
      failures := failures ++
        [s!"expected {expectedCount} line(s) containing \"{needle}\", observed {selected.length}"]
    for l in selected do
      if !has l requiredToken then
        failures := failures ++ [s!"line missing {requiredToken}: {l}"]
    for l in lines.filter (fun l => has l forbiddenToken) do
      failures := failures ++ [s!"stale token {forbiddenToken} at line: {l}"]
    pure (outcomeOf failures)

/-- A3: the leanin lakefile carries three sc-http-lean requires at the http tag, one leanin
require at the leanin tag, and no stale tag. -/
def checkLeaninRequires : IO Outcome := do
  match ← readLines "packages/transport-ws-leanin/lakefile.lean" with
  | .error e => pure (fail e)
  | .ok lines =>
    let mut failures : List String := []
    let httpLines := lines.filter (fun l => has l "scidonia/sc-http-lean.git")
    if httpLines.length != 3 then
      failures := failures ++
        [s!"expected 3 line(s) containing \"scidonia/sc-http-lean.git\", observed {httpLines.length}"]
    for l in httpLines do
      if !has l httpTagToken then
        failures := failures ++ [s!"http require line missing {httpTagToken}: {l}"]
      if has l leaninTagToken then
        failures := failures ++ [s!"stale http tag {leaninTagToken}: {l}"]
    let leaninLines := lines.filter (fun l => has l "scidonia/leanin")
    if leaninLines.length != 1 then
      failures := failures ++
        [s!"expected 1 line containing \"scidonia/leanin\", observed {leaninLines.length}"]
    for l in leaninLines do
      if !has l leaninTagToken then
        failures := failures ++ [s!"leanin require line missing {leaninTagToken}: {l}"]
    for l in lines.filter (fun l => has l staleLeaninTagToken) do
      failures := failures ++ [s!"stale token {staleLeaninTagToken} at line: {l}"]
    pure (outcomeOf failures)

def jsonStr? (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

def entryUrl (e : Json) : String := (jsonStr? e "url").getD ""
def entryName (e : Json) : String := (jsonStr? e "name").getD ""
def entryRev (e : Json) : String := (jsonStr? e "rev").getD ""
def entryInputRev (e : Json) : String := (jsonStr? e "inputRev").getD ""

def readPackages (path : String) : IO (Except String (List Json)) := do
  try
    let text ← IO.FS.readFile path
    match Json.parse text with
    | .error e => pure (.error s!"{path}: JSON parse error: {e}")
    | .ok j =>
      match j.getObjVal? "packages" with
      | .error e => pure (.error s!"{path}: {e}")
      | .ok pkgs =>
        match pkgs.getArr? with
        | .error e => pure (.error s!"{path}: {e}")
        | .ok arr => pure (.ok arr.toList)
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

/-- Select one parsed package entry by predicate, bind its parsed rev and inputRev fields to
the expected pins. -/
def checkEntry (entries : List Json) (label : String) (selector : Json → Bool)
    (expectedRev : String) (expectedInputRev : Option String) : List String := Id.run do
  let found := entries.filter selector
  let mut failures : List String := []
  if found.length != 1 then
    let observed :=
      if found.isEmpty then "none"
      else String.intercalate ", " (found.map fun e => s!"{entryName e} rev={entryRev e}")
    failures := failures ++
      [s!"{label}: expected exactly 1 entry, observed {found.length} ({observed})"]
  for e in found do
    let rev := entryRev e
    if rev != expectedRev then
      failures := failures ++
        [s!"{label}: rev expected {expectedRev}, observed {rev} (entry {entryName e})"]
    match expectedInputRev with
    | some ir =>
      let got := entryInputRev e
      if got != ir then
        failures := failures ++
          [s!"{label}: inputRev expected {ir}, observed {got} (entry {entryName e})"]
    | none => pure ()
  return failures

def checkManifest (path : String) (withTls withLeanin : Bool) : IO Outcome := do
  match ← readPackages path with
  | .error e => pure (fail e)
  | .ok entries =>
    let mut failures : List String := []
    let httpSelector := fun (e : Json) =>
      entryName e == "http" && (entryUrl e).contains "sc-http-lean"
    failures := failures ++ checkEntry entries "http entry" httpSelector newHttpRev (some httpTag)
    if withTls then
      let tlsSelector := fun (e : Json) => (entryUrl e).contains "sc-tls-lean"
      failures := failures ++ checkEntry entries "sc-tls entry" tlsSelector newTlsRev none
    if withLeanin then
      let leaninSelector := fun (e : Json) => (entryUrl e).contains "scidonia/leanin"
      failures := failures ++ checkEntry entries "leanin entry" leaninSelector newLeaninRev none
    pure (outcomeOf failures)

/-- A12: no manifest entry carries any stale revision. -/
def checkNoStale : IO Outcome := do
  let mut failures : List String := []
  for path in manifestPaths do
    match ← readPackages path with
    | .error e => failures := failures ++ [e]
    | .ok entries =>
      for e in entries do
        let rev := entryRev e
        if staleRevs.contains rev then
          failures := failures ++ [s!"{path}: stale rev {rev} (entry {entryName e})"]
  pure (outcomeOf failures)

def emit (id name : String) (o : Outcome) : IO Bool := do
  if o.ok then
    IO.println s!"PASS {id} {name}"
  else
    IO.println s!"FAIL {id} {name}: {String.intercalate "; " o.failures}"
  pure o.ok

end DepsCheck

open DepsCheck

def main : IO Unit := do
  let o1 ← checkRequireLines "lakefile.lean" "scidonia/sc-http-lean" 1 httpTagToken leaninTagToken
  let ok1 ← emit "A1" "root-require" o1
  let o2 ← checkRequireLines "packages/transport-ws-std/lakefile.lean"
    "scidonia/sc-http-lean.git" 3 httpTagToken leaninTagToken
  let ok2 ← emit "A2" "std-require" o2
  let o3 ← checkLeaninRequires
  let ok3 ← emit "A3" "leanin-require" o3
  let o4 ← checkRequireLines "tests/integration/lakefile.lean"
    "scidonia/sc-http-lean.git" 2 httpTagToken leaninTagToken
  let ok4 ← emit "A4" "integration-require" o4
  let o5 ← checkManifest "lake-manifest.json" false false
  let ok5 ← emit "A5" "root-manifest" o5
  let o6 ← checkManifest "codegen/lake-manifest.json" false false
  let ok6 ← emit "A6" "codegen-manifest" o6
  let o7 ← checkManifest "packages/transport-ws-std/lake-manifest.json" true false
  let ok7 ← emit "A7" "std-manifest" o7
  let o8 ← checkManifest "packages/transport-ws-leanin/lake-manifest.json" true true
  let ok8 ← emit "A8" "leanin-manifest" o8
  let o9 ← checkManifest "tests/integration/lake-manifest.json" true false
  let ok9 ← emit "A9" "integration-manifest" o9
  let o10 ← checkManifest "tests/transport/ws/lake-manifest.json" true false
  let ok10 ← emit "A10" "ws-manifest" o10
  let o11 ← checkManifest "tests/transport/ws-leanin/lake-manifest.json" true true
  let ok11 ← emit "A11" "ws-leanin-manifest" o11
  let o12 ← checkNoStale
  let ok12 ← emit "A12" "no-stale" o12
  let allOk := ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 && ok10 && ok11 && ok12
  IO.Process.exit (if allOk then 0 else 1)
