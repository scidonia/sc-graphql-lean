import Lean.Data.Json

/-!
Dependency pin check.

A maintainer or CI job runs this check from the checkout root. It reads the tracked require
clauses in the 16 `lakefile.lean` files and parses the 16 tracked `lake-manifest.json` files,
prints one result per case, and exits 0 only when every expected pin is present with the right
direct or inherited status and no stale pin remains in any of the 32 tracked files.
-/

open Lean

namespace DepsCheck

def httpTag : String := "v0.34.0"
def leaninTag : String := "v0.34.1"
def tlsTag : String := "v0.9.0"

def httpRev : String := "cff057467fd38cd71c49d1e35ba64775f06e69f1"
def leaninRev : String := "8fd028ee28d00368e40c2fcfad1c31258f4ef099"
def tlsRev : String := "d6496a88f9a08288b9fb418a40144095175deb86"

def httpNeedle : String := "github.com/scidonia/sc-http-lean"
def leaninNeedle : String := "github.com/scidonia/leanin"
def tlsNeedle : String := "github.com/scidonia/sc-tls-lean"

def staleTags : List String := ["v0.33.0", "v0.21.0", "v0.18.0", "v0.7.0"]

def staleRevs : List String :=
  [ "55ecb905da71ba356c24df17735f8a45f51f22c6"
  , "200560a858ea4deb0c24fd12185b05c1a7bdcd4b"
  , "2af42345fa5937a4d38a03994a4ae2be4d27c8e2"
  , "bc212243774ad4bcb4fcc0b6ed8f3b85c75f2472"
  , "2039905168e237992ff6ffc3ce7d7e66c977ed90"
  , "de0adf131e4ee262e2ec9777b2f5fe9084857970"
  , "db79d5b3d9401683cdb972e3ded2539c550648d3" ]

structure Outcome where
  ok : Bool
  failures : List String

def outcomeOf (failures : List String) : Outcome :=
  if failures.isEmpty then { ok := true, failures := [] }
  else { ok := false, failures := failures }

def fail (msg : String) : Outcome := { ok := false, failures := [msg] }

/-- Expected direct git requirement in a lakefile. -/
structure ReqSpec where
  label : String
  urlNeedle : String
  subdir : Option String
  tag : String
  requireHead : String

/-- Expected manifest entry: a git pin when `gitUrl` is present, or a path entry otherwise. -/
structure ManifestSpec where
  name : String
  gitUrl : Option String
  subdir : Option String
  rev : String
  inputRev : String
  inherited : Bool

def httpRootReq : ReqSpec :=
  { label := "http", urlNeedle := httpNeedle, subdir := none, tag := httpTag
  , requireHead := "require http from" }

def httpSubReq (pkg : String) : ReqSpec :=
  { label := pkg, urlNeedle := httpNeedle, subdir := some s!"packages/{pkg}", tag := httpTag
  , requireHead := s!"require «{pkg}» from" }

def leaninReq : ReqSpec :=
  { label := "leanin", urlNeedle := leaninNeedle, subdir := none, tag := leaninTag
  , requireHead := "require leanin from" }

def tlsReq : ReqSpec :=
  { label := "sc_tls", urlNeedle := tlsNeedle, subdir := none, tag := tlsTag
  , requireHead := "require sc_tls from" }

def mHttp (inherited : Bool) : ManifestSpec :=
  { name := "http", gitUrl := some httpNeedle, subdir := none, rev := httpRev
  , inputRev := httpTag, inherited := inherited }

def mHttpSub (pkg : String) (inherited : Bool) : ManifestSpec :=
  { name := s!"«{pkg}»", gitUrl := some httpNeedle, subdir := some s!"packages/{pkg}"
  , rev := httpRev, inputRev := httpTag, inherited := inherited }

def mLeanin (inherited : Bool) : ManifestSpec :=
  { name := "leanin", gitUrl := some leaninNeedle, subdir := none, rev := leaninRev
  , inputRev := leaninTag, inherited := inherited }

def mTls (inherited : Bool) : ManifestSpec :=
  { name := "sc_tls", gitUrl := some tlsNeedle, subdir := none, rev := tlsRev
  , inputRev := tlsTag, inherited := inherited }

def mLeaninCore : ManifestSpec :=
  { name := "«leanin-core»", gitUrl := none, subdir := none, rev := "", inputRev := ""
  , inherited := true }

structure PackageSpec where
  dir : String
  label : String
  reqs : List ReqSpec
  manifestReqs : List ManifestSpec

def manifestReqsLeanin (inherited : Bool) : List ManifestSpec :=
  [ mLeanin inherited, mHttpSub "transport-leanin" inherited, mHttp inherited
  , mHttpSub "websocket-leanin" inherited, mTls true, mLeaninCore ]

def packageSpecs : List PackageSpec :=
  [ { dir := "", label := "root", reqs := [httpRootReq], manifestReqs := [mHttp false] }
  , { dir := "codegen", label := "codegen", reqs := []
    , manifestReqs := [mHttp true] }
  , { dir := "meta", label := "meta", reqs := []
    , manifestReqs := [mHttp true] }
  , { dir := "packages/client-service-leanin", label := "client-service-leanin"
    , reqs := [ httpRootReq, httpSubReq "transport-leanin", httpSubReq "websocket-leanin"
              , leaninReq, tlsReq ]
    , manifestReqs :=
        [ mLeanin false, mHttpSub "transport-leanin" false, mHttp false
        , mHttpSub "websocket-leanin" false, mTls false, mLeaninCore ] }
  , { dir := "packages/transport-sse", label := "transport-sse"
    , reqs := [httpRootReq, httpSubReq "transport-leanin", leaninReq]
    , manifestReqs :=
        [ mLeanin false, mHttpSub "transport-leanin" false, mHttp false, mTls true
        , mLeaninCore ] }
  , { dir := "packages/transport-ws-leanin", label := "transport-ws-leanin"
    , reqs := [ httpRootReq, httpSubReq "transport-leanin"
              , httpSubReq "websocket-leanin", leaninReq ]
    , manifestReqs :=
        [ mLeanin false, mHttpSub "websocket-leanin" false
        , mHttpSub "transport-leanin" false, mHttp false, mTls true, mLeaninCore ] }
  , { dir := "packages/transport-ws-std", label := "transport-ws-std"
    , reqs := [httpRootReq, httpSubReq "transport-std", httpSubReq "websocket-std"]
    , manifestReqs :=
        [ mHttpSub "websocket-std" false, mHttpSub "transport-std" false, mHttp false
        , mTls true ] }
  , { dir := "tests/codegen-corpus", label := "codegen-corpus", reqs := []
    , manifestReqs := [mHttp true] }
  , { dir := "tests/integration", label := "integration"
    , reqs := [httpRootReq, httpSubReq "transport-std"]
    , manifestReqs :=
        [ mHttpSub "transport-std" false, mHttp false, mTls true ] }
  , { dir := "tests/macro", label := "macro", reqs := []
    , manifestReqs := [mHttp true] }
  , { dir := "tests/schema-module", label := "schema-module", reqs := []
    , manifestReqs := [mHttp true] }
  , { dir := "tests/service", label := "service", reqs := []
    , manifestReqs := manifestReqsLeanin true }
  , { dir := "tests/transport/incremental", label := "transport-incremental"
    , reqs := [httpRootReq, httpSubReq "transport-leanin", leaninReq]
    , manifestReqs :=
        [ mLeanin false, mHttpSub "transport-leanin" false, mHttp false, mTls true
        , mLeaninCore ] }
  , { dir := "tests/transport/sse", label := "transport-sse-check"
    , reqs := [httpRootReq, httpSubReq "transport-leanin", leaninReq]
    , manifestReqs :=
        [ mLeanin false, mHttpSub "transport-leanin" false, mHttp false, mTls true
        , mLeaninCore ] }
  , { dir := "tests/transport/ws-leanin", label := "transport-ws-leanin-check"
    , reqs := [leaninReq]
    , manifestReqs :=
        [ mLeanin false, mHttpSub "websocket-leanin" true
        , mHttpSub "transport-leanin" true, mHttp true, mTls true, mLeaninCore ] }
  , { dir := "tests/transport/ws", label := "transport-ws-check", reqs := []
    , manifestReqs :=
        [ mHttpSub "websocket-std" true, mHttpSub "transport-std" true, mHttp true
        , mTls true ] } ]

def lakefilePath (pkg : PackageSpec) : String :=
  if pkg.dir.isEmpty then "lakefile.lean" else s!"{pkg.dir}/lakefile.lean"

def manifestPath (pkg : PackageSpec) : String :=
  if pkg.dir.isEmpty then "lake-manifest.json" else s!"{pkg.dir}/lake-manifest.json"

structure ParsedReq where
  url : String
  tag : String
  subdir : Option String
  head : String

/-- Parse the direct repository URL lines of a lakefile. A requirement's URL and tag share a
line; a package subdirectory follows as `/ "packages/..."` on that line or its continuation,
and the `require` head is on the same line or the line above it. -/
def parseReqs (lines : List String) : List ParsedReq := Id.run do
  let mut reqs : List ParsedReq := []
  let mut prev : String := ""
  for line in lines do
    if line.contains "github.com/scidonia/" then
      let arr := (line.splitOn "\"").toArray
      let mut idx? : Option Nat := none
      for i in List.range arr.size do
        if arr[i]!.contains "github.com/scidonia/" then
          idx? := some i
      match idx? with
      | some i =>
        let url := arr[i]!
        let tag := if i + 2 < arr.size then arr[i+2]! else ""
        let mut subdir : Option String := none
        for j in List.range arr.size do
          if j > i + 2 then
            let p := arr[j]!
            if p.startsWith "packages/" then
              subdir := some p
        let head := if line.contains "require " then line else prev
        reqs := reqs ++ [{ url := url, tag := tag, subdir := subdir, head := head }]
      | none => pure ()
    prev := line
  return reqs

def reqMatches (s : ReqSpec) (r : ParsedReq) : Bool :=
  r.url.contains s.urlNeedle && r.subdir == s.subdir && r.head.contains s.requireHead

def checkLakefile (pkg : PackageSpec) : IO Outcome := do
  let path := lakefilePath pkg
  try
    let text ← IO.FS.readFile path
    let actual := parseReqs (text.splitOn "\n")
    let mut failures : List String := []
    for spec in pkg.reqs do
      let found := actual.filter (reqMatches spec)
      if found.length != 1 then
        failures := failures ++
          [s!"{path}: expected exactly 1 direct require for {spec.label} ({spec.urlNeedle}, subdir {spec.subdir}), observed {found.length}"]
      for r in found do
        if r.tag != spec.tag then
          failures := failures ++
            [s!"{path}: {spec.label} expected tag @\"{spec.tag}\", observed @\"{r.tag}\": {r.head}"]
    for r in actual do
      if !pkg.reqs.any (fun s => reqMatches s r) then
        failures := failures ++
          [s!"{path}: unexpected direct require URL line: {r.head} ({r.url} @\"{r.tag}\")"]
    pure (outcomeOf failures)
  catch e =>
    pure (fail s!"cannot read {path}: {e}")

def jsonStr? (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

def jsonBool? (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

def entryUrl (e : Json) : String := (jsonStr? e "url").getD ""
def entryName (e : Json) : String := (jsonStr? e "name").getD ""
def entryRev (e : Json) : String := (jsonStr? e "rev").getD ""
def entryInputRev (e : Json) : String := (jsonStr? e "inputRev").getD ""
def entrySubdir (e : Json) : Option String := jsonStr? e "subDir"

def observedInherited (e : Json) : String :=
  match jsonBool? e "inherited" with
  | some b => toString b
  | none => "missing"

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

def relevantEntry (e : Json) : Bool :=
  let url := entryUrl e
  let name := entryName e
  url.contains httpNeedle || url.contains leaninNeedle || url.contains tlsNeedle ||
    name == "«leanin-core»"

def checkManifestEntry (path : String) (spec : ManifestSpec) (e : Json) : List String := Id.run do
  let mut failures : List String := []
  let name := entryName e
  match jsonBool? e "inherited" with
  | some b =>
    if b != spec.inherited then
      failures := failures ++
        [s!"{path}: {name} inherited expected {spec.inherited}, observed {b}"]
  | none =>
    failures := failures ++ [s!"{path}: {name} inherited field missing or not boolean"]
  match spec.gitUrl with
  | some needle =>
    if match jsonStr? e "type" with | some "git" => true | _ => false then
      pure ()
    else
      failures := failures ++ [s!"{path}: {name} expected type git"]
    let url := entryUrl e
    if !url.contains needle then
      failures := failures ++
        [s!"{path}: {name} url expected to contain {needle}, observed {url}"]
    if entrySubdir e != spec.subdir then
      failures := failures ++
        [s!"{path}: {name} subDir expected {spec.subdir}, observed {entrySubdir e}"]
    let rev := entryRev e
    if rev != spec.rev then
      failures := failures ++
        [s!"{path}: {name} rev expected {spec.rev}, observed {rev}"]
    let ir := entryInputRev e
    if ir != spec.inputRev then
      failures := failures ++
        [s!"{path}: {name} inputRev expected {spec.inputRev}, observed {ir}"]
  | none =>
    if jsonStr? e "url" != none then
      failures := failures ++
        [s!"{path}: {name} expected a path entry without url, observed {entryUrl e}"]
  return failures

def checkManifest (pkg : PackageSpec) : IO Outcome := do
  let path := manifestPath pkg
  match ← readPackages path with
  | .error e => pure (fail e)
  | .ok entries =>
    let mut failures : List String := []
    for spec in pkg.manifestReqs do
      let found := entries.filter (fun e => entryName e == spec.name)
      if found.length != 1 then
        let observed :=
          if found.isEmpty then "none"
          else String.intercalate ", " (found.map fun e => s!"{entryName e} rev={entryRev e}")
        failures := failures ++
          [s!"{path}: expected exactly 1 entry named {spec.name}, observed {found.length} ({observed})"]
      for e in found do
        failures := failures ++ checkManifestEntry path spec e
    for e in entries do
      if relevantEntry e && !pkg.manifestReqs.any (fun s => s.name == entryName e) then
        failures := failures ++
          [s!"{path}: unexpected pin entry {entryName e} url={entryUrl e} rev={entryRev e}"]
    pure (outcomeOf failures)

/-- S1: no tracked lakefile or manifest carries a stale tag or old revision. -/
def checkNoStale : IO Outcome := do
  let mut failures : List String := []
  for pkg in packageSpecs do
    for path in [lakefilePath pkg, manifestPath pkg] do
      try
        let text ← IO.FS.readFile path
        let lines := (text.splitOn "\n").toArray
        for i in List.range lines.size do
          let line := lines[i]!
          for tag in staleTags do
            if line.contains tag then
              failures := failures ++ [s!"{path}:{i+1}: stale tag token {tag}"]
          for rev in staleRevs do
            if line.contains rev then
              failures := failures ++ [s!"{path}:{i+1}: stale rev {rev}"]
      catch e =>
        failures := failures ++ [s!"cannot read {path}: {e}"]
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
  let mut allOk := true
  let mut n := 0
  for pkg in packageSpecs do
    n := n + 1
    let id := if n < 10 then s!"L0{n}" else s!"L{n}"
    allOk := (← emit id s!"{pkg.label}-lakefile" (← checkLakefile pkg)) && allOk
  let mut m := 0
  for pkg in packageSpecs do
    m := m + 1
    let id := if m < 10 then s!"M0{m}" else s!"M{m}"
    allOk := (← emit id s!"{pkg.label}-manifest" (← checkManifest pkg)) && allOk
  allOk := (← emit "S1" "no-stale-tokens" (← checkNoStale)) && allOk
  IO.Process.exit (if allOk then 0 else 1)
