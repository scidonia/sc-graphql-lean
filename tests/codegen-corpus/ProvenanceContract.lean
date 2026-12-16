import Lean

/-!
# Vendored corpus provenance contract

Actor: a developer running the corpus-provenance contract from the repository root.

Boundary: the tracked `fixtures/codegen-corpus/` tree, its `manifest.json`, `README.md`, license
texts, and the vendored `conformance/` and `tla/` files.

Outcome: the manifest, README, and on-disk corpus agree on every selection, count, and provenance
field, and the license texts carry the upstream MIT grant.

Every case prints one result and the run exits nonzero when a case does not hold. Every case reads
the tracked corpus relative to the repository root; no case reaches a network, clock, or external
service.
-/

open Lean (Json)

private def corpusRoot : String := "fixtures/codegen-corpus"
private def manifestPath : String := corpusRoot ++ "/manifest.json"
private def readmePath : String := corpusRoot ++ "/README.md"
private def conformanceDir : String := corpusRoot ++ "/conformance"
private def tlaDir : String := corpusRoot ++ "/tla"
private def licenseConformancePath : String := corpusRoot ++ "/LICENSE-conformance"
private def licenseTlaPath : String := corpusRoot ++ "/LICENSE-tla"

private def conformanceUpstreamUrl : String := "https://github.com/jbellenger/graphql-conformance"
private def tlaUpstreamUrl : String := "https://github.com/JoviDeCroock/graphql-tla"
private def conformanceCommitId : String := "24312f011178669d27e41dc2aa2b645c9febb45c"
private def tlaCommitId : String := "71cca4b6e91c8a1d28fe78119f54fe10cdc6cbb2"
private def retrievalDate : String := "2026-12-16"

/-- Fail unless `condition` holds, reporting `message`. -/
private def expect (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Take the value of a present option, or fail with `message`. -/
private def expectSome {α : Type} (value : Option α) (message : String) : Except String α :=
  match value with
  | some value => .ok value
  | none => .error message

/-- Chain two checks, reporting the first failure. -/
private def combine (first second : Except String Unit) : Except String Unit :=
  match first with
  | .error message => .error message
  | .ok () => second

/-- A filesystem path from a string. -/
private def filePath (path : String) : System.FilePath := System.FilePath.mk path

/-- Trim leading and trailing whitespace from a string. -/
private def trimString (s : String) : String := (String.trimAscii s).toString

/-- Read a tracked file, turning an IO error into a case failure. -/
private def readText (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile (filePath path)))
  catch error =>
    pure (.error s!"could not read {path}: {error.toString}")

/-- List a directory's entry names, turning an IO error into a case failure. -/
private def listDirectory (path : String) : IO (Except String (Array String)) := do
  try
    let entries ← System.FilePath.readDir (filePath path)
    pure (.ok (entries.map (fun entry => entry.fileName)))
  catch error =>
    pure (.error s!"could not list directory {path}: {error.toString}")

/-- Read and parse a JSON file. -/
private def parseJsonFile (path : String) : IO (Except String Json) := do
  match ← readText path with
  | .error message => pure (.error message)
  | .ok text =>
    pure <| match Json.parse text with
      | .ok json => .ok json
      | .error message => .error s!"{path} is not valid JSON: {message}"

private def expectMember (json : Json) (name context : String) : Except String Json :=
  match json.getObjVal? name with
  | .ok value => .ok value
  | .error _ => .error s!"{context} has no member {name}"

private def expectString (json : Json) (context : String) : Except String String :=
  match json.getStr? with
  | .ok value => .ok value
  | .error _ => .error s!"{context} is not a string"

private def expectStringMember (json : Json) (name context : String) : Except String String := do
  let value ← expectMember json name context
  expectString value s!"{context}.{name}"

private def expectNatMember (json : Json) (name context : String) : Except String Nat := do
  let value ← expectMember json name context
  match value.getNat? with
  | .ok count => pure count
  | .error _ => throw s!"{context}.{name} is not a natural number"

private def expectArrayMember (json : Json) (name context : String) :
    Except String (Array Json) := do
  let value ← expectMember json name context
  match value.getArr? with
  | .ok items => pure items
  | .error _ => throw s!"{context}.{name} is not an array"

private structure ConformanceEntry where
  id : String
  qid : String
  variablesVariant : Option String
  deriving Repr, BEq, Inhabited

private structure CorpusCounts where
  schemas : Nat
  queries : Nat
  variables : Nat
  tlaFixtures : Nat
  deriving Repr, BEq, Inhabited

private structure CorpusProvenance where
  conformanceUrl : String
  tlaUrl : String
  conformanceCommit : String
  tlaCommit : String
  retrievalDate : String
  selectionRule : String
  deriving Repr

private structure ReadmeUpstream where
  label : String
  url : String
  commit : String
  deriving Repr, Inhabited

private def parseConformanceEntries (manifest : Json) : Except String (Array ConformanceEntry) := do
  let items ← expectArrayMember manifest "conformance" "manifest"
  let mut entries : Array ConformanceEntry := #[]
  for index in [:items.size] do
    let item := items[index]!
    let context := s!"manifest.conformance[{index}]"
    let id ← expectStringMember item "id" context
    let qid ← expectStringMember item "qid" context
    let variantValue ← expectMember item "variablesVariant" context
    let variablesVariant ← match variantValue with
      | .null => pure none
      | .str value => pure (some value)
      | _ => throw s!"{context}.variablesVariant is neither null nor a string"
    entries := entries.push { id := id, qid := qid, variablesVariant := variablesVariant }
  pure entries

private def parseManifestCounts (manifest : Json) : Except String CorpusCounts := do
  let counts ← expectMember manifest "counts" "manifest"
  let context := "manifest.counts"
  let schemas ← expectNatMember counts "conformanceSchemas" context
  let queries ← expectNatMember counts "conformanceQueries" context
  let variables ← expectNatMember counts "variables" context
  let tlaFixtures ← expectNatMember counts "tlaFixtures" context
  pure { schemas := schemas, queries := queries, variables := variables, tlaFixtures := tlaFixtures }

private def parseManifestProvenance (manifest : Json) : Except String CorpusProvenance := do
  let commitIds ← expectMember manifest "commitIds" "manifest"
  let upstreams ← expectMember manifest "upstreams" "manifest"
  let conformanceUrl ← expectStringMember upstreams "conformance" "manifest.upstreams"
  let tlaUrl ← expectStringMember upstreams "tla" "manifest.upstreams"
  let conformanceCommit ← expectStringMember commitIds "conformance" "manifest.commitIds"
  let tlaCommit ← expectStringMember commitIds "tla" "manifest.commitIds"
  let retrievalDate ← expectStringMember manifest "retrievalDate" "manifest"
  let selectionRule ← expectStringMember manifest "selectionRule" "manifest"
  pure {
    conformanceUrl := conformanceUrl
    tlaUrl := tlaUrl
    conformanceCommit := conformanceCommit
    tlaCommit := tlaCommit
    retrievalDate := retrievalDate
    selectionRule := selectionRule
  }

/-- Parse the README tables whose rows are `| label | value | ... |` and carry a natural number in
the second cell, yielding `(label, count)` pairs. -/
private def parseTrackedCounts (readme : String) : Array (String × Nat) := Id.run do
  let lines := readme.splitOn "\n"
  let mut rows : Array (String × Nat) := #[]
  for rawLine in lines do
    let line := trimString rawLine
    if line.startsWith "|" then
      let cells := (line.splitOn "|").toArray.map trimString
      if cells.size >= 3 then
        match cells[2]!.toNat? with
        | some count => rows := rows.push (cells[1]!, count)
        | none => pure ()
  return rows

/-- The single tracked-counts row whose label starts with `labelPrefix`. -/
private def expectCountRow (rows : Array (String × Nat)) (labelPrefix : String) :
    Except String Nat :=
  let matching := rows.filter (fun row => row.1.startsWith labelPrefix)
  match matching.toList with
  | [(_, count)] => .ok count
  | [] => .error s!"README tracked-counts table has no row starting with {repr labelPrefix}"
  | _ => .error
      s!"README tracked-counts table has {matching.size} rows starting with {repr labelPrefix}, expected one"

/-- Parse the README upstream-sources table rows labeled `Conformance` and `TLA`. -/
private def parseReadmeUpstreams (readme : String) : Array ReadmeUpstream := Id.run do
  let lines := readme.splitOn "\n"
  let mut rows : Array ReadmeUpstream := #[]
  for rawLine in lines do
    let line := trimString rawLine
    if line.startsWith "|" then
      let cells := (line.splitOn "|").toArray.map trimString
      if cells.size >= 4 then
        let label := cells[1]!
        if label == "Conformance" || label == "TLA" then
          let url := cells[2]!
          let commit := trimString ((cells[3]!).replace "`" "")
          rows := rows.push { label := label, url := url, commit := commit }
  return rows

/-- Count the query directories and variables files below one conformance schema directory. -/
private def countQueryLevel (idDir : String) (entries : Array String) :
    IO (Except String (Nat × Nat)) := do
  let mut queries := 0
  let mut variables := 0
  let mut failure : Option String := none
  for entry in entries do
    if entry != "schema.graphqls" && failure.isNone then
      let queryDir := s!"{idDir}/{entry}"
      let isDir ← System.FilePath.isDir (filePath queryDir)
      if !isDir then
        failure := some s!"{queryDir} is not a directory"
      else
        match ← listDirectory queryDir with
        | .error message => failure := some message
        | .ok queryEntries =>
          if queryEntries.contains "query.graphql" then
            queries := queries + 1
          if queryEntries.contains "variables.json" then
            variables := variables + 1
  match failure with
  | some message => pure (.error message)
  | none => pure (.ok (queries, variables))

/-- Scan the corpus tree and count schemas, queries, variables files, and TLA fixtures. -/
private def scanTreeCounts : IO (Except String CorpusCounts) := do
  match ← listDirectory conformanceDir with
  | .error message => pure (.error message)
  | .ok ids =>
    let mut schemas := 0
    let mut queries := 0
    let mut variables := 0
    let mut failure : Option String := none
    for id in ids do
      if failure.isNone then
        let idDir := s!"{conformanceDir}/{id}"
        let isDir ← System.FilePath.isDir (filePath idDir)
        if !isDir then
          failure := some s!"{idDir} is not a directory"
        else
          match ← listDirectory idDir with
          | .error message => failure := some message
          | .ok entries =>
            if entries.contains "schema.graphqls" then
              schemas := schemas + 1
            match ← countQueryLevel idDir entries with
            | .error message => failure := some message
            | .ok (queryCount, variableCount) =>
              queries := queries + queryCount
              variables := variables + variableCount
    match failure with
    | some message => pure (.error message)
    | none =>
      match ← listDirectory tlaDir with
      | .error message => pure (.error message)
      | .ok tlaEntries =>
        let tlaFixtures :=
          (tlaEntries.filter (fun name => name.endsWith ".graphql")).size
        pure (.ok {
          schemas := schemas
          queries := queries
          variables := variables
          tlaFixtures := tlaFixtures
        })

/-- Actor: a developer running the corpus-provenance contract from the repository root.
Boundary: the tracked manifest's conformance selection against the vendored query directories.
Outcome: every manifest entry's query directory exists, holds exactly `query.graphql`, and holds
`variables.json` exactly when `variablesVariant` is non-null. -/
private def checkConformanceSelections : IO (Except String Unit) := do
  match ← parseJsonFile manifestPath with
  | .error message => pure (.error message)
  | .ok manifest =>
    match parseConformanceEntries manifest with
    | .error message => pure (.error message)
    | .ok entries =>
      let mut results : Array (Except String Unit) := #[]
      for index in [:entries.size] do
        let entry := entries[index]!
        let queryDir := s!"{conformanceDir}/{entry.id}/{entry.qid}"
        let listed ← listDirectory queryDir
        results := results.push do
          let names ← listed
          let expectedNames : Array String :=
            match entry.variablesVariant with
            | some _ => #["query.graphql", "variables.json"]
            | none => #["query.graphql"]
          let _ ← expect (names.contains "query.graphql")
            s!"{queryDir} carries no query.graphql; found {repr names}"
          let _ ← expect ((names.contains "variables.json") == entry.variablesVariant.isSome)
            s!"{queryDir} variables.json presence disagrees with variablesVariant={repr entry.variablesVariant}; found {repr names}"
          let unexpected := names.filter (fun name => !expectedNames.contains name)
          let _ ← expect (unexpected.isEmpty)
            s!"{queryDir} holds unexpected entries {repr unexpected}"
          expect (names.size == expectedNames.size)
            s!"{queryDir} holds {names.size} entries {repr names}, expected exactly {expectedNames.size} {repr expectedNames}"
      pure (results.foldl combine (.ok ()))

/-- Actor: a developer running the corpus-provenance contract from the repository root.
Boundary: the tracked conformance schema directories against the manifest's conformance entries.
Outcome: every on-disk schema directory corresponds to exactly one manifest entry, carries
`schema.graphqls`, and holds only that schema and the manifest's selected query directory; no
manifest entry lacks a directory. -/
private def checkSchemaDirectories : IO (Except String Unit) := do
  match ← parseJsonFile manifestPath with
  | .error message => pure (.error message)
  | .ok manifest =>
    match parseConformanceEntries manifest with
    | .error message => pure (.error message)
    | .ok entries =>
      match ← listDirectory conformanceDir with
      | .error message => pure (.error message)
      | .ok diskNames =>
        let mut results : Array (Except String Unit) := #[]
        let mut seen : Array String := #[]
        for index in [:entries.size] do
          let entry := entries[index]!
          if seen.contains entry.id then
            results := results.push
              (.error s!"manifest carries more than one conformance entry for id {repr entry.id}")
          else
            seen := seen.push entry.id
          results := results.push (expect (diskNames.contains entry.id)
            s!"manifest conformance id {repr entry.id} has no directory under {conformanceDir}")
        for diskName in diskNames do
          let diskDir := s!"{conformanceDir}/{diskName}"
          let isDir ← System.FilePath.isDir (filePath diskDir)
          let listed ← listDirectory diskDir
          let matching := entries.filter (fun entry => entry.id == diskName)
          results := results.push do
            let _ ← expect isDir s!"{diskDir} is not a directory"
            let children ← listed
            let _ ← expect (matching.size == 1)
              s!"{diskDir} corresponds to {matching.size} manifest entries, expected exactly one"
            let _ ← expect (children.contains "schema.graphqls")
              s!"{diskDir} carries no schema.graphqls; found {repr children}"
            if matching.size == 1 then
              let entry := matching[0]!
              let expected := #["schema.graphqls", entry.qid]
              let unexpected := children.filter (fun child => !expected.contains child)
              let _ ← expect (children.contains entry.qid)
                s!"{diskDir} carries no selected query directory {repr entry.qid} from the manifest; found {repr children}"
              expect (unexpected.isEmpty)
                s!"{diskDir} holds entries outside schema.graphqls and its manifest query directory: {repr unexpected}"
            else
              pure ()
        pure (results.foldl combine (.ok ()))

/-- Actor: a developer running the corpus-provenance contract from the repository root.
Boundary: the manifest counts block, the README tracked-counts table, and the corpus tree scan.
Outcome: each category count agrees across all three sources. -/
private def checkCounts : IO (Except String Unit) := do
  match ← parseJsonFile manifestPath with
  | .error message => pure (.error message)
  | .ok manifest =>
    match parseManifestCounts manifest with
    | .error message => pure (.error message)
    | .ok counts =>
      match ← readText readmePath with
      | .error message => pure (.error message)
      | .ok readme =>
        match ← scanTreeCounts with
        | .error message => pure (.error message)
        | .ok tree =>
          let rows := parseTrackedCounts readme
          pure do
            let readmeSchemas ← expectCountRow rows "Conformance schemas"
            let readmeQueries ← expectCountRow rows "Conformance selected queries"
            let readmeVariables ← expectCountRow rows "Conformance variables files"
            let readmeTla ← expectCountRow rows "TLA fixtures"
            let _ ← expect (counts.schemas == readmeSchemas && counts.schemas == tree.schemas)
              s!"schema counts disagree: manifest={counts.schemas}, README={readmeSchemas}, tree={tree.schemas}"
            let _ ← expect (counts.queries == readmeQueries && counts.queries == tree.queries)
              s!"query counts disagree: manifest={counts.queries}, README={readmeQueries}, tree={tree.queries}"
            let _ ← expect (counts.variables == readmeVariables && counts.variables == tree.variables)
              s!"variables counts disagree: manifest={counts.variables}, README={readmeVariables}, tree={tree.variables}"
            expect (counts.tlaFixtures == readmeTla && counts.tlaFixtures == tree.tlaFixtures)
              s!"tla fixture counts disagree: manifest={counts.tlaFixtures}, README={readmeTla}, tree={tree.tlaFixtures}"

/-- Actor: a developer running the corpus-provenance contract from the repository root.
Boundary: the manifest provenance fields and the README provenance sections.
Outcome: the manifest names both pinned upstream URLs and commit ids, and the README's upstream
rows, retrieval date, selection-rule section, and variables-flattening sentence agree with them. -/
private def checkProvenance : IO (Except String Unit) := do
  match ← parseJsonFile manifestPath with
  | .error message => pure (.error message)
  | .ok manifest =>
    match parseManifestProvenance manifest with
    | .error message => pure (.error message)
    | .ok provenance =>
      match ← readText readmePath with
      | .error message => pure (.error message)
      | .ok readme =>
        let upstreams := parseReadmeUpstreams readme
        let conformanceRows := upstreams.filter (fun row => row.label == "Conformance")
        let tlaRows := upstreams.filter (fun row => row.label == "TLA")
        pure do
          let _ ← expect (provenance.conformanceUrl == conformanceUpstreamUrl)
            s!"manifest conformance upstream URL was {repr provenance.conformanceUrl}, expected {repr conformanceUpstreamUrl}"
          let _ ← expect (provenance.tlaUrl == tlaUpstreamUrl)
            s!"manifest tla upstream URL was {repr provenance.tlaUrl}, expected {repr tlaUpstreamUrl}"
          let _ ← expect (provenance.conformanceCommit == conformanceCommitId)
            s!"manifest conformance commit id was {repr provenance.conformanceCommit}, expected {repr conformanceCommitId}"
          let _ ← expect (provenance.tlaCommit == tlaCommitId)
            s!"manifest tla commit id was {repr provenance.tlaCommit}, expected {repr tlaCommitId}"
          let _ ← expect (provenance.retrievalDate == retrievalDate)
            s!"manifest retrieval date was {repr provenance.retrievalDate}, expected {repr retrievalDate}"
          let _ ← expect (!provenance.selectionRule.isEmpty)
            "manifest selectionRule is empty"
          let _ ← expect (conformanceRows.size == 1)
            s!"README upstream-sources table has {conformanceRows.size} Conformance rows, expected one"
          let conformanceRow ← expectSome conformanceRows[0]?
            "README upstream-sources table has no Conformance row"
          let _ ← expect
              (conformanceRow.url == provenance.conformanceUrl && conformanceRow.commit == provenance.conformanceCommit)
            s!"README Conformance row ({conformanceRow.url}, {conformanceRow.commit}) disagrees with manifest ({provenance.conformanceUrl}, {provenance.conformanceCommit})"
          let _ ← expect (tlaRows.size == 1)
            s!"README upstream-sources table has {tlaRows.size} TLA rows, expected one"
          let tlaRow ← expectSome tlaRows[0]?
            "README upstream-sources table has no TLA row"
          let _ ← expect
              (tlaRow.url == provenance.tlaUrl && tlaRow.commit == provenance.tlaCommit)
            s!"README TLA row ({tlaRow.url}, {tlaRow.commit}) disagrees with manifest ({provenance.tlaUrl}, {provenance.tlaCommit})"
          let _ ← expect (readme.contains provenance.retrievalDate)
            s!"README does not carry the retrieval date {provenance.retrievalDate}"
          let _ ← expect (readme.contains "## Selection rule")
            "README has no selection rule section"
          let _ ← expect (readme.contains "flattens the lexicographically smallest variant")
            "README does not state that variables are flattened from the lexicographically smallest variant"
          expect (readme.contains "<qid>/variables.json")
            "README does not describe the flattened variables path <qid>/variables.json"

/-- Actor: a developer running the corpus-provenance contract from the repository root.
Boundary: the tracked `tla/` directory against the manifest's TLA fixture count.
Outcome: `tla/` holds exactly the manifest's count of `.graphql` files and nothing else. -/
private def checkTlaFixtures : IO (Except String Unit) := do
  match ← parseJsonFile manifestPath with
  | .error message => pure (.error message)
  | .ok manifest =>
    match parseManifestCounts manifest with
    | .error message => pure (.error message)
    | .ok counts =>
      match ← listDirectory tlaDir with
      | .error message => pure (.error message)
      | .ok names =>
        let mut results : Array (Except String Unit) := #[]
        for name in names do
          let entryPath := s!"{tlaDir}/{name}"
          let isDir ← System.FilePath.isDir (filePath entryPath)
          results := results.push do
            let _ ← expect (!isDir)
              s!"{entryPath} is a directory, expected a .graphql fixture file"
            expect (name.endsWith ".graphql")
              s!"{entryPath} is not a .graphql fixture"
        results := results.push do
          let graphqlCount := (names.filter (fun name => name.endsWith ".graphql")).size
          expect (graphqlCount == counts.tlaFixtures)
            s!"{tlaDir} holds {graphqlCount} .graphql files, expected {counts.tlaFixtures} from manifest counts.tlaFixtures"
        pure (results.foldl combine (.ok ()))

/-- Check one license text for the MIT grant paragraph and a copyright line. -/
private def checkLicenseText (path : String) : IO (Except String Unit) := do
  match ← readText path with
  | .error message => pure (.error message)
  | .ok text =>
    pure do
      let _ ← expect (text.contains "Permission is hereby granted, free of charge")
        s!"{path} carries no MIT grant paragraph"
      let hasCopyright :=
        (text.splitOn "\n").any (fun line => (trimString line).startsWith "Copyright")
      expect hasCopyright s!"{path} carries no copyright line"

/-- Actor: a developer running the corpus-provenance contract from the repository root.
Boundary: the tracked `LICENSE-conformance` and `LICENSE-tla` files.
Outcome: both license texts carry the MIT grant paragraph and a copyright line. -/
private def checkLicenses : IO (Except String Unit) := do
  let conformance ← checkLicenseText licenseConformancePath
  let tla ← checkLicenseText licenseTlaPath
  pure (combine conformance tla)

def main : IO Unit := do
  let checks : List (String × IO (Except String Unit)) := [
    ("C1a every manifest conformance entry binds its query and variables files",
      checkConformanceSelections),
    ("C1b every schema directory matches one manifest entry and carries schema.graphqls",
      checkSchemaDirectories),
    ("C1c manifest, README, and tree counts agree per category", checkCounts),
    ("C1d README provenance and manifest commit ids agree", checkProvenance),
    ("C1e tla tree holds exactly the manifest's .graphql fixtures", checkTlaFixtures),
    ("C1f both license texts carry the MIT grant and a copyright line", checkLicenses)
  ]
  let mut failures := 0
  for (scenario, check) in checks do
    match ← check with
    | .ok () => IO.println s!"ok   {scenario}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {scenario}: {message}"
  if failures == 0 then
    IO.println "all codegen-corpus provenance checks passed"
  else
    IO.println s!"{failures} codegen-corpus provenance check(s) failed"
    IO.Process.exit 1
