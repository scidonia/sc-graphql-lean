import MacroCheck.Harness

/-!
# `MacroCheck.C5`

Behavior-contract scenarios GM5 for codec schema access and the per-constant decode cache:
two term quotations of the same schema constant in one elaboration process report a decode miss
then a cache hit with recorded costs, a codec-generated GitHub schema module expands twice
without any `.graphql` input in the consumer working directory, and the macro library closure
imports no SDL parser, with an affirmative control on the existing generator.
-/

open MacroCheck

namespace MacroCheck.C5

/-! ## Consumer source and timing parsing -/

private def rawStringLiteral (content : String) : String :=
  "r#\"" ++ content ++ "\"#"

private def escapeChar (acc : String) (ch : Char) : String :=
  match ch with
  | '\\' => acc ++ "\\\\"
  | '"' => acc ++ "\\\""
  | '\n' => acc ++ "\\n"
  | '\r' => acc ++ "\\r"
  | '\t' => acc ++ "\\t"
  | _ => acc.push ch

private def leanStringLiteral (text : String) : String :=
  "\"" ++ text.toList.foldl escapeChar "" ++ "\""

private def timingProgram (schemaModule document : String) : String :=
  "import GqlMacro\n" ++
  "import " ++ schemaModule ++ "\n" ++
  "\n" ++
  "def firstDocument : GraphQL.Language.Document :=\n" ++
  "  gql% " ++ schemaModule ++ ".schema " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def secondDocument : GraphQL.Language.Document :=\n" ++
  "  gql% " ++ schemaModule ++ ".schema " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let timings ← GqlMacro.expansionTimings\n" ++
  "  for timing in timings do\n" ++
  "    IO.println s!\"timing form={timing.form} schemaConstant={timing.schemaConstant} schemaCacheHit={timing.schemaCacheHit} schemaAccessMs={timing.schemaAccessMs} validationMs={timing.validationMs} generationMs={timing.generationMs} elaborationMs={timing.elaborationMs} totalMs={timing.totalMs}\"\n"

private def clearTimingProgram (schemaModule document : String) : String :=
  "import GqlMacro\n" ++
  "import " ++ schemaModule ++ "\n" ++
  "\n" ++
  "def firstDocument : GraphQL.Language.Document :=\n" ++
  "  gql% " ++ schemaModule ++ ".schema " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let before ← GqlMacro.expansionTimings\n" ++
  "  GqlMacro.clearExpansionTimings\n" ++
  "  let after ← GqlMacro.expansionTimings\n" ++
  "  IO.println s!\"GM5.6 before={before.length} after={after.length}\"\n"

private def commandTimingProgram (schemaModule vocabularyModule operationName mappingJson
    document : String) : String :=
  "import GqlMacro\n" ++
  "import " ++ schemaModule ++ "\n" ++
  "import " ++ vocabularyModule ++ "\n" ++
  "\n" ++
  "gqlSchema " ++ schemaModule ++ ".schema " ++ leanStringLiteral vocabularyModule ++ " " ++
    leanStringLiteral mappingJson ++ "\n" ++
  "\n" ++
  "gql% " ++ schemaModule ++ ".schema " ++ operationName ++ " " ++
    rawStringLiteral document ++ "\n" ++
  "\n" ++
  "namespace Demo\n" ++
  "\n" ++
  "gql% " ++ schemaModule ++ ".schema " ++ operationName ++ " " ++
    rawStringLiteral document ++ "\n" ++
  "\n" ++
  "end Demo\n" ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let timings ← GqlMacro.expansionTimings\n" ++
  "  for timing in timings do\n" ++
  "    IO.println s!\"timing form={timing.form} schemaConstant={timing.schemaConstant} schemaCacheHit={timing.schemaCacheHit} schemaAccessMs={timing.schemaAccessMs} validationMs={timing.validationMs} generationMs={timing.generationMs} elaborationMs={timing.elaborationMs} totalMs={timing.totalMs}\"\n"

private def writeSource (dir : System.FilePath) (sourceName source : String) :
    IO (Except String Unit) := do
  try
    IO.FS.writeFile (pathJoin dir sourceName) source
    pure (.ok ())
  catch error =>
    pure (.error s!"could not write scratch source {sourceName}: {error}")

private def timingLines (output : ProcessOutput) : List String :=
  (output.stdout.splitOn "\n").filter fun line => line.startsWith "timing "

private def expectedTimingKeys : List String :=
  ["form", "schemaConstant", "schemaCacheHit", "schemaAccessMs", "validationMs",
   "generationMs", "elaborationMs", "totalMs"]

private def parseTimingLine (line : String) : Except String (List (String × String)) := do
  if !(line.startsWith "timing ") then
    throw s!"timing line does not start with `timing `: {repr line}"
  let body := (line.drop 7).toString
  (body.splitOn " ").mapM fun field => do
    match field.splitOn "=" with
    | [key, value] => pure (key, value)
    | _ => throw s!"malformed timing field {repr field} in {repr line}"

private def lookupTiming (pairs : List (String × String)) (key : String) :
    Except String String :=
  match pairs.find? (fun pair => pair.1 == key) with
  | some (_, value) => pure value
  | none => throw s!"missing timing field `{key}`"

private def checkTimingRecord (what : String) (pairs : List (String × String))
    (expectedSchema : String) (expectedCacheHit : Bool) : Except String Unit := do
  let _ ← expectEq s!"{what}: timing field order and names"
    (pairs.map (fun pair => pair.1)) expectedTimingKeys
  let _ ← expectEq s!"{what}: timing form" (← lookupTiming pairs "form") "term"
  let _ ← expectEq s!"{what}: timing schema constant"
    (← lookupTiming pairs "schemaConstant") expectedSchema
  let _ ← expectEq s!"{what}: timing schema cache hit"
    (← lookupTiming pairs "schemaCacheHit") (if expectedCacheHit then "true" else "false")
  let _ ← expectEq s!"{what}: timing generation milliseconds"
    (← lookupTiming pairs "generationMs") "0"
  for key in ["schemaAccessMs", "validationMs", "generationMs", "elaborationMs", "totalMs"] do
    let value ← lookupTiming pairs key
    match String.toNat? value with
    | some _ => pure ()
    | none => throw s!"{what}: timing field {key}={repr value} is not a Nat"
  pure ()

private def checkTimings (what : String) (output : ProcessOutput)
    (expectedSchema : String) : Except String Unit := do
  let lines := timingLines output
  let _ ← expectEq s!"{what}: number of expansion timing records" lines.length 2
  let parsed ← lines.mapM parseTimingLine
  match parsed with
  | [first, second] => do
      let _ ← checkTimingRecord s!"{what} first expansion" first expectedSchema false
      let _ ← checkTimingRecord s!"{what} second expansion" second expectedSchema true
      pure ()
  | _ => throw s!"{what}: expected exactly two parsed timing records, got {parsed.length}"

private def checkCommandTimingRecord (what : String) (pairs : List (String × String))
    (expectedSchema : String) (expectedCacheHit : Bool) : Except String Unit := do
  let _ ← expectEq s!"{what}: timing field order and names"
    (pairs.map (fun pair => pair.1)) expectedTimingKeys
  let _ ← expectEq s!"{what}: timing form" (← lookupTiming pairs "form") "command"
  let _ ← expectEq s!"{what}: timing schema constant"
    (← lookupTiming pairs "schemaConstant") expectedSchema
  let _ ← expectEq s!"{what}: timing schema cache hit"
    (← lookupTiming pairs "schemaCacheHit") (if expectedCacheHit then "true" else "false")
  for key in ["schemaAccessMs", "validationMs", "generationMs", "elaborationMs", "totalMs"] do
    let value ← lookupTiming pairs key
    match String.toNat? value with
    | some _ => pure ()
    | none => throw s!"{what}: timing field {key}={repr value} is not a Nat"
  pure ()

private def checkCommandTimings (what : String) (output : ProcessOutput)
    (expectedSchema : String) : Except String Unit := do
  let lines := timingLines output
  let _ ← expectEq s!"{what}: number of expansion timing records" lines.length 2
  let parsed ← lines.mapM parseTimingLine
  match parsed with
  | [first, second] => do
      let _ ← checkCommandTimingRecord s!"{what} first expansion" first expectedSchema false
      let _ ← checkCommandTimingRecord s!"{what} second expansion" second expectedSchema true
      pure ()
  | _ => throw s!"{what}: expected exactly two parsed timing records, got {parsed.length}"

private def echoTimings (output : ProcessOutput) : IO Unit := do
  for line in timingLines output do
    IO.println line

/-! ## SDL-census helpers -/

private def isSDLImportLine (line : String) : Bool :=
  let trimmed := line.trimAscii.toString
  if !(trimmed.startsWith "import") then
    false
  else
    let rest := (trimmed.drop 6).toString
    match rest.toList.head? with
    | some ' ' | some '\t' =>
        let module :=
          ((rest.replace "\t" " ").splitOn " ").find? (fun part => !part.isEmpty)
            |>.getD ""
        module == "GraphQL.Schema.SDL"
    | _ => false

private def closurePaths : List String :=
  ["meta/GqlMacro.lean", "meta/GqlMacro/Timing.lean", "meta/GqlMacro/Schema.lean",
   "meta/GqlMacro/Diagnostics.lean", "meta/GqlMacro/ToExpr.lean", "meta/GqlMacro/Term.lean",
   "meta/GqlMacro/Registration.lean", "meta/GqlMacro/Command.lean"]

private def checkClosureSource (path source : String) : Except String Unit := do
  let lines := source.splitOn "\n"
  let importMatches := lines.filter isSDLImportLine
  let _ ← expectTrue
    s!"GM5.3: {path} imports GraphQL.Schema.SDL (matches: {repr importMatches})"
    importMatches.isEmpty
  let parseMatches := lines.filter fun line => containsSubstring line "SDL.parse"
  let _ ← expectTrue
    s!"GM5.3: {path} contains SDL.parse (matches: {repr parseMatches})"
    parseMatches.isEmpty
  pure ()

private partial def checkClosureFiles : List String → IO (Except String Unit)
  | [] => pure (.ok ())
  | path :: rest => do
      match ← readFixture path with
      | .error message => pure (.error message)
      | .ok source =>
          match checkClosureSource path source with
          | .error message => pure (.error message)
          | .ok () => checkClosureFiles rest

private def checkControlSource (source : String) : Except String Unit := do
  let lines := source.splitOn "\n"
  let importMatches := lines.filter isSDLImportLine
  let parseMatches := lines.filter fun line => containsSubstring line "SDL.parse"
  let _ ← expectTrue
    s!"GM5.3 affirmative control: meta/Main.lean has no `import GraphQL.Schema.SDL` match"
    (!importMatches.isEmpty)
  let _ ← expectTrue
    s!"GM5.3 affirmative control: meta/Main.lean has no `SDL.parse` match"
    (!parseMatches.isEmpty)
  let _ ← expectTrue
    "GM5.3 affirmative control: meta/Main.lean has no `GraphQL.Schema.SDL.parse` match"
    (parseMatches.any fun line => containsSubstring line "GraphQL.Schema.SDL.parse")
  pure ()

/-! ## GM5 cases -/

private def checkGm5Fixture : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM5.1: {message}")
        | .ok _ =>
            let sourceName := "Gm5FixtureConsumer.lean"
            let source := timingProgram "FixtureSchema" document
            match ← writeSource dir sourceName source with
            | .error message => pure (.error message)
            | .ok () =>
                match ← runLeanProgram dir sourceName with
                | .error message => pure (.error s!"GM5.1: consumer failed: {message}")
                | .ok output =>
                    match checkTimings "GM5.1" output "FixtureSchema.schema" with
                    | .error message => pure (.error message)
                    | .ok () =>
                        echoTimings output
                        pure (.ok ())

private def checkGm5GitHub : IO (Except String Unit) := do
  match ← readFixture githubRepositoryIssuesPath with
  | .error message => pure (.error message)
  | .ok document =>
      withTempDir fun dir => do
        match ← generateGitHubSchemaModule dir with
        | .error message => pure (.error s!"GM5.2: {message}")
        | .ok () =>
            let sourceName := "Gm5GithubConsumer.lean"
            let source := timingProgram "GithubSchema" document
            match ← writeSource dir sourceName source with
            | .error message => pure (.error message)
            | .ok () =>
                let checkInput : IO (Except String Unit) := do
                  let entries ← System.FilePath.readDir dir
                  let graphqlNames :=
                    (entries.map fun entry => entry.fileName).filter fun name =>
                      name.endsWith ".graphql"
                  match expectTrue
                      s!"GM5.2: consumer directory contains .graphql input(s): {repr graphqlNames}"
                      graphqlNames.isEmpty with
                  | .error message => pure (.error message)
                  | .ok () =>
                      let sdlImports :=
                        (source.splitOn "\n").filter isSDLImportLine
                      match expectTrue
                          s!"GM5.2: consumer source imports an SDL module (matches: {repr sdlImports})"
                          (sdlImports.isEmpty && !containsSubstring source "GraphQL.Schema.SDL") with
                      | .error message => pure (.error message)
                      | .ok () =>
                          match ← runLeanProgram dir sourceName with
                          | .error message =>
                              pure (.error s!"GM5.2: consumer failed: {message}")
                          | .ok output =>
                              match checkTimings "GM5.2" output "GithubSchema.schema" with
                              | .error message => pure (.error message)
                              | .ok () =>
                                  echoTimings output
                                  pure (.ok ())
                checkInput

private def checkGm5FixtureCommand : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture scalarMappingPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← compileFixtureSchemaModule dir with
            | .error message => pure (.error s!"GM5.4: {message}")
            | .ok _ =>
                match ← compileVocabularyModule dir with
                | .error message => pure (.error s!"GM5.4: {message}")
                | .ok _ =>
                    let sourceName := "Gm5FixtureCommandConsumer.lean"
                    let source := commandTimingProgram "FixtureSchema" "GeneratedSchema"
                      "GetEvent" mappingJson document
                    match ← writeSource dir sourceName source with
                    | .error message => pure (.error message)
                    | .ok () =>
                        match ← runLeanProgram dir sourceName with
                        | .error message => pure (.error s!"GM5.4: consumer failed: {message}")
                        | .ok output =>
                            match checkCommandTimings "GM5.4" output "FixtureSchema.schema" with
                            | .error message => pure (.error message)
                            | .ok () =>
                                echoTimings output
                                pure (.ok ())

private def checkGm5GitHubCommand : IO (Except String Unit) := do
  match ← readFixture githubRepositoryIssuesPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture githubScalarsPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← generateGitHubSchemaModule dir with
            | .error message => pure (.error s!"GM5.5: {message}")
            | .ok () =>
                match ← compileGitHubVocabularyModule dir with
                | .error message => pure (.error s!"GM5.5: {message}")
                | .ok _ =>
                    let sourceName := "Gm5GithubCommandConsumer.lean"
                    let source := commandTimingProgram "GithubSchema" "GeneratedGitHubSchema"
                      "RepositoryIssues" mappingJson document
                    match ← writeSource dir sourceName source with
                    | .error message => pure (.error message)
                    | .ok () =>
                        let checkInput : IO (Except String Unit) := do
                          let entries ← System.FilePath.readDir dir
                          let graphqlNames :=
                            (entries.map fun entry => entry.fileName).filter fun name =>
                              name.endsWith ".graphql"
                          match expectTrue
                              s!"GM5.5: consumer directory contains .graphql input(s): {repr graphqlNames}"
                              graphqlNames.isEmpty with
                          | .error message => pure (.error message)
                          | .ok () =>
                              let sdlImports :=
                                (source.splitOn "\n").filter isSDLImportLine
                              match expectTrue
                                  s!"GM5.5: consumer source imports an SDL module (matches: {repr sdlImports})"
                                  (sdlImports.isEmpty && !containsSubstring source "GraphQL.Schema.SDL") with
                              | .error message => pure (.error message)
                              | .ok () =>
                                  match ← runLeanProgram dir sourceName with
                                  | .error message =>
                                      pure (.error s!"GM5.5: consumer failed: {message}")
                                  | .ok output =>
                                      match checkCommandTimings "GM5.5" output "GithubSchema.schema" with
                                      | .error message => pure (.error message)
                                      | .ok () =>
                                          echoTimings output
                                          pure (.ok ())
                        checkInput

private def clearTimingLines (output : ProcessOutput) : List String :=
  (output.stdout.splitOn "\n").filter fun line => line.startsWith "GM5.6 "

private def checkGm5ClearExpansionTimings : IO (Except String Unit) := do
  match ← readFixture eventOperationPath with
  | .error message => pure (.error message)
  | .ok document =>
      withTempDir fun dir => do
        match ← compileFixtureSchemaModule dir with
        | .error message => pure (.error s!"GM5.6: {message}")
        | .ok _ =>
            let sourceName := "Gm56ClearTimingConsumer.lean"
            let source := clearTimingProgram "FixtureSchema" document
            match ← writeSource dir sourceName source with
            | .error message => pure (.error message)
            | .ok () =>
                match ← runLeanProgram dir sourceName with
                | .error message => pure (.error s!"GM5.6: consumer failed: {message}")
                | .ok output =>
                    let lines := clearTimingLines output
                    match expectEq "GM5.6: structured output lines" lines
                        ["GM5.6 before=1 after=0"] with
                    | .error message => pure (.error message)
                    | .ok () =>
                        for line in lines do
                          IO.println line
                        pure (.ok ())

private def checkGm5Census : IO (Except String Unit) := do
  match ← checkClosureFiles closurePaths with
  | .error message => pure (.error message)
  | .ok () =>
      match ← readFixture "meta/Main.lean" with
      | .error message => pure (.error message)
      | .ok control => pure (checkControlSource control)

def cases : IO (Array CaseResult) := do
  let gm51 ← runCase
    "GM5.1 fixture schema term expansions report decode miss then cache hit" checkGm5Fixture
  let gm52 ← runCase
    "GM5.2 GitHub codec schema term expansions report cache hit without SDL input"
    checkGm5GitHub
  let gm53 ← runCase
    "GM5.3 macro closure imports no SDL parser with affirmative control" checkGm5Census
  let gm54 ← runCase
    "GM5.4 fixture schema command expansions report decode miss then cache hit"
    checkGm5FixtureCommand
  let gm55 ← runCase
    "GM5.5 GitHub codec schema command expansions report cache hit without SDL input"
    checkGm5GitHubCommand
  let gm56 ← runCase
    "GM5.6 clearExpansionTimings clears recorded timing reports"
    checkGm5ClearExpansionTimings
  pure #[gm51, gm52, gm53, gm54, gm55, gm56]

end MacroCheck.C5
