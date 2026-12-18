import MacroCheck.Harness

/-!
# `MacroCheck.C6`

Behavior-contract scenario GM6 for a GitHub-scale command consumer: a codec-generated
`GithubSchema` module and the tracked GitHub vocabulary compile a `RepositoryIssues` command
quotation at file root and inside `namespace Demo`, the generated declarations are usable in
both namespaces, and the program prints recorded expansion timings and cache-hit flags.
-/

open MacroCheck

namespace MacroCheck.C6

/-! ## Source and timing helpers -/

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

private def withoutTrailingNewline (text : String) : String :=
  match text.toList.reverse with
  | '\n' :: rest => String.ofList rest.reverse
  | _ => text

private def repositoryIssuesEnvelope : String :=
  r#"{"data":{"repository":{"id":"R_1","nameWithOwner":"octo/repo","createdAt":"2020-01-01T00:00:00Z","url":"https://github.com/octo/repo","issues":{"pageInfo":{"hasNextPage":true,"endCursor":"cursor-2"},"nodes":[{"__typename":"Issue","id":"I_1","number":7,"title":"First issue","createdAt":"2024-01-02T03:04:05Z","url":"https://github.com/octo/repo/issues/7","author":{"__typename":"User","login":"alice","name":"Alice","createdAt":"2019-05-06T07:08:09Z"}}]}},"search":{"nodes":[]}}}"#

private def memberCheck : String :=
  "def gqlMember? (gqlJson : Json) (gqlName : String) : Option Json :=\n" ++
  "  (gqlJson.getObjVal? gqlName).toOption\n"

private def consumerSource (document mappingJson : String) : String :=
  let expectedCanonical := withoutTrailingNewline document
  "import GqlMacro\n" ++
  "import GithubSchema\n" ++
  "import GeneratedGitHubSchema\n" ++
  "open Lean (Json)\n" ++
  "\n" ++
  "gqlSchema GithubSchema.schema " ++ leanStringLiteral "GeneratedGitHubSchema" ++ " " ++
    leanStringLiteral mappingJson ++ "\n" ++
  "\n" ++
  "gql% GithubSchema.schema RepositoryIssues " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "namespace Demo\n" ++
  "\n" ++
  "gql% GithubSchema.schema RepositoryIssues " ++ rawStringLiteral document ++ "\n" ++
  "\n" ++
  "end Demo\n" ++
  "\n" ++
  "def expectedCanonical : String := " ++ rawStringLiteral expectedCanonical ++ "\n" ++
  "\n" ++
  memberCheck ++
  "\n" ++
  "def main : IO Unit := do\n" ++
  "  let documentEq : Bool :=\n" ++
  "    Generated_RepositoryIssues.gqlDocument == expectedCanonical &&\n" ++
  "    Demo.Generated_RepositoryIssues.gqlDocument == expectedCanonical\n" ++
  "  let variables : Generated_RepositoryIssues.GqlVariables_RepositoryIssues := {\n" ++
  "    gql_owner := \"octo\"\n" ++
  "    gql_name := \"repo\"\n" ++
  "    gql_pageSize := 5\n" ++
  "    gql_after := .omitted\n" ++
  "    gql_orderBy := { gql_direction := .«DESC», gql_field := .«CREATED_AT» }\n" ++
  "    gql_query := \"is:issue\"\n" ++
  "    gql_searchType := .«ISSUE» }\n" ++
  "  let encodeEq : Bool := match Generated_RepositoryIssues.GqlEncodeVariables_RepositoryIssues variables with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok encoded =>\n" ++
  "        match gqlMember? encoded \"orderBy\" with\n" ++
  "        | none => false\n" ++
  "        | some orderBy =>\n" ++
  "            gqlMember? encoded \"owner\" == some (Json.str \"octo\") &&\n" ++
  "            gqlMember? encoded \"name\" == some (Json.str \"repo\") &&\n" ++
  "            gqlMember? encoded \"pageSize\" == some (Json.num 5) &&\n" ++
  "            gqlMember? orderBy \"direction\" == some (Json.str \"DESC\") &&\n" ++
  "            gqlMember? orderBy \"field\" == some (Json.str \"CREATED_AT\") &&\n" ++
  "            gqlMember? encoded \"query\" == some (Json.str \"is:issue\") &&\n" ++
  "            gqlMember? encoded \"searchType\" == some (Json.str \"ISSUE\") &&\n" ++
  "            gqlMember? encoded \"after\" == none\n" ++
  "  let decodeEq : Bool := match Json.parse " ++ rawStringLiteral repositoryIssuesEnvelope ++ " with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok envelope =>\n" ++
  "        match Generated_RepositoryIssues.GqlDecode_RepositoryIssues envelope with\n" ++
  "        | .error _ => false\n" ++
  "        | .ok response =>\n" ++
  "            match response.data with\n" ++
  "            | .value data =>\n" ++
  "                match data.gql_repository with\n" ++
  "                | none => false\n" ++
  "                | some repository =>\n" ++
  "                    repository.gql_id == \"R_1\" &&\n" ++
  "                    repository.gql_nameWithOwner == \"octo/repo\" &&\n" ++
  "                    repository.gql_createdAt == \"2020-01-01T00:00:00Z\" &&\n" ++
  "                    repository.gql_url == \"https://github.com/octo/repo\" &&\n" ++
  "                    repository.gql_issues.gql_pageInfo.gql_hasNextPage == true &&\n" ++
  "                    repository.gql_issues.gql_pageInfo.gql_endCursor == some \"cursor-2\" &&\n" ++
  "                    (match repository.gql_issues.gql_nodes with\n" ++
  "                    | some nodes =>\n" ++
  "                        match nodes[0]? with\n" ++
  "                        | some (some node) =>\n" ++
  "                            node.gql_id == \"I_1\" &&\n" ++
  "                            node.gql_number == 7 &&\n" ++
  "                            node.gql_title == \"First issue\" &&\n" ++
  "                            node.gql_createdAt == \"2024-01-02T03:04:05Z\" &&\n" ++
  "                            node.gql_url == \"https://github.com/octo/repo/issues/7\" &&\n" ++
  "                            (match node.gql_author with\n" ++
  "                            | some (.«User» common specific) =>\n" ++
  "                                common.gql_login == \"alice\" &&\n" ++
  "                                specific.gql_name == some \"Alice\" &&\n" ++
  "                                specific.gql_createdAt == \"2019-05-06T07:08:09Z\"\n" ++
  "                            | _ => false)\n" ++
  "                        | _ => false\n" ++
  "                    | none => false)\n" ++
  "            | _ => false\n" ++
  "  let nestedDecodeEq : Bool := match Json.parse " ++ rawStringLiteral repositoryIssuesEnvelope ++ " with\n" ++
  "    | .error _ => false\n" ++
  "    | .ok envelope =>\n" ++
  "        match Demo.Generated_RepositoryIssues.GqlDecode_RepositoryIssues envelope with\n" ++
  "        | .error _ => false\n" ++
  "        | .ok response =>\n" ++
  "            match response.data with\n" ++
  "            | .value data =>\n" ++
  "                match data.gql_repository with\n" ++
  "                | some repository => repository.gql_id == \"R_1\"\n" ++
  "                | none => false\n" ++
  "            | _ => false\n" ++
  "  let nestedOperationOk : Bool := match Demo.Generated_RepositoryIssues.GqlOperation_RepositoryIssues with\n" ++
  "    | .ok _ => true\n" ++
  "    | .error _ => false\n" ++
  "  IO.println s!\"GM6 documentEq={documentEq} encodeEq={encodeEq} decodeEq={decodeEq} nestedDecodeEq={nestedDecodeEq} nestedOperationOk={nestedOperationOk}\"\n" ++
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

private def checkStructuredLine (output : ProcessOutput) : Except String Unit := do
  let text := output.stdout ++ "\n" ++ output.stderr
  let found := (text.splitOn "\n").filter fun line => line.startsWith "GM6 documentEq="
  match found with
  | [] =>
      throw s!"GM6: consumer printed no structured result line; output: {repr output}"
  | [line] =>
      expectEq "GM6 structured result line" line
        "GM6 documentEq=true encodeEq=true decodeEq=true nestedDecodeEq=true nestedOperationOk=true"
  | _ =>
      throw s!"GM6: consumer printed multiple structured result lines: {repr found}"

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

private def checkConsumerInputs (dir : System.FilePath) (source : String) :
    IO (Except String Unit) := do
  let entries ← System.FilePath.readDir dir
  let graphqlNames :=
    (entries.map fun entry => entry.fileName).filter fun name => name.endsWith ".graphql"
  match expectTrue
      s!"GM6: consumer directory contains .graphql input(s): {repr graphqlNames}"
      graphqlNames.isEmpty with
  | .error message => pure (.error message)
  | .ok () =>
      let sdlLines := (source.splitOn "\n").filter fun line =>
        let trimmed := line.trimAscii.toString
        trimmed.startsWith "import GraphQL.Schema.SDL"
      match expectTrue
          s!"GM6: consumer source imports SDL (matches: {repr sdlLines})"
          (sdlLines.isEmpty && !containsSubstring source "GraphQL.Schema.SDL") with
      | .error message => pure (.error message)
      | .ok () => pure (.ok ())

private def checkGm6 : IO (Except String Unit) := do
  match ← readFixture githubRepositoryIssuesPath with
  | .error message => pure (.error message)
  | .ok document =>
      match ← readFixture githubScalarsPath with
      | .error message => pure (.error message)
      | .ok mappingJson =>
          withTempDir fun dir => do
            match ← generateGitHubSchemaModule dir with
            | .error message => pure (.error s!"GM6: {message}")
            | .ok () =>
                match ← compileGitHubVocabularyModule dir with
                | .error message => pure (.error s!"GM6: {message}")
                | .ok _ =>
                    let source := consumerSource document mappingJson
                    let sourceName := "Gm6Consumer.lean"
                    match ← writeSource dir sourceName source with
                    | .error message => pure (.error message)
                    | .ok () =>
                        match ← checkConsumerInputs dir source with
                        | .error message => pure (.error message)
                        | .ok () =>
                            match ← runLeanProgram dir sourceName with
                            | .error message => pure (.error s!"GM6: consumer failed: {message}")
                            | .ok output =>
                                match checkStructuredLine output with
                                | .error message => pure (.error message)
                                | .ok () =>
                                    match checkCommandTimings "GM6" output "GithubSchema.schema" with
                                    | .error message => pure (.error message)
                                    | .ok () =>
                                        echoTimings output
                                        pure (.ok ())

def cases : IO (Array CaseResult) := do
  let gm6 ← runCase
    "GM6 GitHub-scale command operation elaborates usable declarations with recorded costs"
    checkGm6
  pure #[gm6]

end MacroCheck.C6
