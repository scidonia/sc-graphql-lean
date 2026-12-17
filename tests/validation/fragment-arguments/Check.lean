import GraphQL.Validation
import GraphQL.Language
import GraphQL.Schema.SDL

/-!
# Fragment-argument corpus checks

Actor: a downstream Lean module client that imports `GraphQL.Validation`,
`GraphQL.Language`, and `GraphQL.Schema.SDL`, reads four tracked corpus documents
by relative path from the repository root, splits each source into its
type-system prefix and executable document at the first top-level `query` line,
parses the schema with `GraphQL.Schema.SDL.parse` and the document with
`GraphQL.Language.parse` and `GraphQL.Language.parseLocated`, and calls the public
`GraphQL.Validation.validate` once per document.

Boundary: one `validate schema located` invocation for each document, against the
schema that document's own source declares. Each document yields one result: its
source splits cleanly, its schema and document parse, the located document equals
the structural parse, and validation returns `.ok ()`.

The check reads only `fixtures/codegen-corpus/tla/fragmentArguments.graphql`,
`fixtures/codegen-corpus/tla/fragmentArgumentsDetails.graphql`,
`fixtures/codegen-corpus/tla/fragmentArgumentsNull.graphql`, and
`fixtures/codegen-corpus/tla/fragmentArgumentsScope.graphql`, relative to the
repository root. It imports nothing from `tests/codegen-corpus/` and touches
nothing there. No clock or network is involved.
-/

open GraphQL.Language
open GraphQL.Schema
open GraphQL.Validation

/-- Join source lines with a line feed, preserving an empty line list. -/
private def joinLines (lines : List String) : String :=
  match lines with
  | [] => ""
  | first :: rest => rest.foldl (fun acc line => acc ++ "\n" ++ line) first

/-- Split a corpus source into its leading type-system text and its executable
document, starting at the first line whose first token is `query`. -/
private def splitTypeSystemAndDocument (source : String) : Option (String × String) :=
  let rec go (typeLines : List String) : List String → Option (String × String)
    | [] => none
    | line :: rest =>
      if line.startsWith "query" then
        some (joinLines typeLines.reverse, joinLines (line :: rest))
      else
        go (line :: typeLines) rest
  go [] (source.splitOn "\n")

/-- Parse `source`'s declared schema and document, and validate the document
against that schema. -/
private def checkSource (path source : String) : Except String Unit :=
  match splitTypeSystemAndDocument source with
  | none =>
    .error s!"`{path}` has no top-level `query` line separating schema from document"
  | some (typeSystem, executable) =>
    match GraphQL.Schema.SDL.parse typeSystem with
    | .error error =>
      .error s!"`{path}` schema did not parse: {error.message} at {repr error.position}"
    | .ok schema =>
      match parse executable with
      | .error error =>
        .error s!"`{path}` document did not parse: {error.message} at {repr error.position}"
      | .ok document =>
        match parseLocated executable with
        | .error error =>
          .error s!"`{path}` located document did not parse: {error.message} at {repr error.position}"
        | .ok located =>
          if located.document != document then
            .error s!"`{path}` located document differs from its structural parse"
          else
            match validate schema located with
            | .ok () => .ok ()
            | .error error =>
              .error s!"`{path}` was rejected: {repr error}"

/-- Read a corpus document from the repository root and check it. -/
private def readAndCheck (path : String) : IO (Except String Unit) := do
  try
    let source ← IO.FS.readFile path
    pure (checkSource path source)
  catch error =>
    pure (.error s!"could not read `{path}`: {error}")

private def corpusPaths : List String :=
  [ "fixtures/codegen-corpus/tla/fragmentArguments.graphql"
  , "fixtures/codegen-corpus/tla/fragmentArgumentsDetails.graphql"
  , "fixtures/codegen-corpus/tla/fragmentArgumentsNull.graphql"
  , "fixtures/codegen-corpus/tla/fragmentArgumentsScope.graphql" ]

def main : IO Unit := do
  let mut failures := 0
  for path in corpusPaths do
    match ← readAndCheck path with
    | .ok () => IO.println s!"ok   {path}"
    | .error message =>
      failures := failures + 1
      IO.println s!"FAIL {path}: {message}"
  if failures == 0 then
    IO.println "all fragment-argument corpus checks passed"
  else
    IO.println s!"{failures} fragment-argument corpus check(s) failed"
    IO.Process.exit 1
