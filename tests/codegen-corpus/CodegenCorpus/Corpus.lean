import Lean
import GraphQL.Language

/-!
# `CodegenCorpus.Corpus`

The tracked corpus is read relative to the repository root. The manifest names every conformance
schema and its selected query directory, in deterministic sorted order; the TLA fixtures are the
sorted tracked `fixtures/codegen-corpus/tla/*.graphql` files.

A TLA fixture is one mixed document holding both type-system and executable definitions, while
the public GraphQL parsers each accept one side only: `GraphQL.Schema.SDL.parse` accepts
type-system definitions and rejects executable ones, and `GraphQL.Language.parseLocated` accepts
executable definitions and rejects type-system ones. Neither public AST can hold the other side,
so the mixed source is split on top-level definition boundaries using the lexer's token stream
and sliced back from the original text. The type-system slices are parsed by `SDL.parse`; the
executable slices are parsed by `parseLocated`.
-/

namespace CodegenCorpus

open Lean (Json)
open GraphQL.Language

structure ConformanceEntry where
  id : String
  qid : String
deriving Repr, BEq

inductive CaseSource where
  | conformance (schemaPath operationPath : String)
  | tla (path : String)
deriving Repr, BEq

structure CorpusCase where
  caseId : String
  source : CaseSource
deriving Repr, BEq

private def manifestPath : String := "fixtures/codegen-corpus/manifest.json"
private def conformanceRoot : String := "fixtures/codegen-corpus/conformance"
private def tlaRoot : String := "fixtures/codegen-corpus/tla"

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

private def parseConformanceEntries (manifest : Json) : Except String (Array ConformanceEntry) := do
  let items ← expectArrayMember manifest "conformance" "manifest"
  let mut entries : Array ConformanceEntry := #[]
  for index in [:items.size] do
    let item := items[index]!
    let context := s!"manifest.conformance[{index}]"
    let id ← expectStringMember item "id" context
    let qid ← expectStringMember item "qid" context
    entries := entries.push { id, qid }
  pure entries

private def parseManifestCounts (manifest : Json) : Except String (Nat × Nat) := do
  let counts ← expectMember manifest "counts" "manifest"
  let schemas ← expectNatMember counts "conformanceSchemas" "manifest.counts"
  let tlaFixtures ← expectNatMember counts "tlaFixtures" "manifest.counts"
  pure (schemas, tlaFixtures)

private def stringLt (a b : String) : Bool :=
  match compare a b with
  | .lt => true
  | _ => false

private def conformanceLt (a b : ConformanceEntry) : Bool :=
  if a.id == b.id then stringLt a.qid b.qid else stringLt a.id b.id

private def sortedTlaNames : IO (Array String) := do
  let entries ← System.FilePath.readDir (System.FilePath.mk tlaRoot)
  let names := entries.map (fun entry => entry.fileName)
  let graphqlNames := names.filter (fun name => name.endsWith ".graphql")
  pure (graphqlNames.qsort stringLt)

/-- Scan the tracked corpus into its deterministic case list: manifest conformance entries sorted
by `(id, qid)` followed by the sorted TLA fixture file names. -/
def scanCorpus : IO (Array CorpusCase) := do
  let manifestText ← IO.FS.readFile manifestPath
  let manifest ← match Json.parse manifestText with
    | .ok json => pure json
    | .error message => throw (IO.userError s!"{manifestPath} is not valid JSON: {message}")
  let entries ← match parseConformanceEntries manifest with
    | .ok entries => pure entries
    | .error message => throw (IO.userError message)
  let (expectedSchemas, expectedTla) ← match parseManifestCounts manifest with
    | .ok counts => pure counts
    | .error message => throw (IO.userError message)
  let tlaNames ← sortedTlaNames
  if entries.size != expectedSchemas then
    throw (IO.userError
      s!"manifest lists {entries.size} conformance entries but counts.conformanceSchemas is {expectedSchemas}")
  if tlaNames.size != expectedTla then
    throw (IO.userError
      s!"found {tlaNames.size} TLA fixtures but counts.tlaFixtures is {expectedTla}")
  let sortedEntries := entries.qsort conformanceLt
  let mut cases : Array CorpusCase := #[]
  for entry in sortedEntries do
    let schemaPath := s!"{conformanceRoot}/{entry.id}/schema.graphqls"
    let operationPath := s!"{conformanceRoot}/{entry.id}/{entry.qid}/query.graphql"
    cases := cases.push {
      caseId := s!"conformance/{entry.id}/{entry.qid}"
      source := .conformance schemaPath operationPath
    }
  for name in tlaNames do
    cases := cases.push {
      caseId := s!"tla/{name}"
      source := .tla s!"{tlaRoot}/{name}"
    }
  pure cases

/-! ## Mixed-document splitting -/

private def nameOf? (token : Token) : Option String :=
  match token.kind with
  | .name value => some value
  | _ => none

private def isStringToken (token : Token) : Bool :=
  match token.kind with
  | .string _ => true
  | _ => false

private def isDefinitionKeyword (value : String) : Bool :=
  value == "schema" || value == "scalar" || value == "type" || value == "interface" ||
  value == "union" || value == "enum" || value == "input" || value == "directive" ||
  value == "extend" || value == "query" || value == "mutation" ||
  value == "subscription" || value == "fragment"

/-- The definition keyword of a chunk, skipping a leading description and an `extend` prefix. -/
private def definitionKind (chunk : Array Token) : String :=
  let names := chunk.toList.filterMap nameOf?
  match names with
  | "extend" :: second :: _ => second
  | first :: _ => first
  | [] => ""

private def kindHasBody (kind : String) : Bool :=
  kind == "type" || kind == "interface" || kind == "input" || kind == "enum" ||
  kind == "schema" || kind == "query" || kind == "mutation" || kind == "subscription" ||
  kind == "fragment" || kind == "extend"

private def isTypeSystemKeyword (keyword : String) : Bool :=
  keyword == "schema" || keyword == "scalar" || keyword == "type" ||
  keyword == "interface" || keyword == "union" || keyword == "enum" ||
  keyword == "input" || keyword == "directive" || keyword == "extend"

/-- Split a mixed token stream into top-level definitions. A new definition begins at a
top-level definition keyword, a top-level description string, or a top-level `{` shorthand
selection set when the current definition does not still expect its own body. -/
private def splitDefinitions (tokens : Array Token) : Array (Array Token) := Id.run do
  let mut chunks : Array (Array Token) := #[]
  let mut current : Array Token := #[]
  let mut braceDepth := 0
  let mut parenDepth := 0
  let mut bracketDepth := 0
  let mut bodyClosed := false
  for token in tokens do
    let atTop := braceDepth == 0 && parenDepth == 0 && bracketDepth == 0
    let prevIsExtend :=
      match current.back? with
      | some previous => nameOf? previous == some "extend"
      | none => false
    let currentIsPendingDescription :=
      match current[0]? with
      | some first => current.size == 1 && isStringToken first
      | none => false
    let kind := definitionKind current
    let startsNew :=
      if !atTop || current.isEmpty then false
      else match token.kind with
        | .string _ => true
        | .name value =>
          isDefinitionKeyword value && !prevIsExtend && !currentIsPendingDescription
        | .punctuator '{' =>
          !(kindHasBody kind) || bodyClosed
        | _ => false
    if startsNew then
      chunks := chunks.push current
      current := #[]
      braceDepth := 0
      parenDepth := 0
      bracketDepth := 0
      bodyClosed := false
    current := current.push token
    match token.kind with
    | .punctuator '{' => braceDepth := braceDepth + 1
    | .punctuator '}' =>
      if braceDepth > 0 then
        braceDepth := braceDepth - 1
        if braceDepth == 0 && parenDepth == 0 && bracketDepth == 0 then
          bodyClosed := true
    | .punctuator '(' => parenDepth := parenDepth + 1
    | .punctuator ')' => if parenDepth > 0 then parenDepth := parenDepth - 1
    | .punctuator '[' => bracketDepth := bracketDepth + 1
    | .punctuator ']' => if bracketDepth > 0 then bracketDepth := bracketDepth - 1
    | _ => pure ()
  if !current.isEmpty then
    chunks := chunks.push current
  return chunks

private def chunkKind (chunk : Array Token) : String :=
  match chunk[0]? with
  | some first =>
    match first.kind with
    | .string _ =>
      match chunk[1]? with
      | some second =>
        match nameOf? second with
        | some value => value
        | none => ""
      | none => ""
    | .name value => value
    | .punctuator '{' => "{"
    | _ => ""
  | none => ""

private def chunkIsTypeSystem (chunk : Array Token) : Bool :=
  let keyword := chunkKind chunk
  if keyword == "{" then false
  else isTypeSystemKeyword keyword

private def lineStartOffsets (chars : Array Char) : Array Nat := Id.run do
  let mut starts : Array Nat := #[0]
  let mut index := 0
  while index < chars.size do
    let c := chars[index]!
    if c == '\r' then
      if index + 1 < chars.size && chars[index + 1]! == '\n' then
        starts := starts.push (index + 2)
        index := index + 2
      else
        starts := starts.push (index + 1)
        index := index + 1
    else if c == '\n' then
      starts := starts.push (index + 1)
      index := index + 1
    else
      index := index + 1
  return starts

private def positionOffset (starts : Array Nat) (total : Nat) (position : SourcePosition) : Nat :=
  let lineIndex := position.line - 1
  let start :=
    if h : lineIndex < starts.size then starts[lineIndex] else total
  let offset := start + (position.column - 1)
  if offset > total then total else offset

/-- Split one mixed GraphQL document into its type-system source and executable source. Each
definition is sliced from the original text between its first token and the next definition's
first token, so descriptions, string spellings, and comments are preserved. -/
def splitMixed (source : String) : Except String (String × String) := do
  let tokens ← match GraphQL.Language.lex source with
    | .ok tokens => pure tokens
    | .error error =>
      throw s!"mixed document lex error at {error.position.line}:{error.position.column}: {error.message}"
  let tokenArray :=
    (tokens.toArray).filter (fun token =>
      match token.kind with
      | .eof => false
      | _ => true)
  let chunks := splitDefinitions tokenArray
  let chars := source.toList
  let charArray := chars.toArray
  let starts := lineStartOffsets charArray
  let charCount := chars.length
  let mut schemaParts : Array String := #[]
  let mut operationParts : Array String := #[]
  for index in [:chunks.size] do
    match chunks[index]? with
    | none => pure ()
    | some chunk =>
      match chunk[0]? with
      | none => pure ()
      | some first =>
        let start := positionOffset starts charCount first.position
        let finish :=
          match chunks[index + 1]? with
          | some nextChunk =>
            match nextChunk[0]? with
            | some nextFirst => positionOffset starts charCount nextFirst.position
            | none => charCount
          | none => charCount
        let finish' := if finish < start then start else finish
        let slice := String.ofList ((chars.drop start).take (finish' - start))
        if chunkIsTypeSystem chunk then
          schemaParts := schemaParts.push slice
        else
          operationParts := operationParts.push slice
  pure (String.intercalate "\n" schemaParts.toList,
    String.intercalate "\n" operationParts.toList)

end CodegenCorpus
