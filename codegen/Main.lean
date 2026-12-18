import Codegen
import Lean.Data.Json
import GraphQL.Language
import GraphQL.Schema.SDL
import GraphQL.Validation

/-!
# The codegen executable

The executable has two subcommands. `operation` reads a pinned SDL document and an executable
document, selects one query, mutation, or subscription operation — by name from a document that
declares named operations, or the sole anonymous operation under the requested name — checks
the whole document with `GraphQL.Validation.validate`, and writes the generated Lean operation
module, which imports and opens the named shared vocabulary module. `vocabulary` reads a pinned
SDL document and writes the shared schema vocabulary module: schema-wide, or limited to the
types reachable from the zero or more `--operation <operation.graphql>:<operation-name>` inputs,
with an optional `--mapping <scalar-mapping.json>` spec. Directive definitions, placements,
repeatability, and argument legality are checked by validation; the model processes
`@include`/`@skip` conditions on selections, preserves declared or custom directives, and
refuses `@defer`/`@stream` and unsupported directive placements with one diagnostic. A scalar
mapping spec is a JSON array of objects with the members `name`, `leanType`, `decoder`, and
`encoder`, plus an optional `import` naming a dotted Lean module the vocabulary module imports.
A failure prints one diagnostic and exits nonzero; nothing is written on failure.
-/

namespace Codegen

open Lean (Json)
open GraphQL.Language
open GraphQL.Schema

private def usage : String :=
  "usage:\n" ++
  "  codegen vocabulary <schema.graphql> <output.lean> <vocabulary-module> [--mapping <scalar-mapping.json>] [--operation <operation.graphql>:<operation-name>]...\n" ++
  "  codegen operation <schema.graphql> <operation.graphql> <operation-name> <output.lean> <vocabulary-module> [scalar-mapping.json]"

private def parseSchema (source : String) : Except String Schema :=
  match GraphQL.Schema.SDL.parse source with
  | .ok schema => .ok schema
  | .error error =>
    .error s!"schema parse error at {error.position.line}:{error.position.column}: {error.message}"

private def parseOperation (source : String) : Except String LocatedDocument :=
  match parseLocated source with
  | .ok located => .ok located
  | .error error =>
    .error s!"operation parse error at {error.position.line}:{error.position.column}: {error.message}"

/-- The name of a validation layer in a diagnostic. -/
private def validationLayerName : GraphQL.Validation.ValidationLayer → String
  | .fields => "field"
  | .variables => "variable"
  | .fragments => "fragment"

/-- Parse one scalar-mapping JSON entry: an object with the required string members `name`,
`leanType`, `decoder`, and `encoder` and the optional string member `import`, which must be a
dotted Lean module name. -/
private def parseMappingEntry (index : Nat) (entry : Json) : Except String ScalarMapping := do
  let members ← match Json.getObj? entry with
    | .ok members => pure members.toList
    | .error _ => .error s!"scalar mapping entry {index} must be a JSON object"
  let required : List String := ["name", "leanType", "decoder", "encoder"]
  let expected : List String := required ++ ["import"]
  let names := members.map Prod.fst
  let unknown := names.filter fun name => !expected.contains name
  if !unknown.isEmpty then
    .error s!"scalar mapping entry {index} has unknown member(s): {String.intercalate ", " unknown}"
  for name in required do
    if !names.contains name then
      .error s!"scalar mapping entry {index} is missing the member {name}"
  let member (name : String) : Except String String :=
    match members.find? (fun member => member.1 == name) with
    | some (_, .str value) => .ok value
    | some (_, _) => .error s!"scalar mapping entry {index} member {name} must be a string"
    | none => .error s!"scalar mapping entry {index} is missing the member {name}"
  let importModule : Option String ←
    match members.find? (fun member => member.1 == "import") with
    | none => pure none
    | some (_, .str value) =>
      match validateModuleName "import" value with
      | .ok () => pure (some value)
      | .error message => .error s!"scalar mapping entry {index}: {message}"
    | some (_, _) => .error s!"scalar mapping entry {index} member import must be a string"
  .ok { name := ← member "name"
        leanType := ← member "leanType"
        decoder := ← member "decoder"
        encoder := ← member "encoder"
        importModule := importModule }

/-- Parse a scalar-mapping spec: a JSON array of mapping objects. -/
private def parseMappingEntries (index : Nat) (entries : List Json) :
    Except String (List ScalarMapping) :=
  match entries with
  | [] => .ok []
  | entry :: rest => do
    let mapping ← parseMappingEntry index entry
    let mappings ← parseMappingEntries (index + 1) rest
    .ok (mapping :: mappings)

/-- Parse the scalar-mapping JSON spec. -/
private def parseScalarMappings (source : String) : Except String (List ScalarMapping) := do
  let json ← match Json.parse source with
    | .ok json => pure json
    | .error message => .error s!"scalar mapping spec parse error: {message}"
  match json with
  | .arr entries => parseMappingEntries 0 entries.toList
  | _ => .error "scalar mapping spec must be a JSON array of mapping objects"

/-- Collapse a diagnostic to one nonempty line. -/
private def oneLine (text : String) : String :=
  let lines := (text.splitOn "\n").map fun line => line.trimAscii.toString
  String.intercalate " " (lines.filter fun line => !line.isEmpty)

/-- Read a source file, reporting the path with any failure on one line. -/
private def readSource (path : String) : IO String :=
  try
    IO.FS.readFile path
  catch error =>
    throw (IO.userError s!"cannot read {path}: {oneLine (toString error)}")

/-- Read and parse the optional scalar-mapping spec. -/
private def readScalarMappings (mappingPath : Option String) :
    IO (Except String (List ScalarMapping)) := do
  match mappingPath with
  | none => pure (.ok [])
  | some path => do
    let source ← readSource path
    pure (parseScalarMappings source)

/-- One operation input read for vocabulary generation: its requested name and source text. -/
private structure OperationSource where
  name : String
  source : String

/-- The options of the `vocabulary` subcommand. -/
private structure VocabularyOptions where
  schemaPath : String
  outputPath : String
  vocabularyModule : String
  mappingPath : Option String := none
  operations : List (String × String) := []

/-- The options of the `operation` subcommand. -/
private structure OperationOptions where
  schemaPath : String
  operationPath : String
  operationName : String
  outputPath : String
  vocabularyModule : String
  mappingPath : Option String := none

/-- Parse one `--operation <operation.graphql>:<operation-name>` value. -/
private def parseOperationSpec (spec : String) : Except String (String × String) :=
  match spec.splitOn ":" with
  | [path, operationName] =>
    if path.isEmpty || operationName.isEmpty then
      .error s!"invalid --operation value {spec}"
    else .ok (path, operationName)
  | _ => .error s!"invalid --operation value {spec}"

/-- Parse the flags following the three positional arguments of `vocabulary`. -/
private partial def parseVocabularyFlags (mappingPath : Option String)
    (operations : List (String × String)) :
    List String → Except String (Option String × List (String × String))
  | [] => .ok (mappingPath, operations.reverse)
  | "--mapping" :: path :: rest =>
    if path.startsWith "--" then
      .error "missing value after --mapping"
    else
      match mappingPath with
      | some _ => .error "--mapping may appear at most once"
      | none => parseVocabularyFlags (some path) operations rest
  | "--operation" :: spec :: rest => do
    let entry ← parseOperationSpec spec
    parseVocabularyFlags mappingPath (entry :: operations) rest
  | _ => .error "invalid vocabulary arguments"

/-- Parse the arguments of the `vocabulary` subcommand. -/
private def parseVocabularyOptions : List String → Except String VocabularyOptions
  | schemaPath :: outputPath :: vocabularyModule :: flags => do
    let (mappingPath, operations) ← parseVocabularyFlags none [] flags
    .ok { schemaPath, outputPath, vocabularyModule, mappingPath, operations }
  | _ => .error "invalid vocabulary arguments"

/-- Parse the arguments of the `operation` subcommand. -/
private def parseOperationOptions : List String → Except String OperationOptions
  | [schemaPath, operationPath, operationName, outputPath, vocabularyModule] =>
    .ok { schemaPath, operationPath, operationName, outputPath, vocabularyModule }
  | [schemaPath, operationPath, operationName, outputPath, vocabularyModule, mappingPath] =>
    .ok { schemaPath, operationPath, operationName, outputPath, vocabularyModule
          mappingPath := some mappingPath }
  | _ => .error "invalid operation arguments"

/-- Generate one operation module against a shared vocabulary module, or one diagnostic. -/
private def generateOperation (schemaSource operationSource operationName vocabularyModule :
    String) (scalarMappings : List ScalarMapping) : Except String String := do
  let schema ← parseSchema schemaSource
  let located ← parseOperation operationSource
  match GraphQL.Validation.validate schema located with
  | .ok () => pure ()
  | .error error =>
    .error s!"operation validation failed in the {validationLayerName error.layer} rules: {repr error}"
  let operation ← buildOperation schema located.document operationName scalarMappings
  .ok (render operation vocabularyModule)

/-- Generate the shared vocabulary module from a schema, the selected operation documents, and
the caller's scalar mappings, or one diagnostic. -/
private def generateVocabulary (schemaSource : String) (operationSources : List OperationSource)
    (vocabularyModule : String) (scalarMappings : List ScalarMapping) :
    Except String String := do
  let schema ← parseSchema schemaSource
  let operations ← operationSources.foldlM (fun accumulated source => do
    let located ← parseOperation source.source
    match GraphQL.Validation.validate schema located with
    | .ok () => pure ()
    | .error error =>
      .error s!"operation validation failed in the {validationLayerName error.layer} rules: {repr error}"
    let operation ← buildOperation schema located.document source.name scalarMappings
    pure (accumulated ++ [operation])) ([] : List TypedOperation)
  renderVocabulary vocabularyModule schema operations scalarMappings

/-- Run the `vocabulary` subcommand. -/
private def runVocabulary (args : List String) : IO UInt32 := do
  match parseVocabularyOptions args with
  | .error _ =>
    IO.eprintln usage
    return 1
  | .ok options =>
    match validateVocabularyModule options.vocabularyModule with
    | .error message =>
      IO.eprintln s!"error: {oneLine message}"
      return 1
    | .ok () =>
      let schemaSource ← readSource options.schemaPath
      let mappingResult ← readScalarMappings options.mappingPath
      match mappingResult with
      | .error message =>
        IO.eprintln s!"error: {oneLine message}"
        return 1
      | .ok scalarMappings =>
        let mut operationSources : List OperationSource := []
        for (operationPath, operationName) in options.operations do
          let operationSource ← readSource operationPath
          operationSources := operationSources ++
            [{ name := operationName, source := operationSource }]
        match generateVocabulary schemaSource operationSources options.vocabularyModule
            scalarMappings with
        | .error message =>
          IO.eprintln s!"error: {oneLine message}"
          return 1
        | .ok source =>
          IO.FS.writeFile options.outputPath source
          return 0

/-- Run the `operation` subcommand. -/
private def runOperation (args : List String) : IO UInt32 := do
  match parseOperationOptions args with
  | .error _ =>
    IO.eprintln usage
    return 1
  | .ok options =>
    match validateVocabularyModule options.vocabularyModule with
    | .error message =>
      IO.eprintln s!"error: {oneLine message}"
      return 1
    | .ok () =>
      let schemaSource ← readSource options.schemaPath
      let operationSource ← readSource options.operationPath
      let mappingResult ← readScalarMappings options.mappingPath
      match mappingResult with
      | .error message =>
        IO.eprintln s!"error: {oneLine message}"
        return 1
      | .ok scalarMappings =>
        match generateOperation schemaSource operationSource options.operationName
            options.vocabularyModule scalarMappings with
        | .error message =>
          IO.eprintln s!"error: {oneLine message}"
          return 1
        | .ok source =>
          IO.FS.writeFile options.outputPath source
          return 0

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "vocabulary" :: rest => runVocabulary rest
    | "operation" :: rest => runOperation rest
    | _ =>
      IO.eprintln usage
      return 1
  catch error =>
    IO.eprintln s!"error: {oneLine (toString error)}"
    return 1

end Codegen

def main (args : List String) : IO UInt32 := Codegen.main args
