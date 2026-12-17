import Codegen
import Lean.Data.Json
import GraphQL.Language
import GraphQL.Schema.SDL
import GraphQL.Validation

/-!
# The codegen executable

The command reads a pinned SDL document and an executable document, selects one query, mutation,
or subscription operation — by name from a document that declares named operations, or the sole
anonymous operation under the requested name — checks the whole document with
`GraphQL.Validation.validate`, and writes the
generated Lean module for that operation to the output path. Directive definitions, placements,
repeatability, and argument legality are checked by validation; the model processes
`@include`/`@skip` conditions on selections, preserves declared or custom directives, and refuses
`@defer`/`@stream` and unsupported directive placements with one diagnostic. An optional fifth
argument names a JSON scalar-mapping spec: an array of objects with exactly the members `name`,
`leanType`, `decoder`, and `encoder`. A failure prints one diagnostic and exits nonzero; nothing
is written on failure.
-/

namespace Codegen

open Lean (Json)
open GraphQL.Language
open GraphQL.Schema

private def usage : String :=
  "usage: codegen <schema.graphql> <operation.graphql> <operation-name> <output.lean> [scalar-mapping.json]"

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

/-- Parse one scalar-mapping JSON entry, requiring an object with exactly the members `name`,
`leanType`, `decoder`, and `encoder`, all strings. -/
private def parseMappingEntry (index : Nat) (entry : Json) : Except String ScalarMapping := do
  let members ← match Json.getObj? entry with
    | .ok members => pure members.toList
    | .error _ => .error s!"scalar mapping entry {index} must be a JSON object"
  let expected : List String := ["name", "leanType", "decoder", "encoder"]
  let names := members.map Prod.fst
  let unknown := names.filter fun name => !expected.contains name
  if !unknown.isEmpty then
    .error s!"scalar mapping entry {index} has unknown member(s): {String.intercalate ", " unknown}"
  for name in expected do
    if !names.contains name then
      .error s!"scalar mapping entry {index} is missing the member {name}"
  let member (name : String) : Except String String :=
    match members.find? (fun member => member.1 == name) with
    | some (_, .str value) => .ok value
    | some (_, _) => .error s!"scalar mapping entry {index} member {name} must be a string"
    | none => .error s!"scalar mapping entry {index} is missing the member {name}"
  .ok { name := ← member "name"
        leanType := ← member "leanType"
        decoder := ← member "decoder"
        encoder := ← member "encoder" }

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

/-- The generated module for one operation, or one diagnostic. -/
private def generate (schemaSource operationSource operationName : String)
    (scalarMappings : List ScalarMapping) : Except String String := do
  let schema ← parseSchema schemaSource
  let located ← parseOperation operationSource
  match GraphQL.Validation.validate schema located with
  | .ok () => pure ()
  | .error error =>
    .error s!"operation validation failed in the {validationLayerName error.layer} rules: {repr error}"
  let operation ← buildOperation schema located.document operationName scalarMappings
  .ok (render operation)

/-- Read a source file, reporting the path with any failure. -/
private def readSource (path : String) : IO String :=
  try
    IO.FS.readFile path
  catch error =>
    throw (IO.userError s!"cannot read {path}: {error}")

/-- Generate and write the module for one CLI invocation, printing one diagnostic and exiting
nonzero on failure without writing the output path. -/
private def runGeneration (schemaPath operationPath operationName outputPath : String)
    (scalarMappings : List ScalarMapping) : IO UInt32 := do
  let schemaSource ← readSource schemaPath
  let operationSource ← readSource operationPath
  match generate schemaSource operationSource operationName scalarMappings with
  | .ok source =>
    IO.FS.writeFile outputPath source
    return 0
  | .error message =>
    IO.eprintln s!"error: {message}"
    return 1

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [schemaPath, operationPath, operationName, outputPath] =>
      runGeneration schemaPath operationPath operationName outputPath []
    | [schemaPath, operationPath, operationName, outputPath, mappingPath] => do
      let mappingSource ← readSource mappingPath
      match parseScalarMappings mappingSource with
      | .ok scalarMappings =>
        runGeneration schemaPath operationPath operationName outputPath scalarMappings
      | .error message =>
        IO.eprintln s!"error: {message}"
        return 1
    | _ =>
      IO.eprintln usage
      return 1
  catch error =>
    IO.eprintln s!"error: {error}"
    return 1

end Codegen

def main (args : List String) : IO UInt32 := Codegen.main args
