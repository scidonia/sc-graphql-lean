import Codegen
import GraphQL.Language
import GraphQL.Schema.SDL
import GraphQL.Validation

/-!
# The codegen executable

The command reads a pinned SDL document and an executable document, selects one named query,
checks the whole document with `GraphQL.Validation.validate`, and writes the generated Lean
module for that operation to the output path. A failure prints one diagnostic and exits
nonzero; nothing is written on failure.
-/

namespace Codegen

open GraphQL.Language
open GraphQL.Schema

private def usage : String :=
  "usage: codegen <schema.graphql> <operation.graphql> <operation-name> <output.lean>"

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

/-- The generated module for one operation, or one diagnostic. -/
private def generate (schemaSource operationSource operationName : String) :
    Except String String := do
  let schema ← parseSchema schemaSource
  let located ← parseOperation operationSource
  match GraphQL.Validation.validate schema located with
  | .ok () => pure ()
  | .error error =>
    .error s!"operation validation failed in the {validationLayerName error.layer} rules: {repr error}"
  let operation ← buildOperation schema located.document operationName
  .ok (render operation)

/-- Read a source file, reporting the path with any failure. -/
private def readSource (path : String) : IO String :=
  try
    IO.FS.readFile path
  catch error =>
    throw (IO.userError s!"cannot read {path}: {error}")

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [schemaPath, operationPath, operationName, outputPath] => do
      let schemaSource ← readSource schemaPath
      let operationSource ← readSource operationPath
      match generate schemaSource operationSource operationName with
      | .ok source =>
        IO.FS.writeFile outputPath source
        return 0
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
