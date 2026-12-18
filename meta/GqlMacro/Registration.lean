import Lean
import Lean.Data.Json
import Codegen.Model
import Codegen.Vocabulary

/-!
# `GqlMacro.Registration`

The `gqlSchema` command registers one generated schema constant with the vocabulary module and
scalar-mapping JSON the command quotation passes to the code generator. Registrations live in an
environment extension keyed by the resolved schema constant name.
-/

namespace GqlMacro

open Lean Elab Command
open Lean (Json)

/-- One schema constant's registration: the shared vocabulary module and the caller's custom-scalar
mappings. -/
structure SchemaRegistration where
  /-- The dotted Lean module and namespace name of the generated vocabulary module. -/
  vocabularyModule : String
  /-- The custom-scalar mappings registered for the schema. -/
  scalarMappings : List Codegen.ScalarMapping

private meta initialize schemaRegistrationExt :
    SimplePersistentEnvExtension (Name × SchemaRegistration) (NameMap SchemaRegistration) ←
  registerSimplePersistentEnvExtension {
    name := `GqlMacro.schemaRegistrations
    addEntryFn := fun registrations (name, registration) =>
      registrations.insert name registration
    addImportedFn := fun arrays =>
      arrays.foldl (fun registrations entries =>
        entries.foldl (fun registrations (name, registration) =>
          registrations.insert name registration) registrations) {} }

/-- The registration recorded for the resolved schema constant `name`, if any. -/
def getSchemaRegistration [Monad m] [MonadEnv m] (name : Name) :
    m (Option SchemaRegistration) := do
  let env ← getEnv
  pure ((schemaRegistrationExt.getState env).find? name)

/-- Record a schema constant's registration in the current environment. -/
def addSchemaRegistration [Monad m] [MonadEnv m] (name : Name)
    (registration : SchemaRegistration) : m Unit :=
  modifyEnv fun env => schemaRegistrationExt.addEntry env (name, registration)

/-! ## Scalar-mapping JSON parsing -/

/-- Parse one scalar-mapping JSON entry: an object with the required string members `name`,
`leanType`, `decoder`, and `encoder` and the optional string member `import`, which must be a
dotted Lean module name. -/
private def parseMappingEntry (index : Nat) (entry : Json) :
    Except String Codegen.ScalarMapping := do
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
      match Codegen.validateModuleName "import" value with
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
    Except String (List Codegen.ScalarMapping) :=
  match entries with
  | [] => .ok []
  | entry :: rest => do
    let mapping ← parseMappingEntry index entry
    let mappings ← parseMappingEntries (index + 1) rest
    .ok (mapping :: mappings)

/-- Parse the scalar-mapping JSON spec. -/
private def parseScalarMappings (source : String) :
    Except String (List Codegen.ScalarMapping) := do
  let json ← match Json.parse source with
    | .ok json => pure json
    | .error message => .error s!"scalar mapping spec parse error: {message}"
  match json with
  | .arr entries => parseMappingEntries 0 entries.toList
  | _ => .error "scalar mapping spec must be a JSON array of mapping objects"

private def stringLiteralContent (what : String) (litStx : Syntax) :
    Except String String :=
  match Syntax.isStrLit? litStx with
  | some value => .ok value
  | none => .error s!"gqlSchema expects a string literal for {what}"

/-! ## Registration command -/

syntax (name := gqlSchemaCommand) "gqlSchema" ident str str : command

@[command_elab gqlSchemaCommand]
def elabGqlSchemaCommand : CommandElab := fun stx => do
  match stx with
  | `(gqlSchema $schemaId:ident $vocabularyStx:str $mappingStx:str) => do
      let vocabularyModule ← match stringLiteralContent "the vocabulary module" vocabularyStx.raw with
        | .ok value => pure value
        | .error message => throwErrorAt vocabularyStx.raw m!"{message}"
      match Codegen.validateVocabularyModule vocabularyModule with
      | .ok () => pure ()
      | .error message => throwErrorAt vocabularyStx.raw m!"{message}"
      let mappingSource ← match stringLiteralContent "the scalar-mapping JSON" mappingStx.raw with
        | .ok value => pure value
        | .error message => throwErrorAt mappingStx.raw m!"{message}"
      let scalarMappings ← match parseScalarMappings mappingSource with
        | .ok mappings => pure mappings
        | .error message => throwErrorAt mappingStx.raw m!"{message}"
      let schemaName ← resolveGlobalConstNoOverload schemaId.raw
      if (← getSchemaRegistration schemaName).isSome then
        throwErrorAt schemaId.raw
          m!"gqlSchema: schema constant `{schemaName}` already has a registration"
      addSchemaRegistration schemaName
        { vocabularyModule := vocabularyModule, scalarMappings := scalarMappings }
  | _ => throwUnsupportedSyntax

end GqlMacro
