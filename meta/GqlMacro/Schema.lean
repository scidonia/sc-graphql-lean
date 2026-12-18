import Lean
import GraphQL.Schema.Type
import SchemaModule.Facts
import GqlMacro.Timing

/-!
# `GqlMacro.Schema`

Elaboration-time access to a generated schema module's validation-facts payload. A schema
constant `<Namespace>.schema` resolves to the sibling `<Namespace>.encoded` string constant; the
payload is decoded with `SchemaModule.Facts.decodeFacts` and cached per resolved schema constant
name in a process-global reference.
-/

namespace GqlMacro

open Lean

private meta initialize schemaCacheRef : IO.Ref (List (Name × GraphQL.Schema.Schema)) ← IO.mkRef []

/-- The result of resolving and loading a schema constant. -/
structure LoadedSchema where
  /-- The decoded validation schema. -/
  schema : GraphQL.Schema.Schema
  /-- The resolved schema constant name. -/
  constantName : Name
  /-- Whether this load was served from the per-constant decode cache. -/
  cacheHit : Bool
  /-- Milliseconds spent in schema access, including cache lookup and payload decode on a miss. -/
  accessMs : Nat

private def nowMs {m : Type → Type} [Monad m] [MonadLiftT IO m] : m Nat :=
  monadLift (IO.monoMsNow : IO Nat)

private def encodedNameFor? (schemaName : Name) : Option Name :=
  match schemaName with
  | .str pre component =>
      if component == "schema" then some (.str pre "encoded") else none
  | _ => none

private def getSchemaCache : IO (List (Name × GraphQL.Schema.Schema)) :=
  schemaCacheRef.get

private def putSchemaCache (name : Name) (schema : GraphQL.Schema.Schema) : IO Unit :=
  schemaCacheRef.modify fun entries => (name, schema) :: entries

private def isSchemaType : Expr → Bool
  | .const ``GraphQL.Schema.Schema _ => true
  | _ => false

/-- Resolve the schema identifier `schemaId` to `<Namespace>.schema`, load its sibling
`<Namespace>.encoded` payload string, decode it, and cache the decoded schema per resolved schema
constant. Schema errors are reported at `schemaId`. -/
def loadSchema {m : Type → Type} [Monad m] [MonadResolveName m] [MonadEnv m]
    [MonadError m] [MonadRef m] [MonadOptions m] [MonadLog m] [AddMessageContext m]
    [MonadFileMap m] [MonadLiftT IO m] (schemaId : Syntax) : m LoadedSchema := do
  let start ← nowMs
  let schemaName ← resolveGlobalConstNoOverload schemaId
  let encodedName ← match encodedNameFor? schemaName with
    | some encodedName => pure encodedName
    | none =>
        throwErrorAt schemaId
          m!"gql%: schema constant `{schemaName}` must name a generated schema constant `<Namespace>.schema`"
  let cache : List (Name × GraphQL.Schema.Schema) ← monadLift getSchemaCache
  match cache.find? (fun entry => entry.1 == schemaName) with
  | some (_, schema) =>
      let finish ← nowMs
      pure {
        schema := schema
        constantName := schemaName
        cacheHit := true
        accessMs := finish - start }
  | none => do
      let env ← getEnv
      match env.find? schemaName with
      | none =>
          throwErrorAt schemaId m!"gql%: schema constant `{schemaName}` is not declared"
      | some info =>
          match info with
          | .defnInfo defn =>
              unless isSchemaType defn.type do
                throwErrorAt schemaId
                  m!"gql%: schema constant `{schemaName}` has type {repr defn.type}, expected `GraphQL.Schema.Schema`"
          | _ =>
              throwErrorAt schemaId m!"gql%: schema constant `{schemaName}` is not a definition"
      let payload ← match env.find? encodedName with
        | none =>
            throwErrorAt schemaId
              m!"gql%: schema constant `{schemaName}` has no sibling payload constant `{encodedName}`"
        | some encodedInfo =>
            match encodedInfo with
            | .defnInfo encodedDefn =>
                match encodedDefn.value with
                | .lit (.strVal payload) => pure payload
                | _ =>
                    throwErrorAt schemaId
                      m!"gql%: payload constant `{encodedName}` is not a string literal"
            | _ =>
                throwErrorAt schemaId
                  m!"gql%: payload constant `{encodedName}` is not a definition"
      let schema ← match SchemaModule.Facts.decodeFacts payload with
        | .ok schema => pure schema
        | .error message =>
            throwErrorAt schemaId
              m!"gql%: schema constant `{schemaName}` payload failed to decode: {message}"
      monadLift (putSchemaCache schemaName schema)
      let finish ← nowMs
      pure {
        schema := schema
        constantName := schemaName
        cacheHit := false
        accessMs := finish - start }

end GqlMacro
