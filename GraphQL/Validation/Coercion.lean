import GraphQL.Language
import GraphQL.Schema.Type

/-!
# `GraphQL.Validation.Coercion`

Shared literal compatibility and input-value predicates used by the validation
layers. A supplied argument value is compatible with a declared input type
when a literal of that structure would satisfy the type's input coercion
rules, with a variable reference accepted because variable compatibility
belongs to variable validation.
-/

namespace GraphQL.Validation.Coercion

open GraphQL.Language
open GraphQL.Schema

/-! ## Shared input-value helpers -/

/-- Whether every name in a list is distinct. -/
def namesDistinct : List String → Bool
  | [] => true
  | name :: rest => !rest.contains name && namesDistinct rest

/-- Whether an input value is required: non-null and without a default. -/
def inputIsRequired (input : InputValueDefinition) : Bool :=
  match input.typeRef with
  | .nonNull _ => input.defaultValue.isNone
  | _ => false

/-- The number of constructors in a type reference. -/
def typeRefSize : TypeRef → Nat
  | .named _ => 1
  | .list element => 1 + typeRefSize element
  | .nonNull inner => 1 + typeRefSize inner

mutual

/-- The number of constructors in a value, including nested list elements and
object fields. -/
def valueNodeCount : Value → Nat
  | .list values => 1 + valueListCount values
  | .object fields => 1 + objectFieldCount fields
  | _ => 1

/-- The total node count of a list of values. -/
def valueListCount : List Value → Nat
  | [] => 0
  | value :: rest => valueNodeCount value + valueListCount rest

/-- The total node count of an object literal's field values. -/
def objectFieldCount : List (String × Value) → Nat
  | [] => 0
  | (_, value) :: rest => valueNodeCount value + objectFieldCount rest

end

/-- The largest type-reference size declared anywhere in the schema, over type-definition
fields and directives and their arguments. Every nested input-object field's type reference comes
from one of these declarations, so this bounds the type constructors an input-object descent can
introduce. -/
private def schemaTypeRefBound (schema : Schema) : Nat :=
  let fieldTypeRefs (fields : List FieldDefinition) : List TypeRef :=
    fields.flatMap fun field =>
      field.typeRef :: field.arguments.map fun argument => argument.typeRef
  let typeRefs (definition : TypeDefinition) : List TypeRef :=
    match definition with
    | .scalar _ => []
    | .object definition => fieldTypeRefs definition.fields
    | .interface definition => fieldTypeRefs definition.fields
    | .union _ => []
    | .enum _ => []
    | .inputObject definition =>
      definition.inputFields.map fun input => input.typeRef
  let directiveTypeRefs :=
    schema.directiveDefinitions.flatMap fun directive =>
      directive.arguments.map fun argument => argument.typeRef
  let allTypeRefs := schema.types.flatMap typeRefs ++ directiveTypeRefs
  allTypeRefs.foldl (fun bound typeRef => max bound (typeRefSize typeRef)) 0

/-- Literal compatibility with an explicit step budget. -/
private def valueCompatibleFuel (schema : Schema) : Nat → TypeRef → Value → Bool
  | 0, _, _ => false
  | fuel + 1, typeRef, value =>
    match value with
    | .variable _ => true
    | .null =>
      match typeRef with
      | .nonNull _ => false
      | _ => true
    | _ =>
      match typeRef with
      | .nonNull inner => valueCompatibleFuel schema fuel inner value
      | .list inner =>
        match value with
        | .list values =>
          values.all fun element => valueCompatibleFuel schema fuel inner element
        | _ => valueCompatibleFuel schema fuel inner value
      | .named name =>
        match name with
        | "Int" =>
          match value with
          | .int _ => true
          | _ => false
        | "Float" =>
          match value with
          | .int _ => true
          | .float _ => true
          | _ => false
        | "String" =>
          match value with
          | .string _ => true
          | _ => false
        | "Boolean" =>
          match value with
          | .boolean _ => true
          | _ => false
        | "ID" =>
          match value with
          | .int _ => true
          | .string _ => true
          | _ => false
        | _ =>
          match schema.findType name with
          | some (.scalar _) => true
          | some (.enum definition) =>
            match value with
            | .enum valueName =>
              definition.values.any fun entry => entry.name == valueName
            | _ => false
          | some (.inputObject definition) =>
            match value with
            | .object fields =>
              let names := fields.map fun field => field.1
              let distinct := namesDistinct names
              let known := fields.all fun field =>
                match definition.inputFields.find? (fun input => input.name == field.1) with
                | some input => valueCompatibleFuel schema fuel input.typeRef field.2
                | none => false
              let required := definition.inputFields.all fun input =>
                if inputIsRequired input then names.contains input.name else true
              distinct && known && required
            | _ => false
          | _ => true

/-- Whether `value` is a literal compatible with `typeRef`. A variable
reference is accepted here, because variable compatibility belongs to variable
validation. The work is bounded by the value's node count times the largest
type-reference size in the schema, which covers every type constructor a nested
input-object descent can encounter. -/
def valueCompatible (schema : Schema) (typeRef : TypeRef) (value : Value) : Bool :=
  let typeBound := max (typeRefSize typeRef) (schemaTypeRefBound schema)
  valueCompatibleFuel schema (valueNodeCount value * typeBound + 1) typeRef value

end GraphQL.Validation.Coercion
