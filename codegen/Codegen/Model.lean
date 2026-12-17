import GraphQL.Language
import GraphQL.Schema.Type

/-!
# `Codegen.Model`

The code-generation model: one selected query or mutation operation is normalized into an
ordered tree of output shapes, a list of typed variables, and the operation data the document
text is reconstructed from, and only then rendered as Lean source.

The model keeps the facts the generated code needs:

* an output field records its GraphQL response key, its GraphQL field name, its output shape,
  its presence condition, and its arguments, so the renderer can emit the field's selection
  with its alias, arguments, and directives as well as decode its response value;
* an output shape records the built-in scalar kind, a mapped custom scalar, an enum with its
  declared value list, the id of a nested object shape, the id of an abstract shape, a list
  element, or nullability, so the renderer can emit `Option`/`Array` types and decoders without
  looking at the schema again;
* a variable records its name, its declared type as a tree over list and nullable wrappers with
  a leaf that is a built-in scalar, a mapped custom scalar, an enum carrying its declared value
  list, or an input object named by its type, its default value, and whether it is required (a
  non-null type with no default), so a required variable, an omittable non-null variable, and
  an omittable nullable variable stay three different states and a variable definition keeps
  its declared type and default;
* an input object records its type name and its fields in declared order, each field carrying
  its input type, whether it is required (a non-null type with no default), and whether the
  schema declares a default value, so the encoder writes a required field always, omits an
  omitted non-required field so the server applies its declared default, and keeps a present
  null distinct from an absent member.

The supported boundary is one named query or mutation, object selections, selections on
abstract interface and union types, the built-in scalars `String`, `ID`, `Boolean`, `Int`, and
`Float`, custom scalars the caller maps to a Lean type, decoder, and encoder, enums in output
and variables carrying their declared values, nested nullable and list output, response aliases,
inline fragments on compatible types, named fragments on compatible types anywhere in a
selection, list and nested variable types over those scalar leaves, input objects as variables
and nested inside input objects, and one variable-controlled `@include` or `@skip` on a field.
A selection on an abstract interface or union type is modelled as a common-field shape plus a
concrete-specific shape for each selected concrete type, discriminated by an injected
`__typename`. A query resolves its root through the schema's query root and a mutation through
its mutation root. Everything outside that boundary is refused with a diagnostic rather than
modelled approximately: multiple or anonymous operations, subscriptions, recursive input
objects, unmapped custom scalars, directives on fragments or fragment spreads, directives other
than a field-level variable-controlled `@include`/`@skip`, and a field selected both
unconditionally and under a variable condition with different child selections.

Every generated field and variable projection carries a `gql_` category prefix in front of its
unchanged GraphQL spelling, so the generated name is injective and cannot coincide with a Lean
keyword or a declaration the renderer generates; the rendered declarations are scoped to a
namespace named after the operation.

Object and abstract shape ids are assigned in one shared preorder from the operation's root
selection set. An abstract shape names a common object shape carrying the injected
`__typename` and common fields plus one concrete-specific object shape per selected concrete
type. The object list is kept in dependency order (a nested object's definition precedes the
definition that names it) and the renderer emits abstract declarations after the object shapes
they reference and before the shape that names them, so Lean accepts the order without
`mutual`. Input object definitions are kept in dependency order the same way (a nested input
object's definition precedes the definition that names it) and deduplicated by type name,
holding only the input objects the variables reference.

Traversal and merge are functions of the source order of the operation and its reachable
fragments; no hash map, clock, or absolute path takes part, so the same inputs always produce
the same model.
-/

namespace Codegen

open GraphQL.Language
open GraphQL.Schema

/-! ## Scalars and names -/

/-- A built-in GraphQL scalar that the model maps to a Lean type. -/
inductive ScalarKind where
  /-- The `String` scalar. -/
  | string
  /-- The `ID` scalar, carried as `String`. -/
  | id
  /-- The `Boolean` scalar. -/
  | boolean
  /-- The `Int` scalar. -/
  | int
  /-- The `Float` scalar. -/
  | float
deriving Repr, BEq, DecidableEq

/-- The built-in scalar a GraphQL type name denotes, if it denotes one. -/
def ScalarKind.ofTypeName? (name : String) : Option ScalarKind :=
  if name == "String" then some .string
  else if name == "ID" then some .id
  else if name == "Boolean" then some .boolean
  else if name == "Int" then some .int
  else if name == "Float" then some .float
  else none

/-- The Lean type of a built-in scalar in a generated structure field. -/
def ScalarKind.leanType : ScalarKind → String
  | .string => "String"
  | .id => "String"
  | .boolean => "Bool"
  | .int => "Int"
  | .float => "Float"

/-- A caller-supplied mapping for one custom GraphQL scalar type: its GraphQL type name, the
Lean type the generated module carries the value in, a decoder expression of type
`Json → Except DecodeError <leanType>`, and an encoder expression of type
`<leanType> → Except String Json`. -/
structure ScalarMapping where
  /-- The custom GraphQL scalar type name. -/
  name : String
  /-- The Lean type expression the generated module uses for this scalar. -/
  leanType : String
  /-- A Lean expression of type `Json → Except DecodeError <leanType>`. -/
  decoder : String
  /-- A Lean expression of type `<leanType> → Except String Json`. -/
  encoder : String
deriving Repr, BEq

/-- An enum type with its GraphQL name and its declared value names in declared order. -/
structure EnumType where
  /-- The GraphQL enum type name. -/
  name : String
  /-- The declared value names, in declared order. -/
  values : List String
deriving Repr, BEq

/-- The generated inductive name of an enum type. -/
def EnumType.leanType (enum : EnumType) : String :=
  "GqlEnum_" ++ enum.name

/-- The scalar leaf of an input type: a built-in scalar kind, a mapped custom scalar carrying
its mapping, or an enum carrying its declared values. -/
inductive VariableScalar where
  /-- A built-in scalar. -/
  | builtin (kind : ScalarKind)
  /-- A mapped custom scalar. -/
  | custom (mapping : ScalarMapping)
  /-- An enum type. -/
  | enum (definition : EnumType)
deriving Repr, BEq

/-- The Lean type of a variable's scalar. -/
def VariableScalar.leanType : VariableScalar → String
  | .builtin kind => kind.leanType
  | .custom mapping => mapping.leanType
  | .enum definition => definition.leanType

/-- The GraphQL type name of a variable's scalar. -/
def VariableScalar.graphqlName : VariableScalar → String
  | .builtin .string => "String"
  | .builtin .id => "ID"
  | .builtin .boolean => "Boolean"
  | .builtin .int => "Int"
  | .builtin .float => "Float"
  | .custom mapping => mapping.name
  | .enum definition => definition.name

/-- The declared type of an operation variable or input-object field: a scalar leaf or an input
object leaf wrapped by list and nullable wrappers, where a nullable position is marked by a
`.nullable` wrapper and a non-null position carries none. -/
inductive InputType where
  /-- A built-in scalar, a mapped custom scalar, or an enum leaf. -/
  | scalar (scalar : VariableScalar)
  /-- An input object leaf, naming the input object the operation's input-object list carries. -/
  | inputObject (typeName : String)
  /-- A list whose elements have their own input type. -/
  | list (element : InputType)
  /-- A nullable value. -/
  | nullable (inner : InputType)
deriving Repr, BEq

/-- One input-object field: its GraphQL name, its declared input type, whether it must be
supplied (a non-null type with no default), and whether the schema declares a default value. -/
structure InputObjectField where
  /-- The field name, without a leading `$`. -/
  name : String
  /-- The field's declared input type, with nullable wrappers and an `.inputObject` leaf. -/
  inputType : InputType
  /-- Whether a value must be supplied: a non-null type with no default. -/
  required : Bool
  /-- Whether the schema declares a default value for the field. -/
  hasDefault : Bool
deriving Repr, BEq

/-- One input object type: its GraphQL name and its fields in declared order. -/
structure InputObject where
  /-- The GraphQL input object type name, rendered as the suffix of `GqlInput_<name>`. -/
  typeName : String
  /-- The input object's fields in declared order. -/
  fields : Array InputObjectField
deriving Repr, BEq

/-- The operation kind a generated module serves. -/
inductive OperationKind where
  /-- A read-only query operation. -/
  | query
  /-- A write mutation operation. -/
  | mutation
deriving Repr, BEq, DecidableEq

/-- The runtime presence condition of one field occurrence. -/
inductive PresenceCondition where
  /-- The occurrence is unconditional. -/
  | always
  /-- The occurrence is guarded by `@include` or `@skip` on one Boolean variable. -/
  | conditional (directive : String) (conditionVariable : String)
deriving Repr, BEq

/-- Whether a presence condition is conditional. -/
def PresenceCondition.isConditional : PresenceCondition → Bool
  | .always => false
  | .conditional _ _ => true

/-! ## Model -/

/-- An output shape: a scalar leaf, an enum leaf, a nested object shape, an abstract shape, a
list, or a nullable wrapper. -/
inductive OutputShape where
  /-- A built-in scalar leaf. -/
  | scalar (kind : ScalarKind)
  /-- A mapped custom scalar leaf. -/
  | customScalar (mapping : ScalarMapping)
  /-- An enum leaf. -/
  | enum (definition : EnumType)
  /-- A nested object shape, named by its preorder id. -/
  | object (id : Nat)
  /-- An abstract interface or union selection, named by its preorder id. -/
  | abstract (id : Nat)
  /-- A list whose element has its own shape. -/
  | array (element : OutputShape)
  /-- A nullable value. -/
  | nullable (inner : OutputShape)
deriving Repr, BEq

/-- One output field of an object shape. -/
structure OutputField where
  /-- The GraphQL response key: the alias when one was written, otherwise the field name. -/
  key : String
  /-- The GraphQL field name, without an alias. -/
  fieldName : String
  /-- The field's output shape. -/
  shape : OutputShape
  /-- The field's presence condition in the operation document. -/
  condition : PresenceCondition
  /-- The field's GraphQL arguments, in the order they appear in the request document. -/
  arguments : List Argument := []
deriving Repr, BEq

/-- One object shape: its preorder id and its fields in first-seen response-key order. -/
structure OutputObject where
  /-- The preorder id, rendered as the suffix of `GqlObject_<id>`. -/
  id : Nat
  /-- The object's fields. -/
  fields : Array OutputField
deriving Repr, BEq

/-- One selected concrete variant of an abstract shape: its concrete GraphQL type name and the
object shape carrying the fields selected only for that concrete type. -/
structure OutputVariant where
  /-- The concrete GraphQL object type name that this variant's `__typename` names. -/
  typeName : String
  /-- The preorder id of the object shape holding the concrete-specific fields. -/
  specificId : Nat
deriving Repr, BEq

/-- One abstract interface or union selection shape: the preorder id of the common object
shape (holding the discriminator `__typename` and the common fields) and the selected concrete
variants in first-seen order. -/
structure OutputAbstract where
  /-- The preorder id, rendered as the suffix of `GqlAbstract_<id>`. -/
  id : Nat
  /-- The preorder id of the object shape holding the typename and common fields. -/
  commonId : Nat
  /-- The selected concrete variants, in first-seen type order. -/
  variants : Array OutputVariant
deriving Repr, BEq

/-- One operation variable. -/
structure InputVariable where
  /-- The variable name, without the leading `$`. -/
  name : String
  /-- The variable's declared type: a scalar or input-object leaf wrapped by list and nullable
  wrappers. -/
  inputType : InputType
  /-- Whether a value must be supplied: a non-null type with no default. -/
  required : Bool
  /-- The variable's default value, when the operation declares one. -/
  defaultValue : Option Value := none
deriving Repr, BEq

/-- A supported operation: its name, its root object id, its object shapes in dependency order,
its input object definitions in dependency order, and its variables in declaration order. -/
structure TypedOperation where
  /-- The operation name. -/
  name : String
  /-- Whether the operation is a query or a mutation. -/
  operationType : OperationKind := .query
  /-- The id of the root operation object shape. -/
  root : Nat
  /-- The object shapes, each nested shape before the shape that names it. -/
  objects : Array OutputObject
  /-- The variables in declaration order. -/
  variables : Array InputVariable
  /-- The input object definitions the variables reference, each nested definition before the
  one that names it. -/
  inputObjects : Array InputObject := #[]
  /-- The abstract shapes of the operation, in construction order. -/
  abstracts : Array OutputAbstract := #[]
deriving Repr, BEq

/-! ## Merge state -/

/-- One response key's occurrences, merged. -/
structure MergedField where
  /-- The response key. -/
  key : String
  /-- The field name, which every occurrence of the key must share. -/
  fieldName : String
  /-- The field's arguments, taken from the first occurrence. -/
  arguments : List Argument := []
  /-- The merged presence condition. -/
  condition : PresenceCondition
  /-- The merged child selections, in first-seen order. -/
  children : List Selection
deriving Repr, BEq

/-- The state threaded through object construction. -/
structure BuildState where
  /-- The next preorder id. -/
  nextId : Nat := 0
  /-- The object shapes built so far, in dependency order. -/
  objects : Array OutputObject := #[]
  /-- The abstract shapes built so far, in construction order. -/
  abstracts : Array OutputAbstract := #[]

/-- The schema and fragment environment a build reads. -/
structure Context where
  /-- The schema the operation is checked against. -/
  schema : Schema
  /-- Every fragment the document declares. -/
  fragments : List FragmentDefinition
  /-- The caller's custom-scalar mappings. -/
  scalarMappings : List ScalarMapping

/-! ## Errors -/

/-- Append a diagnostic to a failing computation. -/
private def ensure (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- The mapping declared for a custom scalar type name, if the caller supplied one. -/
private def findMapping (mappings : List ScalarMapping) (name : String) :
    Option ScalarMapping :=
  mappings.find? fun mapping => mapping.name == name

/-! ## Schema type relations -/

/-- Whether `target` is reached through the `implements` clauses from one of `interfaces`,
including a direct `target` entry. `visited` bounds a cyclic interface declaration, and the fuel
bounds the traversal over the schema's declared types. -/
private def interfaceReaches (schema : Schema) (target : String) :
    Nat → List String → List String → Bool
  | 0, _, _ => false
  | _, _, [] => false
  | fuel + 1, visited, name :: rest =>
    if name == target then true
    else if visited.contains name then
      interfaceReaches schema target fuel visited rest
    else
      match schema.findType name with
      | some (.interface definition) =>
        interfaceReaches schema target fuel (name :: visited)
          (rest ++ definition.interfaces.filter fun next =>
            !visited.contains next && !rest.contains next)
      | _ => interfaceReaches schema target fuel visited rest

/-- Whether a type declaring `interfaces` implements `target` directly or through an interface
that itself implements `target`. -/
private def interfaceImplements (schema : Schema) (interfaces : List String)
    (target : String) : Bool :=
  interfaceReaches schema target (interfaces.length + schema.types.length + 1) []
    interfaces

/-- Whether a name denotes a declared object, interface, or union schema type. -/
private def isCompositeTypeName (schema : Schema) (name : String) : Bool :=
  match schema.findType name with
  | some (.object _) | some (.interface _) | some (.union _) => true
  | _ => false

/-- Whether a concrete object type satisfies a fragment type condition: it is the condition
object itself, it implements the condition interface, or it is a member of the condition union. -/
private def typeSatisfies (schema : Schema) (concreteType conditionType : String) : Bool :=
  if concreteType == conditionType then true
  else
    match schema.findType conditionType with
    | some (.object _) => false
    | some (.interface _) =>
      match schema.findType concreteType with
      | some (.object definition) =>
        interfaceImplements schema definition.interfaces conditionType
      | _ => false
    | some (.union definition) => definition.members.contains concreteType
    | _ => false

/-- The concrete object types a named schema type can resolve to: an object is itself, an
interface's possible types are the declared objects implementing it, and a union's are its
declared members. -/
private def possibleTypes (schema : Schema) (typeName : String) : List String :=
  match schema.findType typeName with
  | some (.object _) => [typeName]
  | some (.interface _) =>
    schema.types.filterMap fun definition =>
      match definition with
      | .object objectDefinition =>
        if interfaceImplements schema objectDefinition.interfaces typeName then
          some objectDefinition.name
        else none
      | _ => none
  | some (.union definition) => definition.members
  | _ => []

/-- Whether a fragment type condition applies to every concrete possible type of an abstract
parent by schema structure, so its fields are common fields rather than a narrowing variant. A
concrete type condition never covers an abstract parent this way, even when it happens to be
the only declared implementation, so a later schema addition still decodes through `other`. -/
private def conditionCoversParent (schema : Schema) (parentType conditionType : String) :
    Bool :=
  if parentType == conditionType then true
  else
    match schema.findType parentType, schema.findType conditionType with
    | some (.interface parentDefinition), some (.interface _) =>
      interfaceImplements schema parentDefinition.interfaces conditionType
    | _, _ => false

/-! ## Selection normalization -/

/-- The presence condition a field occurrence's directives state, or a diagnostic when the
directives are outside the supported boundary. -/
private def presenceCondition (key : String) (directives : List Directive) :
    Except String PresenceCondition :=
  match directives with
  | [] => .ok .always
  | [directive] =>
    if directive.name == "include" || directive.name == "skip" then
      match directive.arguments with
      | [argument] =>
        if argument.name == "if" then
          match argument.value with
          | .variable conditionVariable => .ok (.conditional directive.name conditionVariable)
          | _ => .error s!"directive @{directive.name} on {key} must be controlled by a variable"
        else .error s!"directive @{directive.name} on {key} supports only the argument `if`"
      | _ => .error s!"directive @{directive.name} on {key} must carry exactly one `if` argument"
    else
      .error s!"directive @{directive.name} on {key} is not supported; only a variable-controlled @include or @skip is supported"
  | _ =>
    .error s!"response key {key} carries more than one directive; only one variable-controlled @include or @skip is supported"

/-- Merge two occurrences of one response key. An unconditional occurrence makes the field
unconditional; two conditional occurrences merge only when they state the same directive and
variable. -/
private def mergeCondition (key : String) (existing incoming : PresenceCondition) :
    Except String PresenceCondition :=
  match existing, incoming with
  | .always, _ => .ok .always
  | _, .always => .ok .always
  | .conditional directive conditionVariable, .conditional directive' conditionVariable' =>
    if directive == directive' && conditionVariable == conditionVariable' then
      .ok (.conditional directive conditionVariable)
    else
      .error s!"response key {key} is selected under incompatible @{directive}(if: ${conditionVariable}) and @{directive'}(if: ${conditionVariable'}) conditions"

/-- Merge one occurrence into the accumulated fields, keeping first-seen response-key order. -/
private def mergeOne : List MergedField → MergedField → Except String (List MergedField)
  | [], field => .ok [field]
  | existing :: rest, field =>
    if existing.key == field.key then do
      ensure (existing.fieldName == field.fieldName)
        s!"response key {field.key} names both {existing.fieldName} and {field.fieldName}"
      let condition ← mergeCondition field.key existing.condition field.condition
      if existing.condition == field.condition then
        .ok ({ existing with children := existing.children ++ field.children } :: rest)
      else do
        ensure (existing.children == field.children)
          s!"response key {field.key} is selected both unconditionally and under a variable condition with different child selections; the conditional children cannot be decoded as required"
        .ok ({ existing with condition := condition } :: rest)
    else do
      let rest ← mergeOne rest field
      .ok (existing :: rest)

/-- The single fragment definition a name denotes, or a diagnostic when the document declares
none or more than one. -/
private def resolveFragment (fragments : List FragmentDefinition) (name : String) :
    Except String FragmentDefinition :=
  match fragments.filter (fun fragment => fragment.name == name) with
  | [fragment] => .ok fragment
  | [] => .error s!"the document declares no fragment named {name}"
  | _ => .error s!"the document declares more than one fragment named {name}"

/-- Expand a selection set under a concrete object type into merged fields, following inline and
named fragments whose type condition is compatible with that concrete type. Fragments that do
not apply to the concrete runtime type are skipped, as GraphQL field collection skips them.
`stack` holds the fragments currently being expanded, so a document with a cycle is refused
instead of recursing without bound. -/
private partial def expandSelections (schema : Schema) (fragments : List FragmentDefinition)
    (stack : List String) (parentType : String) (accumulated : List MergedField)
    (selections : List Selection) : Except String (List MergedField) :=
  match selections with
  | [] => .ok accumulated
  | selection :: rest =>
    match selection with
    | .field alias name arguments directives children => do
      let key := alias.getD name
      let condition ← presenceCondition key directives
      let accumulated ← mergeOne accumulated
        { key := key
          fieldName := name
          arguments := arguments
          condition := condition
          children := children.getD [] }
      expandSelections schema fragments stack parentType accumulated rest
    | .inlineFragment typeCondition directives selectionSet => do
      ensure directives.isEmpty
        "an inline fragment carries a directive; directives on an inline fragment are not supported"
      let condition := typeCondition.getD parentType
      ensure (isCompositeTypeName schema condition)
        s!"inline fragment type condition {condition} is not a declared composite type"
      if typeSatisfies schema parentType condition then do
        let accumulated ← expandSelections schema fragments stack parentType accumulated
          selectionSet
        expandSelections schema fragments stack parentType accumulated rest
      else
        expandSelections schema fragments stack parentType accumulated rest
    | .fragmentSpread spread => do
      ensure spread.directives.isEmpty
        s!"fragment spread {spread.name} carries a directive; directives on a spread are not supported"
      ensure (!stack.contains spread.name)
        s!"fragment {spread.name} is spread recursively; a fragment cycle is not supported"
      let fragment ← resolveFragment fragments spread.name
      ensure fragment.directives.isEmpty
        s!"fragment {fragment.name} carries a directive; directives on a fragment definition are not supported"
      ensure (isCompositeTypeName schema fragment.typeCondition)
        s!"fragment {fragment.name} has a non-composite type condition {fragment.typeCondition}"
      if typeSatisfies schema parentType fragment.typeCondition then do
        let accumulated ← expandSelections schema fragments (spread.name :: stack) parentType
          accumulated fragment.selectionSet
        expandSelections schema fragments stack parentType accumulated rest
      else
        expandSelections schema fragments stack parentType accumulated rest

/-- The normalized selection of an abstract parent type: merged fields common to every possible
concrete type and, per selected concrete type in first-seen order, the merged fields that apply
only to that concrete type. -/
private structure AbstractSelections where
  /-- The fields common to every concrete type. -/
  common : List MergedField := []
  /-- The concrete-specific fields, keyed by concrete GraphQL type name. -/
  variants : List (String × List MergedField) := []

/-- Merge one concrete type's fields into the variant list, preserving first-seen type order. -/
private partial def mergeVariantFields (variants : List (String × List MergedField))
    (typeName : String) (fields : List MergedField) :
    Except String (List (String × List MergedField)) :=
  match variants with
  | [] => .ok [(typeName, fields)]
  | (existingType, existingFields) :: rest =>
    if existingType == typeName then do
      let merged ← fields.foldlM (fun accumulated field => mergeOne accumulated field)
        existingFields
      .ok ((existingType, merged) :: rest)
    else do
      let rest ← mergeVariantFields rest typeName fields
      .ok ((existingType, existingFields) :: rest)

/-- Add one concrete type's selected fields to the abstract selection, skipping an empty
contribution. -/
private def addVariantFields (accumulated : AbstractSelections) (typeName : String)
    (fields : List MergedField) : Except String AbstractSelections := do
  if fields.isEmpty then
    .ok accumulated
  else do
    let variants ← mergeVariantFields accumulated.variants typeName fields
    .ok { accumulated with variants }

mutual

/-- Expand a selection set under an abstract interface or union parent into common fields and
concrete-specific variants. Fragment selections whose type condition covers the whole abstract
parent stay common; any other compatible fragment is expanded under each concrete type it
matches and contributes that concrete type's variant. -/
private partial def expandAbstractSelections (schema : Schema)
    (fragments : List FragmentDefinition) (stack : List String) (parentType : String)
    (accumulated : AbstractSelections) (selections : List Selection) :
    Except String AbstractSelections :=
  match selections with
  | [] => .ok accumulated
  | selection :: rest =>
    match selection with
    | .field alias name arguments directives children => do
      let key := alias.getD name
      let condition ← presenceCondition key directives
      let common ← mergeOne accumulated.common
        { key := key
          fieldName := name
          arguments := arguments
          condition := condition
          children := children.getD [] }
      expandAbstractSelections schema fragments stack parentType
        { accumulated with common } rest
    | .inlineFragment typeCondition directives selectionSet => do
      ensure directives.isEmpty
        "an inline fragment carries a directive; directives on an inline fragment are not supported"
      let condition := typeCondition.getD parentType
      ensure (isCompositeTypeName schema condition)
        s!"inline fragment type condition {condition} is not a declared composite type"
      let accumulated ← applyAbstractFragment schema fragments stack parentType condition
        selectionSet accumulated
      expandAbstractSelections schema fragments stack parentType accumulated rest
    | .fragmentSpread spread => do
      ensure spread.directives.isEmpty
        s!"fragment spread {spread.name} carries a directive; directives on a spread are not supported"
      ensure (!stack.contains spread.name)
        s!"fragment {spread.name} is spread recursively; a fragment cycle is not supported"
      let fragment ← resolveFragment fragments spread.name
      ensure fragment.directives.isEmpty
        s!"fragment {fragment.name} carries a directive; directives on a fragment definition are not supported"
      ensure (isCompositeTypeName schema fragment.typeCondition)
        s!"fragment {fragment.name} has a non-composite type condition {fragment.typeCondition}"
      let accumulated ← applyAbstractFragment schema fragments (spread.name :: stack) parentType
        fragment.typeCondition fragment.selectionSet accumulated
      expandAbstractSelections schema fragments stack parentType accumulated rest

/-- Apply one inline or named fragment under an abstract parent: a condition covering the parent
stays common, and a narrowing condition contributes its fields to each matching concrete type. -/
private partial def applyAbstractFragment (schema : Schema)
    (fragments : List FragmentDefinition) (stack : List String) (parentType : String)
    (condition : String) (selectionSet : List Selection) (accumulated : AbstractSelections) :
    Except String AbstractSelections :=
  if conditionCoversParent schema parentType condition then
    expandAbstractSelections schema fragments stack parentType accumulated selectionSet
  else do
    let possible := possibleTypes schema parentType
    let matching := possible.filter fun typeName =>
      typeSatisfies schema typeName condition
    ensure (!matching.isEmpty)
      s!"a fragment on {condition} selects no concrete type of {parentType}"
    applyAbstractNarrowing schema fragments stack matching selectionSet accumulated

/-- Expand one narrowing fragment's selection set under each concrete type it matches, merging
the resulting fields into that concrete type's variant. -/
private partial def applyAbstractNarrowing (schema : Schema)
    (fragments : List FragmentDefinition) (stack : List String)
    (types : List String) (selectionSet : List Selection)
    (accumulated : AbstractSelections) : Except String AbstractSelections :=
  match types with
  | [] => .ok accumulated
  | typeName :: rest => do
    let fields ← expandSelections schema fragments stack typeName [] selectionSet
    let accumulated ← addVariantFields accumulated typeName fields
    applyAbstractNarrowing schema fragments stack rest selectionSet accumulated

end

/-! ## Shape construction -/

/-- The enum type an enum definition declares: its name and its declared value names. -/
private def enumType (definition : EnumTypeDefinition) : EnumType :=
  { name := definition.name
    values := definition.values.map (fun value => value.name) }

/-- The field definition a merged field names on its parent object, interface, or union type.
`__typename` is declared on every composite type; a union declares no other field. -/
private def requireField (schema : Schema) (typeName : String) (field : MergedField) :
    Except String FieldDefinition :=
  if field.fieldName == "__typename" then
    match schema.findType typeName with
    | some (.object _) | some (.interface _) | some (.union _) =>
      .ok { name := "__typename", typeRef := .nonNull (.named "String") }
    | _ => .error s!"{typeName} is not a composite type the schema declares"
  else
    match schema.findType typeName with
    | some (.object definition) =>
      match definition.fields.find? (fun candidate => candidate.name == field.fieldName) with
      | some fieldDefinition => .ok fieldDefinition
      | none => .error s!"field {field.fieldName} is not declared on {typeName}"
    | some (.interface definition) =>
      match definition.fields.find? (fun candidate => candidate.name == field.fieldName) with
      | some fieldDefinition => .ok fieldDefinition
      | none => .error s!"field {field.fieldName} is not declared on {typeName}"
    | some (.union _) =>
      .error s!"field {field.fieldName} is not declared on union type {typeName}; a union selection selects only __typename and fragments"
    | _ => .error s!"{typeName} is not an object or interface type the schema declares"

mutual

/-- The shape of a declared field type, with the field's merged child selections for each
composite type inside the wrappers. -/
private partial def buildShape (context : Context) (state : BuildState) (typeRef : TypeRef)
    (children : List Selection) : Except String (BuildState × OutputShape) :=
  match typeRef with
  | .named name => buildNamed context state name children true
  | .list element => do
    let (state, elementShape) ← buildShape context state element children
    .ok (state, .nullable (.array elementShape))
  | .nonNull inner =>
    match inner with
    | .named name => buildNamed context state name children false
    | .list element => do
      let (state, elementShape) ← buildShape context state element children
      .ok (state, .array elementShape)
    | .nonNull _ => .error "a non-null type cannot wrap a non-null type"

/-- The shape of a named type, with a nullable wrapper when the reference at this level is
nullable. -/
private partial def buildNamed (context : Context) (state : BuildState) (name : String)
    (children : List Selection) (nullable : Bool) :
    Except String (BuildState × OutputShape) :=
  match ScalarKind.ofTypeName? name with
  | some kind => do
    ensure children.isEmpty s!"scalar type {name} is selected with a selection set"
    .ok (state, if nullable then .nullable (.scalar kind) else .scalar kind)
  | none =>
    match context.schema.findType name with
    | some (.object _) => do
      ensure (!children.isEmpty) s!"object type {name} is selected without a selection set"
      let (state, id) ← buildObject context state name children
      .ok (state, if nullable then .nullable (.object id) else .object id)
    | some (.interface _) => do
      ensure (!children.isEmpty) s!"interface type {name} is selected without a selection set"
      let (state, id) ← buildAbstract context state name children
      .ok (state, if nullable then .nullable (.abstract id) else .abstract id)
    | some (.union _) => do
      ensure (!children.isEmpty) s!"union type {name} is selected without a selection set"
      let (state, id) ← buildAbstract context state name children
      .ok (state, if nullable then .nullable (.abstract id) else .abstract id)
    | some (.enum definition) => do
      ensure children.isEmpty s!"enum type {name} is selected with a selection set"
      let definition := enumType definition
      .ok (state, if nullable then .nullable (.enum definition) else .enum definition)
    | some (.scalar _) =>
      match findMapping context.scalarMappings name with
      | some mapping => do
        ensure children.isEmpty s!"scalar type {name} is selected with a selection set"
        .ok (state, if nullable then .nullable (.customScalar mapping) else .customScalar mapping)
      | none =>
        .error s!"custom scalar type {name} is not mapped; supply a mapping for it"
    | some (.inputObject _) => .error s!"input object {name} is not an output type"
    | none => .error s!"type {name} is not declared by the schema"

/-- The fields of one merged selection list, in first-seen response-key order. -/
private partial def buildFields (context : Context) (state : BuildState) (typeName : String)
    (fields : List MergedField) (accumulated : Array OutputField) :
    Except String (BuildState × Array OutputField) :=
  match fields with
  | [] => .ok (state, accumulated)
  | field :: rest => do
    let definition ← requireField context.schema typeName field
    let (state, shape) ← buildShape context state definition.typeRef field.children
    buildFields context state typeName rest
      (accumulated.push { key := field.key
                          fieldName := field.fieldName
                          shape
                          condition := field.condition
                          arguments := field.arguments })

/-- Build one object shape from merged fields at its assigned preorder id, building its fields
first so every nested definition precedes the definition that names it. -/
private partial def buildObjectAt (context : Context) (state : BuildState) (typeName : String)
    (id : Nat) (merged : List MergedField) : Except String (BuildState × Nat) := do
  ensure (!merged.isEmpty) s!"{typeName} is selected with an empty selection set"
  let (state, fields) ← buildFields context { state with nextId := state.nextId + 1 }
    typeName merged #[]
  .ok ({ state with objects := state.objects.push { id, fields } }, id)

/-- Build one object shape: expand its selections, then build it at the next preorder id. -/
private partial def buildObject (context : Context) (state : BuildState) (typeName : String)
    (selections : List Selection) : Except String (BuildState × Nat) := do
  let merged ← expandSelections context.schema context.fragments [] typeName [] selections
  buildObjectAt context state typeName state.nextId merged

/-- Build the concrete variant shapes of one abstract selection, in normalized type order. -/
private partial def buildVariants (context : Context) (state : BuildState) (variants : List (String × List MergedField))
    (accumulated : Array OutputVariant) :
    Except String (BuildState × Array OutputVariant) :=
  match variants with
  | [] => .ok (state, accumulated)
  | (typeName, fields) :: rest => do
    let filtered := fields.filter fun field =>
      !(field.key == "__typename" && field.fieldName == "__typename")
    let specific := if filtered.isEmpty then fields else filtered
    if specific.isEmpty then
      buildVariants context state rest accumulated
    else do
      let specificId := state.nextId
      let (state, specificId) ← buildObjectAt context state typeName specificId specific
      let accumulated := accumulated.push { typeName := typeName, specificId := specificId }
      buildVariants context state rest accumulated

/-- Build one abstract interface or union shape: inject unconditional `__typename` into the
common selection, build the common object shape and each selected concrete variant shape, then
append the abstract definition at its preorder id. -/
private partial def buildAbstract (context : Context) (state : BuildState) (typeName : String)
    (children : List Selection) : Except String (BuildState × Nat) := do
  ensure (!children.isEmpty) s!"abstract type {typeName} is selected without a selection set"
  let abstractId := state.nextId
  let typenameField : MergedField :=
    { key := "__typename"
      fieldName := "__typename"
      arguments := []
      condition := .always
      children := [] }
  let normalized ← expandAbstractSelections context.schema context.fragments [] typeName
    { common := [typenameField], variants := [] } children
  let stateAfterId := { state with nextId := abstractId + 1 }
  let (state, commonId) ← buildObjectAt context stateAfterId typeName stateAfterId.nextId
    normalized.common
  let (state, variants) ← buildVariants context state normalized.variants #[]
  let abstract : OutputAbstract := { id := abstractId, commonId, variants }
  .ok ({ state with abstracts := state.abstracts.push abstract }, abstractId)

end

/-! ## Operation and variables -/

/-- The query root type name a schema declares, or the default root name it implies. -/
private def queryRoot (schema : Schema) : Except String String :=
  match schema.queryRoot with
  | some name => .ok name
  | none =>
    match schema.defaultRootOperationTypes with
    | some roots => .ok roots.query
    | none => .error "the schema declares no query root"

/-- The mutation root type name a schema declares, or the default root name it implies. -/
private def mutationRoot (schema : Schema) : Except String String :=
  match schema.mutationRoot with
  | some name => .ok name
  | none =>
    match schema.defaultRootOperationTypes with
    | some roots =>
      match roots.mutation with
      | some name => .ok name
      | none => .error "the schema declares no mutation root"
    | none => .error "the schema declares no mutation root"

/-- The model operation kind of a parsed operation, refusing a subscription. -/
private def operationKind (operationType : OperationType) : Except String OperationKind :=
  match operationType with
  | .query => .ok .query
  | .mutation => .ok .mutation
  | .subscription =>
    .error "subscription operations are not supported; only query and mutation operations are supported"

/-- The state threaded through input-type construction: the input object definitions built so
far in dependency order, and the type names currently open for recursive-reference refusal. -/
private structure InputState where
  inputObjects : Array InputObject := #[]
  visiting : List String := []

mutual

/-- Build one input object definition: refuse a recursive reference, build its fields (so every
nested input object definition is appended first), then append this definition. -/
private partial def buildInputObject (context : Context) (state : InputState)
    (definition : InputObjectTypeDefinition) : Except String InputState := do
  if state.inputObjects.any (fun existing => existing.typeName == definition.name) then
    return state
  ensure (!state.visiting.contains definition.name)
    s!"input object type {definition.name} is recursive; recursive input objects are not supported"
  let (stateAfter, fields) ← buildInputObjectFields context
    { state with visiting := definition.name :: state.visiting }
    definition.inputFields #[]
  .ok { stateAfter with
    inputObjects := stateAfter.inputObjects.push { typeName := definition.name, fields }
    visiting := state.visiting }

/-- Build the fields of one input object in declared order, thread-building every nested input
object definition they reference. -/
private partial def buildInputObjectFields (context : Context) (state : InputState)
    (fields : List InputValueDefinition) (accumulated : Array InputObjectField) :
    Except String (InputState × Array InputObjectField) :=
  match fields with
  | [] => .ok (state, accumulated)
  | field :: rest => do
    let (state, inputType) ← buildInputType context state field.typeRef
    let required := match field.typeRef with
      | .nonNull _ => field.defaultValue.isNone
      | _ => false
    let fieldModel : InputObjectField := {
      name := field.name
      inputType := inputType
      required := required
      hasDefault := field.defaultValue.isSome
    }
    buildInputObjectFields context state rest (accumulated.push fieldModel)

/-- The input type a declared type reference denotes. Nullability is carried by a `.nullable`
wrapper at each nullable position; a non-null wrapper removes it. -/
private partial def buildInputType (context : Context) (state : InputState)
    (typeRef : TypeRef) : Except String (InputState × InputType) :=
  match typeRef with
  | .named typeName => do
    let (state, leaf) ← buildNamedInput context state typeName
    .ok (state, .nullable leaf)
  | .list element => do
    let (state, elementType) ← buildInputType context state element
    .ok (state, .nullable (.list elementType))
  | .nonNull inner => buildInputTypeNonNull context state inner

/-- The input type of a non-null type reference: the inner type without a nullable wrapper at
this position. -/
private partial def buildInputTypeNonNull (context : Context) (state : InputState)
    (inner : TypeRef) : Except String (InputState × InputType) :=
  match inner with
  | .named typeName => buildNamedInput context state typeName
  | .list element => do
    let (state, elementType) ← buildInputType context state element
    .ok (state, .list elementType)
  | .nonNull _ => .error "a non-null type cannot wrap a non-null type"

/-- The leaf a named input type denotes: a built-in scalar, a mapped custom scalar, an enum, or
an input object leaf whose definition is built into the state when first needed. A diagnostic
reports a custom scalar with no mapping or a type outside the supported boundary. -/
private partial def buildNamedInput (context : Context) (state : InputState) (name : String) :
    Except String (InputState × InputType) :=
  match ScalarKind.ofTypeName? name with
  | some scalar => .ok (state, .scalar (.builtin scalar))
  | none =>
    match context.schema.findType name with
    | some (.scalar _) =>
      match findMapping context.scalarMappings name with
      | some mapping => .ok (state, .scalar (.custom mapping))
      | none => .error s!"custom scalar type {name} is not mapped; supply a mapping for it"
    | some (.enum definition) => .ok (state, .scalar (.enum (enumType definition)))
    | some (.inputObject definition) => do
      let state ← buildInputObject context state definition
      .ok (state, .inputObject definition.name)
    | some _ =>
      .error s!"type {name} is not a supported input type; only scalars, enums, and input objects are"
    | none => .error s!"type {name} is not declared by the schema"

end

/-- One variable's model, or a diagnostic when its declared type or directives are outside the
supported boundary. -/
private def buildVariable (context : Context) (state : InputState)
    (definition : VariableDefinition) : Except String (InputState × InputVariable) := do
  ensure definition.directives.isEmpty
    s!"variable ${definition.name} carries a directive; directives on variable definitions are not supported"
  let (state, inputType) ← buildInputType context state definition.typeRef
  let required := match definition.typeRef with
    | .nonNull _ => definition.defaultValue.isNone
    | _ => false
  .ok (state, { name := definition.name, inputType, required,
                defaultValue := definition.defaultValue })

/-- Build every variable in declaration order, thread-building the input objects they
reference. -/
private partial def buildVariables (context : Context) (state : InputState)
    (definitions : List VariableDefinition) (accumulated : List InputVariable) :
    Except String (InputState × List InputVariable) :=
  match definitions with
  | [] => .ok (state, accumulated.reverse)
  | definition :: rest => do
    let (state, input) ← buildVariable context state definition
    buildVariables context state rest (input :: accumulated)

/-- Build the model of the named operation in a parsed document. -/
def buildOperation (schema : Schema) (document : Document) (name : String)
    (scalarMappings : List ScalarMapping := []) :
    Except String TypedOperation := do
  let operations := document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none
  let fragments := document.definitions.filterMap fun definition =>
    match definition with
    | .fragment fragment => some fragment
    | .operation _ => none
  let operation ← match operations with
    | [operation] => .ok operation
    | [] => .error "the document declares no operation"
    | _ => .error "the document declares more than one operation; one named operation is supported"
  let kind ← operationKind operation.operationType
  let operationName ← match operation.name with
    | some operationName => .ok operationName
    | none => .error "the operation is anonymous; a named operation is supported"
  ensure (operationName == name) s!"the operation is named {operationName}, not {name}"
  ensure operation.directives.isEmpty
    "the operation carries a directive; operation-level directives are not supported"
  let fragmentNames := fragments.map (fun fragment => fragment.name)
  ensure (fragmentNames.eraseDups.length == fragmentNames.length)
    "the document declares a fragment name more than once"
  let context : Context := { schema, fragments, scalarMappings }
  let (inputState, variables) ←
    buildVariables context {} operation.variableDefinitions []
  let variableNames := variables.map (fun input => input.name)
  ensure (variableNames.eraseDups.length == variableNames.length)
    "the operation declares a variable name more than once"
  let rootName ← match kind with
    | .query => queryRoot schema
    | .mutation => mutationRoot schema
  let (state, root) ← buildObject context {} rootName operation.selectionSet
  .ok { name := operationName
        operationType := kind
        root := root
        objects := state.objects
        variables := variables.toArray
        inputObjects := inputState.inputObjects
        abstracts := state.abstracts }

end Codegen
