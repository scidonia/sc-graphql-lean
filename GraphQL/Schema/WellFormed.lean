import GraphQL.Schema.Type

/-!
# `GraphQL.Schema.WellFormed`

Well-formedness checks for a constructed schema. The module checks the schema's operation roots
and every type reference. A schema must supply a query root, each supplied root must name a
declared object type, and the supplied roots must name distinct types; a mutation or
subscription root may be absent.

A type reference is resolved after unwrapping every list and non-null wrapper. An input value —
a field or directive-definition argument, or an input-object field — may name only a scalar,
enum, or input-object type. A field return type may name only a scalar, object, interface,
union, or enum type. An interface named by an `implements` clause must name an interface
definition, and a union member must name an object definition. An undeclared name and a
declared type of the wrong kind are both refused, except that the five built-in scalar names —
`Int`, `Float`, `String`, `Boolean`, and `ID` — resolve as scalars in input and output positions
without a declaration. A built-in name is still refused where the position does not accept a
scalar.

A schema default must be a constant. Every default-bearing input value — a field argument, an
input-object field, or a directive-definition argument — is refused when its default contains a
variable reference anywhere, including inside list elements and object fields. An applied
directive's arguments are executable values rather than schema defaults, so they are not
checked here.

An object or interface definition must name each of its final fields only once. Because an
assembled definition carries no extension provenance, a duplicate name in the final field list
is refused whether the model's caller declared the fields directly or obtained them from
extensions. Argument names, input-object field names, and enum-value names are not checked here.

A circular input-object reference is refused only when every edge of the cycle is a required
singular reference: an input field whose type is outer non-null, contains no list wrapper
anywhere, and has no default value. A nullable reference, a list-wrapped reference even when its
outer type is non-null such as `[T!]!`, and a non-null reference with a default value all break
the cycle, because such a field can be omitted or given an empty list, so a finite value remains
constructible.

The checks are pure and total, and they depend only on the schema model.
-/

namespace GraphQL.Schema

open GraphQL.Language (TypeRef Value)

/-- One of a schema's three operation roots. -/
inductive RootOperation where
  /-- The query root. -/
  | query
  /-- The mutation root. -/
  | mutation
  /-- The subscription root. -/
  | subscription
deriving Repr, BEq

/-- The position a schema type reference occupies, which fixes the kinds of definition it may
name. -/
inductive ReferencePosition where
  /-- An input value: a field or directive-definition argument, or an input-object field. -/
  | inputValue
  /-- The return type of an object or interface field. -/
  | fieldOutput
  /-- An interface named by an object or interface type's `implements` clause. -/
  | interfaceImplementation
  /-- A member named by a union type definition. -/
  | unionMember
deriving Repr, BEq

/-- A reason a schema is not well formed. -/
inductive SchemaError where
  /-- The schema supplies no query root operation type. -/
  | missingQueryRoot
  /-- A supplied root names a type that is not a declared object type. -/
  | rootIsNotObject (operation : RootOperation) (name : String)
  /-- Two supplied roots name the same type. -/
  | rootsAreNotDistinct (operation : RootOperation) (other : RootOperation) (name : String)
  /-- A type reference names a type the schema does not declare. -/
  | unknownType (name : String)
  /-- A type reference names a declared type whose kind its position does not accept. -/
  | typeInWrongPosition (position : ReferencePosition) (name : String)
  /-- An object or interface definition declares the same field name more than once in its
  final field list. -/
  | duplicateField (typeName : String) (fieldName : String)
  /-- An input value's default references a variable, but a schema default must be
  constant. -/
  | nonConstantDefault (name : String)
  /-- Input objects reference each other only through required singular fields, so no finite
  value can be provided for them. The names trace the cycle from its first object back to it. -/
  | requiredInputCycle (names : List String)
deriving Repr, BEq

/-- The root operation type name a schema supplies for `operation`, if it supplies one. -/
def Schema.rootOperation? (schema : Schema) : RootOperation → Option String
  | .query => schema.queryRoot
  | .mutation => schema.mutationRoot
  | .subscription => schema.subscriptionRoot

/-- The roots a schema supplies, paired with their operation kind in query, mutation,
subscription order. -/
private def Schema.suppliedRoots (schema : Schema) : List (RootOperation × String) :=
  ([RootOperation.query, .mutation, .subscription] : List RootOperation).filterMap
    fun operation => (schema.rootOperation? operation).map fun name => (operation, name)

/-- Whether `name` is the declared name of an object type. -/
private def namesObject (schema : Schema) (name : String) : Bool :=
  match schema.findType name with
  | some definition => definition.isObject
  | none => false

/-- Each pair of entries in `roots` that names the same type, in declaration order. -/
private def duplicateRootErrors : List (RootOperation × String) → List SchemaError
  | [] => []
  | (operation, name) :: rest =>
    let conflicts := rest.filterMap fun (other, otherName) =>
      if otherName == name then
        some (SchemaError.rootsAreNotDistinct operation other name)
      else
        none
    conflicts ++ duplicateRootErrors rest

/-- The root-operation errors of a schema, in a deterministic order: a missing query root,
each supplied root that does not name a declared object type, then each pair of roots that
names the same type. The list is empty exactly when the query root is present and every
supplied root names a distinct declared object type. -/
def Schema.rootErrors (schema : Schema) : List SchemaError :=
  let missingQuery :=
    if schema.queryRoot.isSome then [] else [SchemaError.missingQueryRoot]
  let supplied := schema.suppliedRoots
  let notObjects := supplied.filterMap fun (operation, name) =>
    if namesObject schema name then
      none
    else
      some (SchemaError.rootIsNotObject operation name)
  missingQuery ++ notObjects ++ duplicateRootErrors supplied

/-- Whether the schema's operation roots are well formed. -/
def Schema.rootsWellFormed (schema : Schema) : Bool :=
  schema.rootErrors.isEmpty

/-- The named type a type reference ultimately names, after unwrapping every list and non-null
wrapper. -/
private def referenceName : TypeRef → String
  | .named name => name
  | .list element => referenceName element
  | .nonNull inner => referenceName inner

/-- Whether a reference's position accepts a scalar type. -/
private def acceptsScalar : ReferencePosition → Bool
  | .inputValue => true
  | .fieldOutput => true
  | .interfaceImplementation => false
  | .unionMember => false

/-- Whether a definition may occupy a reference's position. -/
private def acceptsPosition (position : ReferencePosition) (definition : TypeDefinition) : Bool :=
  match definition with
  | .scalar _ => acceptsScalar position
  | .enum _ => position == .inputValue || position == .fieldOutput
  | .inputObject _ => position == .inputValue
  | .object _ => position == .fieldOutput || position == .unionMember
  | .interface _ => position == .fieldOutput || position == .interfaceImplementation
  | .union _ => position == .fieldOutput

/-- Whether `name` is one of the specification's built-in scalar type names. -/
private def isBuiltinScalarName (name : String) : Bool :=
  name == "Int" || name == "Float" || name == "String" || name == "Boolean" || name == "ID"

/-- The error for `name` used in `position`, if any: an undeclared name, or a declared type of a
kind the position does not accept. A built-in scalar name is a scalar reference without a
declaration, so it is accepted exactly where a scalar is, and refused as a wrong position
elsewhere rather than as an undeclared name. An explicit declaration of the same name still
resolves through `Schema.findType` and is checked as the declared kind. -/
private def nameError
    (schema : Schema) (position : ReferencePosition) (name : String) : Option SchemaError :=
  match schema.findType name with
  | none =>
    if isBuiltinScalarName name then
      if acceptsScalar position then
        none
      else
        some (.typeInWrongPosition position name)
    else
      some (.unknownType name)
  | some definition =>
    if acceptsPosition position definition then
      none
    else
      some (.typeInWrongPosition position name)

/-- The error for `reference` used in `position`, if any. -/
private def referenceError
    (schema : Schema) (position : ReferencePosition) (reference : TypeRef) : Option SchemaError :=
  nameError schema position (referenceName reference)

/-- The error for an input value's type reference, if any. -/
private def inputValueErrors
    (schema : Schema) (input : InputValueDefinition) : List SchemaError :=
  match referenceError schema .inputValue input.typeRef with
  | some error => [error]
  | none => []

/-- The errors of a field: its return type first, then its arguments in declaration order. -/
private def fieldErrors (schema : Schema) (field : FieldDefinition) : List SchemaError :=
  let outputErrors :=
    match referenceError schema .fieldOutput field.typeRef with
    | some error => [error]
    | none => []
  outputErrors ++ field.arguments.flatMap (inputValueErrors schema)

/-- The errors of an `implements` clause, in declaration order. -/
private def implementationErrors
    (schema : Schema) (interfaces : List String) : List SchemaError :=
  interfaces.filterMap (nameError schema .interfaceImplementation)

/-- The type-reference errors of one type definition, in declaration order. -/
private def typeDefinitionErrors
    (schema : Schema) : TypeDefinition → List SchemaError
  | .scalar _ => []
  | .object objectDefinition =>
    implementationErrors schema objectDefinition.interfaces ++
      objectDefinition.fields.flatMap (fieldErrors schema)
  | .interface interfaceDefinition =>
    implementationErrors schema interfaceDefinition.interfaces ++
      interfaceDefinition.fields.flatMap (fieldErrors schema)
  | .union unionDefinition =>
    unionDefinition.members.filterMap (nameError schema .unionMember)
  | .enum _ => []
  | .inputObject inputObjectDefinition =>
    inputObjectDefinition.inputFields.flatMap (inputValueErrors schema)

/-- The type-reference errors of one directive definition: its arguments in declaration
order. -/
private def directiveDefinitionErrors
    (schema : Schema) (definition : DirectiveDefinition) : List SchemaError :=
  definition.arguments.flatMap (inputValueErrors schema)

/-- The type-reference errors of a schema, in declaration order: each type's `implements` clause
and fields, each union's members, and each input object's fields, followed by each directive
definition's arguments. A field's return type is reported before its arguments. -/
def Schema.typeReferenceErrors (schema : Schema) : List SchemaError :=
  schema.types.flatMap (typeDefinitionErrors schema) ++
    schema.directiveDefinitions.flatMap (directiveDefinitionErrors schema)

/-- Whether every type reference a schema declares resolves to a declared type of a kind its
position accepts, or to a built-in scalar in a position that accepts a scalar. -/
def Schema.typeReferencesWellFormed (schema : Schema) : Bool :=
  schema.typeReferenceErrors.isEmpty

/-- The duplicate-name errors of one final field list: one error per field name that a later
field repeats, in order of the name's first appearance. -/
private def duplicateFieldErrors (typeName : String) (fields : List FieldDefinition) :
    List SchemaError :=
  go [] fields
where
  /-- Walk the field list, reporting a name once when the remaining fields repeat it. -/
  go : List String → List FieldDefinition → List SchemaError
    | _, [] => []
    | seen, field :: rest =>
      if seen.contains field.name then
        go seen rest
      else if rest.any (fun other => other.name == field.name) then
        SchemaError.duplicateField typeName field.name :: go (field.name :: seen) rest
      else
        go (field.name :: seen) rest

/-- The duplicate-field errors of one type definition: an object's or interface's final field
list is checked, because an assembled definition carries no extension provenance. Other
definition kinds have no field list, and argument, input-field, and enum-value names are not
checked. -/
private def typeDefinitionDuplicateErrors : TypeDefinition → List SchemaError
  | .object definition => duplicateFieldErrors definition.name definition.fields
  | .interface definition => duplicateFieldErrors definition.name definition.fields
  | _ => []

/-- The duplicate-field errors of a schema, in declaration order: each object or interface
definition whose final field list repeats a field name contributes one error per duplicated
name, in order of the name's first appearance. -/
def Schema.duplicateFieldErrors (schema : Schema) : List SchemaError :=
  schema.types.flatMap typeDefinitionDuplicateErrors

/-- Whether every object and interface definition names each of its final fields only once. -/
def Schema.duplicateFieldsWellFormed (schema : Schema) : Bool :=
  schema.duplicateFieldErrors.isEmpty

/-- Whether a value references a variable anywhere, including inside list elements and object
fields. -/
private def containsVariable : Value → Bool
  | .variable _ => true
  | .list values => anyVariable values
  | .object fields => anyObjectFieldVariable fields
  | _ => false
where
  anyVariable : List Value → Bool
    | [] => false
    | value :: rest => containsVariable value || anyVariable rest
  anyObjectFieldVariable : List (String × Value) → Bool
    | [] => false
    | (_, value) :: rest => containsVariable value || anyObjectFieldVariable rest

/-- The constant-default error of an input value definition, when its default references a
variable. -/
private def defaultError (input : InputValueDefinition) : List SchemaError :=
  match input.defaultValue with
  | some value => if containsVariable value then [.nonConstantDefault input.name] else []
  | none => []

/-- The constant-default errors of the input values `inputs`, in declaration order. -/
private def inputValueDefaultErrors (inputs : List InputValueDefinition) : List SchemaError :=
  inputs.flatMap defaultError

/-- The constant-default errors of one type definition, in declaration order: an object's or
interface's field arguments and an input object's fields. -/
private def typeDefinitionDefaultErrors : TypeDefinition → List SchemaError
  | .scalar _ => []
  | .object definition =>
    definition.fields.flatMap fun field => inputValueDefaultErrors field.arguments
  | .interface definition =>
    definition.fields.flatMap fun field => inputValueDefaultErrors field.arguments
  | .union _ => []
  | .enum _ => []
  | .inputObject definition => inputValueDefaultErrors definition.inputFields

/-- The constant-default errors of a schema, in declaration order: each type's field arguments
and input-object fields, followed by each directive definition's arguments. -/
def Schema.defaultValueErrors (schema : Schema) : List SchemaError :=
  schema.types.flatMap typeDefinitionDefaultErrors ++
    schema.directiveDefinitions.flatMap fun definition =>
      inputValueDefaultErrors definition.arguments

/-- Whether every schema default is constant. -/
def Schema.defaultValuesWellFormed (schema : Schema) : Bool :=
  schema.defaultValueErrors.isEmpty

/-- Whether `name` is the declared name of an input-object type. -/
private def namesInputObject (schema : Schema) (name : String) : Bool :=
  match schema.findType name with
  | some (.inputObject _) => true
  | _ => false

/-- The required singular input-object references of `name`, in field order: each input field
whose type is outer non-null, contains no list wrapper anywhere, has no default value, and names
a declared input-object type. Other definitions, and fields that are nullable, list-wrapped,
defaulted, or name an undeclared or non-input-object type, contribute no reference. An
unresolved target is therefore not a graph node: it neither consumes fuel nor masks a cycle
among the declared input objects. -/
private def requiredInputReferences (schema : Schema) (name : String) : List String :=
  match schema.findType name with
  | some (.inputObject definition) =>
    definition.inputFields.filterMap fun field =>
      if field.defaultValue.isSome then
        none
      else
        match field.typeRef with
        | .nonNull (.named target) =>
          if namesInputObject schema target then
            some target
          else
            none
        | _ => none
  | _ => []

/-- A required singular reference cycle found from `start`: the names along a path that leaves
`start` and returns to it. The search expands queued paths in field order over declared
input-object names only, and never places a name twice on one path or on the queue, so each
declared input-object name is expanded at most once; `fuel` bounds the number of expansions. A
return to `start` is detected before a name on the current path is excluded, because that return
closes the cycle rather than repeating a name. -/
private def searchCycleFrom (schema : Schema) (start : String) :
    Nat → List (List String) → List String → Option (List String)
  | 0, _, _ => none
  | _, [], _ => none
  | fuel + 1, path :: rest, visited =>
    match path.getLast? with
    | none => searchCycleFrom schema start fuel rest visited
    | some node =>
      let targets := requiredInputReferences schema node
      if targets.contains start then
        some (path ++ [start])
      else
        let fresh := (targets.filter fun target =>
          !visited.contains target && !path.contains target).eraseDups
        searchCycleFrom schema start fuel (rest ++ fresh.map fun target => path ++ [target])
          (visited ++ fresh)

/-- The input-object names a schema declares, in declaration order. -/
private def inputObjectNames (schema : Schema) : List String :=
  schema.types.filterMap fun definition =>
    match definition with
    | .inputObject definition => some definition.name
    | _ => none

/-- The first required singular reference cycle among a schema's input objects, searched from
each input object in declaration order. The search enqueues only declared input-object names and
expands each of them at most once, so `schema.types.length + 1` expansions suffice. The reported
names start and end at the first input object in declaration order that lies on a cycle. -/
private def inputCycle? (schema : Schema) : Option (List String) :=
  (inputObjectNames schema).findSome? fun start =>
    searchCycleFrom schema start (schema.types.length + 1) [[start]] [start]

/-- The input-cycle errors of a schema: a single error naming the first required singular
input-object cycle, when the schema has one. A schema with no such cycle is accepted, however
much its input objects refer to each other. -/
def Schema.inputCycleErrors (schema : Schema) : List SchemaError :=
  match inputCycle? schema with
  | some names => [.requiredInputCycle names]
  | none => []

/-- Whether the schema's input objects form no required singular reference cycle, so every
circular reference can be given a finite value. -/
def Schema.inputCyclesWellFormed (schema : Schema) : Bool :=
  schema.inputCycleErrors.isEmpty

/-- Every error of a schema, in a deterministic order: the operation-root errors, then the
type-reference errors, then the duplicate-field errors, then the constant-default errors, then
the input-cycle error. -/
def Schema.errors (schema : Schema) : List SchemaError :=
  schema.rootErrors ++ schema.typeReferenceErrors ++ schema.duplicateFieldErrors ++
    schema.defaultValueErrors ++ schema.inputCycleErrors

/-- Whether the schema's operation roots, type references, duplicate field names, constant
defaults, and input cycles are well formed. -/
def Schema.wellFormed (schema : Schema) : Bool :=
  schema.errors.isEmpty

end GraphQL.Schema
