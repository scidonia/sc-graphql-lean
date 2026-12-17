import GraphQL.Schema.Type
import GraphQL.Schema.Builtins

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
checked as defaults here.

An object or interface definition must name each of its final fields only once. Because an
assembled definition carries no extension provenance, a duplicate name in the final field list
is refused whether the model's caller declared the fields directly or obtained them from
extensions. Argument names, input-object field names, and enum-value names are not checked here.

An object or interface that implements an interface must also declare every interface that
interface inherits, contain every interface field, and provide each same-named interface field
argument with exactly equal type reference. An extra argument is permitted only when it is
optional: nullable, or non-null with a default value. A field return type is covariant with the
interface field's type: list shape is preserved and item types compare recursively, a non-null
implementing type may strengthen a nullable interface type but not weaken a non-null one, and a
named type is accepted when it is the same type, an object member of the expected union, or an
object or interface that declares it implements the expected interface. When the implementing
field is deprecated, the interface field must also be deprecated; interface-only deprecation is
permitted. An unknown or wrong-kind interface reference is reported by the type-reference check,
so the compatibility check skips it.

A circular input-object reference is refused only when every edge of the cycle is a required
singular reference: an input field whose type is outer non-null, contains no list wrapper
anywhere, and has no default value. A nullable reference, a list-wrapped reference even when its
outer type is non-null such as `[T!]!`, and a non-null reference with a default value all break
the cycle, because such a field can be omitted or given an empty list, so a finite value remains
constructible.

A directive application attached to a type-system site is checked against its effective
directive definition: the schema's declared definition when it declares one under that name, and
the specification's built-in directive definitions otherwise. A directive whose effective
definition omits the site's location is refused, and a non-repeatable directive applied more than
once at the same site is refused. An application whose name has neither a declared nor a built-in
definition is not refused here. Every site that carries attached directives is checked: the
schema definition, each type definition, field definition, argument definition, input-field
definition, enum value, and directive definition. Arguments of a field or directive definition are
checked at the argument-definition location, and an input object's fields at the input-field
location.

A type-system directive application's arguments are checked against that same effective
definition, uniformly for built-in and declared directives. An argument name the definition does
not declare is refused, a repeated argument name is refused, an argument the definition requires
(non-null type without a default value) is refused when the application omits it, and a constant
literal whose type is incompatible with the declared argument type is refused. An argument value
that contains a variable anywhere is not type-checked here: an applied directive's argument is an
executable value rather than a schema default, and variable compatibility belongs to executable
document validation. Placement and repetition errors precede argument errors, and both precede the
input-cycle error in `Schema.errors`.

The checks are pure and total, and they depend only on the schema model.
-/

namespace GraphQL.Schema

open GraphQL.Language (Argument Directive TypeRef Value)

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

/-- A way in which an object or interface fails to implement a declared interface. -/
inductive InterfaceImplementationReason where
  /-- The implementer does not declare an interface that the implemented interface inherits. -/
  | missingInheritedInterface (interfaceName : String)
  /-- The implementer has no field with the interface field's name. -/
  | missingField (fieldName : String)
  /-- The implementer's field has no argument with the interface field argument's name. -/
  | missingArgument (fieldName argumentName : String)
  /-- The implementer's argument type reference differs from the interface field argument's. -/
  | incompatibleArgumentType (fieldName argumentName : String)
  /-- The implementer's field adds a required argument the interface field does not declare.
  An argument is required when it is non-null and has no default value. -/
  | requiredExtraArgument (fieldName argumentName : String)
  /-- The implementer's field return type is not equal to or a subtype of the interface
  field's return type. -/
  | incompatibleReturnType (fieldName : String)
  /-- The implementer's field is deprecated but the interface field is not. Interface-only
  deprecation is permitted. -/
  | missingDeprecation (fieldName : String)
deriving Repr, BEq

/-- Why a type-system directive application is refused. -/
inductive DirectiveApplicationReason where
  /-- The directive's effective definition does not list the site's location. -/
  | misplaced
  /-- The directive is non-repeatable and is applied more than once at the same site. -/
  | repeated
deriving Repr, BEq

/-- Why an argument of a type-system directive application is refused. -/
inductive DirectiveArgumentReason where
  /-- The directive's effective definition declares no argument with this name. -/
  | unknown
  /-- The application supplies the same argument name more than once. -/
  | duplicate
  /-- The directive's effective definition declares this argument as required, and the
  application omits it. -/
  | missingRequired
  /-- The supplied constant literal is incompatible with the argument's declared type. -/
  | incompatibleType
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
  /-- An object or interface does not correctly implement a declared interface, for
  `reason`. -/
  | interfaceIncompatibility (typeName interfaceName : String)
      (reason : InterfaceImplementationReason)
  /-- An input value's default references a variable, but a schema default must be
  constant. -/
  | nonConstantDefault (name : String)
  /-- A directive application at a type-system site is refused: the directive's effective
  definition omits the site's location, or the directive is non-repeatable and applied more than
  once at the same site. -/
  | directiveApplication (name : String) (location : DirectiveLocation)
      (reason : DirectiveApplicationReason)
  /-- An argument of a directive application at a type-system site is refused: the effective
  definition does not declare the argument, the application repeats it, omits a required
  argument, or supplies a constant literal incompatible with its declared type. -/
  | directiveArgument (name argumentName : String) (reason : DirectiveArgumentReason)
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

/-- The number of interface names the schema's interface definitions declare, which bounds the
work of walking inherited interfaces. -/
private def interfaceEdgeCount (schema : Schema) : Nat :=
  schema.types.foldl
    (fun total definition =>
      match definition with
      | .interface interfaceDefinition => total + interfaceDefinition.interfaces.length
      | _ => total)
    0

/-- The interfaces that `name` inherits, directly or through another interface, in declaration
order without repeats. The interface itself is not included. The walk keeps a visited list and
a fuel bound covering every interface declaration, so it terminates on any schema, including one
whose interfaces name each other cyclically. Only a declared interface contributes an inherited
name; an undeclared or wrong-kind name is left to the type-reference check, which reports it on
the interface that declares it. -/
private def inheritedInterfaceNames (schema : Schema) (name : String) : List String :=
  go (2 * interfaceEdgeCount schema + 1) [name]
    (match schema.findType name with
     | some (.interface definition) => definition.interfaces
     | _ => [])
where
  go : Nat → List String → List String → List String
    | 0, _, _ => []
    | _, _, [] => []
    | fuel + 1, visited, candidate :: rest =>
      match schema.findType candidate with
      | some (.interface definition) =>
        if visited.contains candidate then
          go fuel visited rest
        else
          candidate :: go fuel (candidate :: visited) (definition.interfaces ++ rest)
      | _ => go fuel visited rest

/-- Whether a field carries a `@deprecated` directive application. Deprecation is a directive
application on the field, not a separate model field. -/
private def fieldIsDeprecated (field : FieldDefinition) : Bool :=
  field.directives.any fun directive => directive.name == "deprecated"

/-- Whether an input value is required: its type is non-null and it supplies no default value.
A nullable argument, or a non-null argument with a constant default, is optional. -/
private def argumentIsRequired (argument : InputValueDefinition) : Bool :=
  match argument.typeRef with
  | .nonNull _ => argument.defaultValue.isNone
  | _ => false

/-- Whether the named type `actual` is equal to or a subtype of the named type `implemented`:
the same type, an object member of a union, or an object or interface that declares it
implements the expected interface. -/
private def isOutputSubtype (schema : Schema) (actual implemented : String) : Bool :=
  if actual == implemented then
    true
  else
    match schema.findType actual, schema.findType implemented with
    | some (.object _), some (.union unionDefinition) =>
      unionDefinition.members.contains actual
    | some (.object objectDefinition), some (.interface _) =>
      objectDefinition.interfaces.contains implemented
    | some (.interface interfaceDefinition), some (.interface _) =>
      interfaceDefinition.interfaces.contains implemented
    | _, _ => false

/-- Whether `actual` is equal to or covariant with `implemented`: a non-null actual type may
strengthen a nullable implemented type but a nullable actual type may not weaken a non-null
implemented type; lists keep their shape and their item types are compared recursively; and
named types compare by subtype. -/
private def compatibleReturnType (schema : Schema) : TypeRef → TypeRef → Bool
  | .nonNull actual, .nonNull implemented =>
    compatibleReturnType schema actual implemented
  | .nonNull actual, implemented =>
    compatibleReturnType schema actual implemented
  | .list actualItem, .list implementedItem =>
    compatibleReturnType schema actualItem implementedItem
  | .list _, _ => false
  | _, .list _ => false
  | .named actual, .named implemented => isOutputSubtype schema actual implemented
  | _, _ => false

/-- The argument incompatibilities of `actualField` against `implementedField`, in interface
argument declaration order: a missing same-named argument, or one whose type reference differs.
Then, in the implementer's argument order, each extra argument that is required. Extra nullable
or defaulted arguments are accepted. -/
private def argumentCompatibilityErrors
    (typeName interfaceName fieldName : String)
    (actualField implementedField : FieldDefinition) : List SchemaError :=
  let declared :=
    implementedField.arguments.filterMap fun implementedArgument =>
      match actualField.arguments.find? (fun actualArgument =>
          actualArgument.name == implementedArgument.name) with
      | none =>
        some (.interfaceIncompatibility typeName interfaceName
          (.missingArgument fieldName implementedArgument.name))
      | some actualArgument =>
        if actualArgument.typeRef == implementedArgument.typeRef then
          none
        else
          some (.interfaceIncompatibility typeName interfaceName
            (.incompatibleArgumentType fieldName implementedArgument.name))
  let extra :=
    actualField.arguments.filterMap fun actualArgument =>
      if implementedField.arguments.any (fun implementedArgument =>
          implementedArgument.name == actualArgument.name) then
        none
      else if argumentIsRequired actualArgument then
        some (.interfaceIncompatibility typeName interfaceName
          (.requiredExtraArgument fieldName actualArgument.name))
      else
        none
  declared ++ extra

/-- The incompatibilities of the implementer's same-named field against one interface field: a
missing field, then its argument incompatibilities, then return-type covariance, then the
deprecation direction. When the implementing field is deprecated, the interface field must also
be deprecated; interface-only deprecation is accepted. -/
private def fieldCompatibilityErrors
    (schema : Schema) (typeName interfaceName : String)
    (actualFields : List FieldDefinition) (implementedField : FieldDefinition) :
    List SchemaError :=
  match actualFields.find? (fun actualField => actualField.name == implementedField.name) with
  | none =>
    [.interfaceIncompatibility typeName interfaceName (.missingField implementedField.name)]
  | some actualField =>
    let argumentErrors :=
      argumentCompatibilityErrors typeName interfaceName implementedField.name actualField
        implementedField
    let returnErrors :=
      if compatibleReturnType schema actualField.typeRef implementedField.typeRef then
        []
      else
        [.interfaceIncompatibility typeName interfaceName
          (.incompatibleReturnType implementedField.name)]
    let deprecationErrors :=
      if fieldIsDeprecated actualField && !fieldIsDeprecated implementedField then
        [.interfaceIncompatibility typeName interfaceName
          (.missingDeprecation implementedField.name)]
      else
        []
    argumentErrors ++ returnErrors ++ deprecationErrors

/-- The incompatibilities of one implementer against its declared interfaces, in declaration
order: for each declared interface, the inherited interfaces it does not also declare, then its
fields in declaration order. A declared interface that is undeclared or not an interface is
skipped, because the type-reference check reports it. -/
private def implementationCompatibilityErrors
    (schema : Schema) (typeName : String) (interfaces : List String)
    (fields : List FieldDefinition) : List SchemaError :=
  interfaces.flatMap fun interfaceName =>
    match schema.findType interfaceName with
    | some (.interface interfaceDefinition) =>
      let inheritedErrors :=
        (inheritedInterfaceNames schema interfaceName).filterMap fun inheritedName =>
          if interfaces.contains inheritedName then
            none
          else
            some (.interfaceIncompatibility typeName interfaceName
              (.missingInheritedInterface inheritedName))
      let fieldErrors :=
        interfaceDefinition.fields.flatMap fun implementedField =>
          fieldCompatibilityErrors schema typeName interfaceName fields implementedField
      inheritedErrors ++ fieldErrors
    | _ => []

/-- The interface-compatibility errors of one type definition. Only an object or interface can
implement an interface; every other definition kind contributes none. -/
private def typeDefinitionCompatibilityErrors (schema : Schema) :
    TypeDefinition → List SchemaError
  | .object definition =>
    implementationCompatibilityErrors schema definition.name definition.interfaces
      definition.fields
  | .interface definition =>
    implementationCompatibilityErrors schema definition.name definition.interfaces
      definition.fields
  | _ => []

/-- The interface-compatibility errors of a schema, in declaration order: each object and
interface definition contributes the incompatibilities of its declared interfaces, and each
interface contributes its inherited-interface and field issues in that interface's declaration
order. -/
def Schema.interfaceCompatibilityErrors (schema : Schema) : List SchemaError :=
  schema.types.flatMap (typeDefinitionCompatibilityErrors schema)

/-- Whether every object and interface correctly implements each interface it declares. -/
def Schema.interfacesCompatible (schema : Schema) : Bool :=
  schema.interfaceCompatibilityErrors.isEmpty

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

/-- The number of constructors in a type reference. -/
private def typeRefSize : TypeRef → Nat
  | .named _ => 1
  | .list element => 1 + typeRefSize element
  | .nonNull inner => 1 + typeRefSize inner

mutual

/-- The number of constructors in a value, including nested list elements and object fields. -/
private def valueNodeCount : Value → Nat
  | .list values => 1 + valueListCount values
  | .object fields => 1 + objectFieldCount fields
  | _ => 1

/-- The total node count of a list of values. -/
private def valueListCount : List Value → Nat
  | [] => 0
  | value :: rest => valueNodeCount value + valueListCount rest

/-- The total node count of an object literal's field values. -/
private def objectFieldCount : List (String × Value) → Nat
  | [] => 0
  | (_, value) :: rest => valueNodeCount value + objectFieldCount rest

end

/-- Whether every name in a list is distinct. -/
private def namesDistinct : List String → Bool
  | [] => true
  | name :: rest => !rest.contains name && namesDistinct rest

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

/-- Literal compatibility with an explicit step budget. A variable reference is compatible with
any type; variable-bearing values are filtered out before this helper runs, and a nested variable
is accepted here for totality. -/
private def literalCompatibleFuel (schema : Schema) : Nat → TypeRef → Value → Bool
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
      | .nonNull inner => literalCompatibleFuel schema fuel inner value
      | .list inner =>
        match value with
        | .list values =>
          values.all fun element => literalCompatibleFuel schema fuel inner element
        | _ => literalCompatibleFuel schema fuel inner value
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
                | some input => literalCompatibleFuel schema fuel input.typeRef field.2
                | none => false
              let required := definition.inputFields.all fun input =>
                if argumentIsRequired input then names.contains input.name else true
              distinct && known && required
            | _ => false
          | _ => true

/-- Whether `value` is a constant literal compatible with `typeRef`. A value containing a variable
anywhere is accepted unchecked, because an applied directive's argument is an executable value
rather than a schema default. The work is bounded by the value's node count times the largest
type-reference size in the schema, which covers every type constructor a nested input-object
descent can encounter. -/
private def literalCompatible (schema : Schema) (typeRef : TypeRef) (value : Value) : Bool :=
  if containsVariable value then
    true
  else
    let typeBound := max (typeRefSize typeRef) (schemaTypeRefBound schema)
    literalCompatibleFuel schema (valueNodeCount value * typeBound + 1) typeRef value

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

/-- The directive sites of one field definition: the field's own applications at the
field-definition location, then its arguments in declaration order at the argument-definition
location. -/
private def fieldDirectiveSites (field : FieldDefinition) :
    List (DirectiveLocation × List Directive) :=
  (.fieldDefinition, field.directives) ::
    field.arguments.map fun argument => (.argumentDefinition, argument.directives)

/-- The directive sites of one type definition, in declaration order: the definition's own
applications at its kind's location, then its contained sites. -/
private def typeDefinitionDirectiveSites :
    TypeDefinition → List (DirectiveLocation × List Directive)
  | .scalar definition =>
    [(.scalar, definition.directives)]
  | .object definition =>
    (.object, definition.directives) :: definition.fields.flatMap fieldDirectiveSites
  | .interface definition =>
    (.interface, definition.directives) :: definition.fields.flatMap fieldDirectiveSites
  | .union definition =>
    [(.union, definition.directives)]
  | .enum definition =>
    (.enum, definition.directives) ::
      definition.values.map fun value => (.enumValue, value.directives)
  | .inputObject definition =>
    (.inputObject, definition.directives) ::
      definition.inputFields.map fun input => (.inputFieldDefinition, input.directives)

/-- The directive sites of one directive definition: its own attached applications at the
directive-definition location, then its arguments in declaration order at the
argument-definition location. -/
private def directiveDefinitionDirectiveSites (definition : DirectiveDefinition) :
    List (DirectiveLocation × List Directive) :=
  (.directiveDefinition, definition.directives) ::
    definition.arguments.map fun argument => (.argumentDefinition, argument.directives)

/-- Every type-system directive site of a schema, paired with its location, in declaration order:
the schema definition's own applications, then each type definition's sites, then each directive
definition's sites. -/
private def directiveSites (schema : Schema) :
    List (DirectiveLocation × List Directive) :=
  [(.schema, schema.directives)] ++
    schema.types.flatMap typeDefinitionDirectiveSites ++
    schema.directiveDefinitions.flatMap directiveDefinitionDirectiveSites

/-- The directive-application errors at one site, in declared order: a resolved directive whose
effective definition omits `location`, then a resolved non-repeatable directive whose name was
already applied earlier at the same site. An application whose name has no effective definition
contributes no error. -/
private def directiveApplicationsAt
    (schema : Schema) (location : DirectiveLocation) (directives : List Directive) :
    List SchemaError :=
  go [] directives
where
  /-- Walk the attached applications, reporting each resolved application's location and
  repeat errors in declaration order. -/
  go : List String → List Directive → List SchemaError
    | _, [] => []
    | seen, directive :: rest =>
      let here :=
        match effectiveDirectiveDefinition schema directive.name with
        | none => []
        | some definition =>
          let locationErrors :=
            if definition.locations.contains location then
              []
            else
              [SchemaError.directiveApplication directive.name location .misplaced]
          let repeatErrors :=
            if !definition.repeatable && seen.contains directive.name then
              [SchemaError.directiveApplication directive.name location .repeated]
            else
              []
          locationErrors ++ repeatErrors
      here ++ go (directive.name :: seen) rest

/-- The directive-application errors of a schema, in declaration order: the schema definition's
own applications, then each type definition's sites, then each directive definition's sites. -/
def Schema.directiveApplicationErrors (schema : Schema) : List SchemaError :=
  (directiveSites schema).flatMap fun (location, directives) =>
    directiveApplicationsAt schema location directives

/-- Whether every type-system directive application resolves to an effective definition that
lists its site's location and, when non-repeatable, is applied at most once at that site. -/
def Schema.directiveApplicationsWellFormed (schema : Schema) : Bool :=
  schema.directiveApplicationErrors.isEmpty

/-- The argument errors of one directive application against its effective definition: missing
required arguments in the definition's argument order, then supplied-argument errors in the
application's argument order — for each supplied argument, an undeclared name, a duplicate
occurrence, and a constant literal incompatible with the declared type. A duplicate occurrence is
reported once and its literal is not checked; an undeclared argument has no declared type. -/
private def directiveApplicationArgumentErrors
    (schema : Schema) (name : String) (definition : DirectiveDefinition)
    (arguments : List Argument) : List SchemaError :=
  let missing :=
    definition.arguments.filterMap fun declared =>
      if argumentIsRequired declared &&
          !arguments.any (fun supplied => supplied.name == declared.name) then
        some (.directiveArgument name declared.name .missingRequired)
      else
        none
  let supplied := go [] arguments
  missing ++ supplied
where
  go : List String → List Argument → List SchemaError
    | _, [] => []
    | seen, argument :: rest =>
      let declared? := definition.arguments.find? fun declared =>
        declared.name == argument.name
      let unknownErrors :=
        match declared? with
        | none => [.directiveArgument name argument.name .unknown]
        | some _ => []
      let duplicate := seen.contains argument.name
      let duplicateErrors :=
        if duplicate then
          [.directiveArgument name argument.name .duplicate]
        else
          []
      let typeErrors :=
        match declared? with
        | some declared =>
          if duplicate then
            []
          else if literalCompatible schema declared.typeRef argument.value then
            []
          else
            [.directiveArgument name argument.name .incompatibleType]
        | none => []
      unknownErrors ++ duplicateErrors ++ typeErrors ++ go (argument.name :: seen) rest

/-- The directive-argument errors at one site, in declared application order. -/
private def directiveArgumentsAt
    (schema : Schema) (directives : List Directive) : List SchemaError :=
  directives.flatMap fun directive =>
    match effectiveDirectiveDefinition schema directive.name with
    | none => []
    | some definition =>
      directiveApplicationArgumentErrors schema directive.name definition directive.arguments

/-- The directive-argument errors of a schema, in declaration order over the same type-system
sites as `directiveApplicationErrors`: the schema definition's applications, then each type
definition's sites, then each directive definition's sites. -/
def Schema.directiveArgumentErrors (schema : Schema) : List SchemaError :=
  (directiveSites schema).flatMap fun (_, directives) =>
    directiveArgumentsAt schema directives

/-- Whether every type-system directive application supplies only arguments its effective
definition declares, repeats none, omits no required argument, and gives every constant literal
a value compatible with its declared type. -/
def Schema.directiveArgumentsWellFormed (schema : Schema) : Bool :=
  schema.directiveArgumentErrors.isEmpty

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
type-reference errors, then the interface-compatibility errors, then the duplicate-field errors,
then the constant-default errors, then the directive-application errors, then the
directive-argument errors, then the input-cycle error. -/
def Schema.errors (schema : Schema) : List SchemaError :=
  schema.rootErrors ++ schema.typeReferenceErrors ++ schema.interfaceCompatibilityErrors ++
    schema.duplicateFieldErrors ++ schema.defaultValueErrors ++
    schema.directiveApplicationErrors ++ schema.directiveArgumentErrors ++
    schema.inputCycleErrors

/-- Whether the schema's operation roots, type references, interface implementations, duplicate
field names, constant defaults, directive applications, directive arguments, and input cycles are
well formed. -/
def Schema.wellFormed (schema : Schema) : Bool :=
  schema.errors.isEmpty

end GraphQL.Schema
