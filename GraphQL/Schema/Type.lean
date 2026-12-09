import GraphQL.Language.Ast

/-!
# `GraphQL.Schema.Type`

The schema type model: the definitions a GraphQL schema declares, and the lookups that find
them by name.

A schema holds its type definitions and its directive definitions. A type definition is a
scalar, an object, an interface, a union, an enum, or an input object. An object or an interface
carries the names of the interfaces it implements and its field definitions; a field carries its
argument definitions and its type reference; a union carries the names of its member types; an
enum carries its value definitions; and an input object carries its input-field definitions. A
directive definition carries its argument definitions, whether it is repeatable, the locations
at which it may be applied, and the directive applications attached to it.

A definition carries an optional description, as do fields, arguments, enum values, input
fields, and directive definitions. Directive applications carry no description. The module
reuses `GraphQL.Language.TypeRef` for type references, `GraphQL.Language.Value` for literal
values, and `GraphQL.Language.Directive` for an attached directive application. A default value
is written as a `GraphQL.Language.Value`; that it must be a constant is a well-formedness
question, not a shape one.

A schema carries an optional description, attached directive applications, and the names of its
query, mutation, and subscription root operation types. It preserves custom root names. An
explicit schema definition supplies those roots directly; `Schema.defaultRootOperationTypes`
resolves the GraphQL default root type names `Query`, `Mutation`, and `Subscription` for a
schema whose definition is omitted. That policy yields nothing when the specification forbids
the omission — when the schema has a description or when a type using a default root type name
is not an object type.

The model is pure and total, and it depends only on the language AST.
-/

namespace GraphQL.Schema

open GraphQL.Language (Directive TypeRef Value)

/-- A location at which a directive definition may be applied. The executable-document
locations denote applications in an operation or fragment; the type-system locations denote
applications on a schema definition, its parts, and a directive definition. -/
inductive DirectiveLocation where
  /-- A `query` operation. -/
  | query
  /-- A `mutation` operation. -/
  | mutation
  /-- A `subscription` operation. -/
  | subscription
  /-- A field selection. -/
  | field
  /-- A named fragment definition. -/
  | fragmentDefinition
  /-- A named fragment spread. -/
  | fragmentSpread
  /-- An inline fragment. -/
  | inlineFragment
  /-- A variable definition. -/
  | variableDefinition
  /-- A schema definition. -/
  | schema
  /-- A scalar type definition. -/
  | scalar
  /-- An object type definition. -/
  | object
  /-- A field definition. -/
  | fieldDefinition
  /-- An argument definition of a field or directive. -/
  | argumentDefinition
  /-- An interface type definition. -/
  | interface
  /-- A union type definition. -/
  | union
  /-- An enum type definition. -/
  | enum
  /-- An enum value definition. -/
  | enumValue
  /-- An input object type definition. -/
  | inputObject
  /-- An input-object field definition. -/
  | inputFieldDefinition
  /-- A directive definition. -/
  | directiveDefinition
deriving Repr, BEq, DecidableEq

/-- One input value definition: a field or directive argument, or an input-object field. -/
structure InputValueDefinition where
  /-- The input value's name. -/
  name : String
  /-- The declared type reference. -/
  typeRef : TypeRef
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- The default value, when one was written. It must be a constant. -/
  defaultValue : Option Value := none
  /-- Directive applications attached to the definition. -/
  directives : List Directive := []
deriving Repr, BEq

/-- One field of an object or interface type. -/
structure FieldDefinition where
  /-- The field's name. -/
  name : String
  /-- The declared type reference. -/
  typeRef : TypeRef
  /-- The description preceding the field, when one was written. -/
  description : Option String := none
  /-- The field's argument definitions. -/
  arguments : List InputValueDefinition := []
  /-- Directive applications attached to the field. -/
  directives : List Directive := []
deriving Repr, BEq

/-- One value of an enum type. -/
structure EnumValueDefinition where
  /-- The value's name, such as `ACTIVE`. -/
  name : String
  /-- The description preceding the value, when one was written. -/
  description : Option String := none
  /-- Directive applications attached to the value. -/
  directives : List Directive := []
deriving Repr, BEq

/-- A scalar type definition. -/
structure ScalarTypeDefinition where
  /-- The type's name. -/
  name : String
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- Directive applications attached to the definition. -/
  directives : List Directive := []
deriving Repr, BEq

/-- An object type definition. -/
structure ObjectTypeDefinition where
  /-- The type's name. -/
  name : String
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- The names of the interfaces the object implements. -/
  interfaces : List String := []
  /-- The object's field definitions. -/
  fields : List FieldDefinition := []
  /-- Directive applications attached to the definition. -/
  directives : List Directive := []
deriving Repr, BEq

/-- An interface type definition. -/
structure InterfaceTypeDefinition where
  /-- The type's name. -/
  name : String
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- The names of the interfaces this interface also implements. -/
  interfaces : List String := []
  /-- The interface's field definitions. -/
  fields : List FieldDefinition := []
  /-- Directive applications attached to the definition. -/
  directives : List Directive := []
deriving Repr, BEq

/-- A union type definition. -/
structure UnionTypeDefinition where
  /-- The type's name. -/
  name : String
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- The names of the union's member types, in declared order. -/
  members : List String := []
  /-- Directive applications attached to the definition. -/
  directives : List Directive := []
deriving Repr, BEq

/-- An enum type definition. -/
structure EnumTypeDefinition where
  /-- The type's name. -/
  name : String
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- The enum's value definitions, in declared order. -/
  values : List EnumValueDefinition := []
  /-- Directive applications attached to the definition. -/
  directives : List Directive := []
deriving Repr, BEq

/-- An input object type definition. -/
structure InputObjectTypeDefinition where
  /-- The type's name. -/
  name : String
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- The input object's field definitions. -/
  inputFields : List InputValueDefinition := []
  /-- Directive applications attached to the definition. -/
  directives : List Directive := []
deriving Repr, BEq

/-- A directive definition: where a directive may be applied, what arguments it accepts, and
which directive applications are attached to it. -/
structure DirectiveDefinition where
  /-- The directive's name, without the `@`. -/
  name : String
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- The directive's argument definitions. -/
  arguments : List InputValueDefinition := []
  /-- Whether the directive may be applied more than once at one location. -/
  repeatable : Bool := false
  /-- The locations at which the directive may be applied. -/
  locations : List DirectiveLocation := []
  /-- Directive applications attached to the directive definition, in declared order. -/
  directives : List Directive := []
deriving Repr, BEq

/-- One type definition of a schema, tagged with its kind. -/
inductive TypeDefinition where
  /-- A scalar type definition. -/
  | scalar (definition : ScalarTypeDefinition)
  /-- An object type definition. -/
  | object (definition : ObjectTypeDefinition)
  /-- An interface type definition. -/
  | interface (definition : InterfaceTypeDefinition)
  /-- A union type definition. -/
  | union (definition : UnionTypeDefinition)
  /-- An enum type definition. -/
  | enum (definition : EnumTypeDefinition)
  /-- An input object type definition. -/
  | inputObject (definition : InputObjectTypeDefinition)
deriving Repr, BEq

/-- The declared name of a type definition, whichever kind it is. -/
def TypeDefinition.name : TypeDefinition → String
  | .scalar definition => definition.name
  | .object definition => definition.name
  | .interface definition => definition.name
  | .union definition => definition.name
  | .enum definition => definition.name
  | .inputObject definition => definition.name

/-- Whether a type definition is an object type. Only an object type may be an operation root. -/
def TypeDefinition.isObject : TypeDefinition → Bool
  | .object _ => true
  | _ => false

/-- The root operation type names a schema uses: the required query root and the optional
mutation and subscription roots. -/
structure RootOperationTypes where
  /-- The query root operation type's name. -/
  query : String
  /-- The mutation root operation type's name, when the schema supports mutations. -/
  mutation : Option String := none
  /-- The subscription root operation type's name, when the schema supports subscriptions. -/
  subscription : Option String := none
deriving Repr, BEq

/-- A schema: its description, its attached directive applications, its operation roots, its
type definitions, and its directive definitions. -/
structure Schema where
  /-- The schema definition's description, when one was written. Only an explicit schema
  definition can carry a description; a description also prevents default root-name inference. -/
  description : Option String := none
  /-- The name of the type serving as the query root, when one is supplied. -/
  queryRoot : Option String := none
  /-- The name of the type serving as the mutation root, when one is supplied. -/
  mutationRoot : Option String := none
  /-- The name of the type serving as the subscription root, when one is supplied. -/
  subscriptionRoot : Option String := none
  /-- Directive applications attached to the schema definition, in declared order. -/
  directives : List Directive := []
  /-- The schema's type definitions, in declared order. -/
  types : List TypeDefinition := []
  /-- The schema's directive definitions, in declared order. -/
  directiveDefinitions : List DirectiveDefinition := []
deriving Repr, BEq

/-- The type definition a schema declares under `name`, if it declares one. -/
def Schema.findType (schema : Schema) (name : String) : Option TypeDefinition :=
  schema.types.find? fun definition => definition.name == name

/-- The directive definition a schema declares under `name`, if it declares one. -/
def Schema.findDirectiveDefinition
    (schema : Schema) (name : String) : Option DirectiveDefinition :=
  schema.directiveDefinitions.find? fun definition => definition.name == name

/-- Whether a name is one of GraphQL's default root operation type names. -/
private def isDefaultRootOperationTypeName (name : String) : Bool :=
  name == "Query" || name == "Mutation" || name == "Subscription"

/-- The default root operation type names a schema uses when its schema definition is omitted:
`Query`, and `Mutation` and `Subscription` only when type definitions of those names are
present. Returns nothing when the specification forbids omitting the definition — when the
schema has a description, or when a type using a default root type name is not an object type
and therefore cannot serve as that root.

The caller that omits a schema definition supplies the result as the schema's roots; a caller
that wrote an explicit schema definition uses the roots it parsed instead. -/
def Schema.defaultRootOperationTypes (schema : Schema) : Option RootOperationTypes :=
  if schema.description.isSome then
    none
  else if schema.types.any (fun definition =>
      isDefaultRootOperationTypeName definition.name && !definition.isObject) then
    none
  else
    some
      { query := "Query"
        mutation := if (schema.findType "Mutation").isSome then some "Mutation" else none
        subscription :=
          if (schema.findType "Subscription").isSome then some "Subscription" else none }

end GraphQL.Schema
