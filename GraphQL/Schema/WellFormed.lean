import GraphQL.Schema.Type

/-!
# `GraphQL.Schema.WellFormed`

Well-formedness checks for a constructed schema. This module currently checks the schema's
operation roots: a schema must supply a query root, each supplied root must name a declared
object type, and the supplied roots must name distinct types. A mutation or subscription root
may be absent.

The checks are pure and total, and they depend only on the schema model.
-/

namespace GraphQL.Schema

/-- One of a schema's three operation roots. -/
inductive RootOperation where
  /-- The query root. -/
  | query
  /-- The mutation root. -/
  | mutation
  /-- The subscription root. -/
  | subscription
deriving Repr, BEq

/-- A reason a schema's operation roots are not well formed. -/
inductive SchemaError where
  /-- The schema supplies no query root operation type. -/
  | missingQueryRoot
  /-- A supplied root names a type that is not a declared object type. -/
  | rootIsNotObject (operation : RootOperation) (name : String)
  /-- Two supplied roots name the same type. -/
  | rootsAreNotDistinct (operation : RootOperation) (other : RootOperation) (name : String)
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

end GraphQL.Schema
