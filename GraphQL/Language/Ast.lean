/-!
The GraphQL executable-document AST.

The tree is structural: an operation names its type, its variable definitions,
its directives, and a selection set; a selection is a field, a fragment spread,
or an inline fragment; and a value distinguishes variables, scalar literals,
lists, and objects. Type references are named, list, or non-null.

A fragment definition may declare parameters after its name, and a fragment
spread may supply arguments after the fragment name. This is the draft
fragment-arguments proposal (graphql-spec#1081), outside every released
edition; the parameter grammar is the same as that of an operation's variable
definition.

A selection set is a list of selections. An operation or fragment always has
one (possibly empty, printed `{}`); a field has `none` when it has no nested
selection set and `some []` when it has an empty one. A field selection carries
its alias, name, arguments, directives, and nested set directly, and an inline
fragment carries its optional type condition, directives, and selection set.

Two kinds of spelling are deliberately absent. Nodes carry no source positions,
and a block string is stored only as its decoded value, so two sources that
differ in layout or block-string spelling produce the same tree. An integer or
float literal keeps its written spelling, which is the value a GraphQL AST
needs for an exact print; the parser has already checked that spelling against
the `IntValue` or `FloatValue` grammar, and the printer emits it unchanged.
-/
namespace GraphQL.Language

/-- The three operation types of an executable document. -/
inductive OperationType where
  /-- A read-only operation. -/
  | query
  /-- A write operation. -/
  | mutation
  /-- A long-lived subscription operation. -/
  | subscription
deriving Repr, DecidableEq

/-- A GraphQL type reference, as it appears in a variable definition. -/
inductive TypeRef where
  /-- A named type, such as `Int`. -/
  | named (name : String)
  /-- A list type, such as `[Int]`. The element may itself be non-null. -/
  | list (element : TypeRef)
  /-- A non-null type, such as `Int!` or `[Int]!`. -/
  | nonNull (inner : TypeRef)
deriving Repr, DecidableEq

/-- A GraphQL value: a variable, a literal, a list, or an object. -/
inductive Value where
  /-- A variable reference, written `$name`; `name` excludes the `$`. -/
  | variable (name : String)
  /-- An integer literal, kept as its checked spelling. -/
  | int (text : String)
  /-- A float literal, kept as its checked spelling. -/
  | float (text : String)
  /-- A string literal's decoded value. -/
  | string (value : String)
  /-- A boolean literal. -/
  | boolean (value : Bool)
  /-- The null literal. -/
  | null
  /-- An enum literal, such as `RED`. -/
  | enum (name : String)
  /-- A list literal. -/
  | list (values : List Value)
  /-- An object literal, whose fields are name and value pairs in source order. -/
  | object (fields : List (String × Value))
deriving Repr, BEq

/-- One field of an object literal. -/
abbrev ObjectField := String × Value

/-- One argument of a field, directive, or fragment spread. -/
structure Argument where
  /-- The argument name. -/
  name : String
  /-- The argument value. -/
  value : Value
deriving Repr, BEq

/-- A directive application, such as `@include(if: $flag)`. -/
structure Directive where
  /-- The directive name, without the `@`. -/
  name : String
  /-- The directive's arguments. Empty when none were written. -/
  arguments : List Argument
deriving Repr, BEq

/-- One entry of an operation's variable-definition list or a fragment
definition's parameter list; the written grammar is the same in both. -/
structure VariableDefinition where
  /-- The variable name, without the `$`. -/
  name : String
  /-- The declared type. -/
  typeRef : TypeRef
  /-- The default value, when one was written. -/
  defaultValue : Option Value
  /-- Directives on the variable definition. -/
  directives : List Directive
deriving Repr, BEq

/-- A named fragment spread. A spread may supply arguments to the fragment's
parameters under the draft fragment-arguments proposal (graphql-spec#1081),
outside every released edition. -/
structure FragmentSpread where
  /-- The fragment name, without the `...`. -/
  name : String
  /-- Arguments supplied to the fragment's parameters, in source order. Empty
  when none were written. -/
  arguments : List Argument := []
  /-- Directives on the spread. -/
  directives : List Directive
deriving Repr, BEq

/-- One selection of a selection set. -/
inductive Selection where
  /-- A field selection: optional alias, name, arguments, directives, and an
  optional nested selection set. -/
  | field (alias : Option String) (name : String) (arguments : List Argument)
      (directives : List Directive) (selectionSet : Option (List Selection))
  /-- A named fragment spread. -/
  | fragmentSpread (spread : FragmentSpread)
  /-- An inline fragment: optional type condition, directives, and the
  fragment's selection set. -/
  | inlineFragment (typeCondition : Option String) (directives : List Directive)
      (selectionSet : List Selection)
deriving Repr, BEq

/-- A selection set: its selections in source order. -/
abbrev SelectionSet := List Selection

/-- An operation definition. A shorthand selection set is stored as a `query`
operation with no name, variables, or directives. -/
structure OperationDefinition where
  /-- The operation type. -/
  operationType : OperationType
  /-- The operation name, when one was written. -/
  name : Option String
  /-- The variable definitions, in source order. -/
  variableDefinitions : List VariableDefinition
  /-- The operation's directives. -/
  directives : List Directive
  /-- The operation's selection set. -/
  selectionSet : SelectionSet
deriving Repr, BEq

/-- A fragment definition. A definition may declare parameters after its name
under the draft fragment-arguments proposal (graphql-spec#1081), outside every
released edition. -/
structure FragmentDefinition where
  /-- The fragment name. -/
  name : String
  /-- The parameter definitions, in source order. Empty when none were written. -/
  parameters : List VariableDefinition := []
  /-- The type condition's type name. -/
  typeCondition : String
  /-- The fragment's directives. -/
  directives : List Directive
  /-- The fragment's selection set. -/
  selectionSet : SelectionSet
deriving Repr, BEq

/-- One definition of a document. -/
inductive Definition where
  /-- An operation definition. -/
  | operation (definition : OperationDefinition)
  /-- A fragment definition. -/
  | fragment (definition : FragmentDefinition)
deriving Repr, BEq

/-- A parsed executable document. The parser admits at least one definition. -/
structure Document where
  /-- The definitions, in source order. -/
  definitions : List Definition
deriving Repr, BEq

end GraphQL.Language
