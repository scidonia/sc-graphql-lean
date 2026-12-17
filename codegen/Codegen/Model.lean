import GraphQL.Language
import GraphQL.Schema.Type

/-!
# `Codegen.Model`

The code-generation model: one selected query, mutation, or subscription operation — a named
operation chosen from a document that declares named operations, or the sole anonymous operation
selected under a requested name — is normalized into an ordered tree of output shapes, a list
of typed variables, and the operation data the document text is reconstructed from, and only
then rendered as Lean source.

The model keeps the facts the generated code needs:

* an output field records its GraphQL response key, its GraphQL field name, its output shape,
  its presence condition, its preserved directives, and its arguments, so the renderer can emit
  the field's selection with its alias, arguments, and directives as well as decode its response
  value;
* an object shape records its selection entries in order: field entries carrying the field's
  preserved directives for the fields selected directly in the operation, spread entries
  carrying a named fragment spread with its supplied arguments and preserved directives as
  written, and recursive inline-fragment entries carrying their type condition, preserved
  directives, and nested entries, so the renderer can reconstruct the operation's selection
  structure rather than only its expanded fields;
* the operation records its own preserved directives and the fragment definitions its emitted
  spread entries reach, so the rendered document carries the operation directives and the
  parameterized fragment definitions alongside the operation;
* an output shape records the built-in scalar kind, a mapped custom scalar, an enum with its
  declared value list, the id of a nested object shape, the id of an abstract shape carrying the
  response keys its common object emits directly, a list element, or nullability, so the
  renderer can emit `Option`/`Array` types and decoders without looking at the schema again;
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

The supported boundary is one selected query, mutation, or subscription — a named operation
chosen by name from a document that declares named operations, or the sole anonymous operation
selected under a requested name — object selections, selections on
abstract interface and union types, the built-in scalars `String`, `ID`, `Boolean`, `Int`, and
`Float`, custom scalars the caller maps to a Lean type, decoder, and encoder, enums in output
and variables carrying their declared values, nested nullable and list output, response aliases,
inline fragments on compatible types, named fragments on compatible types anywhere in a
selection, parameterized named fragments with argument-bearing spreads (the draft
fragment-arguments proposal, graphql-spec#1081), list and nested variable types over those
scalar leaves, input objects as variables and nested inside input objects, `@include`/`@skip` conditions on
fields, inline fragments, and fragment spreads, and declared or custom directives on operations,
fragment definitions, fields, fragment spreads, and inline fragments. A condition's Boolean
literal resolves at generation time: an excluded selection is dropped from the shape and the
emitted direct selection, and an included selection becomes unconditional with the literal
directive removed from direct emission. Multiple condition directives on one occurrence combine
into a conjunction, and occurrences of one response key merge into a disjunction with an
unconditional occurrence absorbing. A condition on an inline fragment or fragment spread
propagates to the fields it selects, so those fields become conditional in the generated decoder.
Declared or custom directives are preserved verbatim in source order and do not alter the
response shape or the generated decoder. A selection on an abstract interface or union type is
modelled as a common-field shape plus a concrete-specific shape for each selected concrete type,
discriminated by an injected `__typename`; common fields contributed only inside a
directive-bearing covering inline fragment or fragment spread are emitted inside that retained
construct rather than as bare common selections, and directive-bearing constructs nested inside
a narrowing selection of a concrete variant are emitted inside that variant's synthetic inline
fragment from the variant's recorded entries. Directive-bearing covering inline fragments and
spreads retain their nested narrowing entries so those constructs are emitted inside the wrapper,
while narrowing reached under such a wrapper contributes only to the decode shape and does not
emit a bare synthetic variant. Repeated occurrences of one abstract common response key are
recorded with their own preserved directives, so each distinct occurrence is emitted in source
order rather than collapsing onto the merged field's first directives. A query resolves its root
through the schema's query root, a mutation through its mutation root, and a subscription through
its subscription root.

A spread site binds its target fragment's parameters: a supplied literal stays a literal, a
supplied operation variable stays a variable reference, a nested spread forwarding an outer
fragment's parameter propagates the outer binding at the outer spread site, an omitted parameter
takes its declared default, and a parameter with neither is unbound. A parameter reference in a
field argument or a `@skip`/`@include` condition inside the fragment resolves through that
binding: a literal substitutes its value, a literal Boolean condition includes the selected
field, inline fragment, or fragment spread unconditionally or drops it from the shape, and an
operation variable becomes a variable condition on that variable, propagating from an enclosing
inline fragment or fragment spread to the fields it selects. A referenced unbound parameter is
refused with a diagnostic naming the fragment, the parameter, and the spread rather than being
modelled approximately.

Everything outside that boundary is refused with a diagnostic rather than modelled
approximately: an ambiguous operation choice — several anonymous operations, or an anonymous
operation alongside named operations — recursive input objects, unmapped custom scalars,
directives on variable definitions (including fragment parameters), `@include`/`@skip` on an
operation or fragment definition as unsupported placements, `@defer` and `@stream` at any
executable location as shape-changing directives, condition arguments other than one `if` bound
to a Boolean literal or variable reference, a referenced unbound fragment parameter, and a field
selected under different presence conditions with different child selections.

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
`Json → Except DecodeError <leanType>`, an encoder expression of type
`<leanType> → Except String Json`, and an optional Lean module the shared vocabulary imports to
provide those declarations. -/
structure ScalarMapping where
  /-- The custom GraphQL scalar type name. -/
  name : String
  /-- The Lean type expression the generated module uses for this scalar. -/
  leanType : String
  /-- A Lean expression of type `Json → Except DecodeError <leanType>`. -/
  decoder : String
  /-- A Lean expression of type `<leanType> → Except String Json`. -/
  encoder : String
  /-- An optional dotted Lean module name imported by the shared vocabulary module. -/
  importModule : Option String := none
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
  /-- A long-lived subscription operation. -/
  | subscription
deriving Repr, BEq, DecidableEq

/-- The runtime presence condition of one field occurrence: unconditional, one variable-controlled
`@include`/`@skip` atom, the conjunction of atoms from multiple directives on one occurrence, or
the disjunction of conditions merged onto one response key. -/
inductive PresenceCondition where
  /-- The occurrence is unconditional. -/
  | always
  /-- The occurrence is guarded by `@include` or `@skip` on one Boolean variable. -/
  | conditional (directive : String) (conditionVariable : String)
  /-- The conjuncts from multiple condition directives, or from an enclosing condition and the
  selection's own condition. -/
  | all (conditions : List PresenceCondition)
  /-- The disjuncts of occurrences merged onto one response key. -/
  | any (conditions : List PresenceCondition)
deriving Repr, BEq

/-- Whether a presence condition is conditional. -/
def PresenceCondition.isConditional : PresenceCondition → Bool
  | .always => false
  | _ => true

/-- One selection entry of an object shape's selection set: a field entry names a merged output
field by its response key and carries that occurrence's preserved directives, a spread entry
records a named fragment spread with its supplied arguments and preserved directives, and an
inline-fragment entry records its optional type condition, preserved directives, and nested
selection entries. -/
inductive SelectionEntry where
  /-- A field entry, naming an output field by its response key with its preserved directives. -/
  | field (key : String) (directives : List Directive)
  /-- A named fragment spread with its supplied arguments in source order and preserved
  directives. -/
  | spread (fragmentName : String) (arguments : List Argument) (directives : List Directive)
  /-- An inline fragment with its optional type condition, preserved directives, and nested
  selection entries. -/
  | inlineFragment (typeCondition : Option String) (directives : List Directive)
      (entries : Array SelectionEntry)
deriving Repr, BEq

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
  /-- The field occurrence's preserved directives, used by merged-field emission paths. -/
  directives : List Directive := []
deriving Repr, BEq

/-- One object shape: its preorder id, its fields in first-seen response-key order, and the
selection entries the operation document reconstructs from. -/
structure OutputObject where
  /-- The preorder id, rendered as the suffix of `GqlObject_<id>`. -/
  id : Nat
  /-- The object's fields. -/
  fields : Array OutputField
  /-- The selection entries in first-seen order: direct field entries and named spread entries
  as written. -/
  entries : Array SelectionEntry := #[]
deriving Repr, BEq

/-- One selected concrete variant of an abstract shape: its concrete GraphQL type name and the
object shape carrying the fields selected only for that concrete type. -/
structure OutputVariant where
  /-- The concrete GraphQL object type name that this variant's `__typename` names. -/
  typeName : String
  /-- The preorder id of the object shape holding the concrete-specific fields. -/
  specificId : Nat
  /-- Directives attached to this variant's synthetic inline fragment in the emitted document. -/
  directives : List Directive := []
deriving Repr, BEq

/-- One abstract interface or union selection shape: the preorder id of the common object
shape (holding the discriminator `__typename` and the common fields) and the selected concrete
variants in first-seen type order. -/
structure OutputAbstract where
  /-- The preorder id, rendered as the suffix of `GqlAbstract_<id>`. -/
  id : Nat
  /-- The preorder id of the object shape holding the typename and common fields. -/
  commonId : Nat
  /-- The selected concrete variants, in first-seen type order. -/
  variants : Array OutputVariant
  /-- Response keys of the common object shape emitted directly as bare common fields; other
  common fields are contributed only under directive-bearing covering selections and are emitted
  inside those retained selections. -/
  bareKeys : List String := ["__typename"]
  /-- Ordered occurrences of bare common response keys paired with each occurrence's preserved
  directives; repeated keys keep every distinct directive list in source order. -/
  bareOccurrences : List (String × List Directive) := []
  /-- Concrete type names whose synthetic variant inline fragments are emitted at the abstract
  level, in first-seen order; narrowing reached under a directive-bearing covering construct is
  decode-only and emitted through its wrapper, and a narrowing whose selections all resolve away
  leaves only decode fields and no emitted marker. -/
  emittedVariants : List String := []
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
  /-- The requested operation name, used for the namespace, module header, and generated
  identifiers. -/
  name : String
  /-- Whether the operation is a query, a mutation, or a subscription. -/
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
  /-- The fragment definitions the operation reaches, in source order, each spread by the
  emitted document. -/
  fragments : Array FragmentDefinition := #[]
  /-- The operation's own preserved directives, in source order. -/
  directives : List Directive := []
  /-- The operation's declared name in the source document, or `none` when it is anonymous. -/
  declaredName : Option String := none
deriving Repr, BEq

/-! ## Merge state -/

/-- One selection together with whether it is written directly in the operation's selection
context rather than inside a named fragment body. Direct selections become the field and spread
entries the document emits; fragment-body selections contribute to the merged decoding fields. -/
private structure SourcedSelection where
  /-- The selection. -/
  selection : Selection
  /-- Whether the selection is written directly in the operation's selection context. -/
  direct : Bool
deriving Repr, BEq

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
  /-- The first occurrence's preserved directives. -/
  directives : List Directive := []
  /-- The merged child selections, in first-seen order, with their selection context. -/
  children : List SourcedSelection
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

/-- How one fragment parameter is bound at a spread site: a supplied or default literal, an
operation variable, or no value when the spread supplies none and the parameter has no
default. -/
private inductive ParameterBinding where
  /-- A literal value, supplied or declared as the parameter's default. -/
  | literal (value : Value)
  /-- An operation variable reference. -/
  | variable (name : String)
  /-- No value was supplied and the parameter declares no default. -/
  | unbound
deriving Repr, BEq

/-- The parameter bindings in effect while expanding one fragment body, carrying the fragment
and spread names a diagnostic states when a referenced parameter is unbound. -/
private structure ParameterEnvironment where
  /-- The fragment whose body is being expanded. -/
  fragmentName : String := ""
  /-- The spread that entered the fragment. -/
  spreadName : String := ""
  /-- Every parameter of the fragment, in declaration order, with its binding. -/
  bindings : List (String × ParameterBinding) := []
deriving Repr, BEq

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

/-- Combine condition terms into one conjunction, dropping unconditional terms and flattening
nested conjunctions. One remaining term keeps its atom spelling. -/
private def conditionConjunction (conditions : List PresenceCondition) : PresenceCondition :=
  let terms := conditions.flatMap fun condition =>
    match condition with
    | .always => []
    | .all inner => inner
    | condition => [condition]
  match terms with
  | [] => .always
  | [single] => single
  | many => .all many

/-- Combine two conditions into one disjunction, flattening nested disjunctions and keeping
first-seen order without duplicates. An unconditional disjunct absorbs the whole condition. -/
private def conditionDisjunction (existing incoming : PresenceCondition) :
    PresenceCondition :=
  if existing == .always || incoming == .always then .always
  else
    let flatten : PresenceCondition → List PresenceCondition
      | .always => []
      | .any inner => inner
      | condition => [condition]
    let terms := flatten existing ++ flatten incoming
    let unique := terms.foldl (fun accumulated term =>
      if accumulated.contains term then accumulated else accumulated ++ [term]) []
    match unique with
    | [] => .always
    | [single] => single
    | many => .any many

/-- Merge two occurrences of one response key: equal conditions keep their atom, and distinct
conditions combine into a disjunction with an unconditional occurrence absorbing. -/
private def mergeCondition (existing incoming : PresenceCondition) : PresenceCondition :=
  if existing == incoming then existing
  else conditionDisjunction existing incoming

/-- Merge one occurrence into the accumulated fields, keeping first-seen response-key order. -/
private def mergeOne : List MergedField → MergedField → Except String (List MergedField)
  | [], field => .ok [field]
  | existing :: rest, field =>
    if existing.key == field.key then do
      ensure (existing.fieldName == field.fieldName)
        s!"response key {field.key} names both {existing.fieldName} and {field.fieldName}"
      let condition := mergeCondition existing.condition field.condition
      if existing.condition == field.condition then
        .ok ({ existing with children := existing.children ++ field.children } :: rest)
      else do
        ensure (existing.children == field.children)
          s!"response key {field.key} is selected under different presence conditions with different child selections; the conditional children cannot be decoded as required"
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

/-- The diagnostic for a referenced fragment parameter with no binding. -/
private def unboundParameterMessage (env : ParameterEnvironment) (parameterName : String) :
    String :=
  s!"fragment {env.fragmentName} parameter ${parameterName} is unbound at spread {env.spreadName}; supply a value or declare a default"

mutual

/-- Resolve a value written inside a fragment body through the current parameter bindings. A
parameter reference is replaced by its bound literal or operation variable; an unbound reference
is refused with the fragment, parameter, and spread it names. A variable that is not a parameter
of the fragment stays an operation variable. -/
private partial def resolveValue (env : ParameterEnvironment) (value : Value) :
    Except String Value :=
  match value with
  | .variable name =>
    match env.bindings.find? (fun binding => binding.1 == name) with
    | none => .ok value
    | some (_, .literal literal) => .ok literal
    | some (_, .variable variableName) => .ok (.variable variableName)
    | some (_, .unbound) => .error (unboundParameterMessage env name)
  | .list values => do
    let resolved ← resolveValues env values
    .ok (.list resolved)
  | .object fields => do
    let resolved ← resolveObjectFields env fields
    .ok (.object resolved)
  | _ => .ok value

/-- Resolve every value of a list literal. -/
private partial def resolveValues (env : ParameterEnvironment) (values : List Value) :
    Except String (List Value) :=
  match values with
  | [] => .ok []
  | value :: rest => do
    let resolved ← resolveValue env value
    let restResolved ← resolveValues env rest
    .ok (resolved :: restResolved)

/-- Resolve every field value of an object literal. -/
private partial def resolveObjectFields (env : ParameterEnvironment)
    (fields : List (String × Value)) : Except String (List (String × Value)) :=
  match fields with
  | [] => .ok []
  | (name, value) :: rest => do
    let resolved ← resolveValue env value
    let restResolved ← resolveObjectFields env rest
    .ok ((name, resolved) :: restResolved)

end

/-- Resolve an argument list written inside a fragment body. -/
private partial def resolveArguments (env : ParameterEnvironment)
    (arguments : List Argument) : Except String (List Argument) :=
  match arguments with
  | [] => .ok []
  | argument :: rest => do
    let value ← resolveValue env argument.value
    let rest ← resolveArguments env rest
    .ok ({ argument with value := value } :: rest)

/-- The binding one parameter takes at a spread site: a supplied argument resolved through the
enclosing fragment's bindings, the parameter's declared default when nothing is supplied, or an
unbound binding when neither exists. -/
private def bindParameter (env : ParameterEnvironment) (spread : FragmentSpread)
    (parameter : VariableDefinition) : Except String (String × ParameterBinding) := do
  match spread.arguments.find? (fun argument => argument.name == parameter.name) with
  | some argument => do
    let value ← resolveValue env argument.value
    match value with
    | .variable name => .ok (parameter.name, .variable name)
    | value => .ok (parameter.name, .literal value)
  | none =>
    match parameter.defaultValue with
    | some value => .ok (parameter.name, .literal value)
    | none => .ok (parameter.name, .unbound)

/-- The parameter environment a spread's target fragment body expands under. -/
private partial def bindParametersGo (env : ParameterEnvironment) (spread : FragmentSpread) :
    List VariableDefinition → List (String × ParameterBinding) →
    Except String (List (String × ParameterBinding))
  | [], accumulated => .ok accumulated.reverse
  | parameter :: rest, accumulated => do
    let binding ← bindParameter env spread parameter
    bindParametersGo env spread rest (binding :: accumulated)

/-- Bind every declared parameter of a spread's target fragment in declaration order. -/
private def bindParameters (env : ParameterEnvironment) (spread : FragmentSpread)
    (fragment : FragmentDefinition) : Except String ParameterEnvironment := do
  let bindings ← bindParametersGo env spread fragment.parameters []
  .ok { fragmentName := fragment.name, spreadName := spread.name, bindings }

/-- The diagnostic for `@defer` or `@stream`, naming the directive and calling it
shape-changing. -/
private def shapeChangingMessage (name : String) : String :=
  s!"@{name} is a shape-changing directive and is not supported"

/-- Refuse `@defer` and `@stream` anywhere in a directive list. -/
private def ensureNoShapeChangingDirectives (directives : List Directive) :
    Except String Unit :=
  match directives.find? (fun directive =>
    directive.name == "defer" || directive.name == "stream") with
  | some directive => .error (shapeChangingMessage directive.name)
  | none => .ok ()

/-- Refuse `@defer` and `@stream` anywhere in a selection tree, including fields, fragment
spreads, inline fragments, and their nested selection sets. -/
private partial def ensureNoShapeChangingSelections :
    List Selection → Except String Unit
  | [] => .ok ()
  | selection :: rest => do
    match selection with
    | .field _ _ _ directives children => do
      ensureNoShapeChangingDirectives directives
      match children with
      | none => pure ()
      | some nested => ensureNoShapeChangingSelections nested
    | .fragmentSpread spread => ensureNoShapeChangingDirectives spread.directives
    | .inlineFragment _ directives nested => do
      ensureNoShapeChangingDirectives directives
      ensureNoShapeChangingSelections nested
    ensureNoShapeChangingSelections rest

/-- Resolve directives at an operation or fragment-definition placement: `@defer`/`@stream`
are shape-changing refusals, `@include`/`@skip` are unsupported at that placement, and every
other directive is preserved verbatim in source order. -/
private partial def resolveDefinitionDirectives (placement : String) :
    List Directive → List Directive → Except String (List Directive)
  | [], preserved => .ok preserved.reverse
  | directive :: rest, preserved =>
    if directive.name == "defer" || directive.name == "stream" then
      .error (shapeChangingMessage directive.name)
    else if directive.name == "include" || directive.name == "skip" then
      .error s!"@{directive.name} is not supported at the {placement} placement"
    else resolveDefinitionDirectives placement rest (directive :: preserved)

/-- Refuse directives on a variable definition (an operation variable or a fragment parameter):
`@defer`/`@stream` keep the shape-changing refusal, and any other directive keeps the existing
variable-definition refusal. -/
private def checkVariableDefinitionDirectives (name : String)
    (directives : List Directive) : Except String Unit := do
  ensureNoShapeChangingDirectives directives
  ensure directives.isEmpty
    s!"variable ${name} carries a directive; directives on variable definitions are not supported"

/-- Resolve one occurrence's directives in its parameter environment: condition directives
contribute atoms or literal decisions (`@include`/`@skip`), `@defer`/`@stream` are shape-changing
refusals, and all other directives are preserved verbatim in source order without altering the
condition. A parameter bound to an operation variable or a variable reference stays a
variable-controlled atom, a Boolean literal written or bound evaluates at generation time, and
an unbound parameter is refused. The result records the atom terms, the directives preserved for
emission (custom and variable-condition directives, in source order), and whether a literal
excluded the occurrence. -/
private partial def resolveConditionDirectives (label : String) (env : ParameterEnvironment) :
    List Directive → List PresenceCondition → List Directive → Bool →
    Except String (List PresenceCondition × List Directive × Bool)
  | [], terms, preserved, excluded => .ok (terms, preserved, excluded)
  | directive :: rest, terms, preserved, excluded =>
    if directive.name == "defer" || directive.name == "stream" then
      .error (shapeChangingMessage directive.name)
    else if directive.name == "include" || directive.name == "skip" then
      match directive.arguments with
      | [argument] =>
        if argument.name == "if" then
          match argument.value with
          | .variable conditionVariable =>
            match env.bindings.find? (fun binding => binding.1 == conditionVariable) with
            | some (_, .variable variableName) =>
              let resolved : Directive :=
                { name := directive.name
                  arguments := [{ name := "if", value := .variable variableName }] }
              resolveConditionDirectives label env rest
                (terms ++ [.conditional directive.name variableName])
                (preserved ++ [resolved]) excluded
            | some (_, .unbound) =>
              .error (unboundParameterMessage env conditionVariable)
            | some (_, .literal literal) =>
              match literal with
              | .boolean truth =>
                let includeSelection := if directive.name == "include" then truth else !truth
                resolveConditionDirectives label env rest terms preserved
                  (excluded || !includeSelection)
              | _ =>
                .error s!"directive @{directive.name} on {label} requires a Boolean condition"
            | none =>
              resolveConditionDirectives label env rest
                (terms ++ [.conditional directive.name conditionVariable])
                (preserved ++ [directive]) excluded
          | .boolean truth =>
            let includeSelection := if directive.name == "include" then truth else !truth
            resolveConditionDirectives label env rest terms preserved
              (excluded || !includeSelection)
          | _ =>
            .error s!"directive @{directive.name} on {label} requires a Boolean condition"
        else .error s!"directive @{directive.name} on {label} supports only the argument `if`"
      | _ =>
        .error s!"directive @{directive.name} on {label} must carry exactly one `if` argument"
    else
      resolveConditionDirectives label env rest terms (preserved ++ [directive]) excluded

/-- Resolve one occurrence's directives in its parameter environment. A literal-excluded
occurrence yields `none`; otherwise the result is the conjunction of its variable conditions and
the variable-condition directives preserved in source order. -/
private def resolvePresenceCondition (label : String) (env : ParameterEnvironment)
    (directives : List Directive) :
    Except String (Option PresenceCondition × List Directive) := do
  let (terms, preserved, excluded) ←
    resolveConditionDirectives label env directives [] [] false
  if excluded then .ok (none, [])
  else .ok (some (conditionConjunction terms), preserved)

/-- Expand a selection set under a concrete object type into merged fields and selection
entries, following inline and named fragments whose type condition is compatible with that
concrete type. Every selection under `enclosing` inherits that condition as a conjunct. Direct
selections contribute field, spread, and inline-fragment entries; selections inside a named
fragment body contribute only to the merged fields. A named spread's parameters are bound at its
site and propagated when the body forwards a parameter to a nested spread. Fragments that do not
apply to the concrete runtime type are skipped, as GraphQL field collection skips them. `stack`
holds the fragments currently being expanded, so a document with a cycle is refused instead of
recursing without bound. -/
private partial def expandSelections (schema : Schema) (fragments : List FragmentDefinition)
    (stack : List String) (parentType : String) (env : ParameterEnvironment)
    (enclosing : PresenceCondition)
    (accumulated : List MergedField) (entries : Array SelectionEntry)
    (selections : List SourcedSelection) :
    Except String (Array SelectionEntry × List MergedField) :=
  match selections with
  | [] => .ok (entries, accumulated)
  | sourced :: rest =>
    match sourced.selection with
    | .field alias name arguments directives children => do
      let key := alias.getD name
      let (condition?, preserved) ← resolvePresenceCondition key env directives
      match condition? with
      | none =>
        expandSelections schema fragments stack parentType env enclosing accumulated entries rest
      | some ownCondition => do
        let resolvedArguments ← resolveArguments env arguments
        let sourcedChildren := (children.getD []).map fun child =>
          { selection := child, direct := sourced.direct }
        let condition := conditionConjunction [enclosing, ownCondition]
        let entries :=
          if sourced.direct then entries.push (.field key preserved) else entries
        let accumulated ← mergeOne accumulated
          { key := key
            fieldName := name
            arguments := resolvedArguments
            condition := condition
            directives := preserved
            children := sourcedChildren }
        expandSelections schema fragments stack parentType env enclosing accumulated entries rest
    | .inlineFragment typeCondition directives selectionSet => do
      let condition := typeCondition.getD parentType
      let (condition?, preserved) ← resolvePresenceCondition condition env directives
      match condition? with
      | none =>
        expandSelections schema fragments stack parentType env enclosing accumulated entries rest
      | some ownCondition => do
        ensure (isCompositeTypeName schema condition)
          s!"inline fragment type condition {condition} is not a declared composite type"
        if typeSatisfies schema parentType condition then do
          let nested := selectionSet.map fun selection =>
            { selection := selection, direct := sourced.direct }
          let nestedCondition := conditionConjunction [enclosing, ownCondition]
          let (nestedEntries, accumulated) ←
            expandSelections schema fragments stack parentType env nestedCondition accumulated
              #[] nested
          let entries :=
            if sourced.direct && !nestedEntries.isEmpty then
              entries.push (.inlineFragment typeCondition preserved nestedEntries)
            else entries
          expandSelections schema fragments stack parentType env enclosing accumulated entries rest
        else
          expandSelections schema fragments stack parentType env enclosing accumulated entries rest
    | .fragmentSpread spread => do
      let (condition?, preserved) ←
        resolvePresenceCondition spread.name env spread.directives
      match condition? with
      | none =>
        expandSelections schema fragments stack parentType env enclosing accumulated entries rest
      | some ownCondition => do
        ensure (!stack.contains spread.name)
          s!"fragment {spread.name} is spread recursively; a fragment cycle is not supported"
        let fragment ← resolveFragment fragments spread.name
        ensure (isCompositeTypeName schema fragment.typeCondition)
          s!"fragment {fragment.name} has a non-composite type condition {fragment.typeCondition}"
        if typeSatisfies schema parentType fragment.typeCondition then do
          let fragmentEnv ← bindParameters env spread fragment
          let nested := fragment.selectionSet.map fun selection =>
            { selection := selection, direct := false }
          let nestedCondition := conditionConjunction [enclosing, ownCondition]
          let (_, accumulated) ← expandSelections schema fragments (spread.name :: stack)
            parentType fragmentEnv nestedCondition accumulated #[] nested
          let entries :=
            if sourced.direct then
              entries.push (.spread spread.name spread.arguments preserved)
            else entries
          expandSelections schema fragments stack parentType env enclosing accumulated entries rest
        else
          expandSelections schema fragments stack parentType env enclosing accumulated entries rest

/-- The normalized selection of an abstract parent type: merged fields common to every possible
concrete type and, per selected concrete type in first-seen order, the merged fields that apply
only to that concrete type. -/
private structure AbstractSelections where
  /-- The fields common to every concrete type. -/
  common : List MergedField := []
  /-- The concrete-specific fields, keyed by concrete GraphQL type name. -/
  variants : List (String × List MergedField) := []
  /-- Direct occurrences retained for the emitted abstract selection, such as a directive-bearing
  fragment spread or covering inline fragment on the abstract parent, including nested narrowing
  entries inside a retained wrapper. -/
  entries : Array SelectionEntry := #[]
  /-- Directives attached to each concrete variant's synthetic inline fragment, keyed by concrete
  GraphQL type name. -/
  variantDirectives : List (String × List Directive) := []
  /-- Direct selection entries recorded for each concrete variant's specific object shape,
  keyed by concrete GraphQL type name, in first-seen order. -/
  variantEntries : List (String × Array SelectionEntry) := []
  /-- Response keys emitted directly as bare common fields, in first-seen order. -/
  bareKeys : List String := ["__typename"]
  /-- Ordered bare common field occurrences as response key and preserved directives, starting
  with the injected `__typename`. -/
  bareOccurrences : List (String × List Directive) := [("__typename", [])]
  /-- Concrete type names whose synthetic variant inline fragments are emitted at the abstract
  level, in first-seen order. -/
  emittedVariants : List String := []

/-- Record one common response key that has a bare occurrence outside a directive-bearing
covering construct. -/
private def recordBareKey (accumulated : AbstractSelections) (key : String) :
    AbstractSelections :=
  if accumulated.bareKeys.contains key then accumulated
  else { accumulated with bareKeys := accumulated.bareKeys ++ [key] }

/-- Record one bare common field occurrence with the directives preserved on that occurrence. -/
private def recordBareOccurrence (accumulated : AbstractSelections) (key : String)
    (directives : List Directive) : AbstractSelections :=
  { accumulated with bareOccurrences := accumulated.bareOccurrences ++ [(key, directives)] }

/-- Record one concrete type whose synthetic variant inline fragment is emitted at the abstract
level, keeping first-seen order without duplicates. -/
private def recordEmittedVariant (accumulated : AbstractSelections) (typeName : String) :
    AbstractSelections :=
  if accumulated.emittedVariants.contains typeName then accumulated
  else { accumulated with emittedVariants := accumulated.emittedVariants ++ [typeName] }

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

/-- Record the directives attached to one concrete type's synthetic variant inline fragment. -/
private def addVariantDirectives (accumulated : AbstractSelections) (typeName : String)
    (directives : List Directive) : AbstractSelections :=
  if directives.isEmpty then accumulated
  else
    match accumulated.variantDirectives.find? (fun entry => entry.1 == typeName) with
    | none => { accumulated with
        variantDirectives := accumulated.variantDirectives ++ [(typeName, directives)] }
    | some (_, existing) =>
      let merged := directives.foldl (fun accumulated directive =>
        if accumulated.contains directive then accumulated else accumulated ++ [directive])
        existing
      { accumulated with
        variantDirectives := accumulated.variantDirectives.map fun entry =>
          if entry.1 == typeName then (entry.1, merged) else entry }

/-- Merge one concrete type's recorded selection entries into the variant entry list, keeping
first-seen order across narrowing constructs of the same type. -/
private def addVariantEntries (accumulated : AbstractSelections) (typeName : String)
    (entries : Array SelectionEntry) : AbstractSelections :=
  if entries.isEmpty then accumulated
  else
    match accumulated.variantEntries.find? (fun entry => entry.1 == typeName) with
    | none => { accumulated with
        variantEntries := accumulated.variantEntries ++ [(typeName, entries)] }
    | some (_, existing) =>
      { accumulated with
        variantEntries := accumulated.variantEntries.map fun entry =>
          if entry.1 == typeName then (entry.1, existing ++ entries) else entry }

mutual

/-- Expand a selection set under an abstract interface or union parent into common fields and
concrete-specific variants. Fragment selections whose type condition covers the whole abstract
parent stay common; any other compatible fragment is expanded under each concrete type it
matches and contributes that concrete type's variant. Every selection inherits `enclosing` as a
condition conjunct. When `suppressed` is true, common fields are contributed inside a
directive-bearing covering construct and are not recorded as bare common keys. -/
private partial def expandAbstractSelections (schema : Schema)
    (fragments : List FragmentDefinition) (stack : List String) (parentType : String)
    (env : ParameterEnvironment) (enclosing : PresenceCondition) (suppressed : Bool)
    (accumulated : AbstractSelections)
    (selections : List Selection) : Except String AbstractSelections :=
  match selections with
  | [] => .ok accumulated
  | selection :: rest =>
    match selection with
    | .field alias name arguments directives children => do
      let key := alias.getD name
      let (condition?, preserved) ← resolvePresenceCondition key env directives
      match condition? with
      | none =>
        expandAbstractSelections schema fragments stack parentType env enclosing suppressed
          accumulated rest
      | some ownCondition => do
        let resolvedArguments ← resolveArguments env arguments
        let sourcedChildren := (children.getD []).map fun child =>
          { selection := child, direct := false }
        let common ← mergeOne accumulated.common
          { key := key
            fieldName := name
            arguments := resolvedArguments
            condition := conditionConjunction [enclosing, ownCondition]
            directives := preserved
            children := sourcedChildren }
        let accumulated := { accumulated with common }
        let accumulated :=
          if suppressed then accumulated
          else recordBareOccurrence (recordBareKey accumulated key) key preserved
        expandAbstractSelections schema fragments stack parentType env enclosing suppressed
          accumulated rest
    | .inlineFragment typeCondition directives selectionSet => do
      let condition := typeCondition.getD parentType
      let (condition?, preserved) ← resolvePresenceCondition condition env directives
      match condition? with
      | none =>
        expandAbstractSelections schema fragments stack parentType env enclosing suppressed
          accumulated rest
      | some ownCondition => do
        ensure (isCompositeTypeName schema condition)
          s!"inline fragment type condition {condition} is not a declared composite type"
        let coversParent := conditionCoversParent schema parentType condition
        let childSuppressed := suppressed || (coversParent && !preserved.isEmpty)
        let accumulated ← applyAbstractFragment schema fragments stack parentType env condition
          (conditionConjunction [enclosing, ownCondition]) preserved childSuppressed
          selectionSet accumulated
        let accumulated ←
          if !coversParent || preserved.isEmpty then .ok accumulated
          else do
            let nestedEntries ← abstractEntrySelections schema parentType env selectionSet
            if nestedEntries.isEmpty then .ok accumulated
            else .ok { accumulated with
              entries := accumulated.entries.push
                (.inlineFragment typeCondition preserved nestedEntries) }
        expandAbstractSelections schema fragments stack parentType env enclosing suppressed
          accumulated rest
    | .fragmentSpread spread => do
      let (condition?, preserved) ←
        resolvePresenceCondition spread.name env spread.directives
      match condition? with
      | none =>
        expandAbstractSelections schema fragments stack parentType env enclosing suppressed
          accumulated rest
      | some ownCondition => do
        ensure (!stack.contains spread.name)
          s!"fragment {spread.name} is spread recursively; a fragment cycle is not supported"
        let fragment ← resolveFragment fragments spread.name
        ensure (isCompositeTypeName schema fragment.typeCondition)
          s!"fragment {fragment.name} has a non-composite type condition {fragment.typeCondition}"
        let fragmentEnv ← bindParameters env spread fragment
        let coversParent := conditionCoversParent schema parentType fragment.typeCondition
        let childSuppressed := suppressed || (coversParent && !preserved.isEmpty)
        let accumulated ← applyAbstractFragment schema fragments (spread.name :: stack) parentType
          fragmentEnv fragment.typeCondition (conditionConjunction [enclosing, ownCondition])
          preserved childSuppressed fragment.selectionSet accumulated
        let accumulated :=
          if preserved.isEmpty then accumulated
          else { accumulated with
            entries := accumulated.entries.push
              (.spread spread.name spread.arguments preserved) }
        expandAbstractSelections schema fragments stack parentType env enclosing suppressed
          accumulated rest

/-- Apply one inline or named fragment under an abstract parent: a condition covering the parent
stays common, and a narrowing condition contributes its fields to each matching concrete type.
`attachedDirectives` is attached to a narrowing inline fragment's synthetic variants.
`suppressed` is threaded into a covering expansion so directive-bearing covering fields stay out
of the bare-common key set. -/
private partial def applyAbstractFragment (schema : Schema)
    (fragments : List FragmentDefinition) (stack : List String) (parentType : String)
    (env : ParameterEnvironment) (typeCondition : String)
    (enclosing : PresenceCondition) (attachedDirectives : List Directive)
    (suppressed : Bool) (selectionSet : List Selection)
    (accumulated : AbstractSelections) : Except String AbstractSelections :=
  if conditionCoversParent schema parentType typeCondition then
    expandAbstractSelections schema fragments stack parentType env enclosing suppressed accumulated
      selectionSet
  else do
    let possible := possibleTypes schema parentType
    let matching := possible.filter fun typeName =>
      typeSatisfies schema typeName typeCondition
    ensure (!matching.isEmpty)
      s!"a fragment on {typeCondition} selects no concrete type of {parentType}"
    applyAbstractNarrowing schema fragments stack env enclosing matching attachedDirectives
      suppressed selectionSet accumulated

/-- Collect the direct selection entries a covering inline fragment over an abstract parent
preserves when it carries directives, so its retained inline-fragment entry has concrete nested
selections. Every nested inline fragment is retained with its own preserved directives and
entries, including narrowing fragments inside the wrapper; only narrowing reached outside a
directive-bearing wrapper emits a synthetic variant at the abstract level. -/
private partial def abstractEntrySelections (schema : Schema) (parentType : String)
    (env : ParameterEnvironment) (selections : List Selection) :
    Except String (Array SelectionEntry) :=
  match selections with
  | [] => .ok #[]
  | selection :: rest => do
    let head : Option SelectionEntry ← match selection with
      | .field alias name _ directives _ => do
        let key := alias.getD name
        let (condition?, preserved) ← resolvePresenceCondition key env directives
        match condition? with
        | none => pure none
        | some _ => pure (some (.field key preserved))
      | .fragmentSpread spread => do
        let (condition?, preserved) ←
          resolvePresenceCondition spread.name env spread.directives
        match condition? with
        | none => pure none
        | some _ => pure (some (.spread spread.name spread.arguments preserved))
      | .inlineFragment typeCondition directives selectionSet => do
        let condition := typeCondition.getD parentType
        let (condition?, preserved) ← resolvePresenceCondition condition env directives
        match condition? with
        | none => pure none
        | some _ => do
          let nested ← abstractEntrySelections schema parentType env selectionSet
          if nested.isEmpty then pure none
          else pure (some (.inlineFragment typeCondition preserved nested))
    let tail ← abstractEntrySelections schema parentType env rest
    match head with
    | some entry => .ok (#[entry] ++ tail)
    | none => .ok tail

/-- Expand one narrowing fragment's selection set under each concrete type it matches, merging
the resulting fields into that concrete type's variant decode shape. Outside a directive-bearing
covering wrapper, the variant's entries, inline-fragment directives, and emitted-variant marker
are recorded only when the expansion produced entries; under such a wrapper, or when every
selection resolved away, the fields are decode-only. -/
private partial def applyAbstractNarrowing (schema : Schema)
    (fragments : List FragmentDefinition) (stack : List String)
    (env : ParameterEnvironment) (enclosing : PresenceCondition) (types : List String)
    (attachedDirectives : List Directive) (suppressed : Bool)
    (selectionSet : List Selection)
    (accumulated : AbstractSelections) : Except String AbstractSelections :=
  match types with
  | [] => .ok accumulated
  | typeName :: rest => do
    let sourced := selectionSet.map fun selection =>
      { selection := selection, direct := true }
    let (entries, fields) ←
      expandSelections schema fragments stack typeName env enclosing [] #[] sourced
    let accumulated ← addVariantFields accumulated typeName fields
    let accumulated :=
      if suppressed || entries.isEmpty then accumulated
      else
        let accumulated := addVariantEntries accumulated typeName entries
        let accumulated := addVariantDirectives accumulated typeName attachedDirectives
        recordEmittedVariant accumulated typeName
    applyAbstractNarrowing schema fragments stack env enclosing rest attachedDirectives
      suppressed selectionSet accumulated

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
    (children : List SourcedSelection) : Except String (BuildState × OutputShape) :=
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
    (children : List SourcedSelection) (nullable : Bool) :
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
                          arguments := field.arguments
                          directives := field.directives })

/-- Build one object shape from merged fields at its assigned preorder id, building its fields
first so every nested definition precedes the definition that names it. -/
private partial def buildObjectAt (context : Context) (state : BuildState) (typeName : String)
    (id : Nat) (entries : Array SelectionEntry) (merged : List MergedField) :
    Except String (BuildState × Nat) := do
  ensure (!merged.isEmpty) s!"{typeName} is selected with an empty selection set"
  let (state, fields) ← buildFields context { state with nextId := state.nextId + 1 }
    typeName merged #[]
  .ok ({ state with objects := state.objects.push { id, fields, entries } }, id)

/-- Build one object shape: expand its selections, then build it at the next preorder id. -/
private partial def buildObject (context : Context) (state : BuildState) (typeName : String)
    (selections : List SourcedSelection) : Except String (BuildState × Nat) := do
  let (entries, merged) ←
    expandSelections context.schema context.fragments [] typeName {} .always [] #[] selections
  buildObjectAt context state typeName state.nextId entries merged

/-- Build the concrete variant shapes of one abstract selection, in normalized type order. -/
private partial def buildVariants (context : Context) (state : BuildState)
    (variants : List (String × List MergedField))
    (directivesByType : List (String × List Directive))
    (entriesByType : List (String × Array SelectionEntry))
    (accumulated : Array OutputVariant) :
    Except String (BuildState × Array OutputVariant) :=
  match variants with
  | [] => .ok (state, accumulated)
  | (typeName, fields) :: rest => do
    let filtered := fields.filter fun field =>
      !(field.key == "__typename" && field.fieldName == "__typename")
    let specific := if filtered.isEmpty then fields else filtered
    if specific.isEmpty then
      buildVariants context state rest directivesByType entriesByType accumulated
    else do
      let specificId := state.nextId
      let entries :=
        match entriesByType.find? (fun entry => entry.1 == typeName) with
        | some (_, entries) => entries
        | none => #[]
      let (state, specificId) ← buildObjectAt context state typeName specificId entries specific
      let directives :=
        match directivesByType.find? (fun entry => entry.1 == typeName) with
        | some (_, directives) => directives
        | none => []
      let accumulated :=
        accumulated.push { typeName := typeName, specificId := specificId, directives := directives }
      buildVariants context state rest directivesByType entriesByType accumulated

/-- Build one abstract interface or union shape: inject unconditional `__typename` into the
common selection, build the common object shape and each selected concrete variant shape, then
append the abstract definition at its preorder id. -/
private partial def buildAbstract (context : Context) (state : BuildState) (typeName : String)
    (children : List SourcedSelection) : Except String (BuildState × Nat) := do
  ensure (!children.isEmpty) s!"abstract type {typeName} is selected without a selection set"
  let abstractId := state.nextId
  let typenameField : MergedField :=
    { key := "__typename"
      fieldName := "__typename"
      arguments := []
      condition := .always
      children := [] }
  let rawSelections := children.map fun sourced => sourced.selection
  let normalized ← expandAbstractSelections context.schema context.fragments [] typeName {} .always
    false
    { common := [typenameField], variants := [], entries := #[], variantDirectives := [],
      variantEntries := [], bareKeys := ["__typename"],
      bareOccurrences := [("__typename", [])], emittedVariants := [] }
    rawSelections
  let stateAfterId := { state with nextId := abstractId + 1 }
  let (state, commonId) ← buildObjectAt context stateAfterId typeName stateAfterId.nextId
    normalized.entries normalized.common
  let (state, variants) ← buildVariants context state normalized.variants
    normalized.variantDirectives normalized.variantEntries #[]
  let abstract : OutputAbstract :=
    { id := abstractId, commonId, variants, bareKeys := normalized.bareKeys
      bareOccurrences := normalized.bareOccurrences
      emittedVariants := normalized.emittedVariants }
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

/-- The subscription root type name a schema declares, or the default root name it implies. -/
private def subscriptionRoot (schema : Schema) : Except String String :=
  match schema.subscriptionRoot with
  | some name => .ok name
  | none =>
    match schema.defaultRootOperationTypes with
    | some roots =>
      match roots.subscription with
      | some name => .ok name
      | none => .error "the schema declares no subscription root"
    | none => .error "the schema declares no subscription root"

/-- The model operation kind of a parsed operation. -/
private def operationKind (operationType : OperationType) : Except String OperationKind :=
  match operationType with
  | .query => .ok .query
  | .mutation => .ok .mutation
  | .subscription => .ok .subscription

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

/-- Build every input object definition the schema declares, in dependency order, refusing a
recursive input object, an unsupported input type, or an unmapped custom scalar with one
diagnostic. -/
def buildSchemaInputObjects (schema : Schema) (scalarMappings : List ScalarMapping := []) :
    Except String (Array InputObject) := do
  let context : Context := { schema, fragments := [], scalarMappings }
  let definitions := schema.types.filterMap fun definition =>
    match definition with
    | .inputObject inputObject => some inputObject
    | _ => none
  let state ← definitions.foldlM
    (fun state definition => buildInputObject context state definition) {}
  .ok state.inputObjects

/-- One variable's model, or a diagnostic when its declared type or directives are outside the
supported boundary. -/
private def buildVariable (context : Context) (state : InputState)
    (definition : VariableDefinition) : Except String (InputState × InputVariable) := do
  checkVariableDefinitionDirectives definition.name definition.directives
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

/-- Every fragment-spread name in a selection list, including nested fields and inline
fragments, in source order. -/
private partial def selectionSpreadNames : List Selection → List String
  | [] => []
  | .field _ _ _ _ children :: rest =>
    (match children with
     | none => []
     | some inner => selectionSpreadNames inner) ++
      selectionSpreadNames rest
  | .inlineFragment _ _ inner :: rest =>
    selectionSpreadNames inner ++ selectionSpreadNames rest
  | .fragmentSpread spread :: rest =>
    spread.name :: selectionSpreadNames rest

/-- Every fragment name one selection entry spreads, including spreads nested inside
inline-fragment entries, in source order. -/
private partial def entrySpreadNames : SelectionEntry → List String
  | .field _ _ => []
  | .spread fragmentName _ _ => [fragmentName]
  | .inlineFragment _ _ entries => entries.toList.flatMap entrySpreadNames

/-- Every fragment name the operation's selection entries spread, in source order. -/
private def emittedSpreadNames (objects : Array OutputObject) : List String :=
  objects.toList.flatMap fun object =>
    object.entries.toList.flatMap entrySpreadNames

/-- The transitive closure of fragment names reached from the emitted spreads, in first-seen
order. -/
private partial def reachableFragmentNames (fragments : List FragmentDefinition) :
    List String → List String → List String
  | [], seen => seen
  | name :: rest, seen =>
    if seen.contains name then
      reachableFragmentNames fragments rest seen
    else
      match fragments.find? (fun fragment => fragment.name == name) with
      | none => reachableFragmentNames fragments rest seen
      | some fragment =>
        reachableFragmentNames fragments
          (selectionSpreadNames fragment.selectionSet ++ rest) (seen ++ [name])

/-- The fragment definitions the emitted document reaches, in document order. Every definition
returned is the target of a spread in the emitted operation or in another returned definition. -/
private def reachedFragmentDefinitions (fragments : List FragmentDefinition)
    (spreadNames : List String) : List FragmentDefinition :=
  let reached := reachableFragmentNames fragments spreadNames []
  fragments.filter fun fragment => reached.contains fragment.name

/-- Whether a string is a GraphQL name: `[_A-Za-z][_0-9A-Za-z]*`, non-empty. -/
private def isGraphQLName (value : String) : Bool :=
  match value.toList with
  | [] => false
  | first :: rest =>
    (first == '_' || ('a' <= first && first <= 'z') || ('A' <= first && first <= 'Z')) &&
      rest.all fun char =>
        char == '_' || ('a' <= char && char <= 'z') || ('A' <= char && char <= 'Z') ||
          ('0' <= char && char <= '9')

/-- Select the operation a parsed document supplies under a requested name: the sole operation
when the document declares one (matching a declared name, or accepting an anonymous operation
under a GraphQL requested name), or the named operation whose declared name equals the requested
name when the document declares several named operations. An ambiguous anonymous choice is
refused. -/
private def selectOperation (operations : List OperationDefinition) (name : String) :
    Except String OperationDefinition := do
  match operations with
  | [] => .error "the document declares no operation"
  | [operation] =>
    match operation.name with
    | some operationName =>
      ensure (operationName == name) s!"the operation is named {operationName}, not {name}"
      .ok operation
    | none => .ok operation
  | _ =>
    let anonymousCount := operations.countP fun operation => operation.name.isNone
    if anonymousCount == operations.length then
      .error "the document declares more than one anonymous operation; one anonymous operation alone is supported"
    else if anonymousCount > 0 then
      .error "the document declares an anonymous operation alongside named operations; one anonymous operation alone, or named operations selected by name, is supported"
    else
      match operations.find? (fun operation => operation.name == some name) with
      | some operation => .ok operation
      | none => .error s!"the document declares no operation named {name}"

/-- Build the model of the selected operation in a parsed document. -/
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
  let operation ← selectOperation operations name
  let kind ← operationKind operation.operationType
  let operationName ← match operation.name with
    | some operationName => .ok operationName
    | none =>
      ensure (isGraphQLName name)
        s!"the operation is anonymous; the requested operation name {name} is not a GraphQL name"
      .ok name
  let operationDirectives ←
    resolveDefinitionDirectives "operation" operation.directives []
  let fragmentNames := fragments.map (fun fragment => fragment.name)
  ensure (fragmentNames.eraseDups.length == fragmentNames.length)
    "the document declares a fragment name more than once"
  ensureNoShapeChangingSelections operation.selectionSet
  for fragment in fragments do
    let _ ← resolveDefinitionDirectives "fragment definition" fragment.directives []
    ensureNoShapeChangingSelections fragment.selectionSet
    for parameter in fragment.parameters do
      checkVariableDefinitionDirectives parameter.name parameter.directives
  let context : Context := { schema, fragments, scalarMappings }
  let (inputState, variables) ←
    buildVariables context {} operation.variableDefinitions []
  let variableNames := variables.map (fun input => input.name)
  ensure (variableNames.eraseDups.length == variableNames.length)
    "the operation declares a variable name more than once"
  let rootName ← match kind with
    | .query => queryRoot schema
    | .mutation => mutationRoot schema
    | .subscription => subscriptionRoot schema
  let rootSelections := operation.selectionSet.map fun selection =>
    { selection := selection, direct := true }
  let (state, root) ← buildObject context {} rootName rootSelections
  let reachedFragments :=
    reachedFragmentDefinitions fragments (emittedSpreadNames state.objects)
  .ok { name := operationName
        operationType := kind
        root := root
        objects := state.objects
        variables := variables.toArray
        inputObjects := inputState.inputObjects
        abstracts := state.abstracts
        fragments := reachedFragments.toArray
        directives := operationDirectives
        declaredName := operation.name }

end Codegen
