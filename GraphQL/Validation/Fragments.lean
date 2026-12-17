import GraphQL.Language
import GraphQL.Schema.Type
import GraphQL.Schema.WellFormed
import GraphQL.Validation.Fields
import GraphQL.Validation.Coercion

/-!
# `GraphQL.Validation.Fragments`

Fragment validation of a located executable document against a schema.

The validator walks the document and checks the rules that concern fragments:

* a fragment definition's type condition and every inline fragment's type
  condition must name a declared object, interface, or union type;
* every named and inline spread must be possible: the possible types of its
  type condition and of its static parent type must intersect. An untyped
  inline fragment inherits its enclosing static parent as its condition, so it
  is still checked and is refused when an abstract parent has no possible
  object type. An interface target that implements the parent interface is the
  specification's narrow exception to the intersection rule;
* fragment definitions have unambiguous names, every named spread resolves to
  a definition, and every definition is the target of at least one spread
  anywhere in the document, whether or not an operation reaches that spread;
* a named spread's supplied arguments match the target fragment's parameters:
  every required parameter is supplied, every supplied name is a declared
  parameter and appears once, and every supplied value is compatible with the
  parameter's declared type;
* every declared fragment parameter is referenced in its fragment body by a
  field argument, a directive, or a spread's forwarded argument;
* the fragment-spread graph is acyclic; a cycle is reported at the spread that
  closes it, including cycles beneath field and inline-fragment selections and
  cycles among definitions no operation reaches;
* a selection set whose static parent type does not resolve is still walked:
  each inline fragment's condition is checked for validity, a valid condition
  becomes the static parent of its set, and applicability and merge checks are
  skipped where no type resolves;
* fields that share a response key through a fragment or inline-fragment
  contribution merge under the specification's pair and nested-selection
  rules. Each side of a comparison keeps its own fragment provenance through
  nested comparisons, and a fragment definition's body is walked under that
  fragment's origin, so a conflict inside a fragment-contributed composite
  field stays attributed to the fragment. A conflict between selections that
  no fragment or inline fragment reaches is left to
  `GraphQL.Validation.Fields`.

Every reported error carries the typed rule, its subject, and the source
position of the occurrence from the located document. A position lookup that
does not resolve for a path the traversal generated is reported as a distinct
location-path failure rather than as a rule error, so a rule error never
carries a fabricated position. The failure type is the one
`GraphQL.Validation.Fields` defines, so a caller that composes the validation
layers compares a single failure shape.

The validator is pure and total. Fragment expansion is bounded by the document
it walks: a selection set expands each named fragment at most once, so the
number of occurrences collected from a node cannot exceed the document's
selection count. Merge comparisons carry an equality key for the pairs already
compared, so a reference graph that is not acyclic does not repeat a
comparison. The bounds below are derived from the document's size and cannot
truncate a reachable occurrence; they exist to make the recursive definitions
structurally total.
-/

namespace GraphQL.Validation

open GraphQL.Language
open GraphQL.Schema

/-! ## Result types -/

/-- The fragment-validation rule that rejected a document. -/
inductive FragmentRule where
  /-- A fragment or inline-fragment type condition is not a declared composite
  schema type. -/
  | typeCondition
  /-- A spread's type condition and static parent type are not applicable to
  one another. -/
  | spreadPossible
  /-- Two fragment definitions share a name. -/
  | fragmentNameUnique
  /-- A named fragment spread has no definition in the document. -/
  | spreadTargetExists
  /-- A fragment definition is not the target of any spread in the document. -/
  | fragmentUsed
  /-- The fragment-spread graph contains a cycle. -/
  | fragmentCycle
  /-- Fragment-contributed fields sharing a response key do not merge. -/
  | fieldMerge
  /-- A fragment spread supplies an argument that names no declared parameter of
  the target fragment. -/
  | spreadArgumentExists
  /-- A fragment spread supplies the same argument name more than once. -/
  | duplicateSpreadArgument
  /-- A fragment spread omits a required parameter of its target fragment. -/
  | requiredParameter
  /-- A supplied argument value is not coercible to the parameter's declared type. -/
  | spreadArgumentType
  /-- A declared fragment parameter is never referenced in its fragment body. -/
  | unusedParameter
deriving Repr, BEq, DecidableEq

/-- One fragment form on the path from a definition's selection set to a field
occurrence. A chain is written outermost first, so a field reached through a
named fragment's inline fragment carries both forms, and a field checked in a
fragment definition's own body begins the chain with that fragment. -/
inductive FragmentOrigin where
  /-- The occurrence was reached through a named fragment: its definition body,
  entered either by walking the definition or by following a spread to it. -/
  | namedFragment (name : String)
  /-- The occurrence was reached through an inline fragment, whose condition is
  absent when the fragment wrote none. -/
  | inlineFragment (typeCondition : Option String)
deriving Repr, BEq, DecidableEq

/-- The subject a fragment-validation rule rejected. -/
inductive FragmentErrorSubject where
  /-- A named fragment definition, for a definition-scoped rejection. -/
  | fragmentDefinition (name : String)
  /-- A named fragment spread, for a spread-scoped rejection. -/
  | fragmentSpread (name : String)
  /-- An inline fragment; the condition is absent when the fragment wrote none. -/
  | inlineFragment (typeCondition : Option String)
  /-- A field occurrence that participates in a fragment-driven merge conflict:
  its response key and, for each side of the comparison, the fragment origin
  chain by which the side was reached. A side written directly in an
  operation's selection set carries the empty chain. -/
  | field (responseKey : String) (firstOrigin secondOrigin : List FragmentOrigin)
  /-- A declared fragment parameter, named by its fragment and its own name. -/
  | fragmentParameter (fragmentName parameterName : String)
deriving Repr, DecidableEq

/-- One fragment-validation rejection: a typed rule, its subject, and the
exact position of the occurrence in the located document. -/
structure FragmentError where
  /-- The rule that rejected the occurrence. -/
  rule : FragmentRule
  /-- What the rule rejected. -/
  subject : FragmentErrorSubject
  /-- The position of the occurrence's first token. -/
  position : SourcePosition
deriving Repr, DecidableEq

/-- One spread that closes a cycle in the document's fragment-spread graph. -/
private structure FragmentCycle where
  /-- The name of the fragment definition whose body contains the spread. -/
  fragmentName : String
  /-- The structural path of the closing spread. -/
  path : List LocationStep

/-! ## Schema and type helpers -/

/-- Whether `name` is one of the specification's built-in scalar type names.
The schema model leaves those names undeclared, so the validator recognizes
them directly. -/
private def isBuiltinScalarName (name : String) : Bool :=
  name == "Int" || name == "Float" || name == "String" || name == "Boolean" || name == "ID"

/-- The named type a type reference ultimately names. -/
private def namedTypeOf : TypeRef → String
  | .named name => name
  | .list element => namedTypeOf element
  | .nonNull inner => namedTypeOf inner

/-- How a type reference behaves as a field output type. -/
private inductive OutputShape where
  /-- A scalar or enum type. -/
  | leaf
  /-- An object, interface, or union type. -/
  | composite
  /-- A type the schema does not declare, or a declaration not valid in an
  output position. -/
  | unknown
deriving BEq

/-- The output shape a type reference has after unwrapping its list and
non-null wrappers. -/
private def outputShape (schema : Schema) : TypeRef → OutputShape
  | .nonNull inner => outputShape schema inner
  | .list element => outputShape schema element
  | .named name =>
    if isBuiltinScalarName name then
      .leaf
    else
      match schema.findType name with
      | some (.scalar _) => .leaf
      | some (.enum _) => .leaf
      | some (.object _) => .composite
      | some (.interface _) => .composite
      | some (.union _) => .composite
      | _ => .unknown

/-- Whether `name` is the declared name of an object type. -/
private def isObjectTypeName (schema : Schema) (name : String) : Bool :=
  match schema.findType name with
  | some (.object _) => true
  | _ => false

/-- Whether `name` is the declared name of an object, interface, or union
type, the kinds a fragment type condition may name. -/
private def isCompositeTypeName (schema : Schema) (name : String) : Bool :=
  match schema.findType name with
  | some (.object _) => true
  | some (.interface _) => true
  | some (.union _) => true
  | _ => false

/-- The field definition of the meta-field `__typename`, which every
composite type carries. -/
private def typenameFieldDefinition : FieldDefinition :=
  { name := "__typename", typeRef := .nonNull (.named "String") }

/-- The field definition a selection's name resolves to on `parentType`, if
any. `__typename` resolves on every composite type; an object or interface
resolves its declared fields; a union resolves only `__typename`. -/
private def fieldDefinitionFor
    (schema : Schema) (parentType : String) (fieldName : String) : Option FieldDefinition :=
  if fieldName == "__typename" then
    if isCompositeTypeName schema parentType then
      some typenameFieldDefinition
    else
      none
  else
    match schema.findType parentType with
    | some (.object definition) =>
      definition.fields.find? fun field => field.name == fieldName
    | some (.interface definition) =>
      definition.fields.find? fun field => field.name == fieldName
    | _ => none

/-- The response key of a field selection: its alias when written, otherwise
its name. -/
private def responseKeyOf (alias : Option String) (name : String) : String :=
  match alias with
  | some alias => alias
  | none => name

/-- The named type of a composite output type reference, when it has one. -/
private def compositeReturnName (schema : Schema) (typeRef : TypeRef) : Option String :=
  match outputShape schema typeRef with
  | .composite => some (namedTypeOf typeRef)
  | _ => none

/-! ## Possible types -/

/-- Whether `target` is reached from one of `interfaces` by following the
`implements` clauses of interface definitions. `visited` prevents a cycle in
the interface declarations from repeating work. -/
private def interfaceReaches
    (schema : Schema) (target : String) : Nat → List String → List String → Bool
  | 0, _, _ => false
  | _, _, [] => false
  | fuel + 1, visited, name :: rest =>
    if name == target then
      true
    else if visited.contains name then
      interfaceReaches schema target fuel visited rest
    else
      match schema.findType name with
      | some (.interface definition) =>
        interfaceReaches schema target fuel (name :: visited)
          (rest ++ definition.interfaces.filter fun next =>
            !visited.contains next && !rest.contains next)
      | _ =>
        interfaceReaches schema target fuel (name :: visited) rest

/-- Whether a type that declares `interfaces` implements `target`, directly
or through an interface that itself implements `target`. -/
private def declaresInterface
    (schema : Schema) (interfaces : List String) (target : String) : Bool :=
  interfaceReaches schema target
    (interfaces.length + schema.types.length + 1) [] interfaces

/-- The possible object types of a named schema type: an object is its own
possible type, an interface's possible types are the declared objects that
implement it, and a union's possible types are its declared members. A name
the schema does not declare as a composite type has no possible types. -/
private def possibleTypes (schema : Schema) (typeName : String) : List String :=
  match schema.findType typeName with
  | some (.object _) => [typeName]
  | some (.interface _) =>
    schema.types.filterMap fun definition =>
      match definition with
      | .object objectDefinition =>
        if declaresInterface schema objectDefinition.interfaces typeName then
          some objectDefinition.name
        else
          none
      | _ => none
  | some (.union unionDefinition) => unionDefinition.members
  | _ => []

/-- The specification's narrow interface exception: an interface type may be
spread into an interface scope when it implements that interface, even when no
concrete object witnesses the intersection. -/
private def interfaceSpreadException
    (schema : Schema) (parentType conditionType : String) : Bool :=
  match schema.findType parentType, schema.findType conditionType with
  | some (.interface _), some (.interface conditionDefinition) =>
    declaresInterface schema conditionDefinition.interfaces parentType
  | _, _ => false

/-- Whether a condition's possible types intersect the static parent's, or the
interface-implementation exception applies. -/
private def spreadPossible (schema : Schema) (parentType conditionType : String) : Bool :=
  let conditionPossible := possibleTypes schema conditionType
  (possibleTypes schema parentType).any (fun name => conditionPossible.contains name) ||
    interfaceSpreadException schema parentType conditionType

/-! ## Positions -/

/-- The captured position of a structural path, or a distinct failure when the
located document holds none. -/
private def positionAt (located : LocatedDocument) (path : List LocationStep) :
    Except LocationPathFailure SourcePosition :=
  match located.positionAt? path with
  | some position => .ok position
  | none => .error ⟨path⟩

/-! ## Document structure -/

/-- The number of selection occurrences in a selection set, including nested
field and inline-fragment selections. -/
private def selectionCount : List Selection → Nat
  | [] => 0
  | .field _ _ _ _ none :: rest => 1 + selectionCount rest
  | .field _ _ _ _ (some inner) :: rest => 1 + selectionCount inner + selectionCount rest
  | .inlineFragment _ _ inner :: rest => 1 + selectionCount inner + selectionCount rest
  | .fragmentSpread _ :: rest => 1 + selectionCount rest

/-- The number of selection occurrences in one definition. -/
private def definitionSelectionCount : Definition → Nat
  | .operation operation => selectionCount operation.selectionSet
  | .fragment fragment => selectionCount fragment.selectionSet

/-- The number of selection occurrences in a document. -/
private def documentSelectionCount (document : Document) : Nat :=
  document.definitions.foldl
    (fun total definition => total + definitionSelectionCount definition) 0

/-- The fragment definitions of a document, paired with their definition
index. -/
private def fragmentDefinitions (document : Document) : List (Nat × FragmentDefinition) :=
  go 0 document.definitions
where
  go : Nat → List Definition → List (Nat × FragmentDefinition)
    | _, [] => []
    | index, definition :: rest =>
      match definition with
      | .fragment fragment => (index, fragment) :: go (index + 1) rest
      | .operation _ => go (index + 1) rest

/-- The fragment definition a document declares under `name`, if any. -/
private def findFragment (fragments : List (Nat × FragmentDefinition)) (name : String) :
    Option (Nat × FragmentDefinition) :=
  fragments.find? fun entry => entry.2.name == name

/-! ## Direct spreads and the fragment-spread graph -/

/-- One direct named-fragment spread occurrence, in source order. -/
private structure SpreadOccurrence where
  /-- The definition index that contains the spread. -/
  definitionIndex : Nat
  /-- The name the spread targets. -/
  targetName : String
  /-- The structural path of the spread. -/
  path : List LocationStep
deriving Repr, DecidableEq

/-- The selections of a set, paired with the structural path each occupies. -/
private def selectionTasks (selectionSetPath : List LocationStep)
    (selectionSet : List Selection) : List (List LocationStep × Selection) :=
  go 0 selectionSet
where
  go : Nat → List Selection → List (List LocationStep × Selection)
    | _, [] => []
    | index, selection :: rest =>
      (selectionSetPath ++ [.selection index], selection) :: go (index + 1) rest

/-- Every named spread directly contained in a selection set, in source order,
descending through field and inline-fragment selections but not through a
spread's target definition. -/
private def selectionSpreads :
    Nat → List (List LocationStep × Selection) → List (String × List LocationStep)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, (path, selection) :: rest =>
    match selection with
    | .field _ _ _ _ none => selectionSpreads fuel rest
    | .field _ _ _ _ (some inner) =>
      selectionSpreads fuel (selectionTasks (path ++ [.selectionSet]) inner ++ rest)
    | .inlineFragment _ _ inner =>
      selectionSpreads fuel (selectionTasks (path ++ [.selectionSet]) inner ++ rest)
    | .fragmentSpread spread => (spread.name, path) :: selectionSpreads fuel rest

/-- Every named spread directly contained in one definition. -/
private def definitionSpreads (index : Nat) : Definition → List SpreadOccurrence
  | .operation operation =>
    let tasks :=
      selectionTasks [.definition index, .selectionSet] operation.selectionSet
    (selectionSpreads (selectionCount operation.selectionSet + 1) tasks).map
      fun entry => ⟨index, entry.1, entry.2⟩
  | .fragment fragment =>
    let tasks :=
      selectionTasks [.definition index, .selectionSet] fragment.selectionSet
    (selectionSpreads (selectionCount fragment.selectionSet + 1) tasks).map
      fun entry => ⟨index, entry.1, entry.2⟩

/-- Every direct named spread in the document, in definition and source
order. -/
private def documentSpreads (document : Document) : List SpreadOccurrence :=
  go 0 document.definitions
where
  go : Nat → List Definition → List SpreadOccurrence
    | _, [] => []
    | index, definition :: rest =>
      definitionSpreads index definition ++ go (index + 1) rest

/-- The graph nodes of an indexed fragment list: definition index and name. -/
private def fragmentNodesOf (fragments : List (Nat × FragmentDefinition)) :
    List (Nat × String) :=
  fragments.map fun entry => (entry.1, entry.2.name)

/-- The fragment definitions of a document as graph nodes. -/
private def fragmentNodes (document : Document) : List (Nat × String) :=
  fragmentNodesOf (fragmentDefinitions document)

/-- The direct spread edges whose source is one of `fragments`: source
definition index, target name, and the spread's structural path. -/
private def fragmentEdgesOf (fragments : List (Nat × FragmentDefinition))
    (spreads : List SpreadOccurrence) :
    List (Nat × String × List LocationStep) :=
  let fragmentIndices := fragments.map fun entry => entry.1
  spreads.filterMap fun occurrence =>
    if fragmentIndices.contains occurrence.definitionIndex then
      some (occurrence.definitionIndex, occurrence.targetName, occurrence.path)
    else
      none

/-- The direct spread edges of a document whose source is a fragment
definition. -/
private def fragmentEdges (document : Document) :
    List (Nat × String × List LocationStep) :=
  fragmentEdgesOf (fragmentDefinitions document) (documentSpreads document)

/-- The spread edges whose source is `index`. -/
private def fragmentEdgesFor (edges : List (Nat × String × List LocationStep))
    (index : Nat) : List (String × List LocationStep) :=
  edges.filterMap fun edge =>
    match edge with
    | (source, target, path) => if source == index then some (target, path) else none

/-- The name of the fragment definition at `index`, or the empty string when
no definition occupies it. -/
private def fragmentNameAt (nodes : List (Nat × String)) (index : Nat) : String :=
  match nodes.find? (fun node => node.1 == index) with
  | some node => node.2
  | none => ""

/-- The traversal state of the fragment-spread graph search: the definitions
on the current path, the definitions already finished, and the cycle closures
found so far. -/
private structure CycleSearch where
  /-- The definitions on the current traversal path. -/
  grey : List Nat
  /-- The definitions whose subtrees have been fully explored. -/
  black : List Nat
  /-- The cycle closures found so far, in discovery order. -/
  cycles : List FragmentCycle

mutual

/-- Explore the fragment at `index` for cycle closures. A grey target closes a
cycle; a black target was already explored and cannot close a new one. -/
private def cycleVisit (nodes : List (Nat × String))
    (edges : List (Nat × String × List LocationStep)) :
    Nat → Nat → CycleSearch → CycleSearch
  | 0, _, search => search
  | fuel + 1, index, search =>
    if search.grey.contains index || search.black.contains index then
      search
    else
      let search := { search with grey := index :: search.grey }
      let search :=
        cycleVisitEdges nodes edges fuel (fragmentEdgesFor edges index) search index
      { search with grey := search.grey.erase index, black := index :: search.black }

/-- Explore the spread edges of one fragment, reporting each edge whose target
is on the current traversal path. -/
private def cycleVisitEdges (nodes : List (Nat × String))
    (edges : List (Nat × String × List LocationStep)) :
    Nat → List (String × List LocationStep) → CycleSearch → Nat → CycleSearch
  | 0, _, search, _ => search
  | _, [], search, _ => search
  | fuel + 1, (target, path) :: rest, search, sourceIndex =>
    match nodes.find? (fun node => node.2 == target) with
    | none => cycleVisitEdges nodes edges fuel rest search sourceIndex
    | some node =>
      if search.grey.contains node.1 then
        let cycle : FragmentCycle :=
          { fragmentName := fragmentNameAt nodes sourceIndex
            path := path }
        cycleVisitEdges nodes edges fuel rest
          { search with cycles := search.cycles ++ [cycle] } sourceIndex
      else if search.black.contains node.1 then
        cycleVisitEdges nodes edges fuel rest search sourceIndex
      else
        cycleVisitEdges nodes edges fuel rest
          (cycleVisit nodes edges fuel node.1 search) sourceIndex

end

/-- The cycle closures of a spread graph, given its nodes and edges. The search
starts at every node, so a cycle among definitions that no operation reaches is
reported. -/
private def cyclesFrom (nodes : List (Nat × String))
    (edges : List (Nat × String × List LocationStep)) : List FragmentCycle :=
  let fuel := nodes.length + edges.length + 1
  let initial : CycleSearch := { grey := [], black := [], cycles := [] }
  let search := nodes.foldl
    (fun search node => cycleVisit nodes edges fuel node.1 search) initial
  search.cycles

/-- The spreads that close a cycle in the document's fragment-spread graph, in
discovery order. -/
private def fragmentCycles (document : Document) : List FragmentCycle :=
  cyclesFrom (fragmentNodes document) (fragmentEdges document)

/-- Whether the document's fragment-spread graph is acyclic. -/
def fragmentGraphAcyclic (document : Document) : Bool :=
  (fragmentCycles document).isEmpty

/-! ## Merged fields -/

/-- A field occurrence collected for merge checking, carrying the static
parent type it was resolved against, its structural position, and the fragment
forms by which it was reached. -/
private structure MergedField where
  /-- The response key the occurrence contributes. -/
  responseKey : String
  /-- The field name without an alias. -/
  fieldName : String
  /-- The supplied arguments. -/
  arguments : List Argument
  /-- The static parent type the field was resolved against. -/
  parentType : Option String
  /-- The resolved field output type, when the field resolves. -/
  returnType : Option TypeRef
  /-- The field's own selection set, when written. -/
  selectionSet : Option (List Selection)
  /-- The structural path of the field occurrence. -/
  path : List LocationStep
  /-- The fragment forms by which the occurrence was reached, outermost
  first. A direct occurrence carries the empty chain. -/
  origins : List FragmentOrigin

/-- A field occurrence with its resolved output type. -/
private def mergedField
    (schema : Schema) (parentType : Option String) (path : List LocationStep)
    (origins : List FragmentOrigin)
    (alias : Option String) (name : String) (arguments : List Argument)
    (selectionSet : Option (List Selection)) : MergedField :=
  { responseKey := responseKeyOf alias name
    fieldName := name
    arguments := arguments
    parentType := parentType
    returnType :=
      match parentType with
      | some parent => (fieldDefinitionFor schema parent name).map fun field => field.typeRef
      | none => none
    selectionSet := selectionSet
    path := path
    origins := origins }

/-- The selections of a set, paired with the static parent type, structural
path, and fragment origin chain each selection occupies. -/
private def pendingSelections
    (origin : List FragmentOrigin) (parentType : Option String)
    (selectionSetPath : List LocationStep) (selectionSet : List Selection) :
    List (Option String × List LocationStep × List FragmentOrigin × Selection) :=
  go 0 selectionSet
where
  go : Nat →
      List Selection →
      List (Option String × List LocationStep × List FragmentOrigin × Selection)
    | _, [] => []
    | index, selection :: rest =>
      (parentType, selectionSetPath ++ [.selection index], origin, selection) ::
        go (index + 1) rest

/-- Collect the field occurrences of a selection set for merge checking, each
with the fragment origin chain by which it was reached. Inline fragments
contribute with their type condition as static parent and append their form to
the chain; named fragments are expanded with their definition's type condition
and structural path and append the fragment to the chain. The chain names the
fragment whether the body is entered by walking its definition or by following
a spread, so both routes attribute a conflict to the same fragment. A fragment name is
expanded at most once per collection, so an unresolved or cyclic reference
does not repeat work or prevent termination. -/
private def collectFields
    (schema : Schema) (fragments : List (Nat × FragmentDefinition))
    (fuel : Nat) (origin : List FragmentOrigin)
    (parentType : Option String) (selectionSetPath : List LocationStep)
    (selectionSet : List Selection) : List MergedField :=
  go fuel []
    (pendingSelections origin parentType selectionSetPath selectionSet) []
where
  go : Nat → List String →
      List (Option String × List LocationStep × List FragmentOrigin × Selection) →
      List MergedField → List MergedField
    | 0, _, _, accumulated => accumulated.reverse
    | _, _, [], accumulated => accumulated.reverse
    | fuel + 1, visited, (parent, path, occurrenceOrigin, selection) :: rest, accumulated =>
      match selection with
      | .field alias name arguments _ selectionSet =>
        go fuel visited rest
          (mergedField schema parent path occurrenceOrigin alias name arguments selectionSet ::
            accumulated)
      | .inlineFragment typeCondition _ inner =>
        let nestedParent :=
          match typeCondition with
          | some name => some name
          | none => parent
        go fuel visited
          (pendingSelections
            (occurrenceOrigin ++ [.inlineFragment typeCondition])
            nestedParent (path ++ [.selectionSet]) inner ++ rest)
          accumulated
      | .fragmentSpread spread =>
        if visited.contains spread.name then
          go fuel visited rest accumulated
        else
          match findFragment fragments spread.name with
          | none => go fuel visited rest accumulated
          | some (index, fragment) =>
            go fuel (spread.name :: visited)
              (pendingSelections
                (occurrenceOrigin ++ [.namedFragment spread.name])
                (some fragment.typeCondition)
                [.definition index, .selectionSet] fragment.selectionSet ++ rest)
              accumulated

/-- Value equality with an explicit step budget. -/
private def valueEqualFuel : Nat → Value → Value → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    match a, b with
    | .variable left, .variable right => left == right
    | .int left, .int right => left == right
    | .float left, .float right => left == right
    | .string left, .string right => left == right
    | .boolean left, .boolean right => left == right
    | .null, .null => true
    | .enum left, .enum right => left == right
    | .list left, .list right =>
      left.length == right.length &&
        (left.zip right).all fun pair => valueEqualFuel fuel pair.1 pair.2
    | .object left, .object right =>
      left.length == right.length &&
        left.all fun entry =>
          match right.find? (fun other => other.1 == entry.1) with
          | some other => valueEqualFuel fuel entry.2 other.2
          | none => false
    | _, _ => false

mutual

/-- The number of constructors in a value, including nested list elements and
object fields. -/
private def valueNodeCount : Value → Nat
  | .list values => 1 + valueListCount values
  | .object fields => 1 + objectFieldCount fields
  | _ => 1

private def valueListCount : List Value → Nat
  | [] => 0
  | value :: rest => valueNodeCount value + valueListCount rest

private def objectFieldCount : List (String × Value) → Nat
  | [] => 0
  | (_, value) :: rest => valueNodeCount value + objectFieldCount rest

end

/-- Whether two values are equal for field merging: object-literal fields
compare without regard to order, list elements keep their order, and variable
references compare by name. The step budget is bounded by the sizes of the two
values, which bound the number of descent steps. -/
private def valueEqual (a b : Value) : Bool :=
  valueEqualFuel (valueNodeCount a + valueNodeCount b + 1) a b

/-- Whether two argument lists are equal for field merging: same names with
equal values, without regard to order. -/
private def argumentsEqual (a b : List Argument) : Bool :=
  a.length == b.length && a.all fun argument =>
    match b.find? (fun other => other.name == argument.name) with
    | some other => valueEqual argument.value other.value
    | none => false

/-- Whether two output type references have the same response shape at their
wrappers and at any leaf type. A pair of composite named types returns true
here because its nested selections are compared separately. -/
private def wrapperShapeCompatible (schema : Schema) : TypeRef → TypeRef → Bool
  | .nonNull a, .nonNull b => wrapperShapeCompatible schema a b
  | .nonNull _, _ => false
  | _, .nonNull _ => false
  | .list a, .list b => wrapperShapeCompatible schema a b
  | .list _, _ => false
  | _, .list _ => false
  | .named a, .named b =>
    match outputShape schema (.named a), outputShape schema (.named b) with
    | .composite, .composite => true
    | .leaf, .leaf => a == b
    | .unknown, .unknown => a == b
    | _, _ => false

/-- Whether two field occurrences are on different object parent types and
therefore mutually exclusive. -/
private def mutuallyExclusive (schema : Schema) (a b : MergedField) : Bool :=
  match a.parentType, b.parentType with
  | some aParent, some bParent =>
    aParent != bParent && isObjectTypeName schema aParent && isObjectTypeName schema bParent
  | _, _ => false

/-- The agreements a merge comparison requires of a pair of field occurrences
sharing a response key. Distinct object parent types are mutually exclusive, so
such a pair must agree only on response shape; every other pair must also agree
on field name and arguments. -/
private inductive MergeCheck where
  /-- Field name, arguments, and response shape, with full recursion into the
  pair's nested selections. -/
  | full
  /-- Response shape only, with response-shape recursion into the pair's
  nested selections. -/
  | shapeOnly

/-- Whether a pair of field occurrences sharing a response key disagrees at
this level under `check`: a response-shape disagreement always, and a field-name
or argument difference only when `check` is full and the parents are not
mutually exclusive. Nested composite selections are checked separately. The
pair is ignored when either field did not resolve, because field existence
already reports it. -/
private def pairConflict (schema : Schema) (check : MergeCheck) (a b : MergedField) : Bool :=
  match a.returnType, b.returnType with
  | some aType, some bType =>
    let namingConflict :=
      match check with
      | .shapeOnly => false
      | .full =>
        if mutuallyExclusive schema a b then
          false
        else
          a.fieldName != b.fieldName || !argumentsEqual a.arguments b.arguments
    namingConflict || !wrapperShapeCompatible schema aType bType
  | _, _ => false

/-- The field occurrences to compare when two same-keyed composite fields'
selections are merged. Each side keeps its own fragment origin chain, so a
conflict found at the nested level still records the fragment forms that
contributed either side. -/
private def nestedMergeFields
    (schema : Schema) (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (a b : MergedField) : List MergedField :=
  match a.returnType, b.returnType with
  | some aType, some bType =>
    match compositeReturnName schema aType, compositeReturnName schema bType,
        a.selectionSet, b.selectionSet with
    | some aParent, some bParent, some aSet, some bSet =>
      collectFields schema fragments fuel a.origins (some aParent)
          (a.path ++ [.selectionSet]) aSet ++
        collectFields schema fragments fuel b.origins (some bParent)
          (b.path ++ [.selectionSet]) bSet
    | _, _, _, _ => []
  | _, _ => []

/-- Every pair of distinct field occurrences in `fields` that shares a response
key, each pair ordered by occurrence. Two entries with the same structural path
are one occurrence reached from both sides of a nested comparison, and an
occurrence cannot disagree with itself, so such a pair is not compared. -/
private def sameKeyPairs : List MergedField → List (MergedField × MergedField)
  | [] => []
  | field :: rest =>
    (rest.filter (fun other =>
      other.responseKey == field.responseKey && !decide (other.path = field.path))).map
      (fun other => (field, other)) ++ sameKeyPairs rest

/-- A pair of field occurrences awaiting a merge comparison, together with the
agreements their parent types require of the pair. -/
private structure MergePair where
  /-- The earlier occurrence of the pair. -/
  first : MergedField
  /-- The later occurrence of the pair. -/
  second : MergedField
  /-- The agreements the pair requires. -/
  check : MergeCheck

/-- Whether a queued comparison already covers the pair of `a` and `b` under
`check`. A full comparison of a pair covers a shape-only comparison of the same
pair, because the shape-only comparison requires fewer agreements; a shape-only
comparison does not cover a full one. -/
private def covered
    (visited : List MergePair) (a b : MergedField) (check : MergeCheck) : Bool :=
  visited.any (fun entry =>
    decide (entry.first.path = a.path) && decide (entry.second.path = b.path) &&
      (match entry.check, check with
       | .full, _ => true
       | .shapeOnly, .shapeOnly => true
       | .shapeOnly, .full => false))

/-- The fragment-driven merge conflicts of a collection of field occurrences,
reported at the later occurrence of each conflicting pair. Each pair is
compared under the agreements its parent types require; a pair on mutually
exclusive object parent types is compared by response shape alone and recurses
the same way, while every other pair is compared and recursed in full. A
conflict is emitted only when a side of the pair was reached through a
fragment or inline fragment; a conflict between two direct selections belongs
to the field validator. Nested comparisons still run for a direct-only pair,
because a fragment can contribute beneath either side. A comparison already
made for a pair is not repeated, and a full comparison subsumes a shape-only
one, so a reference graph that is not acyclic does not repeat work; `fuel`
bounds the number of queued comparisons. -/
private def mergeConflicts
    (schema : Schema) (located : LocatedDocument)
    (fragments : List (Nat × FragmentDefinition))
    (collectFuel mergeFuel : Nat) (fields : List MergedField) :
    Except LocationPathFailure (List FragmentError) :=
  go mergeFuel
    ((sameKeyPairs fields).map fun pair =>
      { first := pair.1, second := pair.2, check := MergeCheck.full }) [] []
where
  go : Nat → List MergePair → List MergePair → List FragmentError →
      Except LocationPathFailure (List FragmentError)
    | 0, _, _, errors => .ok errors
    | _, [], _, errors => .ok errors
    | fuel + 1, pair :: rest, visited, errors =>
      if covered visited pair.first pair.second pair.check then
        go fuel rest visited errors
      else do
        let fragmentInvolved :=
          !pair.first.origins.isEmpty || !pair.second.origins.isEmpty
        let here ←
          if fragmentInvolved && pairConflict schema pair.check pair.first pair.second then do
            let position ← positionAt located pair.second.path
            pure [{ rule := .fieldMerge
                    subject := .field pair.first.responseKey
                      pair.first.origins pair.second.origins
                    position := position }]
          else
            pure []
        let nested :=
          nestedMergeFields schema fragments collectFuel pair.first pair.second
        let nestedCheck : MergeCheck :=
          match pair.check with
          | .shapeOnly => .shapeOnly
          | .full =>
            if mutuallyExclusive schema pair.first pair.second then .shapeOnly else .full
        go fuel
          (((sameKeyPairs nested).map fun other =>
            { first := other.1, second := other.2, check := nestedCheck }) ++ rest)
          (pair :: visited) (errors ++ here)

/-! ## Traversal -/

/-- The immutable inputs of one validation run. -/
private structure Context where
  /-- The schema the document is validated against. -/
  schema : Schema
  /-- The located document, which holds the structural positions. -/
  located : LocatedDocument
  /-- The document's fragment definitions, paired with their definition index. -/
  fragments : List (Nat × FragmentDefinition)
  /-- The document's direct named spreads, in definition and source order. -/
  spreads : List SpreadOccurrence
  /-- The budget for collecting a selection set's field occurrences. -/
  collectFuel : Nat
  /-- The budget for merge pair comparisons. -/
  mergeFuel : Nat

/-- Whether a fragment parameter is required: non-null and without a default. -/
private def parameterIsRequired (parameter : VariableDefinition) : Bool :=
  match parameter.typeRef with
  | .nonNull _ => parameter.defaultValue.isNone
  | _ => false

/-- The errors for required parameters that a spread omits, in declaration
order. A missing required parameter is reported at the spread. -/
private def requiredParameterErrors (context : Context) (spreadPath : List LocationStep)
    (spread : FragmentSpread) (parameters : List VariableDefinition) :
    Except LocationPathFailure (List FragmentError) :=
  go parameters
where
  go : List VariableDefinition → Except LocationPathFailure (List FragmentError)
    | [] => .ok []
    | parameter :: rest => do
      let here ←
        if parameterIsRequired parameter &&
            !spread.arguments.any (fun argument => argument.name == parameter.name) then do
          let position ← positionAt context.located spreadPath
          pure [{ rule := .requiredParameter
                  subject := .fragmentSpread spread.name
                  position := position }]
        else
          pure []
      let there ← go rest
      .ok (here ++ there)

/-- The errors for the arguments a spread supplies: a name that is no declared
parameter, a repeated name, and a literal incompatible with the declared
parameter type. Each supplied error is reported at its argument's token, and a
duplicate occurrence's value is not checked again. -/
private def suppliedSpreadArgumentErrors (context : Context)
    (spreadPath : List LocationStep) (spread : FragmentSpread)
    (parameters : List VariableDefinition) :
    Except LocationPathFailure (List FragmentError) :=
  go 0 [] spread.arguments
where
  go : Nat → List String → List Argument → Except LocationPathFailure (List FragmentError)
    | _, _, [] => .ok []
    | index, seen, argument :: rest => do
      let position ← positionAt context.located (spreadPath ++ [.argument index])
      let declared? := parameters.find? fun parameter => parameter.name == argument.name
      let unknownErrors :=
        match declared? with
        | none =>
          [{ rule := .spreadArgumentExists
             subject := .fragmentSpread spread.name
             position := position }]
        | some _ => []
      let duplicate := seen.contains argument.name
      let duplicateErrors :=
        if duplicate then
          [{ rule := .duplicateSpreadArgument
             subject := .fragmentSpread spread.name
             position := position }]
        else
          []
      let typeErrors :=
        match declared? with
        | some parameter =>
          if duplicate then
            []
          else if Coercion.valueCompatible context.schema parameter.typeRef argument.value then
            []
          else
            [{ rule := .spreadArgumentType
               subject := .fragmentSpread spread.name
               position := position }]
        | none => []
      let there ← go (index + 1) (argument.name :: seen) rest
      .ok (unknownErrors ++ duplicateErrors ++ typeErrors ++ there)

/-- The argument errors of one named spread against its target fragment's
parameters: omitted required parameters, then supplied argument errors. -/
private def spreadArgumentErrors (context : Context) (spreadPath : List LocationStep)
    (spread : FragmentSpread) (fragment : FragmentDefinition) :
    Except LocationPathFailure (List FragmentError) := do
  let required ← requiredParameterErrors context spreadPath spread fragment.parameters
  let supplied ← suppliedSpreadArgumentErrors context spreadPath spread fragment.parameters
  .ok (required ++ supplied)

mutual

/-- Every variable name referenced by a value. -/
private def valueVariableNames : Value → List String
  | .variable name => [name]
  | .list values => valuesVariableNames values
  | .object fields => objectFieldsVariableNames fields
  | _ => []

/-- Every variable name referenced by a list of values. -/
private def valuesVariableNames : List Value → List String
  | [] => []
  | value :: rest => valueVariableNames value ++ valuesVariableNames rest

/-- Every variable name referenced by an object literal's field values. -/
private def objectFieldsVariableNames : List (String × Value) → List String
  | [] => []
  | (_, value) :: rest => valueVariableNames value ++ objectFieldsVariableNames rest

end

/-- Every variable name referenced by an argument list. -/
private def argumentVariableNames : List Argument → List String
  | [] => []
  | argument :: rest => valueVariableNames argument.value ++ argumentVariableNames rest

/-- Every variable name referenced by a directive list. -/
private def directiveVariableNames : List Directive → List String
  | [] => []
  | directive :: rest =>
    argumentVariableNames directive.arguments ++ directiveVariableNames rest

/-- Every variable name referenced in a fragment body's selection set, through
field and spread arguments, directives, and nested selections. -/
private def selectionSetVariableNames : List Selection → List String
  | [] => []
  | .field _ _ arguments directives selectionSet :: rest =>
    argumentVariableNames arguments ++ directiveVariableNames directives ++
      (match selectionSet with
       | none => []
       | some inner => selectionSetVariableNames inner) ++
      selectionSetVariableNames rest
  | .inlineFragment _ directives inner :: rest =>
    directiveVariableNames directives ++ selectionSetVariableNames inner ++
      selectionSetVariableNames rest
  | .fragmentSpread spread :: rest =>
    argumentVariableNames spread.arguments ++ directiveVariableNames spread.directives ++
      selectionSetVariableNames rest

mutual

/-- The errors for fragment definitions whose parameters no reference in their
body uses, in definition and declaration order. A parameter is used by a field
argument, a directive, or a spread's forwarded argument. -/
private def unusedParameterErrorsGo (context : Context) :
    List (Nat × FragmentDefinition) → Except LocationPathFailure (List FragmentError)
  | [] => .ok []
  | (index, fragment) :: rest => do
    let used := selectionSetVariableNames fragment.selectionSet
    let here ← unusedParameterErrorsForFragment context index fragment used 0
      fragment.parameters
    let there ← unusedParameterErrorsGo context rest
    .ok (here ++ there)

/-- The unused-parameter errors of one fragment definition, in declaration
order, each reported at its parameter's own token. -/
private def unusedParameterErrorsForFragment (context : Context) (index : Nat)
    (fragment : FragmentDefinition) (used : List String) :
    Nat → List VariableDefinition → Except LocationPathFailure (List FragmentError)
  | _, [] => .ok []
  | parameterIndex, parameter :: rest => do
    let here ←
      if used.contains parameter.name then
        pure []
      else do
        let position ← positionAt context.located
          [.definition index, .parameter parameterIndex]
        pure [{ rule := .unusedParameter
                subject := .fragmentParameter fragment.name parameter.name
                position := position }]
    let there ← unusedParameterErrorsForFragment context index fragment used
      (parameterIndex + 1) rest
    .ok (here ++ there)

end

/-- The unused-parameter errors for every fragment definition in the document. -/
private def unusedParameterErrors (context : Context) :
    Except LocationPathFailure (List FragmentError) :=
  unusedParameterErrorsGo context context.fragments

/-- The errors for named spreads whose target the document does not define, in
document and source order. -/
private def spreadTargetErrors (context : Context) :
    Except LocationPathFailure (List FragmentError) :=
  let names := context.fragments.map fun entry => entry.2.name
  go names context.spreads
where
  go (names : List String) : List SpreadOccurrence →
      Except LocationPathFailure (List FragmentError)
    | [] => .ok []
    | occurrence :: rest => do
      let here ←
        if names.contains occurrence.targetName then
          pure []
        else do
          let position ← positionAt context.located occurrence.path
          pure [{ rule := .spreadTargetExists
                  subject := .fragmentSpread occurrence.targetName
                  position := position }]
      let there ← go names rest
      .ok (here ++ there)

/-- The errors for fragment definitions that repeat an earlier name, in
definition order. The rejection is reported at the later definition. -/
private def duplicateFragmentNameErrors (context : Context) :
    Except LocationPathFailure (List FragmentError) :=
  go [] context.fragments
where
  go (seen : List String) : List (Nat × FragmentDefinition) →
      Except LocationPathFailure (List FragmentError)
    | [] => .ok []
    | (index, definition) :: rest => do
      let here ←
        if seen.contains definition.name then do
          let position ← positionAt context.located [.definition index]
          pure [{ rule := .fragmentNameUnique
                  subject := .fragmentDefinition definition.name
                  position := position }]
        else
          pure []
      let there ← go (definition.name :: seen) rest
      .ok (here ++ there)

/-- The errors for fragment definitions that no spread in the document
targets, in definition order. A spread inside any definition, including a
definition no operation reaches, counts. -/
private def unusedFragmentErrors (context : Context) :
    Except LocationPathFailure (List FragmentError) :=
  let used := context.spreads.map fun occurrence => occurrence.targetName
  go used context.fragments
where
  go (used : List String) : List (Nat × FragmentDefinition) →
      Except LocationPathFailure (List FragmentError)
    | [] => .ok []
    | (index, definition) :: rest => do
      let here ←
        if used.contains definition.name then
          pure []
        else do
          let position ← positionAt context.located [.definition index]
          pure [{ rule := .fragmentUsed
                  subject := .fragmentDefinition definition.name
                  position := position }]
      let there ← go used rest
      .ok (here ++ there)

/-- The errors for the document's cycle closures, in discovery order. Each
rejection identifies the fragment whose body holds the closing spread and the
spread's own position. -/
private def cycleErrorsOf (context : Context) :
    Except LocationPathFailure (List FragmentError) :=
  go (cyclesFrom (fragmentNodesOf context.fragments)
        (fragmentEdgesOf context.fragments context.spreads))
where
  go : List FragmentCycle → Except LocationPathFailure (List FragmentError)
    | [] => .ok []
    | cycle :: rest => do
      let position ← positionAt context.located cycle.path
      let there ← go rest
      .ok ({ rule := .fragmentCycle
             subject := .fragmentDefinition cycle.fragmentName
             position := position } :: there)

mutual

/-- Validate a selection set: its fragment-driven merge conflicts, then each
selection in source order. `origin` is the chain of fragment and inline forms
by which this set is reached; every occurrence collected here, and every
selection-set walk beneath it, carries that chain, so a conflict inside a
fragment-contributed composite field stays attributed to the fragment. When the
set has no resolvable static parent type there is no merge comparison, because
a pair's response shape needs both field types; the selections are still
walked. -/
private def validateSelections (context : Context) :
    Nat → List FragmentOrigin → Option String → List LocationStep → List Selection →
    Except LocationPathFailure (List FragmentError)
  | 0, _, _, _, _ => .ok []
  | fuel + 1, origin, parentType, selectionSetPath, selectionSet => do
    let mergeErrors ←
      match parentType with
      | none => pure ([] : List FragmentError)
      | some _ =>
        let merged := collectFields context.schema context.fragments context.collectFuel
          origin parentType selectionSetPath selectionSet
        mergeConflicts context.schema context.located context.fragments context.collectFuel
          context.mergeFuel merged
    let selectionErrors ←
      validateSelectionList context fuel origin parentType selectionSetPath selectionSet 0
    .ok (mergeErrors ++ selectionErrors)

/-- Validate each selection of a set in source order, under the set's origin
chain. -/
private def validateSelectionList (context : Context) :
    Nat → List FragmentOrigin → Option String → List LocationStep → List Selection → Nat →
    Except LocationPathFailure (List FragmentError)
  | 0, _, _, _, _, _ => .ok []
  | _, _, _, _, [], _ => .ok []
  | fuel + 1, origin, parentType, selectionSetPath, selection :: rest, index => do
    let path := selectionSetPath ++ [.selection index]
    let here ← validateSelection context fuel origin parentType path selection
    let there ←
      validateSelectionList context fuel origin parentType selectionSetPath rest (index + 1)
    .ok (here ++ there)

/-- Validate one selection: a field's nested selections, an inline fragment's
condition, applicability, and nested selections, or a named spread's
applicability. A field's own selection set keeps the origin chain and is walked
under the field's composite return type when that resolves and under no static
parent otherwise; an inline fragment appends its form and is walked under its
condition when that is composite and under no static parent otherwise. Field
existence and shape, argument validity, and directive placement belong to the
field validator. -/
private def validateSelection (context : Context) :
    Nat → List FragmentOrigin → Option String → List LocationStep → Selection →
    Except LocationPathFailure (List FragmentError)
  | 0, _, _, _, _ => .ok []
  | fuel + 1, origin, parentType, path, selection =>
    match selection with
    | .field _ name _ _ selectionSet =>
      match selectionSet with
      | none => .ok []
      | some inner =>
        match inner with
        | [] => .ok []
        | _ :: _ =>
          let nestedParent :=
            match parentType with
            | none => none
            | some parent =>
              match fieldDefinitionFor context.schema parent name with
              | some definition => compositeReturnName context.schema definition.typeRef
              | none => none
          validateSelections context fuel origin nestedParent
            (path ++ [.selectionSet]) inner
    | .inlineFragment typeCondition _ inner =>
      match typeCondition with
      | some condition => do
        let conditionComposite := isCompositeTypeName context.schema condition
        let conditionErrors ←
          if conditionComposite then
            pure []
          else do
            let position ← positionAt context.located path
            pure [{ rule := .typeCondition
                    subject := .inlineFragment (some condition)
                    position := position }]
        let applicabilityErrors ←
          if conditionComposite then
            match parentType with
            | some parent =>
              if spreadPossible context.schema parent condition then
                pure []
              else do
                let position ← positionAt context.located path
                pure [{ rule := .spreadPossible
                        subject := .inlineFragment (some condition)
                        position := position }]
            | none => pure []
          else
            pure []
        let childParent :=
          if conditionComposite then some condition else none
        let childErrors ←
          validateSelections context fuel
            (origin ++ [.inlineFragment (some condition)]) childParent
            (path ++ [.selectionSet]) inner
        .ok (conditionErrors ++ applicabilityErrors ++ childErrors)
      | none => do
        let applicabilityErrors ←
          match parentType with
          | some parent =>
            if (possibleTypes context.schema parent).isEmpty then do
              let position ← positionAt context.located path
              pure [{ rule := .spreadPossible
                      subject := .inlineFragment none
                      position := position }]
            else
              pure []
          | none => pure []
        let childErrors ←
          validateSelections context fuel (origin ++ [.inlineFragment none]) parentType
            (path ++ [.selectionSet]) inner
        .ok (applicabilityErrors ++ childErrors)
    | .fragmentSpread spread =>
      match findFragment context.fragments spread.name with
      | none => .ok []
      | some (_, fragment) => do
        let argumentErrors ← spreadArgumentErrors context path spread fragment
        let applicabilityErrors ←
          if isCompositeTypeName context.schema fragment.typeCondition then
            match parentType with
            | some parent =>
              if spreadPossible context.schema parent fragment.typeCondition then
                pure []
              else do
                let position ← positionAt context.located path
                pure [{ rule := .spreadPossible
                        subject := .fragmentSpread spread.name
                        position := position }]
            | none => pure []
          else
            pure []
        .ok (argumentErrors ++ applicabilityErrors)

end

/-- Validate one document definition. An operation is walked from its schema
root when the root resolves to an object type and from no static parent
otherwise; a fragment definition is walked from its type condition when the
condition is composite and from no static parent otherwise. A direct selection
at an operation root carries no fragment origin, while a fragment definition's
body is walked under that fragment's origin, so a conflict inside one of its
composite fields stays attributed to the fragment. A body whose static parent
does not resolve is still walked, so its inline fragments' conditions are
checked. -/
private def validateDefinition (context : Context) (fuel : Nat) (index : Nat) :
    Definition → Except LocationPathFailure (List FragmentError)
  | .operation operation =>
    let rootOperation : RootOperation :=
      match operation.operationType with
      | .query => .query
      | .mutation => .mutation
      | .subscription => .subscription
    let parentType :=
      match context.schema.rootOperation? rootOperation with
      | some rootName =>
        match context.schema.findType rootName with
        | some (.object _) => some rootName
        | _ => none
      | none => none
    validateSelections context fuel [] parentType
      [.definition index, .selectionSet] operation.selectionSet
  | .fragment fragment => do
    let definitionPath := [.definition index]
    let conditionComposite := isCompositeTypeName context.schema fragment.typeCondition
    let conditionErrors ←
      if conditionComposite then
        pure []
      else do
        let position ← positionAt context.located definitionPath
        pure [{ rule := .typeCondition
                subject := .fragmentDefinition fragment.name
                position := position }]
    let bodyParent :=
      if conditionComposite then some fragment.typeCondition else none
    let bodyErrors ←
      validateSelections context fuel [.namedFragment fragment.name] bodyParent
        (definitionPath ++ [.selectionSet]) fragment.selectionSet
    .ok (conditionErrors ++ bodyErrors)

/-- Validate each document definition in source order. -/
private def validateDefinitions (context : Context) (fuel : Nat) :
    Nat → List Definition → Except LocationPathFailure (List FragmentError)
  | _, [] => .ok []
  | index, definition :: rest => do
    let here ← validateDefinition context fuel index definition
    let there ← validateDefinitions context fuel (index + 1) rest
    .ok (here ++ there)

/-! ## Entry point -/

/-- Whether two fragment errors are identical in rule, subject, and position. -/
private def sameError (a b : FragmentError) : Bool :=
  decide (a.rule = b.rule) && decide (a.subject = b.subject) &&
    decide (a.position = b.position)

/-- Remove later duplicate rejections while preserving the first occurrence. A
fragment definition's body and a spread of that definition carry the same
named-fragment origin, so a conflict reached by both routes is an exact
duplicate and is reported once; distinct occurrence pairs differ in their
origins or at the reported position and are all kept. -/
private def dedupeErrors (errors : List FragmentError) : List FragmentError :=
  let rec go (seen : List FragmentError) : List FragmentError → List FragmentError
    | [] => []
    | error :: rest =>
      if seen.any (fun other => sameError other error) then
        go seen rest
      else
        error :: go (error :: seen) rest
  go [] errors

/-- Validate the fragment rules of a located executable document against
`schema`.

The result is the array of rule errors, after later exact duplicates of an
earlier error are removed, in this emission order:

1. named spreads whose target definition is absent, in document and source
   order;
2. each definition's fragment checks in document order: a fragment
   definition's type condition, then each selection set's fragment-driven
   merge conflicts followed by each selection's inline condition, spread
   argument matching, spread applicability, and nested checks;
3. the fragment-spread graph's cycle closures in discovery order;
4. fragment definitions that repeat an earlier name;
5. fragment definitions that no spread targets;
6. fragment parameters that no reference in their fragment body uses, in
   definition and parameter order.

A position lookup that fails for a path the traversal generated is returned as
a `LocationPathFailure` instead. -/
def validateFragments (schema : Schema) (located : LocatedDocument) :
    Except LocationPathFailure (Array FragmentError) := do
  let document := located.document
  let fragments := fragmentDefinitions document
  let spreads := documentSpreads document
  let selectionTotal := documentSelectionCount document
  let size := document.definitions.length + selectionTotal + 1
  let context : Context :=
    { schema := schema
      located := located
      fragments := fragments
      spreads := spreads
      collectFuel := selectionTotal + 1
      mergeFuel := 8 * size * size * size * size + 1 }
  let targetErrors ← spreadTargetErrors context
  let definitionErrors ← validateDefinitions context (8 * size + 8) 0 document.definitions
  let cycleErrors ← cycleErrorsOf context
  let duplicateErrors ← duplicateFragmentNameErrors context
  let unusedErrors ← unusedFragmentErrors context
  let unusedParameterErrorsList ← unusedParameterErrors context
  .ok (dedupeErrors
    (targetErrors ++ definitionErrors ++ cycleErrors ++ duplicateErrors ++ unusedErrors ++
      unusedParameterErrorsList)).toArray

/-! ## Acceptance of field-only documents -/

mutual
/-- A selection is field-only when it is a field whose nested selection set (if written) is
itself field-only; it has no inline fragment and no fragment spread. -/
def fieldOnlySelection : Selection → Prop
  | .field _ _ _ _ none => True
  | .field _ _ _ _ (some inner) => fieldOnlySelections inner
  | .inlineFragment _ _ _ => False
  | .fragmentSpread _ => False

/-- Every selection of a set is field-only. -/
def fieldOnlySelections : List Selection → Prop
  | [] => True
  | selection :: rest => fieldOnlySelection selection ∧ fieldOnlySelections rest

end

private def fieldOnlySelectionSet : Option (List Selection) → Prop
  | none => True
  | some inner => fieldOnlySelections inner

private theorem fieldOnlySelection_fieldOnlySelectionSet (alias : Option String) (name : String)
    (arguments : List Argument) (directives : List Directive)
    (selectionSet : Option (List Selection))
    (h : fieldOnlySelection (.field alias name arguments directives selectionSet)) :
    fieldOnlySelectionSet selectionSet := by
  cases selectionSet with
  | none => trivial
  | some inner =>
    unfold fieldOnlySelection at h
    exact h

private theorem selectionTasks_go_fieldOnly (path : List LocationStep) :
    ∀ (inner : List Selection) (index : Nat), fieldOnlySelections inner →
      ∀ task ∈ selectionTasks.go path index inner, fieldOnlySelection task.2 := by
  intro inner
  induction inner with
  | nil => intro index _ task htask; cases htask
  | cons selection rest ih =>
    intro index h task htask
    unfold fieldOnlySelections at h
    obtain ⟨hselection, hrest⟩ := h
    simp only [selectionTasks.go] at htask
    rcases List.mem_cons.mp htask with heq | hmem
    · rw [heq]
      exact hselection
    · exact ih (index + 1) hrest task hmem

private theorem selectionTasks_fieldOnly (path : List LocationStep) :
    ∀ (inner : List Selection), fieldOnlySelections inner →
      ∀ task ∈ selectionTasks path inner, fieldOnlySelection task.2 := by
  intro inner h task htask
  exact selectionTasks_go_fieldOnly path inner 0 h task htask

private theorem selectionSpreads_eq_nil :
    ∀ (fuel : Nat) (tasks : List (List LocationStep × Selection)),
      (∀ task ∈ tasks, fieldOnlySelection task.2) → selectionSpreads fuel tasks = [] := by
  intro fuel
  induction fuel with
  | zero => intro tasks _; rfl
  | succ fuel ih =>
    intro tasks htasks
    cases tasks with
    | nil => rfl
    | cons task rest =>
      obtain ⟨path, selection⟩ := task
      obtain ⟨hselection, hrest⟩ : fieldOnlySelection selection ∧
          (∀ t ∈ rest, fieldOnlySelection t.2) :=
        ⟨htasks (path, selection) (by simp),
          fun t ht => htasks t (by simp [ht])⟩
      cases selection with
      | field alias name arguments directives selectionSet =>
        cases selectionSet with
        | none =>
          simp only [selectionSpreads]
          exact ih rest hrest
        | some inner =>
          simp only [selectionSpreads]
          refine ih (selectionTasks (path ++ [.selectionSet]) inner ++ rest) ?_
          intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact selectionTasks_fieldOnly (path ++ [.selectionSet]) inner
              hselection t ht
          · exact hrest t ht
      | inlineFragment typeCondition directives inner =>
        exact absurd hselection (by simp [fieldOnlySelection])
      | fragmentSpread spread =>
        exact absurd hselection (by simp [fieldOnlySelection])

private theorem documentSpreads_eq_nil (document : Document)
    (h : ∀ operation : OperationDefinition,
      Definition.operation operation ∈ document.definitions →
        fieldOnlySelections operation.selectionSet)
    (hfragments : ∀ fragment : FragmentDefinition,
      Definition.fragment fragment ∉ document.definitions) :
    documentSpreads document = [] := by
  have aux : ∀ (definitions : List Definition) (start : Nat),
      (∀ operation : OperationDefinition, Definition.operation operation ∈ definitions →
        fieldOnlySelections operation.selectionSet) →
      (∀ fragment : FragmentDefinition, Definition.fragment fragment ∉ definitions) →
      documentSpreads.go start definitions = [] := by
    intro definitions
    induction definitions with
    | nil => intro start _ _; rfl
    | cons definition rest ih =>
      intro start hop hfrag
      cases definition with
      | operation operation =>
        simp only [documentSpreads.go]
        have hspreads : definitionSpreads start (.operation operation) = [] := by
          simp only [definitionSpreads]
          rw [selectionSpreads_eq_nil (selectionCount operation.selectionSet + 1)
            (selectionTasks [LocationStep.definition start, LocationStep.selectionSet]
              operation.selectionSet)]
          · rfl
          · intro t ht
            exact selectionTasks_fieldOnly _ operation.selectionSet
              (hop operation (by simp)) t ht
        rw [hspreads]
        simp only [List.nil_append]
        exact ih (start + 1) (fun operation hmem => hop operation (by simp [hmem]))
          (fun fragment hmem => hfrag fragment (by simp [hmem]))
      | fragment fragment =>
        exact absurd (by simp) (hfrag fragment)
  simp only [documentSpreads]
  exact aux document.definitions 0 h hfragments

/-- An option selection set whose written set is field-only. -/
private theorem pendingSelections_go_invariant (origin : List FragmentOrigin)
    (parentType : Option String) (selectionSetPath : List LocationStep) :
    ∀ (selectionSet : List Selection) (index : Nat), fieldOnlySelections selectionSet →
      ∀ item ∈ pendingSelections.go origin parentType selectionSetPath index selectionSet,
        item.2.2.1 = origin ∧ fieldOnlySelection item.2.2.2 := by
  intro selectionSet
  induction selectionSet with
  | nil => intro index _ item hitem; cases hitem
  | cons selection rest ih =>
    intro index h item hitem
    unfold fieldOnlySelections at h
    obtain ⟨hselection, hrest⟩ := h
    simp only [pendingSelections.go] at hitem
    rcases List.mem_cons.mp hitem with heq | hmem
    · rw [heq]
      exact ⟨rfl, hselection⟩
    · exact ih (index + 1) hrest item hmem

private theorem collectFields_go_invariant (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) :
    ∀ (fuel : Nat) (visited : List String)
      (work : List (Option String × List LocationStep × List FragmentOrigin × Selection))
      (acc : List MergedField),
      (∀ item ∈ work, item.2.2.1 = [] ∧ fieldOnlySelection item.2.2.2) →
      (∀ field ∈ acc, field.origins = [] ∧ fieldOnlySelectionSet field.selectionSet) →
      ∀ field ∈ collectFields.go schema fragments fuel visited work acc,
        field.origins = [] ∧ fieldOnlySelectionSet field.selectionSet := by
  intro fuel
  induction fuel with
  | zero =>
    intro visited work acc _ hacc field hfield
    have hmem : field ∈ acc.reverse := hfield
    exact hacc field (List.mem_reverse.mp hmem)
  | succ fuel ih =>
    intro visited work acc hwork hacc field hfield
    cases work with
    | nil =>
      have hmem : field ∈ acc.reverse := hfield
      exact hacc field (List.mem_reverse.mp hmem)
    | cons item rest =>
      obtain ⟨parent, path, origin, selection⟩ := item
      obtain ⟨horigin, hselection⟩ := hwork (parent, path, origin, selection) (by simp)
      subst horigin
      have hrest : ∀ t ∈ rest, t.2.2.1 = [] ∧ fieldOnlySelection t.2.2.2 :=
        fun t ht => hwork t (by simp [ht])
      cases selection with
      | field alias name arguments directives selectionSet =>
        have hfieldSet : fieldOnlySelectionSet selectionSet :=
          fieldOnlySelection_fieldOnlySelectionSet alias name arguments directives
            selectionSet hselection
        refine ih visited rest
            (mergedField schema parent path [] alias name arguments selectionSet :: acc)
            hrest ?_ field hfield
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨rfl, hfieldSet⟩
        · exact hacc f hf
      | inlineFragment typeCondition directives inner =>
        exact absurd hselection (by simp [fieldOnlySelection])
      | fragmentSpread spread =>
        exact absurd hselection (by simp [fieldOnlySelection])

private theorem collectFields_invariant (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (parentType : Option String) (path : List LocationStep) (selectionSet : List Selection)
    (hset : fieldOnlySelections selectionSet) :
    ∀ field ∈ collectFields schema fragments fuel [] parentType path selectionSet,
      field.origins = [] ∧ fieldOnlySelectionSet field.selectionSet := by
  intro field hfield
  exact collectFields_go_invariant schema fragments fuel []
    (pendingSelections [] parentType path selectionSet) []
    (pendingSelections_go_invariant [] parentType path selectionSet 0 hset)
    (by intro f hf; cases hf) field hfield

private theorem pureOk {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

private theorem bindOk {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

private theorem bindPureOk {ε α : Type} (x : Except ε α) :
    (x >>= (fun a => Except.ok a)) = x := by
  cases x <;> rfl

/-- A merge pair whose two occurrences were reached directly and whose written selection sets
are field-only. -/
private def MergePairGood (pair : MergePair) : Prop :=
  pair.first.origins = [] ∧ pair.second.origins = [] ∧
    fieldOnlySelectionSet pair.first.selectionSet ∧
    fieldOnlySelectionSet pair.second.selectionSet

private theorem sameKeyPairs_mem :
    ∀ (fields : List MergedField) (pair : MergedField × MergedField),
      pair ∈ sameKeyPairs fields → pair.1 ∈ fields ∧ pair.2 ∈ fields := by
  intro fields
  induction fields with
  | nil => intro pair hpair; cases hpair
  | cons field rest ih =>
    intro pair hpair
    have hpair' : pair ∈ ((rest.filter (fun other =>
        other.responseKey == field.responseKey && !decide (other.path = field.path))).map
          (fun other => (field, other)) ++ sameKeyPairs rest) := hpair
    rcases List.mem_append.mp hpair' with hmap | hrest
    · rw [List.mem_map] at hmap
      obtain ⟨other, hother, rfl⟩ := hmap
      exact ⟨by simp, by simp [(List.mem_filter.mp hother).1]⟩
    · obtain ⟨h1, h2⟩ := ih pair hrest
      exact ⟨by simp [h1], by simp [h2]⟩

private theorem nestedMergeFields_good (schema : Schema) (collectFuel : Nat)
    (a b : MergedField)
    (ha : a.origins = []) (hb : b.origins = []) (hsa : fieldOnlySelectionSet a.selectionSet)
    (hsb : fieldOnlySelectionSet b.selectionSet) :
    ∀ field ∈ nestedMergeFields schema [] collectFuel a b,
      field.origins = [] ∧ fieldOnlySelectionSet field.selectionSet := by
  intro field hfield
  cases hret : a.returnType with
  | none =>
    simp only [nestedMergeFields, hret] at hfield
    cases hfield
  | some aType =>
    cases hret2 : b.returnType with
    | none =>
      simp only [nestedMergeFields, hret, hret2] at hfield
      cases hfield
    | some bType =>
      cases hcomp : compositeReturnName schema aType with
      | none =>
        simp only [nestedMergeFields, hret, hret2, hcomp] at hfield
        cases hfield
      | some aParent =>
        cases hcomp2 : compositeReturnName schema bType with
        | none =>
          simp only [nestedMergeFields, hret, hret2, hcomp, hcomp2] at hfield
          cases hfield
        | some bParent =>
          cases hsetA : a.selectionSet with
          | none =>
            simp only [nestedMergeFields, hret, hret2, hcomp, hcomp2, hsetA] at hfield
            cases hfield
          | some aSet =>
            cases hsetB : b.selectionSet with
            | none =>
              simp only [nestedMergeFields, hret, hret2, hcomp, hcomp2, hsetA, hsetB] at hfield
              cases hfield
            | some bSet =>
              simp only [nestedMergeFields, hret, hret2, hcomp, hcomp2, hsetA, hsetB,
                ha, hb] at hfield
              rcases List.mem_append.mp hfield with hf | hf
              · exact collectFields_invariant schema [] collectFuel (some aParent)
                  (a.path ++ [LocationStep.selectionSet]) aSet
                  (by simpa [fieldOnlySelectionSet, hsetA] using hsa) field hf
              · exact collectFields_invariant schema [] collectFuel (some bParent)
                  (b.path ++ [LocationStep.selectionSet]) bSet
                  (by simpa [fieldOnlySelectionSet, hsetB] using hsb) field hf

private theorem mergeConflicts_go_eq_ok (schema : Schema) (located : LocatedDocument)
    (collectFuel : Nat) :
    ∀ (mergeFuel : Nat) (pairs : List MergePair) (visited : List MergePair)
      (errors : List FragmentError),
      (∀ pair ∈ pairs, MergePairGood pair) → errors = [] →
      mergeConflicts.go schema located [] collectFuel mergeFuel pairs visited errors = .ok [] := by
  intro mergeFuel
  induction mergeFuel with
  | zero => intro pairs visited errors _ herrors; simp [mergeConflicts.go, herrors]
  | succ fuel ih =>
    intro pairs visited errors hgood herrors
    cases pairs with
    | nil => simp [mergeConflicts.go, herrors]
    | cons pair rest =>
      obtain ⟨h1, h2, h3, h4⟩ := hgood pair (by simp)
      have hrest : ∀ p ∈ rest, MergePairGood p := fun p hp => hgood p (by simp [hp])
      subst herrors
      simp only [mergeConflicts.go]
      split
      · exact ih rest visited [] hrest rfl
      · simp only [h1, h2]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, pureOk]
        refine ih _ (pair :: visited) [] ?_ rfl
        intro newPair hnew
        rcases List.mem_append.mp hnew with hmap | hmem
        · rw [List.mem_map] at hmap
          obtain ⟨inner, hinner, rfl⟩ := hmap
          obtain ⟨hinner1, hinner2⟩ := sameKeyPairs_mem _ inner hinner
          obtain ⟨hinnerOrigins1, hinnerSet1⟩ :=
            nestedMergeFields_good schema collectFuel pair.first pair.second h1 h2 h3 h4
              inner.1 hinner1
          obtain ⟨hinnerOrigins2, hinnerSet2⟩ :=
            nestedMergeFields_good schema collectFuel pair.first pair.second h1 h2 h3 h4
              inner.2 hinner2
          exact ⟨hinnerOrigins1, hinnerOrigins2, hinnerSet1, hinnerSet2⟩
        · exact hrest newPair hmem

private theorem fragmentDefinitions_go_eq_nil (definitions : List Definition) (index : Nat)
    (h : ∀ fragment : FragmentDefinition, Definition.fragment fragment ∉ definitions) :
    fragmentDefinitions.go index definitions = [] := by
  induction definitions generalizing index with
  | nil => rfl
  | cons definition rest ih =>
    cases definition with
    | operation operation =>
      simp only [fragmentDefinitions.go]
      exact ih (index + 1) (by
        intro fragment hmem
        exact h fragment (by simp [hmem]))
    | fragment fragment =>
      exact absurd (by simp) (h fragment)

private theorem fragmentDefinitions_eq_nil (document : Document)
    (h : ∀ fragment : FragmentDefinition, Definition.fragment fragment ∉ document.definitions) :
    fragmentDefinitions document = [] := by
  simp only [fragmentDefinitions]
  exact fragmentDefinitions_go_eq_nil document.definitions 0 h

private theorem spreadTargetErrors_eq_ok (context : Context) (h : context.spreads = []) :
    spreadTargetErrors context = .ok [] := by
  unfold spreadTargetErrors
  rw [h]
  rfl

private theorem cycleErrorsOf_eq_ok (context : Context) (h : context.fragments = []) :
    cycleErrorsOf context = .ok [] := by
  unfold cycleErrorsOf
  rw [h]
  simp only [fragmentNodesOf, List.map_nil, cyclesFrom, List.foldl_nil]
  rfl

private theorem duplicateFragmentNameErrors_eq_ok (context : Context)
    (h : context.fragments = []) :
    duplicateFragmentNameErrors context = .ok [] := by
  unfold duplicateFragmentNameErrors
  rw [h]
  rfl

private theorem unusedFragmentErrors_eq_ok (context : Context)
    (h : context.fragments = []) :
    unusedFragmentErrors context = .ok [] := by
  unfold unusedFragmentErrors
  rw [h]
  rfl

private theorem unusedParameterErrors_eq_ok (context : Context)
    (h : context.fragments = []) :
    unusedParameterErrors context = .ok [] := by
  unfold unusedParameterErrors unusedParameterErrorsGo
  rw [h]

private theorem mergeConflicts_eq_ok (schema : Schema) (located : LocatedDocument)
    (collectFuel mergeFuel : Nat) (fields : List MergedField)
    (h : ∀ field ∈ fields, field.origins = [] ∧ fieldOnlySelectionSet field.selectionSet) :
    mergeConflicts schema located [] collectFuel mergeFuel fields = .ok [] := by
  unfold mergeConflicts
  refine mergeConflicts_go_eq_ok schema located collectFuel mergeFuel _ _ [] ?_ rfl
  intro pair hpair
  rw [List.mem_map] at hpair
  obtain ⟨inner, hinner, rfl⟩ := hpair
  obtain ⟨h1, h2⟩ := sameKeyPairs_mem _ inner hinner
  exact ⟨(h inner.1 h1).1, (h inner.2 h2).1, (h inner.1 h1).2, (h inner.2 h2).2⟩

private theorem fieldOnly_validate (context : Context) (hcontext : context.fragments = []) :
    ∀ (fuel : Nat),
    (∀ (parentType : Option String) (path : List LocationStep) (selectionSet : List Selection),
      fieldOnlySelections selectionSet →
      validateSelections context fuel [] parentType path selectionSet = .ok []) ∧
    (∀ (parentType : Option String) (path : List LocationStep) (selectionSet : List Selection)
      (index : Nat),
      fieldOnlySelections selectionSet →
      validateSelectionList context fuel [] parentType path selectionSet index = .ok []) ∧
    (∀ (parentType : Option String) (path : List LocationStep) (selection : Selection),
      fieldOnlySelection selection →
      validateSelection context fuel [] parentType path selection = .ok []) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro parentType path selectionSet _; rfl
    · intro parentType path selectionSet index _; rfl
    · intro parentType path selection _; rfl
  | succ fuel ih =>
    obtain ⟨ihSelections, ihList, ihSelection⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro parentType path selectionSet hset
      have hmerge : (match parentType with
          | none => (pure [] : Except LocationPathFailure (List FragmentError))
          | some _ =>
            mergeConflicts context.schema context.located context.fragments
              context.collectFuel context.mergeFuel
              (collectFields context.schema context.fragments context.collectFuel []
                parentType path selectionSet)) = .ok [] := by
        cases parentType with
        | none => rfl
        | some parent =>
          dsimp only
          have hgood := mergeConflicts_eq_ok context.schema context.located context.collectFuel
            context.mergeFuel _
            (collectFields_invariant context.schema context.fragments context.collectFuel
              (some parent) path selectionSet hset)
          simpa [hcontext] using hgood
      have hlist := ihList parentType path selectionSet 0 hset
      simp only [validateSelections]
      simp [bindOk, bindPureOk, hmerge, hlist]
    · intro parentType path selectionSet index hset
      cases selectionSet with
      | nil => rfl
      | cons selection rest =>
        unfold fieldOnlySelections at hset
        obtain ⟨hone, hrest⟩ := hset
        simp only [validateSelectionList]
        simp [bindOk, bindPureOk, ihSelection parentType (path ++ [.selection index]) selection hone,
          ihList parentType path rest (index + 1) hrest]
    · intro parentType path selection hone
      cases selection with
      | field alias name arguments directives selectionSet =>
        have hset := fieldOnlySelection_fieldOnlySelectionSet alias name arguments directives
          selectionSet hone
        cases selectionSet with
        | none => rfl
        | some inner =>
          unfold fieldOnlySelectionSet at hset
          cases inner with
          | nil => rfl
          | cons head tail =>
            simp only [validateSelection]
            simp [ihSelections _ _ (head :: tail) hset]
      | inlineFragment typeCondition directives inner =>
        exact absurd hone (by simp [fieldOnlySelection])
      | fragmentSpread spread =>
        exact absurd hone (by simp [fieldOnlySelection])

private theorem validateDefinitions_eq_ok (context : Context) (fuel : Nat)
    (hcontext : context.fragments = []) :
    ∀ (start : Nat) (definitions : List Definition),
      (∀ operation : OperationDefinition, Definition.operation operation ∈ definitions →
        fieldOnlySelections operation.selectionSet) →
      (∀ fragment : FragmentDefinition, Definition.fragment fragment ∉ definitions) →
      validateDefinitions context fuel start definitions = .ok [] := by
  intro start definitions
  induction definitions generalizing start with
  | nil => intro _ _; rfl
  | cons definition rest ih =>
    intro hope hfrag
    cases definition with
    | operation operation =>
      have hsel := hope operation (by simp)
      have hdef : validateDefinition context fuel start (.operation operation) = .ok [] := by
        simp only [validateDefinition]
        exact (fieldOnly_validate context hcontext fuel).1 _ _ _ hsel
      simp only [validateDefinitions]
      simp [bindOk, hdef, ih (start + 1) (fun op hmem => hope op (by simp [hmem]))
        (fun fr hmem => hfrag fr (by simp [hmem]))]
    | fragment fragment =>
      exact absurd (by simp) (hfrag fragment)

set_option maxHeartbeats 800000 in
/-- The fragment layer accepts a located document whose operations select fields only and
which defines no fragment.

A field-only selection tree contains no named spread and no inline fragment, so every merge
comparison is between directly reached occurrences and reports no fragment-driven conflict; a
spread-free tree and an empty definition list leave the spread-target, cycle, duplicate-name,
and unused-definition checks with nothing to inspect. -/
theorem validateFragments_ok_of_no_fragments (schema : Schema) (located : LocatedDocument)
    (hope : ∀ operation : OperationDefinition,
      Definition.operation operation ∈ located.document.definitions →
        fieldOnlySelections operation.selectionSet)
    (hfrag : ∀ fragment : FragmentDefinition,
      Definition.fragment fragment ∉ located.document.definitions) :
    validateFragments schema located = .ok #[] := by
  have hfragments : fragmentDefinitions located.document = [] :=
    fragmentDefinitions_eq_nil located.document hfrag
  have hspreads : documentSpreads located.document = [] :=
    documentSpreads_eq_nil located.document hope hfrag
  simp only [validateFragments, hfragments, hspreads]
  let context : Context :=
    { schema := schema, located := located, fragments := [], spreads := [],
      collectFuel := documentSelectionCount located.document + 1,
      mergeFuel := 8 * (located.document.definitions.length + documentSelectionCount located.document + 1) *
        (located.document.definitions.length + documentSelectionCount located.document + 1) *
        (located.document.definitions.length + documentSelectionCount located.document + 1) *
        (located.document.definitions.length + documentSelectionCount located.document + 1) + 1 }
  change (do
    let targetErrors ← spreadTargetErrors context
    let definitionErrors ← validateDefinitions context
      (8 * (located.document.definitions.length + documentSelectionCount located.document + 1) + 8)
      0 located.document.definitions
    let cycleErrors ← cycleErrorsOf context
    let duplicateErrors ← duplicateFragmentNameErrors context
    let unusedErrors ← unusedFragmentErrors context
    let unusedParameterErrorsList ← unusedParameterErrors context
    .ok (dedupeErrors
      (targetErrors ++ definitionErrors ++ cycleErrors ++ duplicateErrors ++ unusedErrors ++
        unusedParameterErrorsList)).toArray)
    = .ok #[]
  have htarget : spreadTargetErrors context = .ok [] := spreadTargetErrors_eq_ok context rfl
  have hcycle : cycleErrorsOf context = .ok [] := cycleErrorsOf_eq_ok context rfl
  have hduplicate : duplicateFragmentNameErrors context = .ok [] :=
    duplicateFragmentNameErrors_eq_ok context rfl
  have hunused : unusedFragmentErrors context = .ok [] := unusedFragmentErrors_eq_ok context rfl
  have hunusedParameters : unusedParameterErrors context = .ok [] :=
    unusedParameterErrors_eq_ok context rfl
  have hdefs : validateDefinitions context
      (8 * (located.document.definitions.length + documentSelectionCount located.document + 1) + 8)
      0 located.document.definitions = .ok [] :=
    validateDefinitions_eq_ok context
      (8 * (located.document.definitions.length + documentSelectionCount located.document + 1) + 8)
      rfl 0 located.document.definitions hope hfrag
  simp [bindOk, htarget, hcycle, hduplicate, hunused, hunusedParameters, hdefs]
  rfl

end GraphQL.Validation
