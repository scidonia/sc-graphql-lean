import GraphQL.Language
import GraphQL.Schema.Type
import GraphQL.Schema.WellFormed
import GraphQL.Schema.Builtins

/-!
# `GraphQL.Validation.Fields`

Field and argument validation of an executable document against a schema.

The validator walks the located document once per definition and checks the
rules that concern fields:

* a selected field must exist on its static parent type, and `__typename` is
  available on every object, interface, and union;
* a field's arguments must name declared arguments, repeat no name, provide
  every required argument, and carry a literal compatible with the declared
  argument type (`Int`, `Float`, `String`, `Boolean`, `ID`, enums, input
  objects, lists, and non-null wrappers); a variable reference is left to
  variable validation;
* a leaf field must not carry a selection set, and a composite field must
  carry a non-empty one;
* fields that share a response key must merge, including fields contributed by
  inline fragments and named fragments and fields on abstract parent types;
* every executable directive application must resolve through the effective
  directive definition — the schema's declared definition when it has one, the
  specification's built-in definition otherwise — and must list the location at
  which it is applied;
* a non-repeatable directive must not be applied more than once at the same
  location, and a directive application's arguments follow the same rules as a
  field's: declared names, distinct names, required arguments without a default,
  and literal compatibility with the declared argument type, with variable
  references left to variable validation.

Every reported error carries the typed rule, its subject, and the source
position of the occurrence from the located document. A position lookup that
does not resolve for a path the traversal generated is reported as a distinct
location-path failure rather than as a rule error, so a rule error never
carries a fabricated position.
-/

namespace GraphQL.Validation

open GraphQL.Language
open GraphQL.Schema

/-! ## Result types -/

/-- The field-validation rule that rejected a document. -/
inductive FieldRule where
  /-- The selected field is not declared on its static parent type. -/
  | fieldExists
  /-- A supplied argument name is not declared by the field. -/
  | argumentExists
  /-- A supplied argument name occurs more than once. -/
  | duplicateArgument
  /-- A required declared argument is not supplied. -/
  | requiredArgument
  /-- A supplied literal is incompatible with the argument's declared type. -/
  | argumentType
  /-- The field's selection set does not match its output type's leaf or composite kind. -/
  | selectionShape
  /-- Fields that share a response key cannot merge. -/
  | fieldMerge
  /-- A directive is unknown or is applied at a location its definition omits. -/
  | directiveLocation
  /-- A non-repeatable directive is applied more than once at one location. -/
  | duplicateDirective
  /-- A directive applies an argument its definition does not declare. -/
  | directiveArgumentExists
  /-- A directive applies an argument name more than once. -/
  | duplicateDirectiveArgument
  /-- A directive omits a required argument its definition declares. -/
  | requiredDirectiveArgument
  /-- A directive supplies a literal incompatible with the argument's declared type. -/
  | directiveArgumentType
  /-- The operation's root type is absent or is not an object type. -/
  | operationRoot
deriving Repr, BEq, DecidableEq

/-- The subject a field-validation rule rejected. -/
inductive FieldErrorSubject where
  /-- A field occurrence: its field name for an existence or shape rejection, its
  response key for a merge rejection. -/
  | field (name : String)
  /-- An argument occurrence, named by its owning field and its own name. -/
  | argument (fieldName argumentName : String)
  /-- A directive argument occurrence, named by its directive and its own name. -/
  | directiveArgument (directiveName argumentName : String)
  /-- A directive application, named by the directive and its actual location. -/
  | directive (name : String) (location : DirectiveLocation)
  /-- An operation whose root cannot be resolved. -/
  | operationRoot (operationType : OperationType)
deriving Repr, DecidableEq

/-- One field-validation rejection: a typed rule, its subject, and the exact
position of the occurrence in the located document. -/
structure FieldError where
  /-- The rule that rejected the occurrence. -/
  rule : FieldRule
  /-- What the rule rejected. -/
  subject : FieldErrorSubject
  /-- The position of the occurrence's first token. -/
  position : SourcePosition
deriving Repr, DecidableEq

/-- A traversal generated a path for which the located document holds no
position. Validation stops instead of reporting a rule error with a fabricated
or default position. -/
structure LocationPathFailure where
  /-- The structural path that did not resolve. -/
  path : List LocationStep
deriving Repr, DecidableEq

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

/-- The number of constructors in a type reference. -/
private def typeRefSize : TypeRef → Nat
  | .named _ => 1
  | .list element => 1 + typeRefSize element
  | .nonNull inner => 1 + typeRefSize inner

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

/-- Whether selections on `name` can be checked against declared fields. -/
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

/-- Whether an input value is required: non-null and without a default. -/
private def inputIsRequired (input : InputValueDefinition) : Bool :=
  match input.typeRef with
  | .nonNull _ => input.defaultValue.isNone
  | _ => false

/-! ## Positions -/

/-- The captured position of a structural path, or a distinct failure when the
located document holds none. -/
private def positionAt (located : LocatedDocument) (path : List LocationStep) :
    Except LocationPathFailure SourcePosition :=
  match located.positionAt? path with
  | some position => .ok position
  | none => .error ⟨path⟩

/-! ## Literal compatibility -/

/-- Whether every name in a list is distinct. -/
private def namesDistinct : List String → Bool
  | [] => true
  | name :: rest => !rest.contains name && namesDistinct rest

mutual

/-- The number of constructors in a value, including nested list elements and
object fields. -/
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
private def valueCompatible (schema : Schema) (typeRef : TypeRef) (value : Value) : Bool :=
  let typeBound := max (typeRefSize typeRef) (schemaTypeRefBound schema)
  valueCompatibleFuel schema (valueNodeCount value * typeBound + 1) typeRef value

/-! ## Merged fields -/

/-- A field occurrence collected for merge checking, carrying the static
parent type it was resolved against and its structural position. -/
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

/-- A field occurrence with its resolved output type. -/
private def mergedField
    (schema : Schema) (parentType : Option String) (path : List LocationStep)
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
    path := path }

/-- The number of selection occurrences in a selection set, including
nested field and inline-fragment selections. -/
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

/-- The selections of a set, paired with the static parent type and the
structural path each selection occupies. -/
private def pendingSelections
    (parentType : Option String) (selectionSetPath : List LocationStep)
    (selectionSet : List Selection) :
    List (Option String × List LocationStep × Selection) :=
  go 0 selectionSet
where
  go : Nat → List Selection → List (Option String × List LocationStep × Selection)
    | _, [] => []
    | index, selection :: rest =>
      (parentType, selectionSetPath ++ [.selection index], selection) ::
        go (index + 1) rest

/-- Collect the field occurrences of a selection set for merge checking. Inline
fragments contribute with their type condition as static parent, and named
fragments are expanded with their definition's type condition and structural
path. A fragment name is expanded at most once per collection, so a cyclic or
unresolved reference does not prevent termination. -/
private def collectFields
    (schema : Schema) (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (parentType : Option String) (selectionSetPath : List LocationStep)
    (selectionSet : List Selection) : List MergedField :=
  collect fuel [] (pendingSelections parentType selectionSetPath selectionSet) []
where
  collect : Nat → List String →
      List (Option String × List LocationStep × Selection) → List MergedField →
      List MergedField
    | 0, _, _, accumulated => accumulated.reverse
    | _, _, [], accumulated => accumulated.reverse
    | fuel + 1, visited, (parent, path, selection) :: rest, accumulated =>
      match selection with
      | .field alias name arguments _ selectionSet =>
        collect fuel visited rest
          (mergedField schema parent path alias name arguments selectionSet :: accumulated)
      | .inlineFragment typeCondition _ selectionSet =>
        let nestedParent :=
          match typeCondition with
          | some name => some name
          | none => parent
        collect fuel visited
          (pendingSelections nestedParent (path ++ [.selectionSet]) selectionSet ++ rest)
          accumulated
      | .fragmentSpread spread =>
        if visited.contains spread.name then
          collect fuel visited rest accumulated
        else
          match findFragment fragments spread.name with
          | none => collect fuel visited rest accumulated
          | some (index, fragment) =>
            collect fuel (spread.name :: visited)
              (pendingSelections (some fragment.typeCondition)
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

/-- The named type of a composite output type reference, when it has one. -/
private def compositeReturnName (schema : Schema) (typeRef : TypeRef) : Option String :=
  match outputShape schema typeRef with
  | .composite => some (namedTypeOf typeRef)
  | _ => none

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
  /-- Response shape only, with response-shape recursion into the pair's nested
  selections. -/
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
selections are merged. -/
private def nestedMergeFields
    (schema : Schema) (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (a b : MergedField) : List MergedField :=
  match a.returnType, b.returnType with
  | some aType, some bType =>
    match compositeReturnName schema aType, compositeReturnName schema bType,
        a.selectionSet, b.selectionSet with
    | some aParent, some bParent, some aSet, some bSet =>
      collectFields schema fragments fuel (some aParent) (a.path ++ [.selectionSet]) aSet ++
        collectFields schema fragments fuel (some bParent) (b.path ++ [.selectionSet]) bSet
    | _, _, _, _ => []
  | _, _ => []

/-- Every pair of field occurrences in `fields` that shares a response key,
each pair ordered by occurrence. -/
private def sameKeyPairs : List MergedField → List (MergedField × MergedField)
  | [] => []
  | field :: rest =>
    (rest.filter (fun other => other.responseKey == field.responseKey)).map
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

/-- The merge conflicts of a collection of field occurrences, reported at the
later occurrence of each conflicting pair. Each pair is compared under the
agreements its parent types require: a pair on mutually exclusive object parent
types is compared by response shape alone and recurses the same way, while every
other pair is compared and recursed in full. A comparison already made for a
pair is not repeated, and a full comparison subsumes a shape-only one, so cyclic
fragment references do not repeat work; `fuel` bounds the number of pair checks
that remain. -/
private def mergeConflicts
    (schema : Schema) (located : LocatedDocument)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (fields : List MergedField) : Except LocationPathFailure (List FieldError) :=
  go fuel
    ((sameKeyPairs fields).map (fun pair =>
      { first := pair.1, second := pair.2, check := MergeCheck.full })) [] []
where
  go : Nat → List MergePair → List MergePair → List FieldError →
      Except LocationPathFailure (List FieldError)
    | 0, _, _, errors => .ok errors
    | _, [], _, errors => .ok errors
    | fuel + 1, pair :: rest, visited, errors =>
      if covered visited pair.first pair.second pair.check then
        go fuel rest visited errors
      else do
        let here ←
          if pairConflict schema pair.check pair.first pair.second then do
            let position ← positionAt located pair.second.path
            pure [{ rule := .fieldMerge,
                    subject := .field pair.first.responseKey,
                    position := position }]
          else
            pure []
        let nested := nestedMergeFields schema fragments fuel pair.first pair.second
        let nestedCheck : MergeCheck :=
          match pair.check with
          | .shapeOnly => .shapeOnly
          | .full =>
            if mutuallyExclusive schema pair.first pair.second then .shapeOnly else .full
        go fuel
          (((sameKeyPairs nested).map (fun other =>
            { first := other.1, second := other.2, check := nestedCheck })) ++ rest)
          (pair :: visited) (errors ++ here)

/-! ## Arguments -/

/-- The rule variants an argument check reports, so field arguments and
directive arguments share the argument-validation machinery. -/
private structure ArgumentRules where
  /-- The rule for an undeclared argument name. -/
  argumentExists : FieldRule
  /-- The rule for a repeated argument name. -/
  duplicateArgument : FieldRule
  /-- The rule for an omitted required argument. -/
  requiredArgument : FieldRule
  /-- The rule for a literal incompatible with the declared type. -/
  argumentType : FieldRule

/-- The rule variants field arguments report. -/
private def fieldArgumentRules : ArgumentRules :=
  { argumentExists := .argumentExists
    duplicateArgument := .duplicateArgument
    requiredArgument := .requiredArgument
    argumentType := .argumentType }

/-- The rule variants directive arguments report. -/
private def directiveArgumentRules : ArgumentRules :=
  { argumentExists := .directiveArgumentExists
    duplicateArgument := .duplicateDirectiveArgument
    requiredArgument := .requiredDirectiveArgument
    argumentType := .directiveArgumentType }

/-- The errors for declared arguments that the application does not supply. A
missing required argument is reported at the owning occurrence. -/
private def requiredArgumentErrors
    (rules : ArgumentRules) (subjectFor : String → FieldErrorSubject)
    (located : LocatedDocument) (ownerPath : List LocationStep)
    (arguments : List Argument)
    (declared : List InputValueDefinition) :
    Except LocationPathFailure (List FieldError) :=
  match declared with
  | [] => .ok []
  | input :: rest => do
    let here ←
      if inputIsRequired input && !arguments.any (fun argument => argument.name == input.name) then do
        let position ← positionAt located ownerPath
        pure [{ rule := rules.requiredArgument,
                subject := subjectFor input.name,
                position := position }]
      else
        pure []
    let there ← requiredArgumentErrors rules subjectFor located ownerPath arguments rest
    .ok (here ++ there)

/-- The errors for supplied arguments: an undeclared name, a repeated name, and
a literal incompatible with the declared argument type. A duplicate
occurrence is reported once and its literal is not checked again. -/
private def suppliedArgumentErrors
    (rules : ArgumentRules) (subjectFor : String → FieldErrorSubject)
    (schema : Schema) (located : LocatedDocument) (ownerPath : List LocationStep)
    (declared : List InputValueDefinition)
    (arguments : List Argument) : Except LocationPathFailure (List FieldError) :=
  go 0 [] arguments
where
  go : Nat → List String → List Argument → Except LocationPathFailure (List FieldError)
    | _, _, [] => .ok []
    | index, seen, argument :: rest => do
      let position ← positionAt located (ownerPath ++ [.argument index])
      let declared? := declared.find? fun input => input.name == argument.name
      let unknownErrors :=
        match declared? with
        | none =>
          [{ rule := rules.argumentExists,
             subject := subjectFor argument.name,
             position := position }]
        | some _ => []
      let duplicate := seen.contains argument.name
      let duplicateErrors :=
        if duplicate then
          [{ rule := rules.duplicateArgument,
             subject := subjectFor argument.name,
             position := position }]
        else
          []
      let typeErrors :=
        match declared? with
        | some input =>
          if duplicate then
            []
          else if valueCompatible schema input.typeRef argument.value then
            []
          else
            [{ rule := rules.argumentType,
               subject := subjectFor argument.name,
               position := position }]
        | none => []
      let there ← go (index + 1) (argument.name :: seen) rest
      .ok (unknownErrors ++ duplicateErrors ++ typeErrors ++ there)

/-- The argument errors of one resolved field. -/
private def validateFieldArguments
    (schema : Schema) (located : LocatedDocument) (fieldPath : List LocationStep)
    (fieldName : String) (arguments : List Argument)
    (definition : FieldDefinition) : Except LocationPathFailure (List FieldError) := do
  let subjectFor := fun name => FieldErrorSubject.argument fieldName name
  let required ←
    requiredArgumentErrors fieldArgumentRules subjectFor located fieldPath arguments
      definition.arguments
  let supplied ←
    suppliedArgumentErrors fieldArgumentRules subjectFor schema located fieldPath
      definition.arguments arguments
  .ok (required ++ supplied)

/-- The argument errors of one resolved directive application, using the same
argument rules as a field's arguments. -/
private def validateDirectiveArguments
    (schema : Schema) (located : LocatedDocument) (directivePath : List LocationStep)
    (directiveName : String) (arguments : List Argument)
    (definition : DirectiveDefinition) : Except LocationPathFailure (List FieldError) := do
  let subjectFor := fun name => FieldErrorSubject.directiveArgument directiveName name
  let required ←
    requiredArgumentErrors directiveArgumentRules subjectFor located directivePath arguments
      definition.arguments
  let supplied ←
    suppliedArgumentErrors directiveArgumentRules subjectFor schema located directivePath
      definition.arguments arguments
  .ok (required ++ supplied)

/-- The selection-shape errors of one resolved field. A leaf output type must
not carry a selection set; a composite output type must carry a non-empty one,
which distinguishes the absent set from an empty one. -/
private def validateSelectionShape
    (schema : Schema) (located : LocatedDocument) (path : List LocationStep)
    (fieldName : String) (returnType : TypeRef) (selectionSet : Option (List Selection)) :
    Except LocationPathFailure (List FieldError) :=
  match outputShape schema returnType with
  | .leaf =>
    if selectionSet.isSome then do
      let position ← positionAt located path
      .ok [{ rule := .selectionShape, subject := .field fieldName, position := position }]
    else
      .ok []
  | .composite =>
    match selectionSet with
    | none => do
      let position ← positionAt located path
      .ok [{ rule := .selectionShape, subject := .field fieldName, position := position }]
    | some [] => do
      let position ← positionAt located path
      .ok [{ rule := .selectionShape, subject := .field fieldName, position := position }]
    | some (_ :: _) => .ok []
  | .unknown => .ok []

/-! ## Traversal -/

/-- The immutable inputs of one validation run. -/
private structure Context where
  /-- The schema the document is validated against. -/
  schema : Schema
  /-- The located document, which holds the structural positions. -/
  located : LocatedDocument
  /-- The document's fragment definitions, paired with their definition index. -/
  fragments : List (Nat × FragmentDefinition)
  /-- The budget for merge pair checks. -/
  mergeFuel : Nat

/-- Validate every executable directive application at `basePath` against the
location at which it is applied and against its effective directive
definition. A directive whose effective definition is absent is unknown; a
resolved directive is misplaced when it does not list the location, a second
application of a non-repeatable directive at the same location is refused, and
its arguments are checked against the definition's declared arguments. -/
private def validateDirectivesAt
    (context : Context) (basePath : List LocationStep) (directives : List Directive)
    (location : DirectiveLocation) : Except LocationPathFailure (List FieldError) :=
  go 0 [] directives
where
  go : Nat → List String → List Directive → Except LocationPathFailure (List FieldError)
    | _, _, [] => .ok []
    | index, seen, directive :: rest => do
      let directivePath := basePath ++ [.directive index]
      let position ← positionAt context.located directivePath
      let definition? := effectiveDirectiveDefinition context.schema directive.name
      let locationError? :=
        match definition? with
        | none =>
          some { rule := .directiveLocation,
                 subject := .directive directive.name location,
                 position := position }
        | some definition =>
          if definition.locations.contains location then
            none
          else
            some { rule := .directiveLocation,
                   subject := .directive directive.name location,
                   position := position }
      let repeatError? :=
        match definition? with
        | some definition =>
          if !definition.repeatable && seen.contains directive.name then
            some { rule := .duplicateDirective,
                   subject := .directive directive.name location,
                   position := position }
          else
            none
        | none => none
      let argumentErrors ←
        match definition? with
        | some definition =>
          validateDirectiveArguments context.schema context.located directivePath directive.name
            directive.arguments definition
        | none => pure []
      let here :=
        (match locationError? with
         | some error => [error]
         | none => []) ++
        (match repeatError? with
         | some error => [error]
         | none => []) ++
        argumentErrors
      let tail ← go (index + 1) (directive.name :: seen) rest
      .ok (here ++ tail)

/-- The directive errors of an operation's variable definitions, in source
order. -/
private def validateVariableDirectives
    (context : Context) (definitionPath : List LocationStep) :
    Nat → List VariableDefinition → Except LocationPathFailure (List FieldError)
  | _, [] => .ok []
  | index, definition :: rest => do
    let here ← validateDirectivesAt context
      (definitionPath ++ [.variableDefinition index]) definition.directives .variableDefinition
    let there ← validateVariableDirectives context definitionPath (index + 1) rest
    .ok (here ++ there)

mutual

/-- Validate a document's definitions. -/
private def validateDefinitions (context : Context) :
    Nat → Nat → List Definition → Except LocationPathFailure (List FieldError)
  | 0, _, _ => .ok []
  | _, _, [] => .ok []
  | fuel + 1, index, definition :: rest => do
    let here ← validateDefinition context fuel index definition
    let there ← validateDefinitions context fuel (index + 1) rest
    .ok (here ++ there)

/-- Validate one document definition: its directives, an operation's variable
directives and root, and the definition's selection set. -/
private def validateDefinition (context : Context) :
    Nat → Nat → Definition → Except LocationPathFailure (List FieldError)
  | 0, _, _ => .ok []
  | fuel + 1, index, definition =>
    match definition with
    | .operation operation => do
      let definitionPath := [.definition index]
      let operationLocation :=
        match operation.operationType with
        | .query => DirectiveLocation.query
        | .mutation => DirectiveLocation.mutation
        | .subscription => DirectiveLocation.subscription
      let directiveErrors ←
        validateDirectivesAt context definitionPath operation.directives operationLocation
      let variableErrors ←
        validateVariableDirectives context definitionPath 0 operation.variableDefinitions
      let rootOperation :=
        match operation.operationType with
        | .query => RootOperation.query
        | .mutation => RootOperation.mutation
        | .subscription => RootOperation.subscription
      let (rootErrors, parentType) ←
        match context.schema.rootOperation? rootOperation with
        | some rootName =>
          match context.schema.findType rootName with
          | some (.object _) => pure ([], some rootName)
          | _ => do
            let position ← positionAt context.located definitionPath
            pure ([{ rule := .operationRoot,
                     subject := .operationRoot operation.operationType,
                     position := position }], none)
        | none => do
          let position ← positionAt context.located definitionPath
          pure ([{ rule := .operationRoot,
                   subject := .operationRoot operation.operationType,
                   position := position }], none)
      let fieldErrors ←
        match parentType with
        | some parent =>
          validateSelections context fuel (some parent) (definitionPath ++ [.selectionSet])
            operation.selectionSet
        | none => pure []
      .ok (rootErrors ++ directiveErrors ++ variableErrors ++ fieldErrors)
    | .fragment fragment => do
      let definitionPath := [.definition index]
      let directiveErrors ←
        validateDirectivesAt context definitionPath fragment.directives .fragmentDefinition
      let fieldErrors ←
        validateSelections context fuel (some fragment.typeCondition)
          (definitionPath ++ [.selectionSet]) fragment.selectionSet
      .ok (directiveErrors ++ fieldErrors)

/-- Validate a selection set: its merge conflicts, then each selection. -/
private def validateSelections (context : Context) :
    Nat → Option String → List LocationStep → List Selection →
    Except LocationPathFailure (List FieldError)
  | 0, _, _, _ => .ok []
  | fuel + 1, parentType, selectionSetPath, selectionSet => do
    let mergedFields :=
      collectFields context.schema context.fragments context.mergeFuel parentType
        selectionSetPath selectionSet
    let merges ←
      mergeConflicts context.schema context.located context.fragments context.mergeFuel
        mergedFields
    let fieldErrors ←
      validateSelectionsAux context fuel parentType selectionSetPath selectionSet 0
    .ok (merges ++ fieldErrors)

/-- Validate each selection of a set in source order. -/
private def validateSelectionsAux (context : Context) :
    Nat → Option String → List LocationStep → List Selection → Nat →
    Except LocationPathFailure (List FieldError)
  | 0, _, _, _, _ => .ok []
  | _, _, _, [], _ => .ok []
  | fuel + 1, parentType, selectionSetPath, selection :: rest, index => do
    let path := selectionSetPath ++ [.selection index]
    let here ← validateSelection context fuel parentType path selection
    let there ← validateSelectionsAux context fuel parentType selectionSetPath rest (index + 1)
    .ok (here ++ there)

/-- Validate one selection: a field's directives, existence, arguments, shape,
and child selections; an inline fragment's directives and child selections; or
a fragment spread's directives. -/
private def validateSelection (context : Context) :
    Nat → Option String → List LocationStep → Selection →
    Except LocationPathFailure (List FieldError)
  | 0, _, _, _ => .ok []
  | fuel + 1, parentType, path, selection =>
    match selection with
    | .field alias name arguments directives selectionSet => do
      let directiveErrors ← validateDirectivesAt context path directives .field
      let fieldErrors ←
        validateField context fuel parentType path alias name arguments selectionSet
      .ok (directiveErrors ++ fieldErrors)
    | .inlineFragment typeCondition directives selectionSet => do
      let directiveErrors ← validateDirectivesAt context path directives .inlineFragment
      let nestedParent :=
        match typeCondition with
        | some name => some name
        | none => parentType
      let nestedErrors ←
        validateSelections context fuel nestedParent (path ++ [.selectionSet]) selectionSet
      .ok (directiveErrors ++ nestedErrors)
    | .fragmentSpread spread =>
      validateDirectivesAt context path spread.directives .fragmentSpread

/-- Validate one field occurrence: its existence and arguments when the parent
type is composite, its selection shape, and its child selections. -/
private def validateField (context : Context) :
    Nat → Option String → List LocationStep → Option String → String →
    List Argument → Option (List Selection) →
    Except LocationPathFailure (List FieldError)
  | 0, _, _, _, _, _, _ => .ok []
  | fuel + 1, parentType, path, _alias, name, arguments, selectionSet =>
    match parentType with
    | some parent =>
      if isCompositeTypeName context.schema parent then
        match fieldDefinitionFor context.schema parent name with
        | none => do
          let position ← positionAt context.located path
          .ok [{ rule := .fieldExists, subject := .field name, position := position }]
        | some definition => do
          let argumentErrors ←
            validateFieldArguments context.schema context.located path name arguments definition
          let shapeErrors ←
            validateSelectionShape context.schema context.located path name definition.typeRef
              selectionSet
          let nestedErrors ←
            match outputShape context.schema definition.typeRef, selectionSet with
            | .leaf, _ => pure []
            | _, some selections =>
              match selections with
              | [] => pure []
              | _ :: _ =>
                validateSelections context fuel (some (namedTypeOf definition.typeRef))
                  (path ++ [.selectionSet]) selections
            | _, none => pure []
          .ok (argumentErrors ++ shapeErrors ++ nestedErrors)
      else
        match selectionSet with
        | some selections =>
          match selections with
          | [] => .ok []
          | _ :: _ =>
            validateSelections context fuel parentType (path ++ [.selectionSet]) selections
        | none => .ok []
    | none =>
      match selectionSet with
      | some selections =>
        match selections with
        | [] => .ok []
        | _ :: _ =>
          validateSelections context fuel parentType (path ++ [.selectionSet]) selections
      | none => .ok []

end

/-! ## Entry point -/

/-- Remove later exact duplicates while preserving the first occurrence. -/
private def sameError (a b : FieldError) : Bool :=
  decide (a.rule = b.rule) && decide (a.subject = b.subject) &&
    decide (a.position = b.position)

private def dedupeErrors (errors : List FieldError) : List FieldError :=
  let rec go (seen : List FieldError) : List FieldError → List FieldError
    | [] => []
    | error :: rest =>
      if seen.any (fun other => sameError other error) then
        go seen rest
      else
        error :: go (error :: seen) rest
  go [] errors

/-- Validate the fields, arguments, selection shapes, field merging, directive
placements, directive repeatability, and directive arguments of a located
executable document against `schema`.

The result is the array of rule errors in validation-pass emission order,
after later exact duplicates of an earlier error are removed. A position
lookup that fails for a path the traversal generated is returned as a
`LocationPathFailure` instead. -/
def validateFields (schema : Schema) (located : LocatedDocument) :
    Except LocationPathFailure (Array FieldError) := do
  let document := located.document
  let size := document.definitions.length + documentSelectionCount document + 1
  let context : Context :=
    { schema := schema
      located := located
      fragments := fragmentDefinitions document
      mergeFuel := size * size * size * size + 1 }
  let errors ← validateDefinitions context (8 * size + 8) 0 document.definitions
  .ok (dedupeErrors errors).toArray

/-! ## Proof-facing interface -/

/-- Whether a field occurrence with the given name resolves on its static parent type.

An occurrence whose static parent is an object or interface type resolves when the type
declares the field; `__typename` resolves on every composite type and a union declares no
other field. An occurrence without a static parent, or whose static parent is not a
composite type, carries no existence requirement. -/
def fieldResolvesOnParent (schema : Schema) (parent : Option String) (name : String) : Prop :=
  match parent with
  | none => True
  | some parentName =>
    isCompositeTypeName schema parentName = true →
      (fieldDefinitionFor schema parentName name).isSome

/-- The static parent type of a field occurrence's nested selection set, derived from the
occurrence itself: the declared output type of the field it resolves to, the enclosing
parent when that parent is not composite, and no parent when the field does not resolve. -/
def nestedFieldParent (schema : Schema) (parent : Option String) (name : String) : Option String :=
  match parent with
  | none => none
  | some parentName =>
    if isCompositeTypeName schema parentName then
      match fieldDefinitionFor schema parentName name with
      | some definition => some (namedTypeOf definition.typeRef)
      | none => none
    else
      some parentName

mutual

/-- Every field occurrence in a selection set, statically contained in `parent`, resolves on
the composite type that contains it. -/
def selectionSetDeclaresFieldsOnParents
    (schema : Schema) (parent : Option String) (selectionSet : List Selection) : Prop :=
  match selectionSet with
  | [] => True
  | selection :: rest =>
    selectionDeclaresFieldsOnParents schema parent selection ∧
      selectionSetDeclaresFieldsOnParents schema parent rest

/-- A selection's field occurrences resolve on the composite types that statically contain
them. A field's own nested selections are checked against the static parent derived from the
field occurrence; an inline fragment's selections are checked against its type condition,
or against the enclosing parent when it carries none; a fragment spread contributes no
occurrence of its own, because the fragment body is checked at its own definition. -/
def selectionDeclaresFieldsOnParents
    (schema : Schema) (parent : Option String) (selection : Selection) : Prop :=
  match selection with
  | .field _ name _ _ selectionSet =>
    fieldResolvesOnParent schema parent name ∧
      (match selectionSet with
       | none => True
       | some inner =>
         selectionSetDeclaresFieldsOnParents schema (nestedFieldParent schema parent name)
           inner)
  | .inlineFragment typeCondition _ selectionSet =>
    selectionSetDeclaresFieldsOnParents schema
      (match typeCondition with
       | some name => some name
       | none => parent)
      selectionSet
  | .fragmentSpread _ => True

end

/-- The declared name of an object type serving as the schema's root for the given root
operation, when the schema supplies one. -/
def objectRootOperationName (schema : Schema) (operation : RootOperation) : Option String :=
  match schema.rootOperation? operation with
  | some name =>
    match schema.findType name with
    | some (.object _) => some name
    | _ => none
  | none => none

/-- The static parent type of an operation's root selections: the object type the schema
supplies at that operation's root, when it supplies one. -/
def operationRootParent (schema : Schema) : OperationType → Option String
  | .query => objectRootOperationName schema .query
  | .mutation => objectRootOperationName schema .mutation
  | .subscription => objectRootOperationName schema .subscription

/-- A definition's field occurrences resolve on the composite types that statically contain
them: an operation's selections are checked against the object type the schema supplies as
that operation's root, and a fragment's selections against the fragment's type condition. -/
def definitionDeclaresFieldsOnParents (schema : Schema) : Definition → Prop
  | .operation operation =>
    selectionSetDeclaresFieldsOnParents schema
      (operationRootParent schema operation.operationType) operation.selectionSet
  | .fragment fragment =>
    selectionSetDeclaresFieldsOnParents schema (some fragment.typeCondition)
      fragment.selectionSet

/-- Every field occurrence in an executable document resolves on the composite type that
statically contains it.

The static parent of an operation's selections is the object type the schema supplies as
that operation's root; an operation without such a root carries no existence requirement.
The static parent of a fragment body is the fragment's type condition. A field occurrence
resolves on its parent when the parent is an object or interface type that declares the
field, or when the occurrence is `__typename` on any composite type; a union declares only
`__typename`. A field occurrence's nested selections are checked against its declared output
composite type, and an inline fragment's selections against its type condition, inheriting
the enclosing parent when it carries none. -/
def SelectedFieldsDeclaredOnParents (schema : Schema) (document : Document) : Prop :=
  ∀ definition, definition ∈ document.definitions →
    definitionDeclaresFieldsOnParents schema definition


/-! ## Soundness of the field layer -/

/-- The selection count of one selection: one plus the count of its nested set. -/
private def selectionSize (selection : Selection) : Nat :=
  selectionCount [selection]

/-- The count of the selection set shape a field carries: one plus the count of a written
set. -/
private def fieldSize (selectionSet : Option (List Selection)) : Nat :=
  match selectionSet with
  | none => 1
  | some inner => 1 + selectionCount inner

/-- The selection count of a definition list, summed over its definitions. -/
private def definitionsSelectionCount : List Definition → Nat
  | [] => 0
  | definition :: rest =>
    definitionSelectionCount definition + definitionsSelectionCount rest

/-- Folding the selection count over a definition list adds the accumulated count to the
list's own sum. -/
private theorem foldl_definitionSelectionCount (definitions : List Definition) (acc : Nat) :
    definitions.foldl (fun total definition => total + definitionSelectionCount definition) acc =
      acc + definitionsSelectionCount definitions := by
  induction definitions generalizing acc with
  | nil => simp [definitionsSelectionCount]
  | cons definition rest ih =>
    simp only [List.foldl_cons, definitionsSelectionCount]
    rw [ih]
    omega

/-- The document's selection count is the sum of its definitions' counts. -/
private theorem documentSelectionCount_eq_definitionsSelectionCount (document : Document) :
    documentSelectionCount document = definitionsSelectionCount document.definitions := by
  simp only [documentSelectionCount]
  rw [foldl_definitionSelectionCount]
  omega

/-- The `pure` of `Except` is its success constructor. -/
private theorem pureOk {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

/-- Decompose a successful `Except` bind: the left computation succeeded with a value that
the continuation maps to the observed success. -/
private theorem except_bind_eq_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β)
    (b : β) : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a =>
    have h : (Except.ok a >>= f) = f a := rfl
    rw [h]
    simp
  | error e =>
    have h : (Except.error e >>= f) = Except.error e := rfl
    rw [h]
    simp

/-- The selection count of a cons is the head selection's count plus the tail's. -/
private theorem selectionCount_cons (selection : Selection) (rest : List Selection) :
    selectionCount (selection :: rest) = selectionSize selection + selectionCount rest := by
  cases selection with
  | field alias name arguments directives selectionSet =>
    cases selectionSet with
    | none => simp [selectionSize, selectionCount]
    | some inner => simp [selectionSize, selectionCount]
  | inlineFragment typeCondition directives selectionSet =>
    simp [selectionSize, selectionCount]
  | fragmentSpread spread => simp [selectionSize, selectionCount]

/-- A field selection's count is the count of its own selection set shape. -/
private theorem selectionSize_field (alias : Option String) (name : String)
    (arguments : List Argument) (directives : List Directive)
    (selectionSet : Option (List Selection)) :
    selectionSize (.field alias name arguments directives selectionSet) =
      fieldSize selectionSet := by
  cases selectionSet with
  | none => simp [selectionSize, fieldSize, selectionCount]
  | some inner => simp [selectionSize, fieldSize, selectionCount]

/-- An inline fragment's count is one plus the count of its selection set. -/
private theorem selectionSize_inlineFragment (typeCondition : Option String)
    (directives : List Directive) (selectionSet : List Selection) :
    selectionSize (.inlineFragment typeCondition directives selectionSet) =
      1 + selectionCount selectionSet := by
  simp [selectionSize, selectionCount]

/-- A selection's count is positive. -/
private theorem one_le_selectionSize (selection : Selection) : 1 ≤ selectionSize selection := by
  cases selection with
  | field alias name arguments directives selectionSet =>
    cases selectionSet with
    | none => simp [selectionSize, selectionCount]
    | some inner => simp [selectionSize, selectionCount]
  | inlineFragment typeCondition directives selectionSet =>
    simp [selectionSize, selectionCount]
  | fragmentSpread spread => simp [selectionSize, selectionCount]

/-- Removing later duplicates never empties a non-empty error list. -/
private theorem dedupeErrors_cons_ne_nil (error : FieldError) (rest : List FieldError) :
    dedupeErrors (error :: rest) ≠ [] := by
  unfold dedupeErrors
  simp only [dedupeErrors.go]
  simp

/-- An empty deduplicated array means the original error list was empty. -/
private theorem eq_nil_of_dedupeErrors_toArray_eq_empty (errors : List FieldError)
    (h : (dedupeErrors errors).toArray = #[]) : errors = [] := by
  cases errors with
  | nil => rfl
  | cons error rest =>
    have hne := dedupeErrors_cons_ne_nil error rest
    have hnil : dedupeErrors (error :: rest) = [] := by
      have := congrArg Array.toList h
      simpa using this
    exact absurd hnil hne

/-- A leaf output type rejects any written selection set: the shape check reports an error
rather than succeeding with no errors. -/
private theorem selectionShape_leaf_not_ok_nil
    (schema : Schema) (located : LocatedDocument) (path : List LocationStep)
    (fieldName : String) (typeRef : TypeRef) (selectionSet : List Selection)
    (hshape : outputShape schema typeRef = .leaf) :
    validateSelectionShape schema located path fieldName typeRef (some selectionSet) ≠ .ok [] := by
  intro h
  unfold validateSelectionShape at h
  rw [hshape] at h
  simp only [Option.isSome_some, ite_true] at h
  rw [except_bind_eq_ok] at h
  obtain ⟨position, _hposition, hnil⟩ := h
  simp at hnil

/-- The bounded traversal reports no error exactly when every field occurrence it reaches
resolves on the composite type that statically contains it. Each component carries the fuel
its structure needs, so running out of budget cannot silently skip an occurrence. -/
private theorem validateFields_sound_core (context : Context) (fuel : Nat) :
    (∀ (index : Nat) (definitions : List Definition),
      validateDefinitions context fuel index definitions = .ok [] →
      4 * definitionsSelectionCount definitions + definitions.length + 13 ≤ fuel →
      ∀ definition, definition ∈ definitions →
        definitionDeclaresFieldsOnParents context.schema definition) ∧
    (∀ (index : Nat) (definition : Definition),
      validateDefinition context fuel index definition = .ok [] →
      4 * definitionSelectionCount definition + 10 ≤ fuel →
      definitionDeclaresFieldsOnParents context.schema definition) ∧
    (∀ (parentType : Option String) (selectionSetPath : List LocationStep)
        (selectionSet : List Selection),
      validateSelections context fuel parentType selectionSetPath selectionSet = .ok [] →
      4 * selectionCount selectionSet + 9 ≤ fuel →
      selectionSetDeclaresFieldsOnParents context.schema parentType selectionSet) ∧
    (∀ (parentType : Option String) (selectionSetPath : List LocationStep)
        (selectionSet : List Selection) (index : Nat),
      validateSelectionsAux context fuel parentType selectionSetPath selectionSet index = .ok [] →
      4 * selectionCount selectionSet + 8 ≤ fuel →
      selectionSetDeclaresFieldsOnParents context.schema parentType selectionSet) ∧
    (∀ (parentType : Option String) (path : List LocationStep) (selection : Selection),
      validateSelection context fuel parentType path selection = .ok [] →
      4 * selectionSize selection + 7 ≤ fuel →
      selectionDeclaresFieldsOnParents context.schema parentType selection) ∧
    (∀ (parentType : Option String) (path : List LocationStep) (alias : Option String)
        (name : String) (arguments : List Argument) (selectionSet : Option (List Selection)),
      validateField context fuel parentType path alias name arguments selectionSet = .ok [] →
      4 * fieldSize selectionSet + 6 ≤ fuel →
      fieldResolvesOnParent context.schema parentType name ∧
        (match selectionSet with
         | none => True
         | some inner =>
           selectionSetDeclaresFieldsOnParents context.schema
             (nestedFieldParent context.schema parentType name) inner)) := by
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro; omega)
    | succ m =>
      obtain ⟨ihD1, ihD2, ihS1, ihS1aux, ihS2, ihS3⟩ := ih m (Nat.lt_succ_self m)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- validateDefinitions
        intro index definitions h hfuel
        cases definitions with
        | nil => intro definition hmem; exact absurd hmem (by simp)
        | cons head rest =>
          simp only [validateDefinitions] at h
          simp only [except_bind_eq_ok, Except.ok.injEq] at h
          obtain ⟨here, hhere, there, hthere, hnil⟩ := h
          simp only [List.append_eq_nil_iff] at hnil
          obtain ⟨hhereNil, hthereNil⟩ := hnil
          rw [hhereNil] at hhere
          rw [hthereNil] at hthere
          intro d hmem
          rcases List.mem_cons.mp hmem with hd | hmem
          · rw [hd]
            exact ihD2 index head hhere (by
              simp only [definitionsSelectionCount, List.length_cons] at hfuel
              omega)
          · exact ihD1 (index + 1) rest hthere (by
              simp only [definitionsSelectionCount, List.length_cons] at hfuel
              omega) d hmem
      · -- validateDefinition
        intro index definition h hfuel
        cases definition with
        | operation operation =>
          rcases operation with
            ⟨operationType, name, variableDefinitions, directives, selectionSet⟩
          cases operationType with
          | query =>
            simp only [validateDefinition] at h
            simp only [except_bind_eq_ok] at h
            obtain ⟨directiveErrors, _hdir, variableErrors, _hvar, h⟩ := h
            split at h
            · rename_i rootName heqRoot
              split at h
              · rename_i objectDefinition heqType
                simp only [except_bind_eq_ok] at h
                obtain ⟨__x, hx, hfinal⟩ := h
                simp only [pureOk, Except.ok.injEq] at hx
                cases hx
                simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
                obtain ⟨fieldErrors, hfield, hnil⟩ := hfinal
                simp only [List.nil_append, List.append_eq_nil_iff] at hnil
                obtain ⟨⟨_, _⟩, hfieldNil⟩ := hnil
                rw [hfieldNil] at hfield
                have hparentEq : operationRootParent context.schema .query = some rootName := by
                  simp [operationRootParent, objectRootOperationName, heqRoot, heqType]
                have hsound := ihS1 (some rootName) ([.definition index] ++ [.selectionSet])
                  selectionSet hfield (by
                    simp only [definitionSelectionCount] at hfuel
                    omega)
                simpa only [definitionDeclaresFieldsOnParents, hparentEq] using hsound
              · rename_i heqType
                simp only [except_bind_eq_ok] at h
                obtain ⟨position, _hposition, h⟩ := h
                obtain ⟨__x, hx, hfinal⟩ := h
                simp only [pureOk, Except.ok.injEq] at hx
                cases hx
                simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
                obtain ⟨fieldErrors, _hfield, hnil⟩ := hfinal
                simp at hnil
            · rename_i heqRoot
              simp only [except_bind_eq_ok] at h
              obtain ⟨position, _hposition, h⟩ := h
              obtain ⟨__x, hx, hfinal⟩ := h
              simp only [pureOk, Except.ok.injEq] at hx
              cases hx
              simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
              obtain ⟨fieldErrors, _hfield, hnil⟩ := hfinal
              simp at hnil
          | mutation =>
            simp only [validateDefinition] at h
            simp only [except_bind_eq_ok] at h
            obtain ⟨directiveErrors, _hdir, variableErrors, _hvar, h⟩ := h
            split at h
            · rename_i rootName heqRoot
              split at h
              · rename_i objectDefinition heqType
                simp only [except_bind_eq_ok] at h
                obtain ⟨__x, hx, hfinal⟩ := h
                simp only [pureOk, Except.ok.injEq] at hx
                cases hx
                simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
                obtain ⟨fieldErrors, hfield, hnil⟩ := hfinal
                simp only [List.nil_append, List.append_eq_nil_iff] at hnil
                obtain ⟨⟨_, _⟩, hfieldNil⟩ := hnil
                rw [hfieldNil] at hfield
                have hparentEq : operationRootParent context.schema .mutation = some rootName := by
                  simp [operationRootParent, objectRootOperationName, heqRoot, heqType]
                have hsound := ihS1 (some rootName) ([.definition index] ++ [.selectionSet])
                  selectionSet hfield (by
                    simp only [definitionSelectionCount] at hfuel
                    omega)
                simpa only [definitionDeclaresFieldsOnParents, hparentEq] using hsound
              · rename_i heqType
                simp only [except_bind_eq_ok] at h
                obtain ⟨position, _hposition, h⟩ := h
                obtain ⟨__x, hx, hfinal⟩ := h
                simp only [pureOk, Except.ok.injEq] at hx
                cases hx
                simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
                obtain ⟨fieldErrors, _hfield, hnil⟩ := hfinal
                simp at hnil
            · rename_i heqRoot
              simp only [except_bind_eq_ok] at h
              obtain ⟨position, _hposition, h⟩ := h
              obtain ⟨__x, hx, hfinal⟩ := h
              simp only [pureOk, Except.ok.injEq] at hx
              cases hx
              simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
              obtain ⟨fieldErrors, _hfield, hnil⟩ := hfinal
              simp at hnil
          | subscription =>
            simp only [validateDefinition] at h
            simp only [except_bind_eq_ok] at h
            obtain ⟨directiveErrors, _hdir, variableErrors, _hvar, h⟩ := h
            split at h
            · rename_i rootName heqRoot
              split at h
              · rename_i objectDefinition heqType
                simp only [except_bind_eq_ok] at h
                obtain ⟨__x, hx, hfinal⟩ := h
                simp only [pureOk, Except.ok.injEq] at hx
                cases hx
                simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
                obtain ⟨fieldErrors, hfield, hnil⟩ := hfinal
                simp only [List.nil_append, List.append_eq_nil_iff] at hnil
                obtain ⟨⟨_, _⟩, hfieldNil⟩ := hnil
                rw [hfieldNil] at hfield
                have hparentEq : operationRootParent context.schema .subscription = some rootName := by
                  simp [operationRootParent, objectRootOperationName, heqRoot, heqType]
                have hsound := ihS1 (some rootName) ([.definition index] ++ [.selectionSet])
                  selectionSet hfield (by
                    simp only [definitionSelectionCount] at hfuel
                    omega)
                simpa only [definitionDeclaresFieldsOnParents, hparentEq] using hsound
              · rename_i heqType
                simp only [except_bind_eq_ok] at h
                obtain ⟨position, _hposition, h⟩ := h
                obtain ⟨__x, hx, hfinal⟩ := h
                simp only [pureOk, Except.ok.injEq] at hx
                cases hx
                simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
                obtain ⟨fieldErrors, _hfield, hnil⟩ := hfinal
                simp at hnil
            · rename_i heqRoot
              simp only [except_bind_eq_ok] at h
              obtain ⟨position, _hposition, h⟩ := h
              obtain ⟨__x, hx, hfinal⟩ := h
              simp only [pureOk, Except.ok.injEq] at hx
              cases hx
              simp only [except_bind_eq_ok, Except.ok.injEq] at hfinal
              obtain ⟨fieldErrors, _hfield, hnil⟩ := hfinal
              simp at hnil
        | fragment fragment =>
          simp only [validateDefinition] at h
          simp only [except_bind_eq_ok, Except.ok.injEq] at h
          obtain ⟨directiveErrors, _hdir, fieldErrors, hfield, hnil⟩ := h
          simp only [List.append_eq_nil_iff] at hnil
          obtain ⟨_hdirNil, hfieldNil⟩ := hnil
          rw [hfieldNil] at hfield
          have hselect := ihS1 (some fragment.typeCondition)
            ([.definition index] ++ [.selectionSet]) fragment.selectionSet hfield (by
              simp only [definitionSelectionCount] at hfuel
              omega)
          simpa only [definitionDeclaresFieldsOnParents] using hselect
      · -- validateSelections
        intro parentType selectionSetPath selectionSet h hfuel
        simp only [validateSelections] at h
        simp only [except_bind_eq_ok, Except.ok.injEq] at h
        obtain ⟨merges, _hmerges, fieldErrors, haux, hnil⟩ := h
        simp only [List.append_eq_nil_iff] at hnil
        obtain ⟨_, fieldErrorsNil⟩ := hnil
        rw [fieldErrorsNil] at haux
        exact ihS1aux parentType selectionSetPath selectionSet 0 haux (by omega)
      · -- validateSelectionsAux
        intro parentType selectionSetPath selectionSet index h hfuel
        cases selectionSet with
        | nil => trivial
        | cons selection rest =>
          simp only [validateSelectionsAux] at h
          simp only [except_bind_eq_ok, Except.ok.injEq] at h
          obtain ⟨here, hhere, there, hthere, hnil⟩ := h
          simp only [List.append_eq_nil_iff] at hnil
          obtain ⟨hereNil, thereNil⟩ := hnil
          rw [hereNil] at hhere
          rw [thereNil] at hthere
          constructor
          · refine ihS2 parentType (selectionSetPath ++ [.selection index]) selection hhere ?_
            rw [selectionCount_cons] at hfuel
            have hone := one_le_selectionSize selection
            omega
          · refine ihS1aux parentType selectionSetPath rest (index + 1) hthere ?_
            rw [selectionCount_cons] at hfuel
            have hone := one_le_selectionSize selection
            omega
      · -- validateSelection
        intro parentType path selection h hfuel
        cases selection with
        | field alias name arguments directives selectionSet =>
          cases selectionSet with
          | none =>
            simp only [validateSelection] at h
            simp only [except_bind_eq_ok, Except.ok.injEq] at h
            obtain ⟨directiveErrors, _hdir, fieldErrors, hfield, hnil⟩ := h
            simp only [List.append_eq_nil_iff] at hnil
            obtain ⟨_, fieldErrorsNil⟩ := hnil
            rw [fieldErrorsNil] at hfield
            refine ihS3 parentType path alias name arguments none hfield ?_
            rw [selectionSize_field] at hfuel
            simp only [fieldSize] at hfuel ⊢
            omega
          | some inner =>
            simp only [validateSelection] at h
            simp only [except_bind_eq_ok, Except.ok.injEq] at h
            obtain ⟨directiveErrors, _hdir, fieldErrors, hfield, hnil⟩ := h
            simp only [List.append_eq_nil_iff] at hnil
            obtain ⟨_, fieldErrorsNil⟩ := hnil
            rw [fieldErrorsNil] at hfield
            refine ihS3 parentType path alias name arguments (some inner) hfield ?_
            rw [selectionSize_field] at hfuel
            simp only [fieldSize] at hfuel ⊢
            omega
        | inlineFragment typeCondition directives selectionSet =>
          cases typeCondition with
          | none =>
            simp only [validateSelection] at h
            simp only [except_bind_eq_ok, Except.ok.injEq] at h
            obtain ⟨directiveErrors, _hdir, nestedErrors, hnested, hnil⟩ := h
            simp only [List.append_eq_nil_iff] at hnil
            obtain ⟨_, nestedErrorsNil⟩ := hnil
            rw [nestedErrorsNil] at hnested
            refine ihS1 parentType (path ++ [.selectionSet]) selectionSet hnested ?_
            rw [selectionSize_inlineFragment] at hfuel
            omega
          | some condition =>
            simp only [validateSelection] at h
            simp only [except_bind_eq_ok, Except.ok.injEq] at h
            obtain ⟨directiveErrors, _hdir, nestedErrors, hnested, hnil⟩ := h
            simp only [List.append_eq_nil_iff] at hnil
            obtain ⟨_, nestedErrorsNil⟩ := hnil
            rw [nestedErrorsNil] at hnested
            refine ihS1 (some condition) (path ++ [.selectionSet]) selectionSet hnested ?_
            rw [selectionSize_inlineFragment] at hfuel
            omega
        | fragmentSpread spread => trivial
      · -- validateField
        intro parentType path alias name arguments selectionSet h hfuel
        cases parentType with
        | none =>
          cases selectionSet with
          | none => exact ⟨trivial, trivial⟩
          | some inner =>
            cases inner with
            | nil => exact ⟨trivial, trivial⟩
            | cons first rest =>
              simp only [validateField] at h
              refine ⟨trivial, ?_⟩
              simp only [nestedFieldParent]
              exact ihS1 none (path ++ [.selectionSet]) (first :: rest) h (by
                simp only [fieldSize] at hfuel
                omega)
        | some parent =>
          cases hcomp : isCompositeTypeName context.schema parent with
          | false =>
            cases selectionSet with
            | none => exact ⟨by simp [fieldResolvesOnParent, hcomp], trivial⟩
            | some inner =>
              cases inner with
              | nil => exact ⟨by simp [fieldResolvesOnParent, hcomp], trivial⟩
              | cons first rest =>
                simp only [validateField, hcomp, Bool.false_eq_true, ite_false] at h
                refine ⟨by simp [fieldResolvesOnParent, hcomp], ?_⟩
                simp only [nestedFieldParent, hcomp, Bool.false_eq_true, ite_false]
                exact ihS1 (some parent) (path ++ [.selectionSet]) (first :: rest) h (by
                  simp only [fieldSize] at hfuel
                  omega)
          | true =>
            cases hfield : fieldDefinitionFor context.schema parent name with
            | none =>
              simp only [validateField, hcomp, hfield, ite_true] at h
              simp only [except_bind_eq_ok, Except.ok.injEq] at h
              obtain ⟨position, _hposition, hnil⟩ := h
              simp at hnil
            | some definition =>
              cases selectionSet with
              | none =>
                exact ⟨by simp [fieldResolvesOnParent, hcomp, hfield], trivial⟩
              | some inner =>
                cases inner with
                | nil =>
                  exact ⟨by simp [fieldResolvesOnParent, hcomp, hfield], trivial⟩
                | cons first rest =>
                  cases hshape : outputShape context.schema definition.typeRef with
                  | leaf =>
                    simp only [validateField, hcomp, hfield, hshape, ite_true] at h
                    simp only [except_bind_eq_ok, Except.ok.injEq] at h
                    obtain ⟨argumentErrors, _harg, shapeErrors, hshapeErrors, nestedErrors,
                      _hnested, hnil⟩ := h
                    simp only [List.append_eq_nil_iff] at hnil
                    obtain ⟨⟨_hargNil, hshapeNil⟩, _hnestNil⟩ := hnil
                    rw [hshapeNil] at hshapeErrors
                    exact absurd hshapeErrors (selectionShape_leaf_not_ok_nil context.schema
                      context.located path name definition.typeRef (first :: rest) hshape)
                  | composite =>
                    simp only [validateField, hcomp, hfield, hshape, ite_true] at h
                    simp only [except_bind_eq_ok, Except.ok.injEq] at h
                    obtain ⟨argumentErrors, _harg, shapeErrors, _hshapeErrors, nestedErrors,
                      hnested, hnil⟩ := h
                    simp only [List.append_eq_nil_iff] at hnil
                    obtain ⟨⟨_hargNil, _hshapeNil⟩, hnestNil⟩ := hnil
                    rw [hnestNil] at hnested
                    refine ⟨by simp [fieldResolvesOnParent, hcomp, hfield], ?_⟩
                    simp only [nestedFieldParent, hcomp, hfield]
                    exact ihS1 (some (namedTypeOf definition.typeRef))
                      (path ++ [.selectionSet]) (first :: rest) hnested (by
                        simp only [fieldSize] at hfuel
                        omega)
                  | unknown =>
                    simp only [validateField, hcomp, hfield, hshape, ite_true] at h
                    simp only [except_bind_eq_ok, Except.ok.injEq] at h
                    obtain ⟨argumentErrors, _harg, shapeErrors, _hshapeErrors, nestedErrors,
                      hnested, hnil⟩ := h
                    simp only [List.append_eq_nil_iff] at hnil
                    obtain ⟨⟨_hargNil, _hshapeNil⟩, hnestNil⟩ := hnil
                    rw [hnestNil] at hnested
                    refine ⟨by simp [fieldResolvesOnParent, hcomp, hfield], ?_⟩
                    simp only [nestedFieldParent, hcomp, hfield]
                    exact ihS1 (some (namedTypeOf definition.typeRef))
                      (path ++ [.selectionSet]) (first :: rest) hnested (by
                        simp only [fieldSize] at hfuel
                        omega)

/-- The field layer is sound: when `validateFields` reports no error, every field occurrence
in the document resolves on the composite type that statically contains it. -/
theorem validateFields_sound (schema : Schema) (located : LocatedDocument)
    (h : validateFields schema located = .ok #[]) :
    SelectedFieldsDeclaredOnParents schema located.document := by
  intro definition hmem
  simp only [validateFields] at h
  simp only [except_bind_eq_ok, Except.ok.injEq] at h
  obtain ⟨errors, herrors, hdedupe⟩ := h
  have herrorsNil : errors = [] := eq_nil_of_dedupeErrors_toArray_eq_empty errors hdedupe
  rw [herrorsNil] at herrors
  have hneed : 4 * definitionsSelectionCount located.document.definitions +
      located.document.definitions.length + 13 ≤
      8 * (located.document.definitions.length + documentSelectionCount located.document + 1) + 8 := by
    rw [documentSelectionCount_eq_definitionsSelectionCount]
    omega
  have hall := validateFields_sound_core
    { schema := schema
      located := located
      fragments := fragmentDefinitions located.document
      mergeFuel := (located.document.definitions.length +
          documentSelectionCount located.document + 1) *
        (located.document.definitions.length + documentSelectionCount located.document + 1) *
        (located.document.definitions.length + documentSelectionCount located.document + 1) *
        (located.document.definitions.length + documentSelectionCount located.document + 1) + 1 }
    (8 * (located.document.definitions.length + documentSelectionCount located.document + 1) + 8)
  exact hall.1 0 located.document.definitions herrors hneed definition hmem

/-! ## Acceptance of field-only documents -/

mutual
/-- A selection is a field occurrence whose nested selection set (when written) is itself a
list of field occurrences: it carries no inline fragment and no fragment spread. -/
def SelectionFieldOnly : Selection → Prop
  | .field _ _ _ _ none => True
  | .field _ _ _ _ (some inner) => SelectionSetFieldOnly inner
  | .inlineFragment _ _ _ => False
  | .fragmentSpread _ => False

/-- Every selection of the set is a field occurrence. -/
def SelectionSetFieldOnly : List Selection → Prop
  | [] => True
  | selection :: rest => SelectionFieldOnly selection ∧ SelectionSetFieldOnly rest
end

/-- The response keys of the fields a selection set directly contains, in source order. A
selection that is not a field contributes no key. -/
def selectionResponseKeys : List Selection → List String
  | [] => []
  | .field alias name _ _ _ :: rest => responseKeyOf alias name :: selectionResponseKeys rest
  | _ :: rest => selectionResponseKeys rest

/-- The arguments a field occurrence supplies are accepted by the field layer against the
definition the occurrence resolves to: every argument position resolves in the located
document, no argument name repeats, every required declared argument is supplied, and every
supplied name is declared with a compatible literal type. -/
def ArgumentsAccepted (schema : Schema) (located : LocatedDocument) (path : List LocationStep)
    (definition : FieldDefinition) (arguments : List Argument) : Prop :=
  (∀ index, index < arguments.length →
      (located.positionAt? (path ++ [.argument index])).isSome = true) ∧
  (arguments.map (fun argument => argument.name)).Nodup ∧
  (∀ input, input ∈ definition.arguments → inputIsRequired input = true →
      arguments.any (fun argument => argument.name == input.name) = true) ∧
  (∀ (index : Nat) (argument : Argument),
      arguments[index]? = some argument →
        ∃ input, definition.arguments.find? (fun declared => declared.name == argument.name) =
            some input ∧
          valueCompatible schema input.typeRef argument.value = true)

/-- A field occurrence's written selection set matches its resolved output type: a leaf type
carries none, and a composite type carries a non-empty set. An undeclared output type leaves
the shape for the nested checks. -/
def SelectionShapeAccepted (schema : Schema) (typeRef : TypeRef)
    (selectionSet : Option (List Selection)) : Prop :=
  match outputShape schema typeRef with
  | .leaf => selectionSet = none
  | .composite => ∃ inner, selectionSet = some inner ∧ inner ≠ []
  | .unknown => True

/-- A field occurrence resolves on its composite parent to a declared definition whose
arguments and written selection shape are accepted. -/
def FieldDefinitionAccepted (schema : Schema) (located : LocatedDocument) (parentName : String)
    (path : List LocationStep) (name : String) (arguments : List Argument)
    (selectionSet : Option (List Selection)) : Prop :=
  ∃ definition, fieldDefinitionFor schema parentName name = some definition ∧
    ArgumentsAccepted schema located path definition arguments ∧
    SelectionShapeAccepted schema definition.typeRef selectionSet

mutual
/-- The field layer accepts every occurrence of a selection set as the selections of static
parent `parent`, whose first selection occupies index `index` of `path`: each is a field
occurrence, no two share a response key, and each is accepted with its nested selections. -/
inductive SelectionSetAccepted (schema : Schema) (located : LocatedDocument) :
    Option String → List LocationStep → Nat → List Selection → Prop where
  /-- The empty selection set is accepted. -/
  | nil (parent : Option String) (path : List LocationStep) (index : Nat) :
      SelectionSetAccepted schema located parent path index []
  /-- A non-empty selection set is accepted when it is field-only, no two of its direct field
  occurrences share a response key, its first selection is an accepted field occurrence, and
  the rest is accepted. -/
  | cons (parent : Option String) (path : List LocationStep) (index : Nat)
      (selection : Selection) (rest : List Selection) :
      SelectionSetFieldOnly (selection :: rest) →
      (selectionResponseKeys (selection :: rest)).Pairwise (fun left right => left ≠ right) →
      SelectionAccepted schema located parent (path ++ [.selection index]) selection →
      SelectionSetAccepted schema located parent path (index + 1) rest →
      SelectionSetAccepted schema located parent path index (selection :: rest)

/-- The field layer accepts one field occurrence under static parent `parent`: it carries no
directive, and its nested selections (if any) are accepted where the traversal checks them. -/
inductive SelectionAccepted (schema : Schema) (located : LocatedDocument) :
    Option String → List LocationStep → Selection → Prop where
  /-- A field without a static parent and no nested selection set. -/
  | fieldNoParent (path : List LocationStep) (alias : Option String) (name : String)
      (arguments : List Argument) (directives : List Directive) :
      directives = [] →
      SelectionAccepted schema located none path (.field alias name arguments directives none)
  /-- A field without a static parent and an empty nested selection set. -/
  | fieldNoParentEmpty (path : List LocationStep) (alias : Option String) (name : String)
      (arguments : List Argument) (directives : List Directive) :
      directives = [] →
      SelectionAccepted schema located none path (.field alias name arguments directives (some []))
  /-- A field without a static parent whose nested selections are accepted there. -/
  | fieldNoParentNested (path : List LocationStep) (alias : Option String) (name : String)
      (arguments : List Argument) (directives : List Directive) (inner : List Selection) :
      directives = [] →
      inner ≠ [] →
      SelectionSetAccepted schema located none (path ++ [.selectionSet]) 0 inner →
      SelectionAccepted schema located none path (.field alias name arguments directives (some inner))
  /-- A field on a non-composite parent with no nested selection set. -/
  | fieldNonComposite (parentName : String) (path : List LocationStep) (alias : Option String)
      (name : String) (arguments : List Argument) (directives : List Directive) :
      directives = [] →
      isCompositeTypeName schema parentName = false →
      SelectionAccepted schema located (some parentName) path
        (.field alias name arguments directives none)
  /-- A field on a non-composite parent with an empty nested selection set. -/
  | fieldNonCompositeEmpty (parentName : String) (path : List LocationStep)
      (alias : Option String) (name : String) (arguments : List Argument)
      (directives : List Directive) :
      directives = [] →
      isCompositeTypeName schema parentName = false →
      SelectionAccepted schema located (some parentName) path
        (.field alias name arguments directives (some []))
  /-- A field on a non-composite parent whose nested selections are accepted there. -/
  | fieldNonCompositeNested (parentName : String) (path : List LocationStep)
      (alias : Option String) (name : String) (arguments : List Argument)
      (directives : List Directive) (inner : List Selection) :
      directives = [] →
      isCompositeTypeName schema parentName = false →
      inner ≠ [] →
      SelectionSetAccepted schema located (some parentName) (path ++ [.selectionSet]) 0 inner →
      SelectionAccepted schema located (some parentName) path
        (.field alias name arguments directives (some inner))
  /-- A field resolving on a composite parent, with no nested selection set, whose arguments
  and shape are accepted. -/
  | fieldComposite (parentName : String) (path : List LocationStep) (alias : Option String)
      (name : String) (arguments : List Argument) (directives : List Directive) :
      directives = [] →
      isCompositeTypeName schema parentName = true →
      FieldDefinitionAccepted schema located parentName path name arguments none →
      SelectionAccepted schema located (some parentName) path
        (.field alias name arguments directives none)
  /-- A field resolving on a composite parent, with an empty nested selection set, whose
  arguments and shape are accepted. -/
  | fieldCompositeEmpty (parentName : String) (path : List LocationStep)
      (alias : Option String) (name : String) (arguments : List Argument)
      (directives : List Directive) :
      directives = [] →
      isCompositeTypeName schema parentName = true →
      FieldDefinitionAccepted schema located parentName path name arguments (some []) →
      SelectionAccepted schema located (some parentName) path
        (.field alias name arguments directives (some []))
  /-- A field resolving on a composite parent, whose arguments and shape are accepted and whose
  nested selections are accepted against the declared output type. -/
  | fieldCompositeNested (parentName : String) (path : List LocationStep)
      (alias : Option String) (name : String) (arguments : List Argument)
      (directives : List Directive) (definition : FieldDefinition) (inner : List Selection) :
      directives = [] →
      isCompositeTypeName schema parentName = true →
      fieldDefinitionFor schema parentName name = some definition →
      ArgumentsAccepted schema located path definition arguments →
      SelectionShapeAccepted schema definition.typeRef (some inner) →
      inner ≠ [] →
      SelectionSetAccepted schema located (some (namedTypeOf definition.typeRef))
        (path ++ [.selectionSet]) 0 inner →
      SelectionAccepted schema located (some parentName) path
        (.field alias name arguments directives (some inner))
end

/-- The field layer accepts one document definition. An operation carries no directive and
declares no variable, its operation root is an object type of the schema, and its selection set
is accepted against that root. A fragment definition is not part of a field-only document. -/
def DefinitionAccepted (schema : Schema) (located : LocatedDocument) (index : Nat)
    (definition : Definition) : Prop :=
  match definition with
  | .operation operation =>
      operation.directives = [] ∧
      operation.variableDefinitions = [] ∧
      (match operationRootParent schema operation.operationType with
       | some root =>
           SelectionSetAccepted schema located (some root) [.definition index, .selectionSet] 0
             operation.selectionSet
       | none => False)
  | .fragment _ => False

/-- A field-only document the field layer accepts: each definition at its index is accepted,
the operations selecting fields on their root types and defining no fragment. -/
def FieldOnlyDocumentAccepted (schema : Schema) (located : LocatedDocument) : Prop :=
  ∀ (index : Nat) (definition : Definition),
    located.document.definitions[index]? = some definition →
      DefinitionAccepted schema located index definition



/-- A successful position lookup at a structural path. -/
private theorem positionAt_eq_ok {located : LocatedDocument} {path : List LocationStep}
    {position : SourcePosition} (h : located.positionAt? path = some position) :
    positionAt located path = .ok position := by
  unfold positionAt
  rw [h]

/-- Binding on a successful computation applies the continuation. -/
private theorem bindOk {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- A name absent from a list is absent from its membership test. -/
private theorem contains_eq_false_of_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {a : α} {l : List α} (h : a ∉ l) : l.contains a = false := by
  cases hc : l.contains a with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hc) h

/-- A mapped pairwise relation reflects to the mapped list's source list. -/
private theorem pairwise_of_map_pairwise {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (h : ∀ a b, S (f a) (f b) → R a b) :
    ∀ {l : List α}, (l.map f).Pairwise S → l.Pairwise R
  | [], _ => by simp
  | a :: l, hl => by
      rw [List.map_cons, List.pairwise_cons] at hl
      exact List.Pairwise.cons (fun b hb => h a b (hl.1 (f b) (List.mem_map_of_mem hb)))
        (pairwise_of_map_pairwise f h hl.2)

/-- A field list whose response keys are pairwise distinct has no same-key pair. -/
private theorem sameKeyPairs_eq_nil_of_pairwise (fields : List MergedField)
    (h : fields.Pairwise (fun left right => left.responseKey ≠ right.responseKey)) :
    sameKeyPairs fields = [] := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    have hparts := List.pairwise_cons.mp h
    have hhead : ∀ other, other ∈ rest →
        ¬(other.responseKey == field.responseKey) = true := by
      intro other hmem hbeq
      exact hparts.1 other hmem (beq_iff_eq.mp hbeq).symm
    have hfilter : rest.filter (fun other => other.responseKey == field.responseKey) = [] :=
      List.filter_eq_nil_iff.mpr hhead
    have hrest : sameKeyPairs rest = [] := ih hparts.2
    simp only [sameKeyPairs, hfilter, List.map_nil, List.nil_append, hrest]

/-- Merge checking with no queued pair reports the accumulated errors unchanged. -/
private theorem mergeConflicts_go_eq_ok_nil_pairs (schema : Schema) (located : LocatedDocument)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (visited : List MergePair) (errors : List FieldError) :
    mergeConflicts.go schema located fragments fuel [] visited errors = .ok errors := by
  cases fuel with
  | zero => rfl
  | succ fuel => rfl

/-- Merge checking reports no error when the collected field list has no same-key pair. -/
private theorem mergeConflicts_eq_ok_of_sameKeyPairs_eq_nil (schema : Schema)
    (located : LocatedDocument) (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (fields : List MergedField) (h : sameKeyPairs fields = []) :
    mergeConflicts schema located fragments fuel fields = .ok [] := by
  unfold mergeConflicts
  rw [h]
  simp only [List.map_nil]
  exact mergeConflicts_go_eq_ok_nil_pairs schema located fragments fuel [] []


/-- The response keys the pending selections of a work list contribute, in order. -/
private def pendingSelectionKeys
    (work : List (Option String × List LocationStep × Selection)) : List String :=
  work.filterMap fun item =>
    match item.2.2 with
    | .field alias name _ _ _ => some (responseKeyOf alias name)
    | _ => none

/-- The field occurrences a work list of pending selections contributes. -/
private def workFields (schema : Schema)
    (work : List (Option String × List LocationStep × Selection)) : List MergedField :=
  work.filterMap fun item =>
    match item.2.2 with
    | .field alias name arguments _ selectionSet =>
        some (mergedField schema item.1 item.2.1 alias name arguments selectionSet)
    | _ => none

/-- A field occurrence prepends its merged field to the work fields of the rest. -/
private theorem workFields_field_cons (schema : Schema) (parentType : Option String)
    (path : List LocationStep) (alias : Option String) (name : String)
    (arguments : List Argument) (directives : List Directive)
    (selectionSet : Option (List Selection))
    (rest : List (Option String × List LocationStep × Selection)) :
    workFields schema ((parentType, path, .field alias name arguments directives selectionSet) ::
        rest) =
      mergedField schema parentType path alias name arguments selectionSet ::
        workFields schema rest := rfl

/-- A non-field selection contributes no work field. -/
private theorem workFields_inlineFragment_cons (schema : Schema) (parentType : Option String)
    (path : List LocationStep) (typeCondition : Option String) (directives : List Directive)
    (selectionSet : List Selection)
    (rest : List (Option String × List LocationStep × Selection)) :
    workFields schema ((parentType, path, .inlineFragment typeCondition directives selectionSet) ::
        rest) =
      workFields schema rest := rfl

/-- A fragment spread contributes no work field. -/
private theorem workFields_fragmentSpread_cons (schema : Schema) (parentType : Option String)
    (path : List LocationStep) (spread : FragmentSpread)
    (rest : List (Option String × List LocationStep × Selection)) :
    workFields schema ((parentType, path, .fragmentSpread spread) :: rest) =
      workFields schema rest := rfl

/-- A field occurrence prepends its key to the pending keys of the rest. -/
private theorem pendingSelectionKeys_field_cons (parentType : Option String)
    (path : List LocationStep) (alias : Option String) (name : String)
    (arguments : List Argument) (directives : List Directive)
    (selectionSet : Option (List Selection))
    (rest : List (Option String × List LocationStep × Selection)) :
    pendingSelectionKeys ((parentType, path, .field alias name arguments directives selectionSet) ::
        rest) =
      responseKeyOf alias name :: pendingSelectionKeys rest := rfl

/-- A non-field selection contributes no pending key. -/
private theorem pendingSelectionKeys_inlineFragment_cons (parentType : Option String)
    (path : List LocationStep) (typeCondition : Option String) (directives : List Directive)
    (selectionSet : List Selection)
    (rest : List (Option String × List LocationStep × Selection)) :
    pendingSelectionKeys ((parentType, path, .inlineFragment typeCondition directives selectionSet) ::
        rest) =
      pendingSelectionKeys rest := rfl

/-- A fragment spread contributes no pending key. -/
private theorem pendingSelectionKeys_fragmentSpread_cons (parentType : Option String)
    (path : List LocationStep) (spread : FragmentSpread)
    (rest : List (Option String × List LocationStep × Selection)) :
    pendingSelectionKeys ((parentType, path, .fragmentSpread spread) :: rest) =
      pendingSelectionKeys rest := rfl

/-- The pending selections of a selection set are its pending selections at index zero. -/
private theorem pendingSelections_eq_go_zero (parentType : Option String)
    (path : List LocationStep) (selectionSet : List Selection) :
    pendingSelections parentType path selectionSet =
      pendingSelections.go parentType path 0 selectionSet := rfl

/-- A pending selection list begins with its first selection at the given index. -/
private theorem pendingSelections_go_cons (parentType : Option String) (path : List LocationStep)
    (index : Nat) (selection : Selection) (rest : List Selection) :
    pendingSelections.go parentType path index (selection :: rest) =
      (parentType, path ++ [.selection index], selection) ::
        pendingSelections.go parentType path (index + 1) rest := rfl

/-- The pending selections of a selection set contribute exactly that list's field keys. -/
private theorem pendingSelections_go_keys (parentType : Option String)
    (selectionSetPath : List LocationStep) :
    ∀ (index : Nat) (selectionSet : List Selection),
      pendingSelectionKeys (pendingSelections.go parentType selectionSetPath index selectionSet) =
        selectionResponseKeys selectionSet := by
  intro index selectionSet
  induction selectionSet generalizing index with
  | nil => rfl
  | cons selection rest ih =>
    rw [pendingSelections_go_cons]
    cases selection with
    | field alias name arguments directives selectionSet =>
      simp only [pendingSelectionKeys_field_cons, selectionResponseKeys, ih]
    | inlineFragment typeCondition directives selectionSet =>
      simp only [pendingSelectionKeys_inlineFragment_cons, selectionResponseKeys, ih]
    | fragmentSpread spread =>
      simp only [pendingSelectionKeys_fragmentSpread_cons, selectionResponseKeys, ih]

/-- A field-only selection set's pending selections are field occurrences. -/
private theorem pendingSelections_go_fieldOnly (parentType : Option String)
    (selectionSetPath : List LocationStep) :
    ∀ (index : Nat) (selectionSet : List Selection), SelectionSetFieldOnly selectionSet →
      ∀ item ∈ pendingSelections.go parentType selectionSetPath index selectionSet,
        SelectionFieldOnly item.2.2 := by
  intro index selectionSet
  induction selectionSet generalizing index with
  | nil => intro _ item hitem; cases hitem
  | cons selection rest ih =>
    intro h item hitem
    simp only [SelectionSetFieldOnly] at h
    obtain ⟨hselection, hrest⟩ := h
    rw [pendingSelections_go_cons] at hitem
    rcases List.mem_cons.mp hitem with rfl | hitem
    · simpa using hselection
    · exact ih (index + 1) hrest item hitem

/-- The work fields of a pending selection list carry exactly its field keys. -/
private theorem workFields_keys (schema : Schema) :
    ∀ (work : List (Option String × List LocationStep × Selection)),
      (workFields schema work).map MergedField.responseKey = pendingSelectionKeys work := by
  intro work
  induction work with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨parent, path, selection⟩ := item
    cases selection with
    | field alias name arguments directives selectionSet =>
      simp only [workFields_field_cons, pendingSelectionKeys_field_cons, List.map_cons]
      rw [ih]
      rfl
    | inlineFragment typeCondition directives selectionSet =>
      simp only [workFields_inlineFragment_cons,
        pendingSelectionKeys_inlineFragment_cons]
      rw [ih]
    | fragmentSpread spread =>
      simp only [workFields_fragmentSpread_cons, pendingSelectionKeys_fragmentSpread_cons]
      rw [ih]

/-- Collecting a field-only work list contributes exactly the field occurrences it contains, in
order, so pairwise distinct keys survive the collection. -/
private theorem collectFields_go_pairwise (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) :
    ∀ (fuel : Nat) (visited : List String)
      (work : List (Option String × List LocationStep × Selection)) (acc : List MergedField),
      (∀ item ∈ work, SelectionFieldOnly item.2.2) →
      ((acc.reverse ++ workFields schema work).Pairwise
        (fun left right => left.responseKey ≠ right.responseKey)) →
      ((collectFields.collect schema fragments fuel visited work acc).Pairwise
        (fun left right => left.responseKey ≠ right.responseKey)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro visited work acc _ hkeys
    have hsplit := List.pairwise_append.mp hkeys
    simp only [collectFields.collect]
    exact hsplit.1
  | succ fuel ih =>
    intro visited work acc hwork hkeys
    cases work with
    | nil =>
      have hsplit := List.pairwise_append.mp hkeys
      simp only [collectFields.collect]
      exact hsplit.1
    | cons item rest =>
      obtain ⟨parent, path, selection⟩ := item
      have hselection : SelectionFieldOnly selection :=
        hwork (parent, path, selection) (by simp)
      have hrest : ∀ t ∈ rest, SelectionFieldOnly t.2.2 := fun t ht => hwork t (by simp [ht])
      cases selection with
      | field alias name arguments directives selectionSet =>
        have hkeys' : (((mergedField schema parent path alias name arguments selectionSet ::
            acc).reverse ++ workFields schema rest).Pairwise
              (fun left right => left.responseKey ≠ right.responseKey)) := by
          rw [workFields_field_cons] at hkeys
          simpa only [List.reverse_cons, List.append_assoc, List.singleton_append]
            using hkeys
        exact ih visited rest
          (mergedField schema parent path alias name arguments selectionSet :: acc) hrest hkeys'
      | inlineFragment typeCondition directives selectionSet =>
        exact absurd hselection (by simp [SelectionFieldOnly])
      | fragmentSpread spread =>
        exact absurd hselection (by simp [SelectionFieldOnly])

/-- A collected field-only selection set has no same-key pair when its keys are distinct. -/
private theorem collectFields_sameKeyPairs_eq_nil (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat) (parentType : Option String)
    (path : List LocationStep) (selectionSet : List Selection)
    (honly : SelectionSetFieldOnly selectionSet)
    (hkeys : (selectionResponseKeys selectionSet).Pairwise (fun left right => left ≠ right)) :
    sameKeyPairs
      (collectFields schema fragments fuel parentType path selectionSet) = [] := by
  have hpair : (workFields schema (pendingSelections parentType path selectionSet)).Pairwise
      (fun left right => left.responseKey ≠ right.responseKey) := by
    refine pairwise_of_map_pairwise (f := MergedField.responseKey) (fun a b h => h) ?_
    rw [workFields_keys, pendingSelections_eq_go_zero, pendingSelections_go_keys]
    exact hkeys
  refine sameKeyPairs_eq_nil_of_pairwise _ ?_
  unfold collectFields
  exact collectFields_go_pairwise schema fragments fuel [] _ []
    (pendingSelections_go_fieldOnly parentType path 0 selectionSet honly)
    (by simpa using hpair)


/-- The required-argument check reports no error when every required declared argument is
supplied. -/
private theorem requiredArgumentErrors_eq_ok (located : LocatedDocument)
    (fieldPath : List LocationStep) (fieldName : String) (arguments : List Argument) :
    ∀ (declared : List InputValueDefinition),
      (∀ input, input ∈ declared → inputIsRequired input = true →
        arguments.any (fun argument => argument.name == input.name) = true) →
      requiredArgumentErrors fieldArgumentRules
          (fun name => FieldErrorSubject.argument fieldName name)
          located fieldPath arguments declared = .ok [] := by
  intro declared
  induction declared with
  | nil => intro _; rfl
  | cons input rest ih =>
    intro hrequired
    have hcondition :
        (inputIsRequired input && !arguments.any (fun argument => argument.name == input.name)) =
          false := by
      cases hs : inputIsRequired input with
      | false => simp
      | true =>
        have hany := hrequired input (by simp) hs
        simp [hany]
    have hrest := ih (fun other hmem hreq => hrequired other (by simp [hmem]) hreq)
    simp only [requiredArgumentErrors, hcondition, Bool.false_eq_true, ite_false, pureOk, hrest]
    rfl

/-- The supplied-argument check reports no error when every supplied name is declared with a
compatible literal, no name repeats, and every argument position resolves. -/
private theorem suppliedArgumentErrors_go_eq_ok (schema : Schema) (located : LocatedDocument)
    (fieldPath : List LocationStep) (fieldName : String) (declared : List InputValueDefinition) :
    ∀ (index : Nat) (seen : List String) (arguments : List Argument),
      (∀ (offset : Nat), offset < arguments.length →
        (located.positionAt? (fieldPath ++ [.argument (index + offset)])).isSome = true) →
      (∀ (offset : Nat) (argument : Argument), arguments[offset]? = some argument →
        (declared.find? (fun input => input.name == argument.name)).isSome = true) →
      (∀ (offset : Nat) (argument : Argument) (input : InputValueDefinition),
        arguments[offset]? = some argument →
        declared.find? (fun input => input.name == argument.name) = some input →
        valueCompatible schema input.typeRef argument.value = true) →
      (arguments.map (fun argument => argument.name)).Nodup →
      (∀ name, name ∈ seen → ∀ argument ∈ arguments, argument.name ≠ name) →
      suppliedArgumentErrors.go fieldArgumentRules
          (fun name => FieldErrorSubject.argument fieldName name)
          schema located fieldPath declared index seen arguments =
        .ok [] := by
  intro index seen arguments
  induction arguments generalizing index seen with
  | nil => intro _ _ _ _ _; rfl
  | cons argument rest ih =>
    intro hpos hdecl htype hnodup hseen
    obtain ⟨position, hposition⟩ := Option.isSome_iff_exists.mp (by
      have := hpos 0 (by simp)
      simpa using this)
    obtain ⟨input, hdeclared⟩ :=
      Option.isSome_iff_exists.mp (hdecl 0 argument (by simp))
    have hunknown : (declared.find? (fun input => input.name == argument.name)) = some input :=
      hdeclared
    have hcompatible : valueCompatible schema input.typeRef argument.value = true :=
      htype 0 argument input (by simp) hdeclared
    have hnotmem : argument.name ∉ seen := by
      intro hmem
      exact hseen argument.name hmem argument (by simp) rfl
    have hduplicate : seen.contains argument.name = false :=
      contains_eq_false_of_not_mem hnotmem
    have hnodup' : (rest.map (fun argument => argument.name)).Nodup :=
      (List.nodup_cons.mp hnodup).2
    have hseen' : ∀ name, name ∈ argument.name :: seen →
        ∀ other ∈ rest, other.name ≠ name := by
      intro name hname other hother
      rcases List.mem_cons.mp hname with rfl | hname'
      · intro heq
        have hmem : argument.name ∈ rest.map (fun a => a.name) := by
          have := List.mem_map_of_mem (f := fun a => a.name) hother
          rwa [heq] at this
        exact (List.nodup_cons.mp hnodup).1 hmem
      · exact hseen name hname' other (by simp [hother])
    have hih := ih (index + 1) (argument.name :: seen)
      (fun offset hoffset => by
        have hlt : offset + 1 < (argument :: rest).length := by simpa using hoffset
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpos (offset + 1) hlt)
      (fun offset a ha => hdecl (offset + 1) a (by
        rw [List.getElem?_cons_succ]
        exact ha))
      (fun offset a i ha hi => htype (offset + 1) a i (by
        rw [List.getElem?_cons_succ]
        exact ha) hi)
      hnodup' hseen'
    simp only [suppliedArgumentErrors.go, positionAt_eq_ok hposition, hdeclared, hduplicate,
      Bool.false_eq_true, ite_false, hcompatible, ite_true, bindOk, hih, List.nil_append]

/-- The supplied-argument check reports no error for accepted arguments. -/
private theorem suppliedArgumentErrors_eq_ok (schema : Schema) (located : LocatedDocument)
    (fieldPath : List LocationStep) (fieldName : String) (definition : FieldDefinition)
    (arguments : List Argument)
    (h : ArgumentsAccepted schema located fieldPath definition arguments) :
    suppliedArgumentErrors fieldArgumentRules
        (fun name => FieldErrorSubject.argument fieldName name)
        schema located fieldPath definition.arguments arguments =
      .ok [] := by
  obtain ⟨hpos, hnodup, _hrequired, hdeclared⟩ := h
  refine suppliedArgumentErrors_go_eq_ok schema located fieldPath fieldName definition.arguments
    0 [] arguments ?_ ?_ ?_ hnodup ?_
  · intro offset hoffset
    simpa using hpos offset hoffset
  · intro offset argument hargument
    obtain ⟨input, hinput, _⟩ := hdeclared offset argument hargument
    rw [hinput]
    rfl
  · intro offset argument input hargument hinput
    obtain ⟨found, hfound, hcompatible⟩ := hdeclared offset argument hargument
    rw [hinput] at hfound
    cases hfound
    exact hcompatible
  · intro name hmem
    cases hmem

/-- The argument checks of a field occurrence report no error when its arguments are accepted. -/
private theorem validateFieldArguments_eq_ok (schema : Schema) (located : LocatedDocument)
    (path : List LocationStep) (fieldName : String) (arguments : List Argument)
    (definition : FieldDefinition)
    (h : ArgumentsAccepted schema located path definition arguments) :
    validateFieldArguments schema located path fieldName arguments definition = .ok [] := by
  obtain ⟨hpos, hnodup, hrequired, hdeclared⟩ := h
  have hrequiredOk := requiredArgumentErrors_eq_ok located path fieldName arguments
    definition.arguments hrequired
  have hsuppliedOk := suppliedArgumentErrors_eq_ok schema located path fieldName definition
    arguments ⟨hpos, hnodup, hrequired, hdeclared⟩
  simp only [validateFieldArguments, hrequiredOk, hsuppliedOk, bindOk, List.nil_append]

/-- The selection-shape check reports no error when the written set matches the output type. -/
private theorem validateSelectionShape_eq_ok (schema : Schema) (located : LocatedDocument)
    (path : List LocationStep) (fieldName : String) (typeRef : TypeRef)
    (selectionSet : Option (List Selection))
    (h : SelectionShapeAccepted schema typeRef selectionSet) :
    validateSelectionShape schema located path fieldName typeRef selectionSet = .ok [] := by
  unfold validateSelectionShape
  unfold SelectionShapeAccepted at h
  split
  · rename_i hshape
    rw [hshape] at h
    simp only [h]
    simp
  · rename_i hshape
    rw [hshape] at h
    obtain ⟨inner, hinner, hne⟩ := h
    subst hinner
    cases inner with
    | nil => exact absurd rfl hne
    | cons first rest => rfl
  · rfl


/-- A selection set the field layer accepts is field-only. -/
private theorem selectionSetFieldOnly_of_accepted (schema : Schema) (located : LocatedDocument) :
    ∀ (parent : Option String) (path : List LocationStep) (index : Nat)
      (selectionSet : List Selection),
      SelectionSetAccepted schema located parent path index selectionSet →
        SelectionSetFieldOnly selectionSet := by
  intro parent path index selectionSet h
  cases h with
  | nil => trivial
  | cons _ _ _ selection rest hfieldOnly hkeys hselection hrest => exact hfieldOnly

/-- A selection set the field layer accepts has pairwise distinct direct field keys. -/
private theorem selectionSetAccepted_keys (schema : Schema) (located : LocatedDocument) :
    ∀ (parent : Option String) (path : List LocationStep) (index : Nat)
      (selectionSet : List Selection),
      SelectionSetAccepted schema located parent path index selectionSet →
        (selectionResponseKeys selectionSet).Pairwise (fun left right => left ≠ right) := by
  intro parent path index selectionSet h
  cases h with
  | nil => exact List.Pairwise.nil
  | cons parent' path' index' selection rest hfieldOnly hkeys hselection hrest => exact hkeys

/-- A definition carries no directive application to check. -/
private theorem validateDirectivesAt_nil (context : Context) (basePath : List LocationStep)
    (location : DirectiveLocation) :
    validateDirectivesAt context basePath [] location = .ok [] := rfl

/-- The object type a root operation names, when the schema declares one. -/
private theorem objectRootOperationName_some {schema : Schema} {operation : RootOperation}
    {root : String} (h : objectRootOperationName schema operation = some root) :
    schema.rootOperation? operation = some root ∧
      ∃ definition : ObjectTypeDefinition, schema.findType root = some (.object definition) := by
  unfold objectRootOperationName at h
  split at h
  · rename_i name hroot
    split at h
    · rename_i definition htype
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hroot, definition, htype⟩
    · simp at h
  · simp at h

/-- An operation's root parent names the object type the schema declares for its operation
type. -/
private theorem operationRootParent_some {schema : Schema} {operationType : OperationType}
    {root : String} (h : operationRootParent schema operationType = some root) :
    schema.rootOperation? (match operationType with
      | .query => RootOperation.query
      | .mutation => RootOperation.mutation
      | .subscription => RootOperation.subscription) = some root ∧
      ∃ definition : ObjectTypeDefinition, schema.findType root = some (.object definition) := by
  cases operationType with
  | query => exact objectRootOperationName_some h
  | mutation => exact objectRootOperationName_some h
  | subscription => exact objectRootOperationName_some h




/-- Collecting the field occurrences of an empty selection set yields none. -/
private theorem collectFields_nil (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat) (parentType : Option String)
    (path : List LocationStep) :
    collectFields schema fragments fuel parentType path [] = [] := by
  unfold collectFields
  cases fuel with
  | zero => rfl
  | succ fuel => rfl

/-- A composite field occurrence's nested selections are accepted against its declared output
type when the predicate accepts them there. -/
private theorem validateNestedCompositeSelections_eq_ok (context : Context) (fuel : Nat)
    (typeRef : TypeRef) (path : List LocationStep) (selectionSet : Option (List Selection))
    (hok : ∀ (inner : List Selection),
        (outputShape context.schema typeRef = .composite ∨
          outputShape context.schema typeRef = .unknown) →
        selectionSet = some inner → inner ≠ [] →
        validateSelections context fuel (some (namedTypeOf typeRef))
          (path ++ [LocationStep.selectionSet]) inner = .ok []) :
    (match outputShape context.schema typeRef, selectionSet with
      | .leaf, _ => (pure [] : Except LocationPathFailure (List FieldError))
      | _, some selections =>
        match selections with
        | [] => pure []
        | _ :: _ => validateSelections context fuel (some (namedTypeOf typeRef))
            (path ++ [LocationStep.selectionSet]) selections
      | _, none => pure []) = .ok [] := by
  cases selectionSet with
  | none =>
    cases hout : outputShape context.schema typeRef <;> rfl
  | some inner =>
    cases inner with
    | nil =>
      cases hout : outputShape context.schema typeRef <;> rfl
    | cons first rest =>
      cases hout : outputShape context.schema typeRef with
      | leaf => rfl
      | composite =>
        exact hok (first :: rest) (Or.inl hout) rfl (by simp)
      | unknown =>
        exact hok (first :: rest) (Or.inr hout) rfl (by simp)

/-- The merge check of a selection set the predicate accepts reports no conflict. -/
private theorem validateSelectionsMerge_eq_ok (schema : Schema) (located : LocatedDocument)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat) (parentType : Option String)
    (path : List LocationStep) (selectionSet : List Selection)
    (h : SelectionSetAccepted schema located parentType path 0 selectionSet) :
    mergeConflicts schema located fragments fuel
      (collectFields schema fragments fuel parentType path selectionSet) = .ok [] := by
  have honly := selectionSetFieldOnly_of_accepted schema located parentType path 0 selectionSet h
  have hkeys := selectionSetAccepted_keys schema located parentType path 0 selectionSet h
  cases selectionSet with
  | nil =>
    rw [collectFields_nil]
    exact mergeConflicts_eq_ok_of_sameKeyPairs_eq_nil schema located fragments fuel _
      (by simp [sameKeyPairs])
  | cons selection rest =>
    exact mergeConflicts_eq_ok_of_sameKeyPairs_eq_nil schema located fragments fuel _
      (collectFields_sameKeyPairs_eq_nil schema fragments fuel parentType path
        (selection :: rest) honly hkeys)


/-- An accepted field occurrence carries no directive application. -/
private theorem selectionAccepted_directives (schema : Schema) (located : LocatedDocument)
    (parent : Option String) (path : List LocationStep) (alias : Option String) (name : String)
    (arguments : List Argument) (directives : List Directive)
    (selectionSet : Option (List Selection))
    (h : SelectionAccepted schema located parent path
      (.field alias name arguments directives selectionSet)) :
    directives = [] := by
  cases h <;> assumption

/-- The bounded field traversal reports no error for a field-only document whose occurrences the
predicate accepts. Each component carries no budget hypothesis: running out of budget returns
success with no error, and every reached occurrence is accepted by hypothesis. -/
private theorem validateFields_accepts_core (context : Context) (fuel : Nat) :
    (∀ (index : Nat) (definitions : List Definition),
      (∀ (offset : Nat) (definition : Definition),
        definitions[offset]? = some definition →
          DefinitionAccepted context.schema context.located (index + offset) definition) →
      validateDefinitions context fuel index definitions = .ok []) ∧
    (∀ (index : Nat) (definition : Definition),
      DefinitionAccepted context.schema context.located index definition →
      validateDefinition context fuel index definition = .ok []) ∧
    (∀ (parentType : Option String) (selectionSetPath : List LocationStep)
        (selectionSet : List Selection),
      SelectionSetAccepted context.schema context.located parentType selectionSetPath 0
        selectionSet →
      validateSelections context fuel parentType selectionSetPath selectionSet = .ok []) ∧
    (∀ (parentType : Option String) (selectionSetPath : List LocationStep)
        (selectionSet : List Selection) (index : Nat),
      SelectionSetAccepted context.schema context.located parentType selectionSetPath index
        selectionSet →
      validateSelectionsAux context fuel parentType selectionSetPath selectionSet index = .ok []) ∧
    (∀ (parentType : Option String) (path : List LocationStep) (selection : Selection),
      SelectionAccepted context.schema context.located parentType path selection →
      validateSelection context fuel parentType path selection = .ok []) ∧
    (∀ (parentType : Option String) (path : List LocationStep) (alias : Option String)
        (name : String) (arguments : List Argument) (directives : List Directive)
        (selectionSet : Option (List Selection)),
      SelectionAccepted context.schema context.located parentType path
        (.field alias name arguments directives selectionSet) →
      validateField context fuel parentType path alias name arguments selectionSet = .ok []) := by
  induction fuel with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; rfl)
  | succ fuel ih =>
    obtain ⟨ihDefs, ihDef, ihSel, ihAux, ihOne, ihField⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- validateDefinitions
      intro index definitions hacc
      cases definitions with
      | nil => rfl
      | cons head rest =>
        have hhead : DefinitionAccepted context.schema context.located index head := by
          have := hacc 0 head (by simp)
          simpa using this
        have hrest : validateDefinitions context fuel (index + 1) rest = .ok [] := by
          refine ihDefs (index + 1) rest ?_
          intro offset definition hmem
          have hmem' : (head :: rest)[offset + 1]? = some definition := by
            rw [List.getElem?_cons_succ]
            exact hmem
          have hacc' := hacc (offset + 1) definition hmem'
          have hidx : index + (offset + 1) = index + 1 + offset := by omega
          rwa [hidx] at hacc'
        have hdef := ihDef index head hhead
        simp only [validateDefinitions, hdef, hrest, bindOk, List.nil_append]
    · -- validateDefinition
      intro index definition h
      cases definition with
      | operation operation =>
        obtain ⟨operationType, name, variableDefinitions, directives, selectionSet⟩ := operation
        simp only [DefinitionAccepted] at h
        obtain ⟨hdir, hvars, hroot⟩ := h
        cases operationType with
        | query =>
          simp only [operationRootParent] at hroot
          cases hrootCase : objectRootOperationName context.schema .query with
          | none =>
            rw [hrootCase] at hroot
            exact absurd hroot (by simp)
          | some root =>
            rw [hrootCase] at hroot
            obtain ⟨hrootOp, objectDefinition, htype⟩ := objectRootOperationName_some hrootCase
            simp only [validateDefinition, hdir, hvars, validateDirectivesAt_nil,
              validateVariableDirectives]
            rw [hrootOp]
            dsimp only
            rw [htype]
            dsimp only
            simp only [pureOk, bindOk]
            rw [ihSel (some root) ([LocationStep.definition index] ++ [LocationStep.selectionSet])
              selectionSet hroot]
            simp only [bindOk, List.nil_append]
        | mutation =>
          simp only [operationRootParent] at hroot
          cases hrootCase : objectRootOperationName context.schema .mutation with
          | none =>
            rw [hrootCase] at hroot
            exact absurd hroot (by simp)
          | some root =>
            rw [hrootCase] at hroot
            obtain ⟨hrootOp, objectDefinition, htype⟩ := objectRootOperationName_some hrootCase
            simp only [validateDefinition, hdir, hvars, validateDirectivesAt_nil,
              validateVariableDirectives]
            rw [hrootOp]
            dsimp only
            rw [htype]
            dsimp only
            simp only [pureOk, bindOk]
            rw [ihSel (some root) ([LocationStep.definition index] ++ [LocationStep.selectionSet])
              selectionSet hroot]
            simp only [bindOk, List.nil_append]
        | subscription =>
          simp only [operationRootParent] at hroot
          cases hrootCase : objectRootOperationName context.schema .subscription with
          | none =>
            rw [hrootCase] at hroot
            exact absurd hroot (by simp)
          | some root =>
            rw [hrootCase] at hroot
            obtain ⟨hrootOp, objectDefinition, htype⟩ := objectRootOperationName_some hrootCase
            simp only [validateDefinition, hdir, hvars, validateDirectivesAt_nil,
              validateVariableDirectives]
            rw [hrootOp]
            dsimp only
            rw [htype]
            dsimp only
            simp only [pureOk, bindOk]
            rw [ihSel (some root) ([LocationStep.definition index] ++ [LocationStep.selectionSet])
              selectionSet hroot]
            simp only [bindOk, List.nil_append]
      | fragment fragment =>
        simp only [DefinitionAccepted] at h
    · -- validateSelections
      intro parentType selectionSetPath selectionSet h
      have hmerge := validateSelectionsMerge_eq_ok context.schema context.located
        context.fragments context.mergeFuel parentType selectionSetPath selectionSet h
      have haux := ihAux parentType selectionSetPath selectionSet 0 h
      simp only [validateSelections, hmerge, haux, bindOk, List.nil_append]
    · -- validateSelectionsAux
      intro parentType path selectionSet index h
      cases h with
      | nil => rfl
      | cons _ _ _ selection rest _hfieldOnly _hkeys hselection hrest =>
        have hhere := ihOne parentType (path ++ [LocationStep.selection index]) selection hselection
        have hthere := ihAux parentType path rest (index + 1) hrest
        simp only [validateSelectionsAux, hhere, hthere, bindOk, List.nil_append]
    · -- validateSelection
      intro parentType path selection h
      cases selection with
      | field alias name arguments directives selectionSet =>
        have hdir := selectionAccepted_directives context.schema context.located parentType path
          alias name arguments directives selectionSet h
        have hfield := ihField parentType path alias name arguments directives selectionSet h
        simp only [validateSelection, hdir, validateDirectivesAt_nil, bindOk]
        rw [hfield]
        simp only [bindOk, List.nil_append]
      | inlineFragment typeCondition directives inner =>
        cases h
      | fragmentSpread spread =>
        cases h
    · -- validateField
      intro parentType path alias name arguments directives selectionSet h
      cases h with
      | fieldNoParent _ _ _ _ _ hdir =>
          rfl
      | fieldNoParentEmpty _ _ _ _ _ hdir =>
          rfl
      | fieldNoParentNested _ _ _ _ _ inner hdir hne hacc =>
          cases inner with
          | nil => exact absurd rfl hne
          | cons first rest =>
              exact ihSel none (path ++ [LocationStep.selectionSet]) (first :: rest) hacc
      | fieldNonComposite parentName _ _ _ _ _ hdir hcomp =>
          simp only [validateField, hcomp, Bool.false_eq_true, ite_false]
      | fieldNonCompositeEmpty parentName _ _ _ _ _ hdir hcomp =>
          simp only [validateField, hcomp, Bool.false_eq_true, ite_false]
      | fieldNonCompositeNested parentName _ _ _ _ _ inner hdir hcomp hne hacc =>
          cases inner with
          | nil => exact absurd rfl hne
          | cons first rest =>
              simp only [validateField, hcomp, Bool.false_eq_true, ite_false]
              exact ihSel (some parentName) (path ++ [LocationStep.selectionSet]) (first :: rest) hacc
      | fieldComposite parentName _ _ _ _ _ hdir hcomp hdef =>
          obtain ⟨definition, hdefEq, hargs, hshape⟩ := hdef
          have hargOk := validateFieldArguments_eq_ok context.schema context.located path name
            arguments definition hargs
          have hshapeOk := validateSelectionShape_eq_ok context.schema context.located path name
            definition.typeRef none hshape
          have hnested := validateNestedCompositeSelections_eq_ok context fuel definition.typeRef
            path none (fun inner _hkind hsome _hne => by cases hsome)
          simp only [validateField, hcomp, hdefEq, hargOk, hshapeOk]
          repeat (split <;> simp_all [bindOk, List.nil_append])
      | fieldCompositeEmpty parentName _ _ _ _ _ hdir hcomp hdef =>
          obtain ⟨definition, hdefEq, hargs, hshape⟩ := hdef
          have hargOk := validateFieldArguments_eq_ok context.schema context.located path name
            arguments definition hargs
          have hshapeOk := validateSelectionShape_eq_ok context.schema context.located path name
            definition.typeRef (some []) hshape
          have hnested := validateNestedCompositeSelections_eq_ok context fuel definition.typeRef
            path (some []) (fun inner _hkind hsome hne => by
              cases hsome
              exact absurd rfl hne)
          simp only [validateField, hcomp, hdefEq, hargOk, hshapeOk]
          repeat (split <;> simp_all [bindOk, List.nil_append])
      | fieldCompositeNested parentName _ _ _ _ _ definition inner hdir hcomp hdef hargs hshape hne
          hacc =>
          have hargOk := validateFieldArguments_eq_ok context.schema context.located path name
            arguments definition hargs
          have hshapeOk := validateSelectionShape_eq_ok context.schema context.located path name
            definition.typeRef (some inner) hshape
          have hnested := validateNestedCompositeSelections_eq_ok context fuel definition.typeRef
            path (some inner) (fun inner' _hkind hsome _hne => by
              cases hsome
              exact ihSel (some (namedTypeOf definition.typeRef))
                (path ++ [LocationStep.selectionSet]) inner hacc)
          simp only [validateField, hcomp, hdef, hargOk, hshapeOk]
          repeat (split <;> simp_all [bindOk, List.nil_append])





/-- The field layer accepts a field-only document: every operation selects fields on the object
type the schema supplies as its root, carries no directive and declares no variable, every
selected field occurrence resolves on the parent that statically contains it to a declared
field whose supplied arguments are declared, unique, complete and compatible with their
declared types at resolving positions, and whose written selection shape matches its resolved
output type, with no two direct field occurrences of a selection set sharing a response key. -/
theorem validateFields_ok_of_fieldOnly (schema : Schema) (located : LocatedDocument)
    (h : FieldOnlyDocumentAccepted schema located) :
    validateFields schema located = .ok #[] := by
  have hdefs : validateDefinitions
      { schema := schema
        located := located
        fragments := fragmentDefinitions located.document
        mergeFuel := (located.document.definitions.length +
            documentSelectionCount located.document + 1) *
          (located.document.definitions.length + documentSelectionCount located.document + 1) *
          (located.document.definitions.length + documentSelectionCount located.document + 1) *
          (located.document.definitions.length + documentSelectionCount located.document + 1) + 1 }
      (8 * (located.document.definitions.length + documentSelectionCount located.document + 1) + 8)
      0 located.document.definitions = .ok [] := by
    refine (validateFields_accepts_core _ _).1 0 located.document.definitions ?_
    intro offset definition hmem
    have := h offset definition hmem
    simpa using this
  simp only [validateFields]
  rw [hdefs]
  rfl

end GraphQL.Validation
