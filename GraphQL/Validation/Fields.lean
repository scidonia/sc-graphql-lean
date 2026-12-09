import GraphQL.Language
import GraphQL.Schema.Type
import GraphQL.Schema.WellFormed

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
* every executable directive application must be declared and must list the
  location at which it is applied.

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
validation. The work is bounded by the sizes of the value and the type
reference, which bound the number of unwrapping and descent steps. -/
private def valueCompatible (schema : Schema) (typeRef : TypeRef) (value : Value) : Bool :=
  valueCompatibleFuel schema (valueNodeCount value + typeRefSize typeRef + 1) typeRef value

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

/-- The errors for declared arguments that the field does not supply. A
missing required argument is reported at the owning field occurrence. -/
private def requiredArgumentErrors
    (schema : Schema) (located : LocatedDocument) (fieldPath : List LocationStep)
    (fieldName : String) (arguments : List Argument)
    (declared : List InputValueDefinition) :
    Except LocationPathFailure (List FieldError) :=
  match declared with
  | [] => .ok []
  | input :: rest => do
    let here ←
      if inputIsRequired input && !arguments.any (fun argument => argument.name == input.name) then do
        let position ← positionAt located fieldPath
        pure [{ rule := .requiredArgument,
                subject := .argument fieldName input.name,
                position := position }]
      else
        pure []
    let there ← requiredArgumentErrors schema located fieldPath fieldName arguments rest
    .ok (here ++ there)

/-- The errors for supplied arguments: an undeclared name, a repeated name, and
a literal incompatible with the declared argument type. A duplicate
occurrence is reported once and its literal is not checked again. -/
private def suppliedArgumentErrors
    (schema : Schema) (located : LocatedDocument) (fieldPath : List LocationStep)
    (fieldName : String) (declared : List InputValueDefinition)
    (arguments : List Argument) : Except LocationPathFailure (List FieldError) :=
  go 0 [] arguments
where
  go : Nat → List String → List Argument → Except LocationPathFailure (List FieldError)
    | _, _, [] => .ok []
    | index, seen, argument :: rest => do
      let position ← positionAt located (fieldPath ++ [.argument index])
      let declared? := declared.find? fun input => input.name == argument.name
      let unknownErrors :=
        match declared? with
        | none =>
          [{ rule := .argumentExists,
             subject := .argument fieldName argument.name,
             position := position }]
        | some _ => []
      let duplicate := seen.contains argument.name
      let duplicateErrors :=
        if duplicate then
          [{ rule := .duplicateArgument,
             subject := .argument fieldName argument.name,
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
            [{ rule := .argumentType,
               subject := .argument fieldName argument.name,
               position := position }]
        | none => []
      let there ← go (index + 1) (argument.name :: seen) rest
      .ok (unknownErrors ++ duplicateErrors ++ typeErrors ++ there)

/-- The argument errors of one resolved field. -/
private def validateFieldArguments
    (schema : Schema) (located : LocatedDocument) (fieldPath : List LocationStep)
    (fieldName : String) (arguments : List Argument)
    (definition : FieldDefinition) : Except LocationPathFailure (List FieldError) := do
  let required ←
    requiredArgumentErrors schema located fieldPath fieldName arguments definition.arguments
  let supplied ←
    suppliedArgumentErrors schema located fieldPath fieldName definition.arguments arguments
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
location at which it is applied. A directive whose definition is absent is
unknown; a declared directive is misplaced when it does not list the location. -/
private def validateDirectivesAt
    (context : Context) (basePath : List LocationStep) (directives : List Directive)
    (location : DirectiveLocation) : Except LocationPathFailure (List FieldError) :=
  go 0 directives
where
  go : Nat → List Directive → Except LocationPathFailure (List FieldError)
    | _, [] => .ok []
    | index, directive :: rest => do
      let position ← positionAt context.located (basePath ++ [.directive index])
      let error? :=
        match context.schema.findDirectiveDefinition directive.name with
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
      let tail ← go (index + 1) rest
      .ok (match error? with
        | some error => error :: tail
        | none => tail)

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

/-- Validate the fields, arguments, selection shapes, field merging, and
directive placements of a located executable document against `schema`.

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

end GraphQL.Validation
