import GraphQL.Language
import GraphQL.Schema.Type
import GraphQL.Schema.WellFormed
import GraphQL.Validation.Fields

/-!
# `GraphQL.Validation.Variables`

Variable validation of an executable document against a schema.

The validator walks each operation definition once and checks the rules the
specification states for variables:

* variable names are unique within an operation;
* a variable's declared type is an input type;
* each variable reference is declared by its operation, collecting references
  recursively through field and directive arguments, list values, and
  input-object values, and through the operation's transitively reachable
  fragments;
* each declared variable is used by its operation or by a fragment it reaches;
* a variable's default value is a constant value valid for its declared type,
  applying the built-in scalar input coercion rules for `Int`, `Float`,
  `String`, `Boolean`, and `ID`. A named custom scalar accepts any constant literal; the schema carries no coercer for service-defined semantics.
  Enum defaults must name members. Input objects require distinct known fields and all required fields; `@oneOf` requires exactly one field, with a non-null value;
* every variable usage is allowed at its location type, under the recursive
  wrapper compatibility rule and the default-value exception, including the
  non-null requirement for a variable placed directly in a `@oneOf`
  input-object field.

The scope is one operation at a time: the operation's own references and the
references of its transitively reachable fragments. A fragment reused by
different operations is checked against each operation's own declarations, and
a cyclic fragment graph is walked without repeating a definition.

Every reported error carries the typed rule, the variable's name without `$`,
and the source position of the occurrence. A declaration rejection points at
the `$` of the declaration, a default-value rejection at the default's first
token, and a usage rejection at the `$` of the reference. A position lookup
that does not resolve for a path the traversal generated is reported as a
distinct `LocationPathFailure` instead, so a rule error never carries a
fabricated position.

The result is the array of rule errors for the document's operations in
document order. Within one operation the declaration rejections come first in
declaration order, then the usage rejections in traversal order, then the
unused-variable rejections in declaration order; later exact duplicates of an
earlier error are removed.
-/

namespace GraphQL.Validation

open GraphQL.Language
open GraphQL.Schema

/-! ## Result types -/

/-- The variable-validation rule that rejected a document. -/
inductive VariableRule where
  /-- A variable name occurs more than once in one operation. -/
  | duplicateVariable
  /-- A variable's declared type is not an input type. -/
  | nonInputType
  /-- A variable's default value is not constant. -/
  | nonConstantDefault
  /-- A variable's default value is not valid for its declared type. -/
  | defaultType
  /-- A variable reference names no variable declared by its operation. -/
  | undefinedVariable
  /-- A declared variable is not used by its operation or a reachable fragment. -/
  | unusedVariable
  /-- A variable usage is not allowed at its location. -/
  | disallowedPosition
deriving Repr, BEq, DecidableEq

/-- One variable-validation rejection: a typed rule, the variable's name
without the leading `$`, and the exact position of the occurrence in the
located document. -/
structure VariableError where
  /-- The rule that rejected the occurrence. -/
  rule : VariableRule
  /-- The variable's name, without the leading `$`. -/
  name : String
  /-- The position of the occurrence's first token. -/
  position : SourcePosition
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

/-- Whether a type reference names an input type: a scalar, an enum, or an
input object. Unwrapping list and non-null wrappers does not change the
answer, and a name the schema does not declare is not an input type. -/
private def isInputTypeRef (schema : Schema) : TypeRef → Bool
  | .nonNull inner => isInputTypeRef schema inner
  | .list element => isInputTypeRef schema element
  | .named name =>
    isBuiltinScalarName name ||
      match schema.findType name with
      | some (.scalar _) => true
      | some (.enum _) => true
      | some (.inputObject _) => true
      | _ => false

/-- Whether every named type in a type reference is one the schema resolves,
counting the built-in scalar names as resolved. -/
private def typeRefResolvable (schema : Schema) : TypeRef → Bool
  | .nonNull inner => typeRefResolvable schema inner
  | .list element => typeRefResolvable schema element
  | .named name => isBuiltinScalarName name || (schema.findType name).isSome

/-- Whether selections on `name` can be checked against declared fields. -/
private def isCompositeTypeName (schema : Schema) (name : String) : Bool :=
  match schema.findType name with
  | some (.object _) => true
  | some (.interface _) => true
  | some (.union _) => true
  | _ => false

/-- Whether a type reference is a composite output type, after unwrapping list
and non-null wrappers. -/
private def isCompositeTypeRef (schema : Schema) (typeRef : TypeRef) : Bool :=
  isCompositeTypeName schema (namedTypeOf typeRef)

/-- Whether a named input object carries the `@oneOf` directive. -/
private def isOneOfInputObjectName (schema : Schema) (name : String) : Bool :=
  match schema.findType name with
  | some (.inputObject definition) =>
    definition.directives.any fun directive => directive.name == "oneOf"
  | _ => false

/-- The field definition a selection's name resolves to on `parentType`, if
any. An object or an interface resolves its declared fields. The meta-field
`__typename` is left unresolved here: it takes no arguments and returns a
scalar, so treating its illegal argument values and child selections as
untyped loses no variable position. -/
private def fieldDefinitionFor
    (schema : Schema) (parentType : String) (fieldName : String) : Option FieldDefinition :=
  match schema.findType parentType with
  | some (.object definition) =>
    definition.fields.find? fun field => field.name == fieldName
  | some (.interface definition) =>
    definition.fields.find? fun field => field.name == fieldName
  | _ => none

/-- The item type of a list location, after removing a non-null wrapper. A
value at a non-list location has no item type. -/
private def listElementType : Option TypeRef → Option TypeRef
  | none => none
  | some (.nonNull inner) => listElementType (some inner)
  | some (.list element) => some element
  | some _ => none

/-- Whether a type reference is a non-null type. -/
private def isNonNull : TypeRef → Bool
  | .nonNull _ => true
  | _ => false

/-- The type reached by removing one or more non-null wrappers. -/
private def nullableType : TypeRef → TypeRef
  | .nonNull inner => nullableType inner
  | typeRef => typeRef

/-- Whether a variable type is compatible with a location type, under the
specification's recursive wrapper rule: a non-null location requires a
non-null variable, a list location requires a list variable with a compatible
item type, a non-null variable may satisfy a nullable location, and named
types must be identical. -/
private def areTypesCompatible : TypeRef → TypeRef → Bool
  | variableType, .nonNull locationInner =>
    match variableType with
    | .nonNull variableInner => areTypesCompatible variableInner locationInner
    | _ => false
  | .nonNull variableInner, locationType => areTypesCompatible variableInner locationType
  | .list variableInner, .list locationInner => areTypesCompatible variableInner locationInner
  | .list _, _ => false
  | _, .list _ => false
  | .named variableName, .named locationName => variableName == locationName

/-- Whether a default value is something other than the null literal. -/
private def isNonNullDefault : Option Value → Bool
  | some (.null) => false
  | some _ => true
  | none => false

/-- Whether a variable usage is allowed at `locationType`.

A non-null position requires a non-null variable, unless the variable has a
non-null default or the location supplies a default; the compatibility check
then runs against the unwrapped location type. A variable used directly in a
field of a `@oneOf` input object is also a non-null position, so the same
exception applies there and the variable must otherwise be non-null. -/
private def allowedVariableUsage
    (variableType : TypeRef) (variableDefault : Option Value)
    (locationType : TypeRef) (locationHasDefault : Bool) (oneOfField : Bool) : Bool :=
  let nonNullPosition := isNonNull locationType || oneOfField
  if nonNullPosition && !isNonNull variableType then
    if isNonNullDefault variableDefault || locationHasDefault then
      areTypesCompatible variableType (nullableType locationType)
    else
      false
  else
    areTypesCompatible variableType locationType

/-! ## Literal validity -/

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

/-- Whether every name in a list is distinct. -/
private def namesDistinct : List String → Bool
  | [] => true
  | name :: rest => !rest.contains name && namesDistinct rest

/-- Whether an input value is required: non-null and without a default. -/
private def inputIsRequired (input : InputValueDefinition) : Bool :=
  match input.typeRef with
  | .nonNull _ => input.defaultValue.isNone
  | _ => false

/-- Whether an integer literal's text denotes a value in the signed 32-bit
range the `Int` scalar accepts. -/
private def isInt32Literal (text : String) : Bool :=
  match String.toInt? text with
  | some value => (-2147483648 : Int) ≤ value && value ≤ 2147483647
  | none => false

/-- The decimal digits of `2 ^ 1024 - 2 ^ 970`, the midpoint between the
largest finite binary64 value and `2 ^ 1024`. A decimal magnitude at or above
this threshold rounds to infinity under round-to-nearest, ties-to-even, so a
literal is finite exactly when its magnitude is below it. -/
private def floatOverflowThreshold : String :=
  "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792"

/-- Split a character list at the first occurrence of `separator`, returning
the part before it and the part after it. When the separator is absent, the
whole list is on the left and the right part is empty. -/
private def splitDigits (separator : Char) (chars : List Char) : List Char × List Char :=
  let (left, right) := List.span (fun c => c != separator) chars
  match right with
  | [] => (left, [])
  | _ :: rest => (left, rest)

/-- The signed integer an exponent's digit list denotes. A leading `+` is
accepted, as the grammar allows one. -/
private def exponentValue (chars : List Char) : Option Int :=
  let unsigned :=
    match chars with
    | '+' :: rest => rest
    | _ => chars
  String.toInt? (String.ofList unsigned)

/-- Whether a `Float` literal's spelling denotes a finite binary64 value.

The parser has already checked the spelling against the `IntValue` or
`FloatValue` grammar, so this only decides whether decimal to binary rounding
overflows. A magnitude below `10 ^ 308` is finite and one at or above
`10 ^ 309` is not; the boundary decade is compared against the overflow
threshold exactly, without converting a possibly enormous mantissa or
exponent to a machine power of ten. -/
private def finiteFloatLiteral (text : String) : Bool :=
  let unsigned :=
    match text.toList with
    | '-' :: rest => rest
    | chars => chars
  let (mantissa, exponentChars) :=
    let (beforeLower, afterLower) := splitDigits 'e' unsigned
    match afterLower with
    | [] => splitDigits 'E' beforeLower
    | _ => (beforeLower, afterLower)
  let (integerPart, fractionalPart) := splitDigits '.' mantissa
  let digits := List.dropWhile (fun c => c == '0') (integerPart ++ fractionalPart)
  if digits.isEmpty then
    true
  else
    let exponent? :=
      match exponentChars with
      | [] => some 0
      | _ => exponentValue exponentChars
    match exponent? with
    | none => false
    | some exponent =>
      let scale : Int := exponent - (fractionalPart.length : Int)
      let adjusted : Int := scale + (digits.length : Int) - 1
      if adjusted > 308 then
        false
      else if adjusted < 308 then
        true
      else
        let boundaryDigits : String :=
          if 0 ≤ scale then
            String.ofList (digits ++ List.replicate scale.toNat '0')
          else
            String.ofList (List.take 309 digits)
        match String.toNat? boundaryDigits with
        | some value =>
          match String.toNat? floatOverflowThreshold with
          | some threshold => value < threshold
          | none => false
        | none => false

/-- The two shapes a type reference takes once its non-null wrappers are
removed: a list location with an item type, or a named location. -/
private inductive NonNullPeel where
  /-- The location accepts a list; `typeRef` is the item type. -/
  | listItem (typeRef : TypeRef)
  /-- The location accepts a named type. -/
  | named (name : String)

/-- Remove the non-null wrappers from a type reference and report whether the
result is a list or a named type. -/
private def peelNonNullType : TypeRef → NonNullPeel
  | .nonNull inner => peelNonNullType inner
  | .list element => .listItem element
  | .named name => .named name

/-- Whether a list literal is valid at a named type. A list is valid only
where the named type imposes no literal shape: a declared scalar, a named type
outside the input-type kinds (whose declaration the input-type rule already
rejects), or a named type the schema does not resolve. A built-in scalar, an
enum, and an input object reject a list literal. -/
private def listLiteralAtNamedType (schema : Schema) (name : String) : Bool :=
  match name with
  | "Int" | "Float" | "String" | "Boolean" | "ID" => false
  | _ =>
    match schema.findType name with
    | some (.enum _) => false
    | some (.inputObject _) => false
    | _ => true

/-- Whether a scalar, boolean, or enum literal is valid at a named type, with
the built-in scalar input coercion rules. -/
private def literalAtNamedType (schema : Schema) (name : String) (value : Value) : Bool :=
  match name with
  | "Int" =>
    match value with
    | .int text => isInt32Literal text
    | _ => false
  | "Float" =>
    match value with
    | .int text => finiteFloatLiteral text
    | .float text => finiteFloatLiteral text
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
      | .enum valueName => definition.values.any fun entry => entry.name == valueName
      | _ => false
    | some (.inputObject _) => false
    | _ => true

/-- Whether `value` is a literal valid for the declared type `typeRef` as a
variable's default value. A variable reference is not a constant; the
built-in scalars apply their input coercion rules; a declared scalar without a
literal rule, and a named type outside the input-type kinds (already rejected
by the declaration's input-type rule), accept any constant; an input object
enforces distinct known field names, required fields, and, when marked
`@oneOf`, exactly one non-null field.

The check recurses structurally on the value: a list literal's elements and an
object literal's field values are proper subvalues, and a nested value's
declared type may be any schema type without exhausting a budget. Non-null and
list wrappers are peeled structurally from the type reference, and a non-list
value at a list type is coerced through every list wrapper to the named type. -/
private def defaultCompatible (schema : Schema) : TypeRef → Value → Bool
  | _, .variable _ => false
  | typeRef, .null =>
    match typeRef with
    | .nonNull _ => false
    | _ => true
  | typeRef, .list values =>
    match peelNonNullType typeRef with
    | .listItem element => allListValues schema element values
    | .named name => listLiteralAtNamedType schema name
  | typeRef, .object fields =>
    let name := namedTypeOf typeRef
    match name with
    | "Int" | "Float" | "String" | "Boolean" | "ID" => false
    | _ =>
      match schema.findType name with
      | some (.scalar _) => true
      | some (.enum _) => false
      | some (.inputObject definition) =>
        let names := fields.map fun field => field.1
        namesDistinct names &&
          allObjectFieldsCompatible schema definition fields &&
          (definition.inputFields.all fun input =>
            if inputIsRequired input then names.contains input.name else true) &&
          (if definition.directives.any fun directive => directive.name == "oneOf" then
            match fields with
            | [field] =>
              match field.2 with
              | .null => false
              | _ => true
            | _ => false
          else
            true)
      | _ => true
  | typeRef, value =>
    literalAtNamedType schema (namedTypeOf typeRef) value
where
  /-- Whether every list element is valid at the item type. -/
  allListValues : Schema → TypeRef → List Value → Bool
    | _, _, [] => true
    | schema, element, value :: rest =>
      defaultCompatible schema element value && allListValues schema element rest

  /-- Whether every object-literal field names a declared input field and
  carries a value valid for that field's type. -/
  allObjectFieldsCompatible :
      Schema → InputObjectTypeDefinition → List (String × Value) → Bool
    | _, _, [] => true
    | schema, definition, (fieldName, value) :: rest =>
      (match definition.inputFields.find? (fun input => input.name == fieldName) with
       | some input => defaultCompatible schema input.typeRef value
       | none => false) &&
      allObjectFieldsCompatible schema definition rest

/-- Whether a value is non-constant because it contains a variable reference
anywhere, including inside list elements and object fields. -/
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

/-! ## Collected variable usages -/

/-- One variable usage: its name, the structural path of the value that is the
reference, the expected input type of the location when the schema resolves
one, whether the nearest argument or input-object field supplies a default,
and whether the reference is the direct value of a `@oneOf` input-object
field. -/
private structure VariableUse where
  /-- The variable's name, without `$`. -/
  name : String
  /-- The path of the value node that is the reference. -/
  path : List LocationStep
  /-- The expected type of the location, when the schema resolves it. -/
  locationType : Option TypeRef
  /-- Whether the nearest argument or input-object field has a default. -/
  locationHasDefault : Bool
  /-- Whether the reference is the direct value of a `@oneOf` input-object field. -/
  oneOfField : Bool

/-- The declaration of a variable name, when the operation's declaration list
holds one. The first declaration of a repeated name supplies its type and
default for usage checks; the repetition is itself reported. -/
private def findDeclaration
    (definitions : List VariableDefinition) (name : String) : Option VariableDefinition :=
  definitions.find? fun definition => definition.name == name

/-- The built-in `@skip` and `@include` definitions, which a schema need not
declare. Each takes `if: Boolean!`. A schema declaration of the same name
takes precedence over this fallback. -/
private def builtinDirective? (name : String) : Option DirectiveDefinition :=
  if name == "skip" || name == "include" then
    some
      { name := name
        arguments := [{ name := "if", typeRef := .nonNull (.named "Boolean") }] }
  else
    none

/-- Collect the variable references of a value, given the expected input type
of its location, whether the nearest argument or input-object field supplies a
default, and whether the reference would be a `@oneOf` direct field.

A list literal's elements take the list's item type; a value at a list
location that is not a list is coerced to a one-element list, so its children
take the item type too. A list item is not an argument or an input-object
field, so no location default carries into it; only a reference that is
directly the value of an argument or input-object field has that default. An
object literal's fields take their declared input types and defaults, and a
direct field of a `@oneOf` input object marks its value as a non-null
position. A location the schema does not resolve carries no type, but the
references inside it are still collected. -/
private def collectValueUses (schema : Schema) :
    Nat → List LocationStep → Value → Option TypeRef → Bool → Bool →
      List VariableUse
  | 0, _, _, _, _, _ => []
  | fuel + 1, path, value, locationType, locationHasDefault, oneOfField =>
    match value with
    | .variable name =>
      [{ name := name
         path := path
         locationType := locationType
         locationHasDefault := locationHasDefault
         oneOfField := oneOfField }]
    | .list values =>
      let elementType := listElementType locationType
      (values.mapIdx fun index element =>
        collectValueUses schema fuel (path ++ [.listItem index]) element elementType
          false false).flatten
    | .object fields =>
      let objectName := locationType.map namedTypeOf
      let oneOf :=
        match objectName with
        | some name => isOneOfInputObjectName schema name
        | none => false
      (fields.mapIdx fun index field =>
        let declared? : Option InputValueDefinition :=
          match objectName with
          | none => none
          | some name =>
            match schema.findType name with
            | some (.inputObject definition) =>
              definition.inputFields.find? fun input => input.name == field.1
            | _ => none
        let fieldType := declared?.map fun input => input.typeRef
        let fieldHasDefault :=
          match declared? with
          | some input => input.defaultValue.isSome
          | none => false
        collectValueUses schema fuel (path ++ [.objectField index, .value]) field.2
          fieldType fieldHasDefault oneOf).flatten
    | _ => []

/-- Collect the variable references of an argument list. A declared argument
supplies its type and default; an undeclared or unresolved argument carries no
type, but its value is still traversed. -/
private def collectArgumentUses
    (schema : Schema) (basePath : List LocationStep) (arguments : List Argument)
    (declared : List InputValueDefinition) : List VariableUse :=
  go 0 arguments
where
  go : Nat → List Argument → List VariableUse
    | _, [] => []
    | index, argument :: rest =>
      let declaration? : Option InputValueDefinition :=
        declared.find? fun input => input.name == argument.name
      let here :=
        collectValueUses schema (valueNodeCount argument.value + 1)
          (basePath ++ [.argument index, .value]) argument.value
          (declaration?.map fun input => input.typeRef)
          (match declaration? with
           | some input => input.defaultValue.isSome
           | none => false)
          false
      here ++ go (index + 1) rest

/-- Collect the variable references of a directive list. A declared directive
supplies its argument types; the built-in `@skip` and `@include` definitions
stand in when the schema does not declare them. An unknown directive or an
undeclared argument carries no type, but its value is still traversed. -/
private def collectDirectiveUses
    (schema : Schema) (basePath : List LocationStep) (directives : List Directive) :
    List VariableUse :=
  go 0 directives
where
  go : Nat → List Directive → List VariableUse
    | _, [] => []
    | index, directive :: rest =>
      let definition? :=
        match schema.findDirectiveDefinition directive.name with
        | some definition => some definition
        | none => builtinDirective? directive.name
      let declared :=
        match definition? with
        | some definition => definition.arguments
        | none => []
      collectArgumentUses schema (basePath ++ [.directive index]) directive.arguments declared
        ++ go (index + 1) rest

/-- Collect the variable references of a selection set, descending into field
and inline-fragment children in source order. A fragment spread contributes
its directives; its definition is traversed separately as part of the
operation's reachable fragment closure. The static parent type resolves field
arguments and child selections; when it is unknown, the references are still
collected. The step budget bounds the descent through the finite selection
tree. -/
private def collectSelectionUses (schema : Schema) :
    Nat → Option String → List LocationStep → List Selection → List VariableUse
  | 0, _, _, _ => []
  | fuel + 1, parentType, selectionSetPath, selections =>
    (selections.mapIdx fun index selection =>
      let path := selectionSetPath ++ [.selection index]
      match selection with
      | .field _alias name arguments directives selectionSet =>
        let definition? :=
          match parentType with
          | some parent => fieldDefinitionFor schema parent name
          | none => none
        let argumentUses :=
          match definition? with
          | some definition =>
            collectArgumentUses schema path arguments definition.arguments
          | none => collectArgumentUses schema path arguments []
        let directiveUses := collectDirectiveUses schema path directives
        let childUses :=
          match selectionSet with
          | none => []
          | some inner =>
            let childParent :=
              match definition? with
              | some definition =>
                if isCompositeTypeRef schema definition.typeRef then
                  some (namedTypeOf definition.typeRef)
                else
                  none
              | none => none
            collectSelectionUses schema fuel childParent (path ++ [.selectionSet]) inner
        argumentUses ++ directiveUses ++ childUses
      | .inlineFragment typeCondition directives inner =>
        let nestedParent :=
          match typeCondition with
          | some name => some name
          | none => parentType
        collectDirectiveUses schema path directives
          ++ collectSelectionUses schema fuel nestedParent (path ++ [.selectionSet]) inner
      | .fragmentSpread spread =>
        collectDirectiveUses schema path spread.directives).flatten

/-- The names of the fragments a selection set spreads, directly or inside a
nested field or inline-fragment selection set, in source order. -/
private def collectSpreadNames : Nat → List Selection → List String
  | 0, _ => []
  | fuel + 1, selections =>
    (selections.map fun selection =>
      match selection with
      | .field _ _ _ _ (some inner) => collectSpreadNames fuel inner
      | .field _ _ _ _ none => []
      | .inlineFragment _ _ inner => collectSpreadNames fuel inner
      | .fragmentSpread spread => [spread.name]).flatten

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

/-- The fragment definitions a root name list reaches transitively, in
first-reachability order. A name is expanded at most once, so a cyclic
fragment graph terminates, and every reachable definition is included. The
work-list budget bounds the spread occurrences processed. -/
private def reachableFragments (fragments : List (Nat × FragmentDefinition)) :
    Nat → List String → List String → List (Nat × FragmentDefinition) →
      List (Nat × FragmentDefinition)
  | 0, _, _, accumulated => accumulated.reverse
  | fuel + 1, pending, visited, accumulated =>
    match pending with
    | [] => accumulated.reverse
    | name :: rest =>
      if visited.contains name then
        reachableFragments fragments fuel rest visited accumulated
      else
        match findFragment fragments name with
        | none => reachableFragments fragments fuel rest (name :: visited) accumulated
        | some (index, fragment) =>
          reachableFragments fragments fuel
            (collectSpreadNames (selectionCount fragment.selectionSet + 1)
              fragment.selectionSet ++ rest)
            (name :: visited) ((index, fragment) :: accumulated)

/-- The declared name of an object type serving as `operation`'s root, when
the schema supplies one. -/
private def objectRootName (schema : Schema) (operation : RootOperation) : Option String :=
  match schema.rootOperation? operation with
  | some name =>
    match schema.findType name with
    | some (.object _) => some name
    | _ => none
  | none => none

/-- The static parent type of an operation's root selections, when the schema
supplies an object type at that root. -/
private def rootParentType (schema : Schema) : OperationType → Option String
  | .query => objectRootName schema .query
  | .mutation => objectRootName schema .mutation
  | .subscription => objectRootName schema .subscription

/-- The variable references of one operation and its transitively reachable
fragments. The operation's directives, then its selection set, are traversed
in source order; each reachable fragment then contributes its definition
directives and its selection set in first-reachability order. -/
private def operationUses
    (schema : Schema) (fragments : List (Nat × FragmentDefinition))
    (spreadFuel : Nat) (definitionPath : List LocationStep)
    (operation : OperationDefinition) : List VariableUse :=
  let directUses :=
    collectDirectiveUses schema definitionPath operation.directives ++
      collectSelectionUses schema (selectionCount operation.selectionSet + 1)
        (rootParentType schema operation.operationType)
        (definitionPath ++ [.selectionSet]) operation.selectionSet
  let roots :=
    collectSpreadNames (selectionCount operation.selectionSet + 1) operation.selectionSet
  let reachable := reachableFragments fragments spreadFuel roots [] []
  directUses ++
    reachable.flatMap fun entry =>
      let index := entry.1
      let fragment := entry.2
      collectDirectiveUses schema [.definition index] fragment.directives ++
        collectSelectionUses schema (selectionCount fragment.selectionSet + 1)
          (some fragment.typeCondition) [.definition index, .selectionSet]
          fragment.selectionSet

/-! ## Reporting -/

/-- The captured position of a structural path, or a distinct failure when the
located document holds none. -/
private def positionAt (located : LocatedDocument) (path : List LocationStep) :
    Except LocationPathFailure SourcePosition :=
  match located.positionAt? path with
  | some position => .ok position
  | none => .error ⟨path⟩

/-- The immutable inputs of one validation run. -/
private structure Context where
  /-- The schema the document is validated against. -/
  schema : Schema
  /-- The located document, which holds the structural positions. -/
  located : LocatedDocument
  /-- The document's fragment definitions, paired with their definition index. -/
  fragments : List (Nat × FragmentDefinition)
  /-- The budget for the work list that closes over fragment spreads. -/
  spreadFuel : Nat

/-- The declaration rejections of one operation: a repeated name, a declared
type that is not an input type, and a non-constant or ill-typed default, in
declaration order. A declaration rejection is reported at the `$`; a
default-value rejection is reported at the default's first token.

The executable grammar's constant-value form already refuses a variable
reference in a default, so the non-constant branch is unreachable through
`parseLocated`; the check keeps the declaration rule independent of that
parse-time refusal. -/
private def declarationErrors
    (context : Context) (definitionPath : List LocationStep)
    (definitions : List VariableDefinition) :
    Except LocationPathFailure (List VariableError) :=
  go 0 [] definitions
where
  go : Nat → List String → List VariableDefinition →
      Except LocationPathFailure (List VariableError)
    | _, _, [] => .ok []
    | index, seen, definition :: rest => do
      let duplicate := seen.contains definition.name
      let nonInput := !isInputTypeRef context.schema definition.typeRef
      let here ←
        if duplicate || nonInput then do
          let position ←
            positionAt context.located (definitionPath ++ [.variableDefinition index])
          pure
            ((if duplicate then
                [{ rule := .duplicateVariable
                   name := definition.name
                   position := position }]
              else
                []) ++
             (if nonInput then
                [{ rule := .nonInputType
                   name := definition.name
                   position := position }]
              else
                []))
        else
          pure []
      let defaultErrors ←
        match definition.defaultValue with
        | none => pure []
        | some value =>
          let rule? : Option VariableRule :=
            if containsVariable value then
              some .nonConstantDefault
            else if defaultCompatible context.schema definition.typeRef value then
              none
            else
              some .defaultType
          match rule? with
          | none => pure []
          | some rule => do
            let position ←
              positionAt context.located
                (definitionPath ++ [.variableDefinition index, .defaultValue])
            pure [{ rule := rule, name := definition.name, position := position }]
      let tail ← go (index + 1) (definition.name :: seen) rest
      .ok (here ++ defaultErrors ++ tail)

/-- The usage rejections of one operation: a reference its declarations do not
define, or one whose declared type is not allowed at the location. A usage is
reported at the `$` of the reference. A declared type the schema cannot
resolve carries no position check. -/
private def usageErrors
    (context : Context) (definitions : List VariableDefinition) (uses : List VariableUse) :
    Except LocationPathFailure (List VariableError) :=
  go uses
where
  go : List VariableUse → Except LocationPathFailure (List VariableError)
    | [] => .ok []
    | use :: rest => do
      let rule? : Option VariableRule :=
        match findDeclaration definitions use.name with
        | none => some .undefinedVariable
        | some definition =>
          match use.locationType with
          | none => none
          | some locationType =>
            if typeRefResolvable context.schema definition.typeRef &&
                !allowedVariableUsage definition.typeRef definition.defaultValue
                  locationType use.locationHasDefault use.oneOfField then
              some .disallowedPosition
            else
              none
      let here ←
        match rule? with
        | none => pure []
        | some rule => do
          let position ← positionAt context.located use.path
          pure [{ rule := rule, name := use.name, position := position }]
      let tail ← go rest
      .ok (here ++ tail)

/-- The rejections of declarations that no reference in the operation or its
reachable fragments names, in declaration order, reported at each declaration's
`$`. -/
private def unusedErrors
    (context : Context) (definitionPath : List LocationStep)
    (definitions : List VariableDefinition) (usedNames : List String) :
    Except LocationPathFailure (List VariableError) :=
  go 0 definitions
where
  go : Nat → List VariableDefinition → Except LocationPathFailure (List VariableError)
    | _, [] => .ok []
    | index, definition :: rest => do
      let here ←
        if usedNames.contains definition.name then
          pure []
        else do
          let position ←
            positionAt context.located (definitionPath ++ [.variableDefinition index])
          pure [{ rule := .unusedVariable, name := definition.name, position := position }]
      let tail ← go (index + 1) rest
      .ok (here ++ tail)

/-- Validate one operation definition: its declarations, then the usages of
the operation and its reachable fragments, then its unused declarations. -/
private def validateOperation
    (context : Context) (index : Nat) (operation : OperationDefinition) :
    Except LocationPathFailure (List VariableError) := do
  let definitionPath := [.definition index]
  let declarations ← declarationErrors context definitionPath operation.variableDefinitions
  let uses :=
    operationUses context.schema context.fragments context.spreadFuel definitionPath operation
  let usages ← usageErrors context operation.variableDefinitions uses
  let usedNames := uses.map fun use => use.name
  let unused ← unusedErrors context definitionPath operation.variableDefinitions usedNames
  .ok (declarations ++ usages ++ unused)

/-- Validate each operation definition in document order. A fragment definition
has no variable scope of its own, so it contributes errors only through the
operations that reach it. -/
private def validateDefinitions (context : Context) (definitions : List Definition) :
    Except LocationPathFailure (List VariableError) :=
  go 0 definitions
where
  go : Nat → List Definition → Except LocationPathFailure (List VariableError)
    | _, [] => .ok []
    | index, definition :: rest => do
      let here ←
        match definition with
        | .operation operation => validateOperation context index operation
        | .fragment _ => pure []
      let there ← go (index + 1) rest
      .ok (here ++ there)

/-- Remove later exact duplicates while preserving the first occurrence. -/
private def sameError (a b : VariableError) : Bool :=
  decide (a.rule = b.rule) && a.name == b.name && decide (a.position = b.position)

private def dedupeErrors (errors : List VariableError) : List VariableError :=
  go [] errors
where
  go : List VariableError → List VariableError → List VariableError
    | _, [] => []
    | seen, error :: rest =>
      if seen.any fun other => sameError other error then
        go seen rest
      else
        error :: go (error :: seen) rest

/-! ## Entry point -/

/-- Validate the variable declarations and usages of a located executable
document against `schema`.

Each operation is checked with its own declarations and the references of its
transitively reachable fragments. The result is the array of rule errors in
document order; within an operation the declaration rejections come first,
then the usage rejections, then the unused declarations. Later exact
duplicates of an earlier error are removed. A position lookup that fails for a
path the traversal generated is returned as a `LocationPathFailure` instead. -/
def validateVariables (schema : Schema) (located : LocatedDocument) :
    Except LocationPathFailure (Array VariableError) := do
  let document := located.document
  let context : Context :=
    { schema := schema
      located := located
      fragments := fragmentDefinitions document
      spreadFuel := documentSelectionCount document + 1 }
  let errors ← validateDefinitions context document.definitions
  .ok (dedupeErrors errors).toArray

end GraphQL.Validation
