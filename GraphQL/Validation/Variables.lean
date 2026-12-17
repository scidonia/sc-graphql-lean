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
* fragment parameter names are unique within one fragment definition, a
  parameter's declared type is an input type, and each parameter default is a
  constant value valid for its declared type;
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
references of its transitively reachable fragments. Inside a fragment body the
fragment's parameters are in scope and shadow an operation variable of the same
name; a spread's supplied arguments and its own directives are read in the
scope where the spread is written. A fragment reused by different operations is
checked against each operation's own declarations, and a cyclic fragment graph
is walked without repeating a definition.

Every reported error carries the typed rule, the variable's or parameter's
name without `$`, and the source position of the occurrence. A declaration
rejection points at the `$` of the declaration, a default-value rejection at
the default's first token, and a usage rejection at the `$` of the reference. A
position lookup that does not resolve for a path the traversal generated is reported as a
distinct `LocationPathFailure` instead, so a rule error never carries a
fabricated position.

The result is the array of rule errors for the document's definitions in
document order. Within one operation the declaration rejections come first in
declaration order, then the usage rejections in traversal order, then the
unused-variable rejections in declaration order; a fragment definition's
parameter declaration rejections are emitted where that definition stands.
Later exact duplicates of an earlier error are removed.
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
  /-- A fragment parameter name occurs more than once on one fragment definition. -/
  | duplicateParameter
  /-- A fragment parameter's declared type is not an input type. -/
  | nonInputParameterType
  /-- A fragment parameter's default value is not constant. -/
  | nonConstantParameterDefault
  /-- A fragment parameter's default value is not valid for its declared type. -/
  | parameterDefaultType
  /-- A variable reference names no variable declared by its operation. -/
  | undefinedVariable
  /-- A declared variable is not used by its operation or a reachable fragment. -/
  | unusedVariable
  /-- A variable usage is not allowed at its location. -/
  | disallowedPosition
deriving Repr, BEq, DecidableEq

/-- One variable-validation rejection: a typed rule, the variable's or fragment
parameter's name without the leading `$`, and the exact position of the
occurrence in the located document. -/
structure VariableError where
  /-- The rule that rejected the occurrence. -/
  rule : VariableRule
  /-- The variable's or parameter's name, without the leading `$`. -/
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
  /-- The fragment parameter that shadows an operation declaration at this use,
  when the use is written in a fragment body that declares that parameter. -/
  parameter : Option VariableDefinition

/-- The declaration of a variable name, when the operation's declaration list
holds one. The first declaration of a repeated name supplies its type and
default for usage checks; the repetition is itself reported. -/
private def findDeclaration
    (definitions : List VariableDefinition) (name : String) : Option VariableDefinition :=
  definitions.find? fun definition => definition.name == name

/-- The names of a declaration list, in declaration order. -/
private def parameterNames (parameters : List VariableDefinition) : List String :=
  parameters.map fun definition => definition.name

/-- A parameter declaration viewed as an input-value declaration, so a spread
argument's location type and default resolve from the target fragment's
parameter list. -/
private def parameterInputs (parameters : List VariableDefinition) : List InputValueDefinition :=
  parameters.map fun definition =>
    { name := definition.name
      typeRef := definition.typeRef
      defaultValue := definition.defaultValue
      directives := definition.directives }

/-- Resolve each use of a fragment body through the fragment's parameters: a
parameter with the same name shadows any operation declaration at that use. -/
private def scopeParameterUses (parameters : List VariableDefinition)
    (uses : List VariableUse) : List VariableUse :=
  uses.map fun use => { use with parameter := findDeclaration parameters use.name }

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

/-- The parameter declarations a named spread targets, viewed as input-value
declarations. An absent target has none. -/
private def spreadParameterInputs (fragments : List (Nat × FragmentDefinition))
    (name : String) : List InputValueDefinition :=
  match findFragment fragments name with
  | some (_, fragment) => parameterInputs fragment.parameters
  | none => []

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
         oneOfField := oneOfField
         parameter := none }]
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

/-- Collect the variable references of a directive list. A directive's
effective definition supplies its argument types, whether declared by the
schema or one of the specification's built-ins. An unknown directive or an
undeclared argument carries no type, but its value is still traversed. -/
private def collectDirectiveUses
    (schema : Schema) (basePath : List LocationStep) (directives : List Directive) :
    List VariableUse :=
  go 0 directives
where
  go : Nat → List Directive → List VariableUse
    | _, [] => []
    | index, directive :: rest =>
      let declared :=
        match effectiveDirectiveDefinition schema directive.name with
        | some definition => definition.arguments
        | none => []
      collectArgumentUses schema (basePath ++ [.directive index]) directive.arguments declared
        ++ go (index + 1) rest

/-- Collect the variable references of a selection set, descending into field
and inline-fragment children in source order. A fragment spread contributes
its supplied arguments and its directives, both read in the scope where the
spread is written: a supplied argument's location type is the target
fragment's declared parameter when the target and parameter resolve, and an
unresolved target or parameter leaves the value's locations untyped. Its
definition is traversed separately as part of the operation's reachable
fragment closure. The static parent type resolves field arguments and child
selections; when it is unknown, the references are still collected. The step
budget bounds the descent through the finite selection tree. -/
private def collectSelectionUses (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) :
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
            collectSelectionUses schema fragments fuel childParent
              (path ++ [.selectionSet]) inner
        argumentUses ++ directiveUses ++ childUses
      | .inlineFragment typeCondition directives inner =>
        let nestedParent :=
          match typeCondition with
          | some name => some name
          | none => parentType
        collectDirectiveUses schema path directives
          ++ collectSelectionUses schema fragments fuel nestedParent
            (path ++ [.selectionSet]) inner
      | .fragmentSpread spread =>
        collectArgumentUses schema path spread.arguments
            (spreadParameterInputs fragments spread.name)
          ++ collectDirectiveUses schema path spread.directives).flatten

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
      collectSelectionUses schema fragments (selectionCount operation.selectionSet + 1)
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
        scopeParameterUses fragment.parameters
          (collectSelectionUses schema fragments (selectionCount fragment.selectionSet + 1)
            (some fragment.typeCondition) [.definition index, .selectionSet]
            fragment.selectionSet)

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

/-- The rule names a declaration check reports, so operation variables and
fragment parameters share the declaration-validation machinery. -/
private structure DeclarationRules where
  /-- The rule for a repeated declaration name. -/
  duplicate : VariableRule
  /-- The rule for a declared type that is not an input type. -/
  nonInput : VariableRule
  /-- The rule for a non-constant default value. -/
  nonConstantDefault : VariableRule
  /-- The rule for a default value invalid for the declared type. -/
  defaultType : VariableRule

/-- The rule names operation variable declarations report. -/
private def variableDeclarationRules : DeclarationRules :=
  { duplicate := .duplicateVariable
    nonInput := .nonInputType
    nonConstantDefault := .nonConstantDefault
    defaultType := .defaultType }

/-- The rule names fragment parameter declarations report. -/
private def parameterDeclarationRules : DeclarationRules :=
  { duplicate := .duplicateParameter
    nonInput := .nonInputParameterType
    nonConstantDefault := .nonConstantParameterDefault
    defaultType := .parameterDefaultType }

/-- The declaration rejections of one declaration list: a repeated name, a
declared type that is not an input type, and a non-constant or ill-typed
default, in declaration order. A declaration rejection is reported at the
declaration's first token; a default-value rejection is reported at the
default's first token.

The executable grammar's constant-value form already refuses a variable
reference in a default, so the non-constant branch is unreachable through
`parseLocated`; the check keeps the declaration rule independent of that
parse-time refusal. -/
private def declarationErrorsUsing
    (context : Context) (rules : DeclarationRules)
    (step : Nat → LocationStep) (definitionPath : List LocationStep)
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
            positionAt context.located (definitionPath ++ [step index])
          pure
            ((if duplicate then
                [{ rule := rules.duplicate
                   name := definition.name
                   position := position }]
              else
                []) ++
             (if nonInput then
                [{ rule := rules.nonInput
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
              some rules.nonConstantDefault
            else if defaultCompatible context.schema definition.typeRef value then
              none
            else
              some rules.defaultType
          match rule? with
          | none => pure []
          | some rule => do
            let position ←
              positionAt context.located
                (definitionPath ++ [step index, .defaultValue])
            pure [{ rule := rule, name := definition.name, position := position }]
      let tail ← go (index + 1) (definition.name :: seen) rest
      .ok (here ++ defaultErrors ++ tail)

/-- The declaration rejections of one operation's variable definitions. -/
private def declarationErrors
    (context : Context) (definitionPath : List LocationStep)
    (definitions : List VariableDefinition) :
    Except LocationPathFailure (List VariableError) :=
  declarationErrorsUsing context variableDeclarationRules
    (fun index => .variableDefinition index) definitionPath definitions

/-- The declaration rejections of one fragment definition's parameters. -/
private def parameterDeclarationErrors
    (context : Context) (definitionPath : List LocationStep)
    (parameters : List VariableDefinition) :
    Except LocationPathFailure (List VariableError) :=
  declarationErrorsUsing context parameterDeclarationRules
    (fun index => .parameter index) definitionPath parameters

/-- The usage rule one reference reports, when it reports one. A use written in
a fragment body resolves through that fragment's own parameter when the
parameter shadows an operation declaration; otherwise it resolves through the
operation's declarations. A usage is reported at the `$` of the reference. A
declared type the schema cannot resolve carries no position check. -/
private def usageRule? (context : Context) (definitions : List VariableDefinition)
    (use : VariableUse) : Option VariableRule :=
  match use.parameter with
  | some parameter =>
    match use.locationType with
    | none => none
    | some locationType =>
      if typeRefResolvable context.schema parameter.typeRef &&
          !allowedVariableUsage parameter.typeRef parameter.defaultValue
            locationType use.locationHasDefault use.oneOfField then
        some .disallowedPosition
      else
        none
  | none =>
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

/-- The usage rejections of one operation: a reference its scope does not
define, or one whose declared type is not allowed at the location. -/
private def usageErrors
    (context : Context) (definitions : List VariableDefinition) (uses : List VariableUse) :
    Except LocationPathFailure (List VariableError) :=
  go uses
where
  go : List VariableUse → Except LocationPathFailure (List VariableError)
    | [] => .ok []
    | use :: rest => do
      let here ←
        match usageRule? context definitions use with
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
  let usedNames := (uses.filter fun use => use.parameter.isNone).map fun use => use.name
  let unused ← unusedErrors context definitionPath operation.variableDefinitions usedNames
  .ok (declarations ++ usages ++ unused)

/-- Validate each definition in document order. A fragment definition's
parameter declarations are checked where it stands; its body references
resolve through the operations that reach it. -/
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
        | .fragment fragment =>
          parameterDeclarationErrors context [.definition index] fragment.parameters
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
transitively reachable fragments, with a reached fragment's parameters shadowing
operation declarations inside its body; each fragment definition's parameter
declarations are checked where the definition stands. The result is the array
of rule errors in document order; within an operation the declaration
rejections come first, then the usage rejections, then the unused declarations.
Later exact duplicates of an earlier error are removed. A position lookup that
fails for a path the traversal generated is returned as a `LocationPathFailure`
instead. -/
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


/-! ## Proof-facing interface -/

mutual

/-- Every variable occurrence in a value names a declared variable. A list literal's elements
and an object literal's field values are checked; a literal without a variable reference
carries no occurrence. -/
def valueNamesDeclared (declared : List String) : Value → Prop
  | .variable name => name ∈ declared
  | .list values => valuesNamesDeclared declared values
  | .object fields => objectFieldsNamesDeclared declared fields
  | _ => True

/-- Every variable occurrence in a list of values names a declared variable. -/
def valuesNamesDeclared (declared : List String) : List Value → Prop
  | [] => True
  | value :: rest => valueNamesDeclared declared value ∧ valuesNamesDeclared declared rest

/-- Every variable occurrence in an object literal's field values names a declared
variable. -/
def objectFieldsNamesDeclared (declared : List String) : List (String × Value) → Prop
  | [] => True
  | (_, value) :: rest =>
    valueNamesDeclared declared value ∧ objectFieldsNamesDeclared declared rest

end

/-- Every variable occurrence in an argument list names a declared variable. -/
def argumentsNamesDeclared (declared : List String) : List Argument → Prop
  | [] => True
  | argument :: rest =>
    valueNamesDeclared declared argument.value ∧ argumentsNamesDeclared declared rest

/-- Every variable occurrence in a directive application's arguments names a declared
variable. -/
def directivesNamesDeclared (declared : List String) : List Directive → Prop
  | [] => True
  | directive :: rest =>
    argumentsNamesDeclared declared directive.arguments ∧
      directivesNamesDeclared declared rest

mutual

/-- Every variable occurrence in a selection set names a declared variable. A fragment
spread contributes its supplied arguments and its directives; the fragment body is checked
where the fragment is reachable from the operation. -/
def selectionSetNamesDeclared (declared : List String) : List Selection → Prop
  | [] => True
  | selection :: rest =>
    selectionNamesDeclared declared selection ∧ selectionSetNamesDeclared declared rest

/-- A selection's variable occurrences name declared variables. A field contributes its
arguments, its directives, and its nested selection set; an inline fragment contributes its
directives and its nested selection set; a fragment spread contributes its supplied
arguments and its directives. -/
def selectionNamesDeclared (declared : List String) : Selection → Prop
  | .field _ _ arguments directives selectionSet =>
    argumentsNamesDeclared declared arguments ∧
      directivesNamesDeclared declared directives ∧
      (match selectionSet with
       | none => True
       | some inner => selectionSetNamesDeclared declared inner)
  | .inlineFragment _ directives selectionSet =>
    directivesNamesDeclared declared directives ∧
      selectionSetNamesDeclared declared selectionSet
  | .fragmentSpread spread =>
    argumentsNamesDeclared declared spread.arguments ∧
      directivesNamesDeclared declared spread.directives

end

/-- A fragment definition's body occurrences name declarations in scope at each use: one of
the operation's declared variables or one of the fragment's own parameters, which shadow the
operation's declarations of the same name. -/
def fragmentBodyNamesDeclared (declared : List String)
    (parameters : List VariableDefinition) (selectionSet : List Selection) : Prop :=
  selectionSetNamesDeclared (declared ++ parameterNames parameters) selectionSet

/-- Every variable occurrence an operation can reach names a declaration in scope at its use.

The occurrences are an operation's directive applications, the arguments and directives of
its selection tree, and the directive applications, arguments, and directive-bearing
selection trees of the fragments the operation reaches transitively through fragment spreads.
An operation's occurrences name its declared variables. A reached fragment's definition
directives are read in the operation's scope, and its body occurrences name one of the
operation's declared variables or one of that fragment's parameters, which shadow an
operation declaration of the same name; a spread's supplied arguments and its own directives
are read in the scope where the spread is written. A fragment's body is reached when a spread
of the operation's selection tree, or of another reached fragment's selection tree, names it;
each fragment definition is used at its own declared type condition, and a fragment reused by
several operations is checked against each operation's declarations. -/
def operationVariableReferencesDeclared (document : Document) : Prop :=
  ∀ operation : OperationDefinition, (.operation operation) ∈ document.definitions →
    let declared := operation.variableDefinitions.map fun definition => definition.name
    let reachable :=
      reachableFragments (fragmentDefinitions document) (documentSelectionCount document + 1)
        (collectSpreadNames (selectionCount operation.selectionSet + 1)
          operation.selectionSet) [] []
    directivesNamesDeclared declared operation.directives ∧
      selectionSetNamesDeclared declared operation.selectionSet ∧
      (∀ entry, entry ∈ reachable →
        directivesNamesDeclared declared entry.2.directives ∧
          fragmentBodyNamesDeclared declared entry.2.parameters entry.2.selectionSet)


/-! ## Soundness of the variable layer -/

/-- The selection count of one selection: one plus the count of its nested set. -/
private def selectionSize (selection : Selection) : Nat :=
  selectionCount [selection]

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

/-- A field selection's count is one plus the count of its written selection set. -/
private theorem selectionSize_field (alias : Option String) (name : String)
    (arguments : List Argument) (directives : List Directive)
    (selectionSet : Option (List Selection)) :
    selectionSize (.field alias name arguments directives selectionSet) =
      match selectionSet with
      | none => 1
      | some inner => 1 + selectionCount inner := by
  cases selectionSet with
  | none => simp [selectionSize, selectionCount]
  | some inner => simp [selectionSize, selectionCount]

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

/-- Every element of a value list contributes at most the list's total node count. -/
private theorem valueNodeCount_le_valueListCount (values : List Value) (i : Nat)
    (hi : i < values.length) : valueNodeCount values[i] ≤ valueListCount values := by
  induction values generalizing i with
  | nil => simp at hi
  | cons value rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, valueListCount]
      exact Nat.le_add_right _ _
    | succ j =>
      simp only [List.getElem_cons_succ, valueListCount]
      exact Nat.le_trans (ih j (by simpa using hi)) (Nat.le_add_left _ _)

/-- Every object-literal field contributes at most the literal's total node count. -/
private theorem valueNodeCount_le_objectFieldCount (fields : List (String × Value)) (i : Nat)
    (hi : i < fields.length) : valueNodeCount fields[i].2 ≤ objectFieldCount fields := by
  induction fields generalizing i with
  | nil => simp at hi
  | cons field rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, objectFieldCount]
      exact Nat.le_add_right _ _
    | succ j =>
      simp only [List.getElem_cons_succ, objectFieldCount]
      exact Nat.le_trans (ih j (by simpa using hi)) (Nat.le_add_left _ _)

/-- A value list satisfies the declaredness property when each of its elements does. -/
private theorem valuesNamesDeclared_of_getElem {declared : List String} (values : List Value)
    (h : ∀ (i : Nat) (hi : i < values.length), valueNamesDeclared declared values[i]) :
    valuesNamesDeclared declared values := by
  induction values with
  | nil => trivial
  | cons value rest ih =>
    constructor
    · exact h 0 (by simp)
    · apply ih
      intro i hi
      have := h (i + 1) (by simp; omega)
      simpa [List.getElem_cons_succ] using this

/-- An object literal satisfies the declaredness property when each of its field values
does. -/
private theorem objectFieldsNamesDeclared_of_getElem {declared : List String}
    (fields : List (String × Value))
    (h : ∀ (i : Nat) (hi : i < fields.length), valueNamesDeclared declared fields[i].2) :
    objectFieldsNamesDeclared declared fields := by
  induction fields with
  | nil => trivial
  | cons field rest ih =>
    constructor
    · exact h 0 (by simp)
    · apply ih
      intro i hi
      have := h (i + 1) (by simp; omega)
      simpa [List.getElem_cons_succ] using this

/-- A selection set satisfies the declaredness property when each of its selections does. -/
private theorem selectionSetNamesDeclared_of_getElem {declared : List String}
    (selections : List Selection)
    (h : ∀ (i : Nat) (hi : i < selections.length), selectionNamesDeclared declared selections[i]) :
    selectionSetNamesDeclared declared selections := by
  induction selections with
  | nil => trivial
  | cons selection rest ih =>
    constructor
    · exact h 0 (by simp)
    · apply ih
      intro i hi
      have := h (i + 1) (by simp; omega)
      simpa [List.getElem_cons_succ] using this


/-- Every variable occurrence collected from a value names a declared variable, provided the
value's node count leaves room for the bounded traversal to reach it. -/
private theorem valueNamesDeclared_of_uses (schema : Schema) (declared : List String) :
    ∀ (fuel : Nat) (path : List LocationStep) (value : Value) (locationType : Option TypeRef)
      (locationHasDefault oneOfField : Bool),
      valueNodeCount value + 1 ≤ fuel →
      (∀ use ∈ collectValueUses schema fuel path value locationType locationHasDefault oneOfField,
        use.name ∈ declared) →
      valueNamesDeclared declared value := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro path value locationType locationHasDefault oneOfField hfuel huses
    cases n with
    | zero => omega
    | succ m =>
      cases value with
      | «variable» name =>
        simp only [collectValueUses] at huses
        have h := huses ⟨name, path, locationType, locationHasDefault, oneOfField, none⟩
          (by simp)
        simpa [valueNamesDeclared] using h
      | list values =>
        simp only [collectValueUses] at huses
        apply valuesNamesDeclared_of_getElem
        intro i hi
        apply ih m (by omega) (path ++ [.listItem i]) values[i] (listElementType locationType)
          false false
        · have hcount := valueNodeCount_le_valueListCount values i hi
          simp only [valueNodeCount] at hfuel
          omega
        · intro use huse
          apply huses
          rw [List.mem_flatten]
          exact ⟨_, List.mem_mapIdx.mpr ⟨i, hi, rfl⟩, huse⟩
      | object fields =>
        simp only [collectValueUses] at huses
        apply objectFieldsNamesDeclared_of_getElem
        intro i hi
        apply ih m (by omega) (path ++ [.objectField i, .value]) fields[i].2 _ _ _
        · have hcount := valueNodeCount_le_objectFieldCount fields i hi
          simp only [valueNodeCount] at hfuel
          omega
        · intro use huse
          apply huses
          rw [List.mem_flatten]
          exact ⟨_, List.mem_mapIdx.mpr ⟨i, hi, rfl⟩, huse⟩
      | int text => trivial
      | float text => trivial
      | string text => trivial
      | boolean flag => trivial
      | null => trivial
      | enum name => trivial


/-- Every variable occurrence collected from an argument list names a declared variable. -/
private theorem argumentsNamesDeclared_of_uses (schema : Schema) (declared : List String)
    (basePath : List LocationStep) (declaredInputs : List InputValueDefinition) :
    ∀ (index : Nat) (arguments : List Argument),
      (∀ use ∈ collectArgumentUses.go schema basePath declaredInputs index arguments,
        use.name ∈ declared) →
      argumentsNamesDeclared declared arguments := by
  intro index arguments
  induction arguments generalizing index with
  | nil => intro _; trivial
  | cons argument rest ih =>
    intro huses
    simp only [collectArgumentUses.go] at huses
    constructor
    · apply valueNamesDeclared_of_uses schema declared (valueNodeCount argument.value + 1)
        (basePath ++ [.argument index, .value]) argument.value _ _ false
      · omega
      · intro use huse
        apply huses
        rw [List.mem_append]
        exact Or.inl huse
    · apply ih (index + 1)
      intro use huse
      apply huses
      rw [List.mem_append]
      exact Or.inr huse

/-- Every variable occurrence collected from a directive list names a declared variable. -/
private theorem directivesNamesDeclared_of_uses (schema : Schema) (declared : List String)
    (basePath : List LocationStep) :
    ∀ (index : Nat) (directives : List Directive),
      (∀ use ∈ collectDirectiveUses.go schema basePath index directives, use.name ∈ declared) →
      directivesNamesDeclared declared directives := by
  intro index directives
  induction directives generalizing index with
  | nil => intro _; trivial
  | cons directive rest ih =>
    intro huses
    simp only [collectDirectiveUses.go] at huses
    constructor
    · apply argumentsNamesDeclared_of_uses schema declared
        (basePath ++ [.directive index]) _ 0 directive.arguments
      intro use huse
      apply huses
      rw [List.mem_append]
      exact Or.inl huse
    · apply ih (index + 1)
      intro use huse
      apply huses
      rw [List.mem_append]
      exact Or.inr huse


/-- Flattening a `mapIdx` of lists commutes with mapping names, and the flattened name list
depends on each element's collected names only. -/
private theorem mapIdx_flatten_name_congr {α : Type} (values : List α)
    (f g : Nat → α → List VariableUse)
    (h : ∀ (i : Nat) (hi : i < values.length),
      (f i values[i]).map (fun use => use.name) =
        (g i values[i]).map (fun use => use.name)) :
    (((values.mapIdx f).flatten).map (fun use => use.name)) =
      (((values.mapIdx g).flatten).map (fun use => use.name)) := by
  revert f g
  induction values with
  | nil => intro f g h; simp
  | cons value rest ih =>
    intro f g h
    rw [List.mapIdx_cons, List.mapIdx_cons]
    simp only [List.flatten_cons, List.map_append]
    congr 1
    · have := h 0 (by simp)
      simpa using this
    · exact ih (f := fun (j : Nat) (x : α) => f (j + 1) x) (g := fun (j : Nat) (x : α) => g (j + 1) x) (by
        intro i hi
        have := h (i + 1) (by simp; omega)
        simpa [List.getElem_cons_succ] using this)

/-- A value's collected variable names do not depend on the location type, the location
default, or the `oneOf` marker: those affect the uses' metadata, not the occurrences. -/
private theorem valueUses_name_indep (schema : Schema) :
    ∀ (fuel : Nat) (path : List LocationStep) (value : Value)
      (locA locB : Option TypeRef) (defaultA defaultB oneOfA oneOfB : Bool),
      (collectValueUses schema fuel path value locA defaultA oneOfA).map
          (fun use => use.name) =
        (collectValueUses schema fuel path value locB defaultB oneOfB).map
          (fun use => use.name) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro path value locA locB defaultA defaultB oneOfA oneOfB
    cases n with
    | zero => simp [collectValueUses]
    | succ m =>
      cases value with
      | «variable» name => simp [collectValueUses]
      | list values =>
        simp only [collectValueUses]
        exact mapIdx_flatten_name_congr values _ _ (by
          intro i hi
          exact ih m (Nat.lt_succ_self m) (path ++ [.listItem i]) values[i]
            (listElementType locA) (listElementType locB) false false false false)
      | object fields =>
        simp only [collectValueUses]
        exact mapIdx_flatten_name_congr fields _ _ (by
          intro i hi
          exact ih m (Nat.lt_succ_self m) (path ++ [.objectField i, .value]) fields[i].2
            _ _ _ _ _ _)
      | int text => simp [collectValueUses]
      | float text => simp [collectValueUses]
      | string text => simp [collectValueUses]
      | boolean flag => simp [collectValueUses]
      | null => simp [collectValueUses]
      | enum name => simp [collectValueUses]

/-- An argument list's collected variable names do not depend on the field's declared
argument definitions. -/
private theorem argumentUses_name_indep (schema : Schema) (path : List LocationStep) :
    ∀ (index : Nat) (arguments : List Argument) (declaredA declaredB : List InputValueDefinition),
      (collectArgumentUses.go schema path declaredA index arguments).map
          (fun use => use.name) =
        (collectArgumentUses.go schema path declaredB index arguments).map
          (fun use => use.name) := by
  intro index arguments
  induction arguments generalizing index with
  | nil =>
    intro declaredA declaredB
    simp [collectArgumentUses.go]
  | cons argument rest ih =>
    intro declaredA declaredB
    simp only [collectArgumentUses.go]
    rw [List.map_append, List.map_append]
    congr 1
    · exact valueUses_name_indep schema (valueNodeCount argument.value + 1)
        (path ++ [.argument index, .value]) argument.value _ _ _ _ _ _
    · exact ih (index + 1) declaredA declaredB

/-- A spread's collected argument names do not depend on the target fragment's parameter
declarations. -/
private theorem spreadArgumentUses_names (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (path : List LocationStep)
    (arguments : List Argument) (name : String) :
    (collectArgumentUses schema path arguments (spreadParameterInputs fragments name)).map
        (fun use => use.name) =
      (collectArgumentUses schema path arguments []).map (fun use => use.name) := by
  simp only [collectArgumentUses]
  exact argumentUses_name_indep schema path 0 arguments
    (spreadParameterInputs fragments name) []

/-- The field definition a field occurrence resolves to under its static parent type, as the
selection collector chooses it. -/
private def fieldDefinitionChoice (schema : Schema) (parentType : Option String)
    (name : String) : Option FieldDefinition :=
  match parentType with
  | some parent => fieldDefinitionFor schema parent name
  | none => none

/-- The static parent type of a field occurrence's nested selection set, as the selection
collector chooses it. -/
private def fieldChildParent (schema : Schema) (parentType : Option String)
    (name : String) : Option String :=
  match fieldDefinitionChoice schema parentType name with
  | some definition =>
    if isCompositeTypeRef schema definition.typeRef then some (namedTypeOf definition.typeRef)
    else none
  | none => none

/-- The collected variable uses of a field's supplied arguments, under the field's resolved
declaration when one exists. -/
private def fieldArgumentUses (schema : Schema) (path : List LocationStep)
    (arguments : List Argument) (definition? : Option FieldDefinition) : List VariableUse :=
  match definition? with
  | some definition => collectArgumentUses schema path arguments definition.arguments
  | none => collectArgumentUses schema path arguments []

/-- The collected argument names are the same whichever declared-argument branch the field
resolution takes. -/
private theorem argumentUses_match_names (schema : Schema) (path : List LocationStep)
    (arguments : List Argument) :
    ∀ (definition? : Option FieldDefinition),
      (fieldArgumentUses schema path arguments definition?).map (fun use => use.name) =
      (collectArgumentUses schema path arguments []).map (fun use => use.name) := by
  intro definition?
  cases definition? with
  | none => rfl
  | some definition =>
    simpa [fieldArgumentUses, collectArgumentUses] using
      argumentUses_name_indep schema path 0 arguments definition.arguments []

/-- Every variable occurrence collected from an argument list names a declared variable,
stated over the collected names. -/
private theorem argumentsNamesDeclared_of_names (schema : Schema) (declared : List String)
    (path : List LocationStep) (arguments : List Argument) :
    (∀ name ∈ (collectArgumentUses schema path arguments []).map (fun use => use.name),
      name ∈ declared) →
    argumentsNamesDeclared declared arguments := by
  intro h
  apply argumentsNamesDeclared_of_uses schema declared path [] 0 arguments
  intro use huse
  exact h use.name (List.mem_map.mpr ⟨(use : VariableUse), by simpa [collectArgumentUses] using huse, rfl⟩)

/-- A selection's count is at most the count of the set that contains it. -/
private theorem selectionSize_le_selectionCount (selections : List Selection) (i : Nat)
    (hi : i < selections.length) : selectionSize selections[i] ≤ selectionCount selections := by
  induction selections generalizing i with
  | nil => simp at hi
  | cons selection rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [selectionCount_cons]
      exact Nat.le_add_right _ _
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [selectionCount_cons]
      exact Nat.le_trans (ih j (by simpa using hi)) (Nat.le_add_left _ _)

/-- The variable uses one selection contributes, with the structural path the enclosing
selection set assigns it. -/
private def collectSelectionUsesOne (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat) (parentType : Option String)
    (path : List LocationStep) (selection : Selection) : List VariableUse :=
  match selection with
  | .field _alias name arguments directives selectionSet =>
    let definition? :=
      match parentType with
      | some parent => fieldDefinitionFor schema parent name
      | none => none
    let argumentUses :=
      match definition? with
      | some definition => collectArgumentUses schema path arguments definition.arguments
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
        collectSelectionUses schema fragments fuel childParent
          (path ++ [.selectionSet]) inner
    argumentUses ++ directiveUses ++ childUses
  | .inlineFragment typeCondition directives inner =>
    let nestedParent :=
      match typeCondition with
      | some name => some name
      | none => parentType
    collectDirectiveUses schema path directives
      ++ collectSelectionUses schema fragments fuel nestedParent
        (path ++ [.selectionSet]) inner
  | .fragmentSpread spread =>
    collectArgumentUses schema path spread.arguments
        (spreadParameterInputs fragments spread.name)
      ++ collectDirectiveUses schema path spread.directives

/-- A selection set's collected uses are the flattening of its selections' per-selection
uses. -/
private theorem collectSelectionUses_eq (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (parentType : Option String) (path : List LocationStep) (selections : List Selection) :
    collectSelectionUses schema fragments (fuel + 1) parentType path selections =
      (selections.mapIdx fun index selection =>
        collectSelectionUsesOne schema fragments fuel parentType (path ++ [.selection index])
          selection).flatten := rfl

/-- Every use collected from a value carries no fragment-parameter binding yet. -/
private theorem collectValueUses_parameter_none (schema : Schema) :
    ∀ (fuel : Nat) (path : List LocationStep) (value : Value)
      (locationType : Option TypeRef) (locationHasDefault oneOfField : Bool),
      ∀ use ∈ collectValueUses schema fuel path value locationType locationHasDefault oneOfField,
        use.parameter = none := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    intro path value locationType locationHasDefault oneOfField use huse
    cases n with
    | zero => simp [collectValueUses] at huse
    | succ m =>
      cases value with
      | «variable» name =>
        simp only [collectValueUses] at huse
        rcases List.mem_singleton.mp huse with rfl
        rfl
      | list values =>
        simp only [collectValueUses] at huse
        rw [List.mem_flatten] at huse
        obtain ⟨inner, hinner, huse'⟩ := huse
        obtain ⟨i, hi, hinnerEq⟩ := List.mem_mapIdx.mp hinner
        rw [← hinnerEq] at huse'
        exact ih m (Nat.lt_succ_self m) (path ++ [.listItem i]) values[i]
          (listElementType locationType) false false use huse'
      | object fields =>
        simp only [collectValueUses] at huse
        rw [List.mem_flatten] at huse
        obtain ⟨inner, hinner, huse'⟩ := huse
        obtain ⟨i, hi, hinnerEq⟩ := List.mem_mapIdx.mp hinner
        rw [← hinnerEq] at huse'
        exact ih m (Nat.lt_succ_self m) (path ++ [.objectField i, .value]) fields[i].2
          _ _ _ use huse'
      | int text => simp [collectValueUses] at huse
      | float text => simp [collectValueUses] at huse
      | string text => simp [collectValueUses] at huse
      | boolean flag => simp [collectValueUses] at huse
      | null => simp [collectValueUses] at huse
      | enum name => simp [collectValueUses] at huse

/-- Every use collected from an argument list carries no fragment-parameter binding yet. -/
private theorem collectArgumentUses_go_parameter_none (schema : Schema)
    (basePath : List LocationStep) (declared : List InputValueDefinition) :
    ∀ (arguments : List Argument) (index : Nat),
      ∀ use ∈ collectArgumentUses.go schema basePath declared index arguments,
        use.parameter = none := by
  intro arguments
  induction arguments with
  | nil => intro index use huse; simp [collectArgumentUses.go] at huse
  | cons argument rest ih =>
    intro index use huse
    simp only [collectArgumentUses.go] at huse
    rw [List.mem_append] at huse
    rcases huse with h | h
    · exact collectValueUses_parameter_none schema (valueNodeCount argument.value + 1)
        (basePath ++ [.argument index, .value]) argument.value _ _ false use h
    · exact ih (index + 1) use h

/-- Every use collected from an argument list carries no fragment-parameter binding yet. -/
private theorem collectArgumentUses_parameter_none (schema : Schema)
    (basePath : List LocationStep) (arguments : List Argument)
    (declared : List InputValueDefinition) :
    ∀ use ∈ collectArgumentUses schema basePath arguments declared, use.parameter = none := by
  intro use huse
  exact collectArgumentUses_go_parameter_none schema basePath declared arguments 0 use
    (by simpa [collectArgumentUses] using huse)

/-- Every use collected from a directive list carries no fragment-parameter binding yet. -/
private theorem collectDirectiveUses_go_parameter_none (schema : Schema)
    (basePath : List LocationStep) :
    ∀ (directives : List Directive) (index : Nat),
      ∀ use ∈ collectDirectiveUses.go schema basePath index directives, use.parameter = none := by
  intro directives
  induction directives with
  | nil => intro index use huse; simp [collectDirectiveUses.go] at huse
  | cons directive rest ih =>
    intro index use huse
    simp only [collectDirectiveUses.go] at huse
    rw [List.mem_append] at huse
    rcases huse with h | h
    · exact collectArgumentUses_parameter_none schema _ directive.arguments _ use h
    · exact ih (index + 1) use h

/-- Every use collected from a field's supplied arguments carries no fragment-parameter
binding yet, whichever declared-argument branch the field resolution takes. -/
private theorem fieldArgumentUses_parameter_none (schema : Schema)
    (path : List LocationStep) (arguments : List Argument)
    (definition? : Option FieldDefinition) :
    ∀ use ∈ fieldArgumentUses schema path arguments definition?, use.parameter = none := by
  intro use huse
  cases definition? with
  | none =>
    exact collectArgumentUses_parameter_none schema path arguments [] use huse
  | some definition =>
    exact collectArgumentUses_parameter_none schema path arguments definition.arguments use huse

set_option maxHeartbeats 2000000 in
/-- A raw selection-use collection tags every use with `parameter := none`; parameter scoping
is applied only after the selection tree is collected. -/
private theorem collectSelectionUses_pair_parameter_none (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) :
    ∀ (fuel : Nat),
      (∀ (parentType : Option String) (path : List LocationStep) (selections : List Selection),
        ∀ use ∈ collectSelectionUses schema fragments fuel parentType path selections,
          use.parameter = none) ∧
      (∀ (parentType : Option String) (path : List LocationStep) (selection : Selection),
        ∀ use ∈ collectSelectionUsesOne schema fragments fuel parentType path selection,
          use.parameter = none) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro parentType path selections use huse
        simp [collectSelectionUses] at huse
      · intro parentType path selection use huse
        cases selection with
        | field alias name arguments directives selectionSet =>
          cases selectionSet with
          | none =>
            simp only [collectSelectionUsesOne] at huse
            rw [List.mem_append, List.mem_append] at huse
            rcases huse with (h | h) | h
            · exact fieldArgumentUses_parameter_none schema path arguments
                (fieldDefinitionChoice schema parentType name) use h
            · exact collectDirectiveUses_go_parameter_none schema path directives 0 use h
            · simp at h
          | some inner =>
            simp only [collectSelectionUsesOne] at huse
            rw [List.mem_append, List.mem_append] at huse
            rcases huse with (h | h) | h
            · exact fieldArgumentUses_parameter_none schema path arguments
                (fieldDefinitionChoice schema parentType name) use h
            · exact collectDirectiveUses_go_parameter_none schema path directives 0 use h
            · simp [collectSelectionUses] at h
        | inlineFragment typeCondition directives inner =>
          cases typeCondition with
          | none =>
            simp only [collectSelectionUsesOne] at huse
            rw [List.mem_append] at huse
            rcases huse with h | h
            · exact collectDirectiveUses_go_parameter_none schema path directives 0 use h
            · simp [collectSelectionUses] at h
          | some condition =>
            simp only [collectSelectionUsesOne] at huse
            rw [List.mem_append] at huse
            rcases huse with h | h
            · exact collectDirectiveUses_go_parameter_none schema path directives 0 use h
            · simp [collectSelectionUses] at h
        | fragmentSpread spread =>
          simp only [collectSelectionUsesOne] at huse
          rw [List.mem_append] at huse
          rcases huse with h | h
          · exact collectArgumentUses_parameter_none schema path spread.arguments
              (spreadParameterInputs fragments spread.name) use h
          · exact collectDirectiveUses_go_parameter_none schema path spread.directives 0 use h
    | succ m =>
      obtain ⟨ihSet, ihOne⟩ := ih m (Nat.lt_succ_self m)
      have hSetSucc : ∀ (parentType : Option String) (path : List LocationStep)
          (selections : List Selection) (use : VariableUse),
          use ∈ collectSelectionUses schema fragments (m + 1) parentType path selections →
            use.parameter = none := by
        intro parentType path selections use huse
        rw [collectSelectionUses_eq schema fragments m] at huse
        rw [List.mem_flatten] at huse
        obtain ⟨inner, hinner, huse'⟩ := huse
        obtain ⟨i, hi, hinnerEq⟩ := List.mem_mapIdx.mp hinner
        rw [← hinnerEq] at huse'
        exact ihOne parentType (path ++ [.selection i]) selections[i] use huse'
      refine ⟨hSetSucc, ?_⟩
      intro parentType path selection use huse
      cases selection with
      | field alias name arguments directives selectionSet =>
        cases selectionSet with
        | none =>
          simp only [collectSelectionUsesOne] at huse
          rw [List.mem_append, List.mem_append] at huse
          rcases huse with (h | h) | h
          · exact fieldArgumentUses_parameter_none schema path arguments
              (fieldDefinitionChoice schema parentType name) use h
          · exact collectDirectiveUses_go_parameter_none schema path directives 0 use h
          · simp at h
        | some inner =>
          simp only [collectSelectionUsesOne] at huse
          rw [List.mem_append, List.mem_append] at huse
          rcases huse with (h | h) | h
          · exact fieldArgumentUses_parameter_none schema path arguments
              (fieldDefinitionChoice schema parentType name) use h
          · exact collectDirectiveUses_go_parameter_none schema path directives 0 use h
          · exact hSetSucc _ (path ++ [.selectionSet]) inner use h
      | inlineFragment typeCondition directives inner =>
        cases typeCondition with
        | none =>
          simp only [collectSelectionUsesOne] at huse
          rw [List.mem_append] at huse
          rcases huse with h | h
          · exact collectDirectiveUses_go_parameter_none schema path directives 0 use h
          · exact hSetSucc _ (path ++ [.selectionSet]) inner use h
        | some condition =>
          simp only [collectSelectionUsesOne] at huse
          rw [List.mem_append] at huse
          rcases huse with h | h
          · exact collectDirectiveUses_go_parameter_none schema path directives 0 use h
          · exact hSetSucc _ (path ++ [.selectionSet]) inner use h
      | fragmentSpread spread =>
        simp only [collectSelectionUsesOne] at huse
        rw [List.mem_append] at huse
        rcases huse with h | h
        · exact collectArgumentUses_parameter_none schema path spread.arguments
            (spreadParameterInputs fragments spread.name) use h
        · exact collectDirectiveUses_go_parameter_none schema path spread.directives 0 use h

/-- Every use collected from a selection set carries no fragment-parameter binding yet. -/
private theorem collectSelectionUses_parameter_none (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (parentType : Option String) (path : List LocationStep) (selections : List Selection) :
    ∀ use ∈ collectSelectionUses schema fragments fuel parentType path selections,
      use.parameter = none :=
  (collectSelectionUses_pair_parameter_none schema fragments fuel).1 parentType path selections

/-- Every use collected from one selection carries no fragment-parameter binding yet. -/
private theorem collectSelectionUsesOne_parameter_none (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (fuel : Nat)
    (parentType : Option String) (path : List LocationStep) (selection : Selection) :
    ∀ use ∈ collectSelectionUsesOne schema fragments fuel parentType path selection,
      use.parameter = none :=
  (collectSelectionUses_pair_parameter_none schema fragments fuel).2 parentType path selection

/-- Applying a fragment's parameter scope tags an existing parameter binding or leaves a use
unbound; every use that receives a parameter binding names a parameter of that fragment. -/
private theorem scopeParameterUses_mem (parameters : List VariableDefinition)
    (uses : List VariableUse) :
    ∀ use ∈ scopeParameterUses parameters uses,
      use.parameter = none ∨
        ∃ parameter : VariableDefinition,
          use.parameter = some parameter ∧ parameter ∈ parameters ∧
            parameter.name = use.name := by
  intro use huse
  simp only [scopeParameterUses, List.mem_map] at huse
  obtain ⟨original, _horig, rfl⟩ := huse
  cases hfind : findDeclaration parameters original.name with
  | none =>
    left
    simp
  | some parameter =>
    right
    refine ⟨parameter, rfl, List.mem_of_find?_eq_some hfind, ?_⟩
    have hfind' := hfind
    simp only [findDeclaration] at hfind'
    simpa using List.find?_some hfind'

/-- Parameter-scope annotation preserves each use's name. -/
private theorem scopeParameterUses_names (parameters : List VariableDefinition)
    (uses : List VariableUse) (declared : List String) :
    (∀ use ∈ scopeParameterUses parameters uses, use.name ∈ declared) →
    ∀ use ∈ uses, use.name ∈ declared := by
  intro h use huse
  have hmem : ({ use with parameter := findDeclaration parameters use.name } : VariableUse) ∈
      scopeParameterUses parameters uses := by
    simp only [scopeParameterUses, List.mem_map]
    exact ⟨use, huse, rfl⟩
  have hdecl := h _ hmem
  simpa using hdecl

/-- A selection set resolves to declared variables when every use the bounded traversal
collects does; the per-selection statement carries the selection's own size, so a nested
selection set inherits the room its enclosing selection leaves. -/
private theorem selectionSetNamesDeclared_aux (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (declared : List String) :
    ∀ (fuel : Nat),
      (∀ (parentType : Option String) (path : List LocationStep) (selections : List Selection),
        selectionCount selections + 1 ≤ fuel →
        (∀ use ∈ collectSelectionUses schema fragments fuel parentType path selections,
          use.name ∈ declared) →
        selectionSetNamesDeclared declared selections) ∧
      (∀ (parentType : Option String) (path : List LocationStep) (selection : Selection),
        selectionSize selection ≤ fuel →
        (∀ use ∈ collectSelectionUsesOne schema fragments fuel parentType path selection,
          use.name ∈ declared) →
        selectionNamesDeclared declared selection) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro parentType path selections hfuel _
        omega
      · intro parentType path selection hsize _
        have := one_le_selectionSize selection
        omega
    | succ m =>
      obtain ⟨ihSet, ihOne⟩ := ih m (Nat.lt_succ_self m)
      have hSet : ∀ (parentType : Option String) (path : List LocationStep)
          (selections : List Selection),
          selectionCount selections + 1 ≤ m + 1 →
          (∀ use ∈ collectSelectionUses schema fragments (m + 1) parentType path selections,
            use.name ∈ declared) →
          selectionSetNamesDeclared declared selections := by
        intro parentType path selections hfuel huses
        rw [collectSelectionUses_eq] at huses
        apply selectionSetNamesDeclared_of_getElem
        intro i hi
        apply ihOne parentType (path ++ [.selection i]) selections[i] (by
          have hcount := selectionSize_le_selectionCount selections i hi
          omega)
        intro use huse
        apply huses
        rw [List.mem_flatten]
        exact ⟨_, List.mem_mapIdx.mpr ⟨i, hi, rfl⟩, huse⟩
      refine ⟨hSet, ?_⟩
      intro parentType path selection hsize huses
      match selection with
      | Selection.field alias name arguments directives inner =>
        simp only [selectionNamesDeclared.eq_def]
        simp only [collectSelectionUsesOne] at huses
        constructor
        · apply argumentsNamesDeclared_of_names schema declared path arguments
          intro name' hname'
          have hbody : name' ∈ (fieldArgumentUses schema path arguments
              (fieldDefinitionChoice schema parentType name)).map (fun use => use.name) := by
            rw [argumentUses_match_names schema path arguments
              (fieldDefinitionChoice schema parentType name)]
            exact hname'
          obtain ⟨use, huse, hnameEq⟩ := List.mem_map.mp hbody
          have hdeclared : use.name ∈ declared := huses use (by
            rw [List.mem_append, List.mem_append]
            exact Or.inl (Or.inl huse))
          rw [← hnameEq]
          exact hdeclared
        · constructor
          · apply directivesNamesDeclared_of_uses schema declared path 0 directives
            intro use huse
            apply huses
            rw [List.mem_append, List.mem_append]
            exact Or.inl (Or.inr huse)
          · cases inner with
            | none => trivial
            | some innerSet =>
              dsimp only at huses
              refine hSet (fieldChildParent schema parentType name)
                (path ++ [.selectionSet]) innerSet ?_ ?_
              · have hcount := hsize
                rw [selectionSize_field] at hcount
                dsimp only at hcount
                omega
              · intro use huse
                apply huses
                rw [List.mem_append, List.mem_append]
                exact Or.inr huse

      | Selection.inlineFragment typeCondition directives innerSet =>
        simp only [selectionNamesDeclared.eq_def]
        simp only [collectSelectionUsesOne] at huses
        cases typeCondition with
        | none =>
          constructor
          · apply directivesNamesDeclared_of_uses schema declared path 0 directives
            intro use huse
            apply huses
            rw [List.mem_append]
            exact Or.inl huse
          · dsimp only at huses
            apply hSet parentType (path ++ [.selectionSet]) innerSet ?_ ?_
            · have hcount := hsize
              rw [selectionSize_inlineFragment] at hcount
              omega
            · intro use huse
              apply huses
              rw [List.mem_append]
              exact Or.inr huse
        | some condition =>
          constructor
          · apply directivesNamesDeclared_of_uses schema declared path 0 directives
            intro use huse
            apply huses
            rw [List.mem_append]
            exact Or.inl huse
          · dsimp only at huses
            apply hSet (some condition) (path ++ [.selectionSet]) innerSet ?_ ?_
            · have hcount := hsize
              rw [selectionSize_inlineFragment] at hcount
              omega
            · intro use huse
              apply huses
              rw [List.mem_append]
              exact Or.inr huse
      | Selection.fragmentSpread spread =>
        simp only [selectionNamesDeclared.eq_def]
        simp only [collectSelectionUsesOne] at huses
        constructor
        · apply argumentsNamesDeclared_of_names schema declared path spread.arguments
          intro name' hname'
          have hbody : name' ∈ (collectArgumentUses schema path spread.arguments
              (spreadParameterInputs fragments spread.name)).map (fun use => use.name) := by
            rw [spreadArgumentUses_names schema fragments path spread.arguments spread.name]
            exact hname'
          obtain ⟨use, huse, hnameEq⟩ := List.mem_map.mp hbody
          have hdeclared : use.name ∈ declared := huses use (by
            rw [List.mem_append]
            exact Or.inl huse)
          rw [← hnameEq]
          exact hdeclared
        · apply directivesNamesDeclared_of_uses schema declared path 0 spread.directives
          intro use huse
          apply huses
          rw [List.mem_append]
          exact Or.inr huse

/-- The `pure` of `Except` is its success constructor. -/
private theorem except_pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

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

set_option maxHeartbeats 2000000 in
/-- The collected uses of one operation are declared exactly when its directives, its
selection tree, and the directives and scoped selection trees of its reachable fragments
are. -/
private theorem operationNamesDeclared_of_uses (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) (spreadFuel : Nat) (index : Nat)
    (operation : OperationDefinition) (declared : List String)
    (huses : ∀ use ∈ operationUses schema fragments spreadFuel [.definition index] operation,
      use.parameter.isSome = true ∨ use.name ∈ declared) :
    directivesNamesDeclared declared operation.directives ∧
      selectionSetNamesDeclared declared operation.selectionSet ∧
      (∀ entry, entry ∈ reachableFragments fragments spreadFuel
          (collectSpreadNames (selectionCount operation.selectionSet + 1)
            operation.selectionSet) [] [] →
        directivesNamesDeclared declared entry.2.directives ∧
          fragmentBodyNamesDeclared declared entry.2.parameters entry.2.selectionSet) := by
  unfold operationUses at huses
  constructor
  · apply directivesNamesDeclared_of_uses schema declared [.definition index] 0
    intro use huse
    have hmem := huses use (by
      rw [List.mem_append]
      exact Or.inl (List.mem_append_left _ huse))
    have hnone := collectDirectiveUses_go_parameter_none schema [.definition index]
      operation.directives 0 use huse
    rw [hnone] at hmem
    simpa using hmem
  constructor
  · refine (selectionSetNamesDeclared_aux schema fragments declared
      (selectionCount operation.selectionSet + 1)).1
      (rootParentType schema operation.operationType) ([.definition index] ++ [.selectionSet])
      operation.selectionSet (Nat.le_refl _) ?_
    intro use huse
    have hmem := huses use (by
      rw [List.mem_append]
      exact Or.inl (List.mem_append_right _ huse))
    have hnone := collectSelectionUses_parameter_none schema fragments
      (selectionCount operation.selectionSet + 1)
      (rootParentType schema operation.operationType)
      ([.definition index] ++ [.selectionSet]) operation.selectionSet use huse
    rw [hnone] at hmem
    simpa using hmem
  · intro entry hentry
    have hentryUses := huses
    constructor
    · apply directivesNamesDeclared_of_uses schema declared [.definition entry.1] 0
      intro use huse
      have hmem := hentryUses use (by
        rw [List.mem_append]
        right
        rw [List.mem_flatMap]
        exact ⟨entry, hentry, List.mem_append_left _ huse⟩)
      have hnone := collectDirectiveUses_go_parameter_none schema [.definition entry.1]
        entry.2.directives 0 use huse
      rw [hnone] at hmem
      simpa using hmem
    · simp only [fragmentBodyNamesDeclared]
      refine (selectionSetNamesDeclared_aux schema fragments
        (declared ++ parameterNames entry.2.parameters)
        (selectionCount entry.2.selectionSet + 1)).1
        (some entry.2.typeCondition) ([.definition entry.1] ++ [.selectionSet])
        entry.2.selectionSet (Nat.le_refl _) ?_
      intro use huse
      let annotated : VariableUse :=
        { use with parameter := findDeclaration entry.2.parameters use.name }
      have hnameEq : annotated.name = use.name := rfl
      have hannotScope : annotated ∈ scopeParameterUses entry.2.parameters
          (collectSelectionUses schema fragments (selectionCount entry.2.selectionSet + 1)
            (some entry.2.typeCondition) ([.definition entry.1] ++ [.selectionSet])
            entry.2.selectionSet) := by
        simp only [scopeParameterUses, List.mem_map]
        exact ⟨use, huse, rfl⟩
      have hannotHuses : annotated.parameter.isSome = true ∨ annotated.name ∈ declared := by
        apply hentryUses
        rw [List.mem_append]
        right
        rw [List.mem_flatMap]
        exact ⟨entry, hentry, List.mem_append_right _ hannotScope⟩
      have hscope := scopeParameterUses_mem entry.2.parameters
        (collectSelectionUses schema fragments (selectionCount entry.2.selectionSet + 1)
          (some entry.2.typeCondition) ([.definition entry.1] ++ [.selectionSet])
          entry.2.selectionSet) annotated hannotScope
      rcases hscope with hnone | ⟨parameter, _hpSome, hpMem, hpName⟩
      · have hdecl : annotated.name ∈ declared := by
          rw [hnone] at hannotHuses
          simpa using hannotHuses
        rw [← hnameEq]
        exact List.mem_append_left _ hdecl
      · have hpNameMem : parameter.name ∈ parameterNames entry.2.parameters :=
          List.mem_map.mpr ⟨parameter, hpMem, rfl⟩
        rw [← hnameEq, ← hpName]
        exact List.mem_append_right _ hpNameMem

/-- A usage error occurs exactly when a collected use is unbound and names no declaration of
its operation; a successful run therefore binds every use to a parameter or a declaration. -/
private theorem usageErrors_sound (context : Context) (definitions : List VariableDefinition) :
    ∀ (uses : List VariableUse),
      usageErrors context definitions uses = .ok [] →
      ∀ use ∈ uses,
        use.parameter.isSome = true ∨ (findDeclaration definitions use.name).isSome = true := by
  intro uses
  induction uses with
  | nil => intro _ use hmem; cases hmem
  | cons use rest ih =>
    intro h
    simp only [usageErrors, usageErrors.go] at h
    split at h
    · rename_i hrule
      simp only [except_bind_eq_ok, Except.ok.injEq] at h
      obtain ⟨here, hhere, tail, htail, hnil⟩ := h
      simp only [except_pure_ok, Except.ok.injEq] at hhere
      rw [← hhere] at hnil
      simp only [List.nil_append] at hnil
      rw [hnil] at htail
      intro use' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases hparam : use'.parameter with
        | some parameter => simp
        | none =>
          unfold usageRule? at hrule
          rw [hparam] at hrule
          cases hfind : findDeclaration definitions use'.name with
          | none => rw [hfind] at hrule; simp at hrule
          | some definition => simp
      · exact ih htail use' hmem
    · rename_i rule hrule
      simp only [except_bind_eq_ok, Except.ok.injEq] at h
      obtain ⟨position, _hposition, here, hhere, _tail, _htail, hnil⟩ := h
      simp only [except_pure_ok, Except.ok.injEq] at hhere
      rw [← hhere] at hnil
      simp at hnil

/-- A successful operation validation leaves no usage error. -/
private theorem validateOperation_usages_nil (context : Context) (index : Nat)
    (operation : OperationDefinition) :
    validateOperation context index operation = .ok [] →
      usageErrors context operation.variableDefinitions
        (operationUses context.schema context.fragments context.spreadFuel
          [.definition index] operation) = .ok [] := by
  intro h
  simp only [validateOperation, except_bind_eq_ok, Except.ok.injEq] at h
  obtain ⟨declarations, _hdeclarations, usages, husages, unused, _hunused, hnil⟩ := h
  simp only [List.append_eq_nil_iff] at hnil
  obtain ⟨⟨_hdeclarationsNil, husagesNil⟩, _hunusedNil⟩ := hnil
  rw [husagesNil] at husages
  exact husages

/-- A successful document validation leaves no usage error on any operation it holds. -/
private theorem validateDefinitions_usages_nil (context : Context) :
    ∀ (start : Nat) (definitions : List Definition),
      validateDefinitions.go context start definitions = .ok [] →
      ∀ (i : Nat) (operation : OperationDefinition),
        definitions[i]? = some (Definition.operation operation) →
        usageErrors context operation.variableDefinitions
          (operationUses context.schema context.fragments context.spreadFuel
            [.definition (start + i)] operation) = .ok [] := by
  intro start definitions
  induction definitions generalizing start with
  | nil => intro _ i operation hmem; cases hmem
  | cons definition rest ih =>
    intro h i operation hmem
    simp only [validateDefinitions.go] at h
    split at h
    · -- operation definition
      simp only [except_bind_eq_ok, Except.ok.injEq] at h
      obtain ⟨here, hhere, there, hthere, hnil⟩ := h
      simp only [List.append_eq_nil_iff] at hnil
      obtain ⟨hhereNil, hthereNil⟩ := hnil
      rw [hhereNil] at hhere
      rw [hthereNil] at hthere
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hmem
        cases hmem
        simpa using validateOperation_usages_nil context start operation hhere
      | succ j =>
        simp only [List.getElem?_cons_succ] at hmem
        have := ih (start + 1) hthere j operation hmem
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · -- fragment definition
      simp only [except_bind_eq_ok, Except.ok.injEq] at h
      obtain ⟨here, _hhere, there, hthere, hnil⟩ := h
      simp only [List.append_eq_nil_iff] at hnil
      obtain ⟨_, hthereNil⟩ := hnil
      rw [hthereNil] at hthere
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero] at hmem
        cases hmem
      | succ j =>
        simp only [List.getElem?_cons_succ] at hmem
        have := ih (start + 1) hthere j operation hmem
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- A deduplicated error array is empty exactly when the original list was. -/
private theorem dedupeErrors_cons_ne_nil (error : VariableError) (rest : List VariableError) :
    dedupeErrors (error :: rest) ≠ [] := by
  unfold dedupeErrors
  simp only [dedupeErrors.go]
  simp

private theorem eq_nil_of_dedupeErrors_toArray_eq_empty (errors : List VariableError)
    (h : (dedupeErrors errors).toArray = #[]) : errors = [] := by
  cases errors with
  | nil => rfl
  | cons error rest =>
    have hne := dedupeErrors_cons_ne_nil error rest
    have hnil : dedupeErrors (error :: rest) = [] := by
      have := congrArg Array.toList h
      simpa using this
    exact absurd hnil hne

/-- An operation that occurs in a definition list has an index at which it appears. -/
private theorem exists_operation_index {definitions : List Definition}
    {operation : OperationDefinition} (hmem : Definition.operation operation ∈ definitions) :
    ∃ (index : Nat), definitions[index]? = some (Definition.operation operation) := by
  induction definitions with
  | nil => cases hmem
  | cons definition rest ih =>
    rcases List.mem_cons.mp hmem with hd | hmem
    · subst hd
      exact ⟨0, by simp⟩
    · rcases ih hmem with ⟨j, hj⟩
      exact ⟨j + 1, by simpa using hj⟩

/-- Variable validation is sound: when `validateVariables` reports no error, every variable
occurrence an operation can reach names one of that operation's declarations. -/
theorem validateVariablesSound (schema : Schema) (located : LocatedDocument)
    (h : validateVariables schema located = .ok #[]) :
    operationVariableReferencesDeclared located.document := by
  intro operation hmem
  simp only [validateVariables, except_bind_eq_ok, Except.ok.injEq] at h
  obtain ⟨errors, herrors, hdedupe⟩ := h
  have herrorsNil : errors = [] := eq_nil_of_dedupeErrors_toArray_eq_empty errors hdedupe
  rw [herrorsNil] at herrors
  -- locate the operation's index in the definition list
  obtain ⟨index, hindex⟩ := exists_operation_index hmem
  let context : Context :=
    { schema := schema
      located := located
      fragments := fragmentDefinitions located.document
      spreadFuel := documentSelectionCount located.document + 1 }
  have husages := validateDefinitions_usages_nil context
    0 located.document.definitions herrors index operation hindex
  have hdeclared : ∀ use ∈ operationUses context.schema context.fragments context.spreadFuel
      [.definition (0 + index)] operation,
      use.parameter.isSome = true ∨
        use.name ∈ operation.variableDefinitions.map (fun definition => definition.name) := by
    intro use huse
    have hsome := usageErrors_sound context
      operation.variableDefinitions _ husages use huse
    rcases hsome with hparam | hfindSome
    · left; exact hparam
    · right
      have hfindSome' := hfindSome
      cases hfind : findDeclaration operation.variableDefinitions use.name with
      | none =>
        rw [hfind] at hfindSome'
        simp at hfindSome'
      | some definition =>
        apply List.mem_map.mpr
        refine ⟨definition, ?_, ?_⟩
        · exact List.mem_of_find?_eq_some hfind
        · have hfind' := hfind
          simp only [findDeclaration] at hfind'
          simpa using List.find?_some hfind'
  have hdeclared' : ∀ use ∈ operationUses context.schema context.fragments context.spreadFuel
      [.definition index] operation,
      use.parameter.isSome = true ∨
        use.name ∈ operation.variableDefinitions.map (fun definition => definition.name) := by
    simpa using hdeclared
  exact operationNamesDeclared_of_uses context.schema context.fragments context.spreadFuel
    index operation (operation.variableDefinitions.map fun definition => definition.name)
    hdeclared'

/-! ## Acceptance of documents without variables -/

private theorem valuesNamesDeclared_of_mem {values : List Value}
    (h : valuesNamesDeclared [] values) : ∀ value ∈ values, valueNamesDeclared [] value := by
  induction values with
  | nil => intro value hmem; cases hmem
  | cons value rest ih =>
    intro value' hmem
    unfold valuesNamesDeclared at h
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact h.1
    · exact ih h.2 value' hmem

private theorem objectFieldsNamesDeclared_of_mem {fields : List (String × Value)}
    (h : objectFieldsNamesDeclared [] fields) :
    ∀ field ∈ fields, valueNamesDeclared [] field.2 := by
  induction fields with
  | nil => intro field hmem; cases hmem
  | cons field rest ih =>
    intro field' hmem
    unfold objectFieldsNamesDeclared at h
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact h.1
    · exact ih h.2 field' hmem

private theorem selectionSetNamesDeclared_of_mem {selections : List Selection}
    (h : selectionSetNamesDeclared [] selections) :
    ∀ selection ∈ selections, selectionNamesDeclared [] selection := by
  induction selections with
  | nil => intro selection hmem; cases hmem
  | cons selection rest ih =>
    intro selection' hmem
    unfold selectionSetNamesDeclared at h
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact h.1
    · exact ih h.2 selection' hmem

/-- Flattening a mapped list is empty when every element's contribution is empty. -/
private theorem mapIdx_flatten_eq_nil {α : Type} (p : α → Prop) :
    ∀ (items : List α) (g : Nat → α → List VariableUse),
      (∀ item ∈ items, p item) →
      (∀ (index : Nat) (item : α), p item → g index item = []) →
      (items.mapIdx g).flatten = [] := by
  intro items
  induction items with
  | nil => intro g _ _; rfl
  | cons item rest ih =>
    intro g hp hg
    simp only [List.mapIdx_cons, List.flatten_cons, hg 0 item (hp item (by simp)),
      List.nil_append]
    exact ih (fun i => g (i + 1)) (fun x hx => hp x (by simp [hx]))
      (fun i x hx => hg (i + 1) x hx)

private theorem collectValueUses_eq_nil (schema : Schema) :
    ∀ (fuel : Nat) (path : List LocationStep) (value : Value) (locationType : Option TypeRef)
      (locationHasDefault oneOfField : Bool),
      valueNamesDeclared [] value →
      collectValueUses schema fuel path value locationType locationHasDefault oneOfField = [] := by
  intro fuel
  induction fuel with
  | zero => intro path value locationType hdef oneOf _; rfl
  | succ fuel ih =>
    intro path value locationType hdef oneOf hvalue
    cases value with
    | «variable» name =>
      unfold valueNamesDeclared at hvalue
      exact absurd hvalue (by simp)
    | int text => simp [collectValueUses]
    | float text => simp [collectValueUses]
    | string text => simp [collectValueUses]
    | boolean value => simp [collectValueUses]
    | null => simp [collectValueUses]
    | enum name => simp [collectValueUses]
    | list values =>
      unfold valueNamesDeclared at hvalue
      simp only [collectValueUses]
      exact mapIdx_flatten_eq_nil (p := valueNamesDeclared []) values _
        (valuesNamesDeclared_of_mem hvalue)
        (fun index element he =>
          ih (path ++ [.listItem index]) element (listElementType locationType) false false he)
    | object fields =>
      unfold valueNamesDeclared at hvalue
      simp only [collectValueUses]
      exact mapIdx_flatten_eq_nil (p := fun field : String × Value => valueNamesDeclared [] field.2)
        fields _
        (objectFieldsNamesDeclared_of_mem hvalue)
        (fun index field hfield =>
          ih (path ++ [.objectField index, .value]) field.2 _ _ _ hfield)

private theorem collectArgumentUses_go_eq_nil (schema : Schema) (basePath : List LocationStep)
    (declared : List InputValueDefinition) :
    ∀ (arguments : List Argument) (index : Nat),
      argumentsNamesDeclared [] arguments →
      collectArgumentUses.go schema basePath declared index arguments = [] := by
  intro arguments
  induction arguments with
  | nil => intro index _; rfl
  | cons argument rest ih =>
    intro index h
    unfold argumentsNamesDeclared at h
    obtain ⟨hvalue, hrest⟩ := h
    simp only [collectArgumentUses.go]
    rw [collectValueUses_eq_nil schema _ _ _ _ _ _ hvalue, ih (index + 1) hrest]
    simp

private theorem collectArgumentUses_eq_nil (schema : Schema) (basePath : List LocationStep)
    (arguments : List Argument) (declared : List InputValueDefinition)
    (h : argumentsNamesDeclared [] arguments) :
    collectArgumentUses schema basePath arguments declared = [] := by
  simp only [collectArgumentUses]
  exact collectArgumentUses_go_eq_nil schema basePath declared arguments 0 h

private theorem collectDirectiveUses_go_eq_nil (schema : Schema) (basePath : List LocationStep) :
    ∀ (directives : List Directive) (index : Nat),
      directivesNamesDeclared [] directives →
      collectDirectiveUses.go schema basePath index directives = [] := by
  intro directives
  induction directives with
  | nil => intro index _; rfl
  | cons directive rest ih =>
    intro index h
    unfold directivesNamesDeclared at h
    obtain ⟨hargs, hrest⟩ := h
    simp only [collectDirectiveUses.go]
    rw [collectArgumentUses_eq_nil schema _ _ _ hargs, ih (index + 1) hrest]
    simp

private theorem collectDirectiveUses_eq_nil (schema : Schema) (basePath : List LocationStep)
    (directives : List Directive) (h : directivesNamesDeclared [] directives) :
    collectDirectiveUses schema basePath directives = [] := by
  simp only [collectDirectiveUses]
  exact collectDirectiveUses_go_eq_nil schema basePath directives 0 h

private theorem argumentUsesOption_eq_nil (schema : Schema) (path : List LocationStep)
    (arguments : List Argument) (definition? : Option FieldDefinition)
    (h : argumentsNamesDeclared [] arguments) :
    (match definition? with
     | some definition => collectArgumentUses schema path arguments definition.arguments
     | none => collectArgumentUses schema path arguments []) = [] := by
  cases definition? with
  | none => exact collectArgumentUses_eq_nil schema path arguments [] h
  | some definition =>
    exact collectArgumentUses_eq_nil schema path arguments definition.arguments h

private theorem collectSelectionUses_eq_nil (schema : Schema)
    (fragments : List (Nat × FragmentDefinition)) :
    ∀ (fuel : Nat) (parentType : Option String) (selectionSetPath : List LocationStep)
      (selections : List Selection),
      selectionSetNamesDeclared [] selections →
      collectSelectionUses schema fragments fuel parentType selectionSetPath selections = [] := by
  intro fuel
  induction fuel with
  | zero => intro parentType path selections _; rfl
  | succ fuel ih =>
    intro parentType path selections hselections
    simp only [collectSelectionUses]
    refine mapIdx_flatten_eq_nil (p := selectionNamesDeclared []) selections _ ?_ ?_
    · exact selectionSetNamesDeclared_of_mem hselections
    · intro index selection hselection
      cases selection with
      | field alias name arguments directives selectionSet =>
        dsimp only
        unfold selectionNamesDeclared at hselection
        obtain ⟨hargs, hdir, hchild⟩ := hselection
        cases selectionSet with
        | none =>
          simp only [argumentUsesOption_eq_nil schema _ arguments _ hargs,
            collectDirectiveUses_eq_nil schema _ directives hdir]
          simp
        | some inner =>
          simp only [argumentUsesOption_eq_nil schema _ arguments _ hargs,
            collectDirectiveUses_eq_nil schema _ directives hdir]
          rw [ih _ _ inner hchild]
          simp
      | inlineFragment typeCondition directives inner =>
        dsimp only
        unfold selectionNamesDeclared at hselection
        obtain ⟨hdir, hchild⟩ := hselection
        rw [collectDirectiveUses_eq_nil schema _ directives hdir,
          ih _ _ inner hchild]
        simp
      | fragmentSpread spread =>
        dsimp only
        unfold selectionNamesDeclared at hselection
        obtain ⟨hargs, hdir⟩ := hselection
        simp only [collectArgumentUses_eq_nil schema _
            spread.arguments (spreadParameterInputs fragments spread.name) hargs,
          collectDirectiveUses_eq_nil schema _ spread.directives hdir]
        simp

/-- A document with no fragment definitions has no fragment definitions to index. -/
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

/-- Reaching through an empty fragment-definition list finds nothing. -/
private theorem reachableFragments_nil (fuel : Nat) :
    ∀ (pending visited : List String), reachableFragments [] fuel pending visited [] = [] := by
  intro pending
  induction fuel generalizing pending with
  | zero => intro visited; rfl
  | succ fuel ih =>
    intro visited
    cases pending with
    | nil => rfl
    | cons name rest =>
      simp only [reachableFragments]
      split
      · exact ih rest visited
      · simp only [findFragment]
        exact ih rest (name :: visited)

/-- The `ok` constructor passes its value to the continuation. -/
private theorem bindOk {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

private theorem operationUses_eq_nil (schema : Schema) (spreadFuel : Nat)
    (definitionPath : List LocationStep) (operation : OperationDefinition)
    (hdirectives : directivesNamesDeclared [] operation.directives)
    (hselection : selectionSetNamesDeclared [] operation.selectionSet) :
    operationUses schema [] spreadFuel definitionPath operation = [] := by
  simp only [operationUses]
  rw [collectDirectiveUses_eq_nil schema definitionPath operation.directives hdirectives]
  simp only [collectSelectionUses_eq_nil schema []
    (selectionCount operation.selectionSet + 1)
    (rootParentType schema operation.operationType)
    (definitionPath ++ [LocationStep.selectionSet])
    operation.selectionSet hselection]
  simp only [List.nil_append]
  rw [reachableFragments_nil spreadFuel
    (collectSpreadNames (selectionCount operation.selectionSet + 1) operation.selectionSet)]
  simp

private theorem declarationErrors_eq_ok (context : Context) (path : List LocationStep) :
    declarationErrors context path [] = .ok [] := rfl

private theorem usageErrors_eq_ok (context : Context) :
    usageErrors context [] [] = .ok [] := rfl

private theorem unusedErrors_eq_ok (context : Context) (path : List LocationStep) :
    unusedErrors context path [] [] = .ok [] := rfl

private theorem validateOperation_eq_ok (context : Context) (index : Nat)
    (operation : OperationDefinition)
    (hdefs : operation.variableDefinitions = [])
    (hdirectives : directivesNamesDeclared [] operation.directives)
    (hselection : selectionSetNamesDeclared [] operation.selectionSet)
    (hfragments : context.fragments = []) :
    validateOperation context index operation = .ok [] := by
  simp only [validateOperation, hdefs, hfragments]
  simp [bindOk, declarationErrors_eq_ok,
    operationUses_eq_nil context.schema context.spreadFuel [.definition index] operation
      hdirectives hselection,
    usageErrors_eq_ok, unusedErrors_eq_ok]

private theorem validateDefinitions_go_eq_ok (context : Context)
    (hfragments : context.fragments = []) :
    ∀ (start : Nat) (definitions : List Definition),
      (∀ operation : OperationDefinition, Definition.operation operation ∈ definitions →
        operation.variableDefinitions = [] ∧
        directivesNamesDeclared [] operation.directives ∧
        selectionSetNamesDeclared [] operation.selectionSet) →
      (∀ fragment : FragmentDefinition, Definition.fragment fragment ∉ definitions) →
      validateDefinitions.go context start definitions = .ok [] := by
  intro start definitions
  induction definitions generalizing start with
  | nil => intro _ _; rfl
  | cons definition rest ih =>
    intro hop hfrag
    cases definition with
    | operation operation =>
      obtain ⟨hdefs, hdirectives, hselection⟩ := hop operation (by simp)
      simp only [validateDefinitions.go]
      rw [validateOperation_eq_ok context start operation hdefs hdirectives hselection hfragments]
      simp [bindOk,
        ih (start + 1) (fun operation hmem => hop operation (by simp [hmem]))
          (fun fragment hmem => hfrag fragment (by simp [hmem]))]
    | fragment fragment =>
      exact absurd (by simp) (hfrag fragment)

/-- The variable layer accepts a located document with no variable declarations and no
variable occurrences.

Every operation of `located` declares no variable, its directives and selection tree carry no
variable reference (with an empty `declared` list the structural predicates allow no variable
occurrence), and the document defines no fragment, so no reachable fragment body contributes a
use either. -/
theorem validateVariables_ok_of_no_variables (schema : Schema) (located : LocatedDocument)
    (hoperations : ∀ operation : OperationDefinition,
      Definition.operation operation ∈ located.document.definitions →
        operation.variableDefinitions = [] ∧
        directivesNamesDeclared [] operation.directives ∧
        selectionSetNamesDeclared [] operation.selectionSet)
    (hfragments : ∀ fragment : FragmentDefinition,
      Definition.fragment fragment ∉ located.document.definitions) :
    validateVariables schema located = .ok #[] := by
  have hfragmentsNil : fragmentDefinitions located.document = [] :=
    fragmentDefinitions_eq_nil located.document hfragments
  simp only [validateVariables, hfragmentsNil]
  have hdefinitions : validateDefinitions
      { schema := schema
        located := located
        fragments := []
        spreadFuel := documentSelectionCount located.document + 1 }
      located.document.definitions = .ok [] := by
    simp only [validateDefinitions]
    exact validateDefinitions_go_eq_ok _ rfl 0 located.document.definitions
      hoperations hfragments
  simp [bindOk, hdefinitions]
  rfl

end GraphQL.Validation
