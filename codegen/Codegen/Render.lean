import Codegen.Vocabulary

/-!
# `Codegen.Render`

The renderer turns a `Codegen.TypedOperation` and the name of its shared schema vocabulary
module into one Lean source file that imports and opens that module.

The output order is fixed: the module header, then each object and abstract selection shape with
its decoder in dependency order, then the variables structure and its encoder, then the response
entry point, then the `gqlDocument` document text, then the positional variables builder, the
`Operation` binding over `gqlDocument`, and the request helper composed from the binding and the
builder. The shared helpers, enums, input-object
structures, and mapped-scalar aliases live in the vocabulary module and are referenced by name.
The document reconstructs the
operation definition with its preserved operation directives and selection entries — field
entries carrying their preserved directives, named fragment spreads with their supplied arguments
and preserved directives, and recursive inline-fragment entries with their type conditions,
preserved directives, and nested selections — followed by the fragment definitions the
operation's spreads reach, each emitted from its parsed definition with its declared parameters
and preserved directives. Resolved literal `@include`/`@skip` directives are not emitted, while
declared or custom directives and variable-controlled conditions are preserved on the construct
they belong to in source order. An abstract selection shape renders a `GqlAbstract_<id>` sum
discriminated by `__typename`, with one variant per selected concrete type plus an `other`
fallback carrying the common object's typename and common fields; a field's preserved directives
ride on its emitted field, a narrowing inline fragment's directives attach to its synthetic
variant inline fragment, and a directive-bearing source spread or covering inline fragment on an
abstract parent is retained alongside the normalized common and variant selections; a
directive-bearing covering wrapper retains its nested narrowing entries, while narrowing reached
under such a wrapper is decode-only and emits no synthetic variant; common fields contributed
only inside those directive-bearing covering selections are emitted inside the retained
constructs rather than as bare common fields, repeated occurrences of one bare common response
key each emit a selection carrying that occurrence's preserved directives in source order, and a
concrete variant emits its recorded selection entries so directive-bearing constructs nested
inside a narrowing selection keep their directives inside the variant, and a synthetic variant
inline fragment is never emitted from merged decode fields when its recorded entries are empty.
Every
declaration is scoped to a namespace named after the requested operation name, and every response
key and variable name is emitted as a structure field through `fieldLabel`, which puts the
`gql_` category prefix in front of the unchanged GraphQL spelling and so cannot collide with a
Lean keyword or another generated name. A response key inside the JSON it addresses is emitted
through `stringLiteral`, so the key never becomes source syntax.

Nothing in the emitted text depends on the input paths, the output path, a clock, or a hash map,
so the same model renders the same bytes every time.
-/

namespace Codegen

open GraphQL.Language

/-! ## Shapes -/

/-- A type expression that is already parenthesized when it is compound, so it can sit inside a
larger type expression. -/
def typeAtom : OutputShape → String
  | .scalar kind => kind.leanType
  | .customScalar mapping => s!"({scalarLeanTypeName mapping.name})"
  | .enum definition => definition.leanType
  | .object id => s!"GqlObject_{id}"
  | .abstract id => s!"GqlAbstract_{id}"
  | .array element => s!"(Array {typeAtom element})"
  | .nullable inner => s!"(Option {typeAtom inner})"

/-- The Lean type expression of an output shape, without redundant outer parentheses. -/
def typeExpr : OutputShape → String
  | .customScalar mapping => scalarLeanTypeName mapping.name
  | .array element => s!"Array {typeAtom element}"
  | .nullable inner => s!"Option {typeAtom inner}"
  | shape => typeAtom shape

mutual

/-- The decoder expression of an output shape. A nullable shape is decoded with `nullable`; any
other shape is decoded with a non-null decoder, so a JSON null cannot pass as a non-null field. -/
private partial def decoderExpr (shape : OutputShape) : String :=
  match shape with
  | .nullable inner => s!"(nullable {nonNullDecoderExpr inner})"
  | _ => s!"(nonNull {nonNullDecoderExpr shape})"

/-- The decoder expression of a non-null shape. A list decodes its elements with their own
shape, preserving element nullability. -/
private partial def nonNullDecoderExpr (shape : OutputShape) : String :=
  match shape with
  | .scalar .string => "asString"
  | .scalar .id => "asString"
  | .scalar .boolean => "asBool"
  | .scalar .int => "asInt"
  | .scalar .float => "GqlDecodeFloat"
  | .customScalar mapping => scalarDecoderName mapping.name
  | .enum definition => s!"GqlDecodeEnum_{definition.name}"
  | .object id => s!"GqlDecodeObject_{id}"
  | .abstract id => s!"GqlDecodeAbstract_{id}"
  | .array element => s!"(GqlDecodeArray {decoderExpr element})"
  | .nullable inner => s!"(nullable {nonNullDecoderExpr inner})"

end

/-- The Lean type of one output field. A conditional field is a presence value, so an omitted
field and a present null stay distinct. -/
private def fieldType (field : OutputField) : String :=
  if field.condition.isConditional then s!"GqlPresence {typeAtom field.shape}" else typeExpr field.shape

/-! ## Blocks -/

/-- The module header: the fixed preamble, imports, namespace, and opens the generated API lives
in. -/
private def header (operation : TypedOperation) (vocabularyModule : String) : List String :=
  [ "import GraphQL.Response"
  , "import GraphQL.Protocol.Operation"
  , "import GraphQL.Protocol.Http"
  , s!"import {vocabularyModule}"
  , ""
  , "/-!"
  , s!"Generated from the `{operation.name}` operation against a pinned schema. Shared schema"
  , s!"vocabulary values and helpers come from `{vocabularyModule}`; response shapes, variables,"
  , "and the document belong to this module. The module defines the positional variables builder"
  , s!"`GqlBuildVariables_{operation.name}`, the `Operation` binding"
  , s!"`GqlOperation_{operation.name}`, and the request helper `GqlRequest_{operation.name}`."
  , "Regenerate with the codegen executable; do not edit this file by hand."
  , "-/"
  , ""
  , s!"namespace Generated_{operation.name}"
  , ""
  , "open Lean (Json)"
  , "open GraphQL.Response"
  , "open GraphQL.Protocol.Operation"
  , s!"open {vocabularyModule}"
  , "" ]

/-- One object structure and its decoder. -/
private def objectBlock (object : OutputObject) : List String :=
  let fields := object.fields.toList
  let structureType := s!"GqlObject_{object.id}"
  let structureLines :=
    [s!"structure {structureType} where"] ++
    fields.map (fun field => s!"  {fieldLabel field.key} : {fieldType field}") ++
    ["deriving Repr, BEq", ""]
  let decoderBinding (field : OutputField) : String :=
    let localName := fieldLabel field.key
    let decoded := decoderExpr field.shape
    if field.condition.isConditional then
      s!"  let {localName} ← GqlDecodePresent {stringLiteral field.key} {decoded} gqlJson"
    else
      s!"  let {localName} ← field {stringLiteral field.key} {decoded} gqlJson"
  let literal :=
    "  return { " ++
      String.intercalate ", "
        (fields.map fun field => s!"{fieldLabel field.key} := {fieldLabel field.key}") ++
      " }"
  let decoder :=
    [s!"private def GqlDecodeObject_{object.id} (gqlJson : Json) : Except DecodeError {structureType} := do"] ++
    fields.map decoderBinding ++
    [literal, ""]
  structureLines ++ decoder

/-- One abstract selection's sum inductive and `__typename`-discriminated decoder. Each selected
concrete type gets a constructor carrying the decoded common object and its concrete-specific
object; any other typename decodes to `other`, carrying the common object's typename and common
fields. -/
private def abstractBlock (abstract : OutputAbstract) : List String :=
  let abstractType := s!"GqlAbstract_{abstract.id}"
  let commonType := s!"GqlObject_{abstract.commonId}"
  let inductiveLines :=
    [s!"inductive {abstractType} where"]
    ++ abstract.variants.toList.map (fun variant =>
      s!"  | {escapedConstructorName variant.typeName} (gqlCommon : {commonType}) (gqlSpecific : GqlObject_{variant.specificId})")
    ++ [s!"  | other (gqlCommon : {commonType})", "deriving Repr, BEq", ""]
  let variantArm (variant : OutputVariant) : List String :=
    [ s!"  | {stringLiteral variant.typeName} => do"
    , s!"      let gqlSpecific ← GqlDecodeObject_{variant.specificId} gqlJson"
    , s!"      pure (.{escapedConstructorName variant.typeName} gqlCommon gqlSpecific)" ]
  let decoderLines :=
    [ s!"private def GqlDecodeAbstract_{abstract.id} (gqlJson : Json) :"
    , s!"    Except DecodeError {abstractType} := do"
    , s!"  let gqlCommon ← GqlDecodeObject_{abstract.commonId} gqlJson"
    , "  match gqlCommon.gql___typename with" ]
    ++ abstract.variants.toList.flatMap variantArm
    ++ [ "  | _ => pure (.other gqlCommon)", "" ]
  inductiveLines ++ decoderLines

/-- The Lean type of one variable: a required variable is its declared type, and an omittable
variable is a presence value whose payload keeps a nullable value inside the presence. -/
private def variableType (input : InputVariable) : String :=
  if input.required then inputTypeExpr input.inputType
  else s!"GqlPresence {inputTypeAtom input.inputType}"

/-- A scalar value encoded as JSON. -/
private def encodeValue (scalar : ScalarKind) (value : String) : String :=
  match scalar with
  | .string => s!"Json.str {value}"
  | .id => s!"Json.str {value}"
  | .boolean => s!"Json.bool {value}"
  | .int => s!"Json.num {value}"
  | .float => value

/-- The scalar and top-level nullability of an input type with no list wrapper. -/
private def leafScalar? : InputType → Option (VariableScalar × Bool)
  | .scalar scalar => some (scalar, false)
  | .nullable (.scalar scalar) => some (scalar, true)
  | _ => none

/-- The encoder statements for one scalar variable: a required variable is always written, and an
omittable variable is written only when present, with a nullable payload written as `null` when
it is present and null. A mapped custom scalar reads its encoder expression instead of a built-in
encoding. -/
private def encodeScalarVariable (access : String) (pushValue : String → String)
    (required : Bool) (scalar : VariableScalar) (nullable : Bool) : List String :=
  if required then
    match scalar with
    | .builtin .float =>
      ["  let gqlEncoded ← GqlEncodeFloat " ++ access
      , "  " ++ pushValue "gqlEncoded"]
    | .builtin kind =>
      ["  " ++ pushValue (encodeValue kind access)]
    | .custom mapping =>
      ["  let gqlEncoded ← " ++ scalarEncoderName mapping.name ++ " " ++ access
      , "  " ++ pushValue "gqlEncoded"]
    | .enum definition =>
      ["  let gqlEncoded ← GqlEncodeEnum_" ++ definition.name ++ " " ++ access
      , "  " ++ pushValue "gqlEncoded"]
  else
    let header :=
      ["  match " ++ access ++ " with", "  | .omitted => pure ()", "  | .present gqlValue =>"]
    let body :=
      if nullable then
        ["      match gqlValue with", "      | none => " ++ pushValue "Json.null"] ++
          match scalar with
          | .builtin .float =>
            ["      | some gqlNumber => do"
            , "          let gqlEncoded ← GqlEncodeFloat gqlNumber"
            , "          " ++ pushValue "gqlEncoded"]
          | .builtin kind =>
            ["      | some gqlText => " ++ pushValue (encodeValue kind "gqlText")]
          | .custom mapping =>
            ["      | some gqlCustom => do"
            , "          let gqlEncoded ← " ++ scalarEncoderName mapping.name ++ " gqlCustom"
            , "          " ++ pushValue "gqlEncoded"]
          | .enum definition =>
            ["      | some gqlEnum => do"
            , "          let gqlEncoded ← GqlEncodeEnum_" ++ definition.name ++ " gqlEnum"
            , "          " ++ pushValue "gqlEncoded"]
      else
        match scalar with
        | .builtin .float =>
          ["      let gqlEncoded ← GqlEncodeFloat gqlValue"
          , "      " ++ pushValue "gqlEncoded"]
        | .builtin kind =>
          ["      " ++ pushValue (encodeValue kind "gqlValue")]
        | .custom mapping =>
          ["      let gqlEncoded ← " ++ scalarEncoderName mapping.name ++ " gqlValue"
          , "      " ++ pushValue "gqlEncoded"]
        | .enum definition =>
          ["      let gqlEncoded ← GqlEncodeEnum_" ++ definition.name ++ " gqlValue"
          , "      " ++ pushValue "gqlEncoded"]
    header ++ body

/-- The encoder statements for one variable. A scalar variable keeps the direct single-value
encoding; a variable whose type contains a list encodes its value through the composed
elementwise encoder. A required variable is always written, and an omittable variable is written
only when present. -/
private def encodeVariable (input : InputVariable) : List String :=
  let key := stringLiteral input.name
  let access := s!"gqlVariables.{fieldLabel input.name}"
  let pushValue (value : String) : String :=
    s!"gqlMembers := gqlMembers.push ({key}, {value})"
  match leafScalar? input.inputType with
  | some (scalar, nullable) =>
    encodeScalarVariable access pushValue input.required scalar nullable
  | none =>
    let encode := inputEncoderExpr input.inputType
    if input.required then
      ["  let gqlEncoded ← " ++ encode ++ " " ++ access
      , "  " ++ pushValue "gqlEncoded"]
    else
      [ "  match " ++ access ++ " with"
      , "  | .omitted => pure ()"
      , "  | .present gqlValue => do"
      , "      let gqlEncoded ← " ++ encode ++ " gqlValue"
      , "      " ++ pushValue "gqlEncoded" ]

/-- The variables structure and its encoder. Every operation gets both, so a query with no
variables still has the uniform `GqlVariables_<operation>` type and an encoder that returns the
empty JSON object. -/
private def variablesBlock (operation : TypedOperation) : List String :=
  let variables := operation.variables.toList
  let structureType := s!"GqlVariables_{operation.name}"
  let binder := if variables.isEmpty then "_gqlVariables" else "gqlVariables"
  let structureLines :=
    [s!"structure {structureType} where"] ++
    variables.map (fun input => s!"  {fieldLabel input.name} : {variableType input}") ++
    ["deriving Repr, BEq", ""]
  let encoder :=
    [s!"def GqlEncodeVariables_{operation.name} ({binder} : {structureType}) :"
    , "    Except String Json := do"
    , "  let mut gqlMembers : Array (String × Json) := #[]"] ++
    variables.flatMap encodeVariable ++
    ["  return Json.mkObj gqlMembers.toList", ""]
  structureLines ++ encoder

/-- The response entry point: envelope decoding is delegated to `decodeResponse`, so partial
data, the error array, locations, and extensions keep the response layer's behavior. -/
private def entryPoint (operation : TypedOperation) : List String :=
  [s!"def GqlDecode_{operation.name} (gqlJson : Json) :"]
  ++ [s!"    Except DecodeError (Response GqlObject_{operation.root}) :="]
  ++ [s!"  decodeResponse GqlDecodeObject_{operation.root} gqlJson"]

/-! ## Operation document text -/

/-- The GraphQL type reference of an input type, reconstructed from the model's wrappers so a
nullable position omits `!` and a non-null position carries it. -/
private def inputTypeRef : InputType → TypeRef
  | .nullable (.scalar scalar) => .named scalar.graphqlName
  | .nullable (.inputObject typeName) => .named typeName
  | .nullable (.list element) => .list (inputTypeRef element)
  | .nullable (.nullable inner) => inputTypeRef inner
  | .scalar scalar => .nonNull (.named scalar.graphqlName)
  | .inputObject typeName => .nonNull (.named typeName)
  | .list element => .nonNull (.list (inputTypeRef element))

/-- The id of the object shape a field selects through its output shape, if it selects one. -/
private def shapeObjectId? : OutputShape → Option Nat
  | .object id => some id
  | .array element => shapeObjectId? element
  | .nullable inner => shapeObjectId? inner
  | _ => none

/-- The id of the abstract shape a field selects through its output shape, if it selects one. -/
private def shapeAbstractId? : OutputShape → Option Nat
  | .abstract id => some id
  | .array element => shapeAbstractId? element
  | .nullable inner => shapeAbstractId? inner
  | _ => none

private instance : Inhabited Selection := ⟨.field none "" [] [] none⟩

/-- Keep each distinct directive list in first-seen order. -/
private def distinctDirectiveLists (lists : List (List Directive)) :
    List (List Directive) :=
  lists.foldl (fun accumulated directives =>
    if accumulated.contains directives then accumulated else accumulated ++ [directives]) []

mutual

/-- Convert one recorded selection-entry tree into document selections. A field entry emits its
merged output field carrying that occurrence's preserved directives, a spread entry emits the
named fragment spread with its arguments and preserved directives, and an inline-fragment entry
emits an inline fragment with its type condition, preserved directives, and nested entries;
`switchObject` resolves the output object whose fields nested entries name after a type
condition (a variant-specific object for a narrowing entry inside a retained wrapper). -/
private partial def entrySelections (fuel : Nat) (operation : TypedOperation)
    (object : OutputObject) (switchObject : OutputObject → Option String → OutputObject)
    (entries : List SelectionEntry) : List Selection :=
  entries.filterMap fun entry =>
    match entry with
    | .field key directives =>
      (object.fields.find? fun field => field.key == key).map fun field =>
        documentFieldSelection fuel operation field directives
    | .spread fragmentName arguments directives =>
      some (.fragmentSpread
        { name := fragmentName, arguments := arguments, directives := directives })
    | .inlineFragment typeCondition directives nested =>
      let nestedObject := switchObject object typeCondition
      let nestedSelections :=
        entrySelections fuel operation nestedObject switchObject nested.toList
      if nestedSelections.isEmpty then none
      else some (.inlineFragment typeCondition directives nestedSelections)

/-- The selections an object shape reconstructs: its recorded selection entries in order, or
its merged fields when no entries were recorded. A shape without recorded entries falls back to
its merged fields, which is the selection of an abstract parent's internal object shape and of a
shape whose selections came only from fragment bodies. -/
private partial def objectEntrySelections (fuel : Nat) (operation : TypedOperation)
    (object : OutputObject) : List Selection :=
  if object.entries.isEmpty then
    object.fields.toList.map (documentSelection fuel operation)
  else
    entrySelections fuel operation object (fun object _ => object) object.entries.toList

/-- One output field as a document selection with the given directives, its alias, arguments,
and the selection set of the object or abstract shape it names. An object shape emits its
recorded field, spread, and inline-fragment entries in order. An abstract shape's selection set
is the common object's bare fields filtered to the shape's emitted-common key set (preserving
field order, with the discriminator always emitted), with one selection per distinct recorded
occurrence directive list for each key in source order (falling back to the merged field's
directives once when no occurrence is recorded), any retained direct selection entries, and one
inline fragment per emitted concrete variant, whose selection set comes from that variant
object's recorded entries; a synthetic variant inline fragment is emitted only for a concrete
type name recorded in the shape's emitted-variant set whose variant object has nonempty entries,
so narrowing reached under a directive-bearing covering wrapper, or a narrowing whose selections
all resolved away, never falls back to bare merged decode fields. The fuel bounds the selection
tree by the model's shape count, so the recursion is structural over the fuel. -/
private partial def documentFieldSelection (fuel : Nat) (operation : TypedOperation)
    (field : OutputField) (directives : List Directive) : Selection :=
  let alias := if field.key == field.fieldName then none else some field.key
  let selectionSet := match fuel with
    | 0 => none
    | fuel + 1 =>
      match shapeObjectId? field.shape with
      | some id =>
        match operation.objects.find? (fun object => object.id == id) with
        | some object => some (objectEntrySelections fuel operation object)
        | none => none
      | none =>
        match shapeAbstractId? field.shape with
        | some id =>
          match operation.abstracts.find? (fun abstract => abstract.id == id) with
          | some abstract =>
            let switchObject (current : OutputObject) (typeCondition : Option String) :
                OutputObject :=
              match typeCondition with
              | some typeName =>
                match abstract.variants.find? fun variant => variant.typeName == typeName with
                | some variant =>
                  match operation.objects.find? fun specific =>
                      specific.id == variant.specificId with
                  | some specific => specific
                  | none => current
                | none => current
              | none => current
            let common :=
              match operation.objects.find? (fun object => object.id == abstract.commonId) with
              | some object =>
                let bareFields := object.fields.toList.filter fun field =>
                  field.key == "__typename" || abstract.bareKeys.contains field.key
                let commonFields := bareFields.flatMap fun field =>
                  let occurrences := abstract.bareOccurrences.filterMap fun occurrence =>
                    if occurrence.1 == field.key then some occurrence.2 else none
                  let directiveLists :=
                    if occurrences.isEmpty then [field.directives]
                    else distinctDirectiveLists occurrences
                  directiveLists.map fun directives =>
                    documentFieldSelection fuel operation field directives
                commonFields ++
                  entrySelections fuel operation object switchObject object.entries.toList
              | none => []
            let variants := abstract.variants.toList.filterMap fun variant =>
              if !abstract.emittedVariants.contains variant.typeName then none
              else
                match operation.objects.find? (fun object =>
                    object.id == variant.specificId) with
                | none => none
                | some object =>
                  if object.entries.isEmpty then none
                  else
                    let specific :=
                      entrySelections fuel operation object switchObject object.entries.toList
                    if specific.isEmpty then none
                    else some (.inlineFragment (some variant.typeName) variant.directives specific)
            some (common ++ variants)
          | none => none
        | none => none
  .field alias field.fieldName field.arguments directives selectionSet

/-- One output field as a document selection carrying its preserved field directives. -/
private partial def documentSelection (fuel : Nat) (operation : TypedOperation)
    (field : OutputField) : Selection :=
  documentFieldSelection fuel operation field field.directives

end

/-- The operation definition the model reconstructs: its kind, name, variable definitions with
their GraphQL types and defaults, preserved operation directives, and the root object's
selection entries. -/
private def documentOperation (operation : TypedOperation) : OperationDefinition :=
  let operationType : OperationType := match operation.operationType with
    | .query => .query
    | .mutation => .mutation
    | .subscription => .subscription
  let fuel := operation.objects.size + operation.abstracts.size + 1
  let rootSelections :=
    match operation.objects.find? (fun object => object.id == operation.root) with
    | some object =>
      objectEntrySelections fuel operation object
    | none => []
  { operationType := operationType
    name := operation.declaredName
    variableDefinitions := operation.variables.toList.map fun input =>
      { name := input.name
        typeRef := inputTypeRef input.inputType
        defaultValue := input.defaultValue
        directives := [] }
    directives := operation.directives
    selectionSet := rootSelections }

/-- The operation document text the generated module carries, reconstructed from the model
rather than echoed from the operation source: the operation definition followed by the
fragment definitions the operation's spread entries reach. -/
private def operationDocumentText (operation : TypedOperation) : String :=
  printDocument { definitions :=
    [.operation (documentOperation operation)] ++
      operation.fragments.toList.map Definition.fragment }

/-- The generated `gqlDocument` constant. -/
private def documentBlock (operation : TypedOperation) : List String :=
  [ "", s!"def gqlDocument : String := {stringLiteral (operationDocumentText operation)}" ]

/-- The positional builder parameters in required-first order: every required variable first in
declaration order, then every defaulted or optional variable in declaration order. -/
private def builderParameters (operation : TypedOperation) : List InputVariable :=
  let variables := operation.variables.toList
  variables.filter (fun input => input.required) ++
    variables.filter (fun input => !input.required)

/-- The rendered parameter list of the variables builder and the request helper. A required
variable is a plain undefaulted parameter; a defaulted or optional variable is a `GqlPresence`
parameter defaulted to `.omitted`. A zero-variable operation has no parameters. -/
private def builderParameterText (operation : TypedOperation) : String :=
  let parameters := builderParameters operation
  if parameters.isEmpty then ""
  else
    " " ++ String.intercalate " " (parameters.map fun input =>
      let name := fieldLabel input.name
      if input.required then
        s!"({name} : {inputTypeExpr input.inputType})"
      else
        s!"({name} : {variableType input} := .omitted)")

/-- The positional variables builder: all required variables first in declaration order as plain
undefaulted parameters, then all defaulted or optional variables in declaration order as
`GqlPresence` parameters defaulted to `.omitted`. -/
private def builderBlock (operation : TypedOperation) : List String :=
  let fieldAssignments := operation.variables.toList.map fun input =>
    s!"{fieldLabel input.name} := {fieldLabel input.name}"
  let value :=
    if fieldAssignments.isEmpty then "{}"
    else "{ " ++ String.intercalate ", " fieldAssignments ++ " }"
  if operation.variables.isEmpty then
    [ "", s!"def GqlBuildVariables_{operation.name} : GqlVariables_{operation.name} := {value}" ]
  else
    [ ""
    , s!"def GqlBuildVariables_{operation.name}{builderParameterText operation} :"
    , s!"    GqlVariables_{operation.name} :="
    , s!"  {value}" ]

/-- The `Operation` binding over the reconstructed document text and the generated encoder,
carrying the declared operation name for a named operation and `none` for an anonymous one. -/
private def operationBlock (operation : TypedOperation) : List String :=
  let operationName := match operation.declaredName with
    | some name => s!"(some {stringLiteral name})"
    | none => "none"
  [ ""
  , s!"def GqlOperation_{operation.name} :"
  , "    Except GraphQL.Protocol.Operation.OperationError"
  , s!"      (GraphQL.Protocol.Operation.Operation GqlVariables_{operation.name}) :="
  , s!"  GraphQL.Protocol.Operation.ofText? {operationName} gqlDocument"
  , s!"    GqlEncodeVariables_{operation.name}" ]

/-- The request helper: takes the same required-first parameter order as the positional builder,
runs the `Operation` binding, and turns the operation and built variables into a
`GraphQL.Protocol.Http.Request` through `GraphQL.Protocol.Operation.request`. -/
private def requestBlock (operation : TypedOperation) : List String :=
  let arguments := (builderParameters operation).map fun input => fieldLabel input.name
  let variables :=
    if arguments.isEmpty then s!"GqlBuildVariables_{operation.name}"
    else s!"(GqlBuildVariables_{operation.name} {String.intercalate " " arguments})"
  [ ""
  , s!"def GqlRequest_{operation.name}{builderParameterText operation} :"
  , "    Except GraphQL.Protocol.Operation.OperationError GraphQL.Protocol.Http.Request := do"
  , s!"  let operation ← GqlOperation_{operation.name}"
  , "  GraphQL.Protocol.Operation.request operation"
  , s!"    {variables}" ]

/-! ## Declaration order -/

mutual

/-- Emit the declaration blocks a shape depends on, before the block that names it. -/
private partial def emitShapeBlocks (operation : TypedOperation) (shape : OutputShape)
    (emitted : List String) (blocks : List String) : List String × List String :=
  match shape with
  | .object id => emitObjectBlock operation id emitted blocks
  | .abstract id => emitAbstractBlock operation id emitted blocks
  | .array element => emitShapeBlocks operation element emitted blocks
  | .nullable inner => emitShapeBlocks operation inner emitted blocks
  | _ => (emitted, blocks)

/-- Emit one object shape's nested declarations and then its own block. -/
private partial def emitObjectBlock (operation : TypedOperation) (id : Nat)
    (emitted : List String) (blocks : List String) : List String × List String :=
  let key := s!"o{id}"
  if emitted.contains key then (emitted, blocks)
  else
    match operation.objects.find? (fun object => object.id == id) with
    | none => (emitted, blocks)
    | some object =>
      let (emitted, blocks) :=
        object.fields.toList.foldl
          (fun state field =>
            match state with
            | (seen, out) => emitShapeBlocks operation field.shape seen out)
          (emitted, blocks)
      (key :: emitted, blocks ++ objectBlock object)

/-- Emit one abstract shape's common and variant object blocks, then its own sum block. -/
private partial def emitAbstractBlock (operation : TypedOperation) (id : Nat)
    (emitted : List String) (blocks : List String) : List String × List String :=
  let key := s!"a{id}"
  if emitted.contains key then (emitted, blocks)
  else
    match operation.abstracts.find? (fun abstract => abstract.id == id) with
    | none => (emitted, blocks)
    | some abstract =>
      let (emitted, blocks) :=
        emitObjectBlock operation abstract.commonId emitted blocks
      let (emitted, blocks) :=
        abstract.variants.toList.foldl
          (fun state variant =>
            match state with
            | (seen, out) => emitObjectBlock operation variant.specificId seen out)
          (emitted, blocks)
      (key :: emitted, blocks ++ abstractBlock abstract)

end

/-- The declaration blocks of the operation in dependency order. Without abstract shapes this is
the object array order; with abstract shapes it is a dependency traversal from the root object. -/
private def outputBlocks (operation : TypedOperation) : List String :=
  if operation.abstracts.isEmpty then
    operation.objects.toList.flatMap objectBlock
  else
    match operation.objects.find? (fun object => object.id == operation.root) with
    | some root => (emitObjectBlock operation root.id [] []).2
    | none => []

/-- Render the whole generated operation module against its shared vocabulary module. -/
def render (operation : TypedOperation) (vocabularyModule : String) : String :=
  let outputs := outputBlocks operation
  let lines :=
    header operation vocabularyModule ++ outputs ++ variablesBlock operation ++
      entryPoint operation ++ documentBlock operation ++ builderBlock operation ++
      operationBlock operation ++ requestBlock operation
  String.intercalate "\n" lines ++ "\n"

end Codegen
