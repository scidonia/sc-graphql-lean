import Codegen.Model

/-!
# `Codegen.Vocabulary`

The shared schema vocabulary renderer turns a parsed schema, a list of typed operations (or an
empty list for schema-wide emission), and the caller's scalar mappings into one Lean source
module.

The emitted module is the single home for the schema-level values and helpers: the public
presence, array, and `Float` helpers; an alias, decoder, and encoder per reachable mapped custom
scalar; one declaration, open decoder, and closed encoder per reachable enum, rendered as an
inductive up to the Lean constructor limit and as a string-wrapper structure with `Values`
constants above it; and one structure with a shared encoder per reachable input object in
dependency order. With operations supplied,
only enums, input objects, and mapped custom scalars reachable from those operations are emitted;
with no operations, every enum and input object the schema declares and every mapped custom
scalar declared by the schema is emitted. An unmapped custom scalar reached from an input-object
field is refused with one diagnostic. The module name is the generated namespace and is validated
as a dotted Lean module name.

The output order is fixed: the module header, the shared helpers, the mapped custom scalars sorted
by GraphQL name, the enums sorted by GraphQL name, and the input objects in deterministic
dependency order with ties broken by GraphQL type name. The header imports `GraphQL.Response`
followed by the sorted unique other Lean modules named by the emitted scalar mappings. Nothing
depends on input paths, clocks, or hash maps, so the same inputs render the same bytes every time.
-/

namespace Codegen

open GraphQL.Schema

/-! ## Literals, names, and validation -/

/-- Escape one character for a Lean string literal. A GraphQL response key or variable name
contains only letters, digits, and underscores, so the control escapes are the complete set a
renderable name can need. -/
private def escapeChar : Char → String
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | char => char.toString

/-- Render a string as a Lean string literal. -/
def stringLiteral (value : String) : String :=
  "\"" ++ String.join (value.toList.map escapeChar) ++ "\""

/-- The Lean structure field name of a GraphQL response key or variable name: the `gql_` category
prefix in front of the unchanged GraphQL spelling. The prefix is injective and makes every
GraphQL name a valid Lean identifier, so no name has to be reserved or rewritten. -/
def fieldLabel (name : String) : String := "gql_" ++ name

/-- The Lean constructor name of one declared enum value or selected concrete type. The declared
GraphQL spelling is kept and escaped as a Lean identifier, except a spelling literally named
`other`, which gets a distinct name so it cannot collide with the open-output fallback
constructor `other`. -/
def escapedConstructorName (value : String) : String :=
  if value == "other" then "«other!»" else s!"«{value}»"

/-- The shared Lean type name of a mapped custom scalar. -/
def scalarLeanTypeName (name : String) : String := "GqlScalar_" ++ name

/-- The shared decoder name of a mapped custom scalar. -/
def scalarDecoderName (name : String) : String := "GqlDecodeScalar_" ++ name

/-- The shared encoder name of a mapped custom scalar. -/
def scalarEncoderName (name : String) : String := "GqlEncodeScalar_" ++ name

/-- Whether a character can start a Lean identifier component. -/
private def isIdentifierStart (char : Char) : Bool :=
  char == '_' || char.isAlpha

/-- Whether a character can continue a Lean identifier component. -/
private def isIdentifierContinue (char : Char) : Bool :=
  char == '_' || char == '\'' || char.isAlpha || char.isDigit

/-- Words that are Lean syntax rather than identifier components. -/
private def leanKeywords : List String :=
  [ "def", "theorem", "lemma", "example", "abbrev", "opaque", "instance", "structure", "class"
  , "inductive", "coinductive", "namespace", "section", "end", "open", "import", "export"
  , "private", "protected", "partial", "unsafe", "noncomputable", "mutual", "where", "with"
  , "match", "fun", "let", "have", "show", "if", "then", "else", "do", "return", "by", "at"
  , "from", "in", "deriving", "attribute", "macro", "syntax", "elab", "notation", "variable"
  , "universe", "set_option", "infix", "infixl", "infixr", "prefix", "postfix", "macro_rules"
  ]

/-- Whether one dot-separated component is a Lean identifier. -/
private def isModuleComponent (component : String) : Bool :=
  if leanKeywords.contains component then false
  else
    match component.toList with
    | [] => false
    | first :: rest =>
      isIdentifierStart first && rest.all isIdentifierContinue

/-- Validate that a dotted Lean module name is well-formed: nonempty, with every dot-separated
component a nonempty Lean identifier. The diagnostic names the role the module plays. -/
def validateModuleName (role : String) (moduleName : String) : Except String Unit :=
  if moduleName.isEmpty then
    .error s!"{role} module name is empty; expected a dotted Lean module name"
  else
    let components := moduleName.splitOn "."
    if components.any (fun component => !isModuleComponent component) then
      .error s!"invalid {role} module name {moduleName}; expected a dotted Lean module name"
    else
      .ok ()

/-- Validate that a vocabulary module name is a dotted Lean module and namespace name: every
dot-separated component is a nonempty Lean identifier. -/
def validateVocabularyModule (moduleName : String) : Except String Unit :=
  validateModuleName "vocabulary" moduleName

/-! ## Shared input-type rendering -/

/-- The Lean type of a variable or input-field scalar leaf, referring to the shared vocabulary
alias for a mapped custom scalar. -/
private def variableScalarLeanType : VariableScalar → String
  | .builtin kind => kind.leanType
  | .custom mapping => scalarLeanTypeName mapping.name
  | .enum definition => definition.leanType

/-- The Lean type expression of an input type, parenthesized when it is compound, so it can sit
inside a larger type expression. -/
def inputTypeAtom : InputType → String
  | .scalar scalar => variableScalarLeanType scalar
  | .inputObject typeName => s!"GqlInput_{typeName}"
  | .list element => s!"(Array {inputTypeAtom element})"
  | .nullable inner => s!"(Option {inputTypeAtom inner})"

/-- The Lean type expression of an input type, without redundant outer parentheses. -/
def inputTypeExpr : InputType → String
  | .scalar scalar => variableScalarLeanType scalar
  | .inputObject typeName => s!"GqlInput_{typeName}"
  | .list element => s!"Array {inputTypeAtom element}"
  | .nullable inner => s!"Option {inputTypeAtom inner}"

/-- The Lean type of one input-object field: a required field is its declared type, and a
non-required field is a presence value wrapping its declared type, so omitted and explicitly
null stay distinct while an omitted field leaves the member absent. -/
def inputFieldType (field : InputObjectField) : String :=
  if field.required then inputTypeExpr field.inputType
  else s!"GqlPresence {inputTypeAtom field.inputType}"

/-- The Lean expression that encodes a value of an input type as JSON, including its list and
nullable wrappers. A list encodes elementwise with `GqlEncodeArray`; a nullable value encodes a
present null as JSON null and any present value through its inner encoder. -/
def inputEncoderExpr : InputType → String
  | .scalar (.builtin .string) => "(fun gqlValue => .ok (Json.str gqlValue))"
  | .scalar (.builtin .id) => "(fun gqlValue => .ok (Json.str gqlValue))"
  | .scalar (.builtin .boolean) => "(fun gqlValue => .ok (Json.bool gqlValue))"
  | .scalar (.builtin .int) => "(fun (gqlValue : Int) => .ok (Json.num gqlValue))"
  | .scalar (.builtin .float) => "GqlEncodeFloat"
  | .scalar (.custom mapping) => scalarEncoderName mapping.name
  | .scalar (.enum definition) => s!"GqlEncodeEnum_{definition.name}"
  | .inputObject typeName => s!"GqlEncodeInput_{typeName}"
  | .list element => s!"(GqlEncodeArray {inputEncoderExpr element})"
  | .nullable inner =>
    s!"(fun gqlValue => match gqlValue with | none => .ok Json.null | some gqlInner => {inputEncoderExpr inner} gqlInner)"

/-- The encoder statements for one input-object field. A required field is always written; a
non-required field is written only when present, and a present null is encoded as JSON null by
the composed input encoder. A non-required field's omission writes no member, so the server
applies its declared default. -/
private def encodeInputField (field : InputObjectField) : List String :=
  let key := stringLiteral field.name
  let access := s!"gqlInput.{fieldLabel field.name}"
  let encode := inputEncoderExpr field.inputType
  if field.required then
    [ "  let gqlEncoded ← " ++ encode ++ " " ++ access
    , "  gqlMembers := gqlMembers.push (" ++ key ++ ", gqlEncoded)" ]
  else
    [ "  match " ++ access ++ " with"
    , "  | .omitted => pure ()"
    , "  | .present gqlValue => do"
    , "      let gqlEncoded ← " ++ encode ++ " gqlValue"
    , "      gqlMembers := gqlMembers.push (" ++ key ++ ", gqlEncoded)" ]

/-- One input object's structure and encoder. -/
private def inputObjectBlock (inputObject : InputObject) : List String :=
  let typeName := s!"GqlInput_{inputObject.typeName}"
  let encoderName := s!"GqlEncodeInput_{inputObject.typeName}"
  let fields := inputObject.fields.toList
  let structureLines :=
    [s!"structure {typeName} where"] ++
    fields.map (fun field => s!"  {fieldLabel field.name} : {inputFieldType field}") ++
    ["deriving Repr, BEq", ""]
  let encoder :=
    [s!"def {encoderName} (gqlInput : {typeName}) : Except String Json := do"
    , "  let mut gqlMembers : Array (String × Json) := #[]"] ++
    fields.flatMap encodeInputField ++
    ["  return Json.mkObj gqlMembers.toList", ""]
  structureLines ++ encoder

/-! ## Shared helpers and shared declarations -/

/-- The presence type used for an omittable variable and a conditional field. -/
private def presenceType : List String :=
  [ "/-- A value the request may omit, kept apart from a present value. -/"
  , "inductive GqlPresence (α : Type) where"
  , "  | omitted"
  , "  | present (value : α)"
  , "deriving Repr, BEq"
  , "" ]

/-- The decoder for a conditional field: an absent member is omitted, and a present member is
decoded through the regular field helper. -/
private def presenceDecoder : List String :=
  [ "def GqlDecodePresent (gqlName : String) (gqlDecode : Json → Except DecodeError α)"
  , "    (gqlJson : Json) : Except DecodeError (GqlPresence α) :="
  , "  match gqlJson with"
  , "  | .obj _ =>"
  , "    match member? gqlJson gqlName with"
  , "    | none => .ok .omitted"
  , "    | some _ => (field gqlName gqlDecode gqlJson).map .present"
  , "  | _ => .error { path := #[PathSegment.field gqlName],"
  , "                  message := s!\"expected an object at member {gqlName}\" }"
  , "" ]

/-- The list decoder: every element decodes through its own shape, and a failure from an element
is prefixed with that element's index. -/
private def arrayDecoder : List String :=
  [ "def GqlDecodeArray (gqlDecode : Json → Except DecodeError α) (gqlJson : Json) :"
  , "    Except DecodeError (Array α) := do"
  , "  let gqlValues ← asArray gqlJson"
  , "  gqlValues.mapIdxM fun gqlIndex gqlValue =>"
  , "    (gqlDecode gqlValue).mapError fun gqlError =>"
  , "      { gqlError with path := #[PathSegment.index gqlIndex] ++ gqlError.path }"
  , "" ]

/-- The list encoder: every element encodes through its own encoder, so an element refusal
propagates unchanged as the list's refusal. -/
private def arrayEncoder : List String :=
  [ "def GqlEncodeArray (gqlEncode : α → Except String Json) (gqlValues : Array α) :"
  , "    Except String Json := do"
  , "  let gqlEncoded ← gqlValues.mapM gqlEncode"
  , "  return Json.arr gqlEncoded"
  , "" ]

/-- The `Float` response decoder. -/
private def floatDecoder : List String :=
  [ "def GqlDecodeFloat (gqlJson : Json) : Except DecodeError Float :="
  , "  match gqlJson.getNum? with"
  , "  | .ok gqlNumber => .ok gqlNumber.toFloat"
  , "  | .error gqlMessage => .error { message := gqlMessage }"
  , "" ]

/-- The `Float` variable encoder. A non-finite value has no JSON number form, so encoding is a
failure rather than a silent substitution. -/
private def floatEncoder : List String :=
  [ "def GqlEncodeFloat (gqlValue : Float) : Except String Json :="
  , "  match JsonNumber.fromFloat? gqlValue with"
  , "  | .inl gqlMessage => .error gqlMessage"
  , "  | .inr gqlNumber => .ok (Json.num gqlNumber)"
  , "" ]

/-- The public helpers every vocabulary module carries. -/
private def helperBlocks : List String :=
  presenceType ++ presenceDecoder ++ arrayDecoder ++ arrayEncoder ++ floatDecoder ++ floatEncoder

/-- One mapped custom scalar's alias, decoder, and encoder in the vocabulary namespace. -/
private def mappedScalarBlock (mapping : ScalarMapping) : List String :=
  let typeName := scalarLeanTypeName mapping.name
  [ s!"abbrev {typeName} := {mapping.leanType}"
  , s!"def {scalarDecoderName mapping.name} : Json → Except DecodeError {typeName} := {mapping.decoder}"
  , s!"def {scalarEncoderName mapping.name} : {typeName} → Except String Json := {mapping.encoder}"
  , "" ]

/-- The largest number of constructors a normal enum inductive may declare: the declared values
plus the open-output `other` constructor. Above this count Lean refuses the inductive, so the
enum is rendered as a string-wrapper structure instead. -/
private def enumConstructorLimit : Nat := 244

/-- One enum's string-wrapper structure, `Values` constants, decoder, and encoder used when the
enum's emitted constructor count exceeds the Lean inductive limit. The structure carries the
raw GraphQL value; the decoder accepts any JSON string as a raw value; the encoder accepts only
declared raw values and refuses any other with a diagnostic. -/
private def wrappedEnumBlock (enum : EnumType) : List String :=
  let typeName := enum.leanType
  let structureLines :=
    [s!"structure {typeName} where"
    , "  raw : String"
    , "deriving Repr, BEq"
    , ""]
  let valueConstant (value : String) : String :=
    "def " ++ escapedConstructorName value ++ " : " ++ typeName ++
      " := { raw := " ++ stringLiteral value ++ " }"
  let constantsLines :=
    [s!"namespace {typeName}.Values"]
    ++ enum.values.map valueConstant
    ++ [s!"end {typeName}.Values", ""]
  let decoderLines :=
    [s!"def GqlDecodeEnum_{enum.name} (gqlJson : Json) : Except DecodeError {typeName} := do"
    , "  let gqlText ← asString gqlJson"
    , "  return { raw := gqlText }"
    , ""]
  let encoderArm (value : String) : String :=
    s!"  | {stringLiteral value} => .ok (Json.str {stringLiteral value})"
  let encoderLines :=
    [s!"def GqlEncodeEnum_{enum.name} (gqlValue : {typeName}) : Except String Json :="
    , "  match gqlValue.raw with"]
    ++ enum.values.map encoderArm
    ++ ["  | gqlRaw => .error s!\"enum type " ++ enum.name
        ++ " has no declared value {gqlRaw}; only declared values can be encoded\"", ""]
  structureLines ++ constantsLines ++ decoderLines ++ encoderLines

/-- One enum's declaration, open output decoder, and closed input encoder. With at most
`enumConstructorLimit` emitted constructors the declaration is an inductive whose decoder maps
a declared value string to its constructor and any other string to `other`, carrying the raw
name; above the limit it is the string-wrapper structure. In both forms the encoder maps each
declared value to its exact GraphQL name and refuses any undeclared value with a diagnostic. -/
private def enumBlock (enum : EnumType) : List String :=
  if enum.values.length + 1 > enumConstructorLimit then
    wrappedEnumBlock enum
  else
    let typeName := enum.leanType
    let inductiveLines :=
      [s!"inductive {typeName} where"]
      ++ enum.values.map (fun value => s!"  | {escapedConstructorName value}")
      ++ ["  | other (raw : String)", "deriving Repr, BEq", ""]
    let decoderArm (value : String) : String :=
      s!"  | {stringLiteral value} => .ok (.{escapedConstructorName value})"
    let decoderLines :=
      [s!"def GqlDecodeEnum_{enum.name} (gqlJson : Json) : Except DecodeError {typeName} := do"
      , "  let gqlText ← asString gqlJson"
      , "  match gqlText with"]
      ++ enum.values.map decoderArm
      ++ ["  | gqlOther => .ok (.other gqlOther)", ""]
    let encoderArm (value : String) : String :=
      s!"  | .{escapedConstructorName value} => .ok (Json.str {stringLiteral value})"
    let encoderLines :=
      [s!"def GqlEncodeEnum_{enum.name} (gqlValue : {typeName}) : Except String Json :="
      , "  match gqlValue with"]
      ++ enum.values.map encoderArm
      ++ ["  | .other gqlRaw => .error s!\"enum type " ++ enum.name
          ++ " has no declared value {gqlRaw}; only declared values can be encoded\"", ""]
    inductiveLines ++ decoderLines ++ encoderLines

/-! ## Collection and deterministic ordering -/

/-- Whether `a` sorts before `b` by string comparison. -/
private def stringLess (a b : String) : Bool :=
  match compare a b with
  | .lt => true
  | _ => false

/-- Insert an item into a list ordered by `less`. -/
private def insertBy {α : Type} (less : α → α → Bool) (item : α) : List α → List α
  | [] => [item]
  | head :: tail =>
    if less item head then item :: head :: tail
    else head :: insertBy less item tail

/-- Sort items by `less`, keeping the sort stable for equal keys. -/
private def sortBy {α : Type} (less : α → α → Bool) (items : List α) : List α :=
  items.foldl (fun sorted item => insertBy less item sorted) []

/-- Deduplicate items by a string key, keeping first-seen order. -/
private def uniqueBy {α : Type} (key : α → String) (items : List α) : List α :=
  items.foldl (fun kept item =>
    if kept.any (fun existing => key existing == key item) then kept else kept ++ [item]) []

/-- Pick the lexicographically first definition by type name. -/
private def pickFirstByName (definitions : List InputObject) : Option InputObject :=
  definitions.foldl (fun best definition =>
    match best with
    | none => some definition
    | some current =>
      if stringLess definition.typeName current.typeName then some definition else best) none

/-- The input-object type names an input type references directly. -/
private partial def inputTypeObjectNames : InputType → List String
  | .scalar _ => []
  | .inputObject typeName => [typeName]
  | .list element => inputTypeObjectNames element
  | .nullable inner => inputTypeObjectNames inner

/-- The distinct input-object type names one input object's fields reference. -/
private def inputObjectDependencies (definition : InputObject) : List String :=
  let names := definition.fields.toList.flatMap fun field =>
    inputTypeObjectNames field.inputType
  names.foldl (fun kept name => if kept.contains name then kept else kept ++ [name]) []

/-- Order input objects so every dependency precedes the definition that names it, breaking
ties by GraphQL type name. -/
private partial def orderInputObjectsGo (fuel : Nat) (remaining : List InputObject)
    (emitted : List String) : Except String (List InputObject) :=
  match fuel with
  | 0 => .error "input object types are recursive; recursive input objects are not supported"
  | fuel + 1 =>
    match remaining with
    | [] => .ok []
    | _ =>
      let ready := remaining.filter fun definition =>
        (inputObjectDependencies definition).all fun dependency => emitted.contains dependency
      match pickFirstByName ready with
      | none =>
        .error "input object types are recursive; recursive input objects are not supported"
      | some chosen =>
        let rest := remaining.filter fun definition =>
          definition.typeName != chosen.typeName
        match orderInputObjectsGo fuel rest (emitted ++ [chosen.typeName]) with
        | .error message => .error message
        | .ok tail => .ok (chosen :: tail)

/-- Order a complete set of input-object definitions in dependency order. -/
private def orderInputObjects (definitions : List InputObject) :
    Except String (List InputObject) :=
  let names := definitions.map fun definition => definition.typeName
  let complete := definitions.all fun definition =>
    (inputObjectDependencies definition).all fun dependency => names.contains dependency
  if !complete then
    .error "an input object definition references an input object type absent from the vocabulary"
  else
    orderInputObjectsGo (definitions.length + 1) definitions []

/-- The mapped custom scalars a schema declares that the caller's mapping spec provides. -/
private def schemaMappedScalars (schema : Schema) (mappings : List ScalarMapping) :
    List ScalarMapping :=
  let candidates := mappings.filter fun mapping =>
    let builtin := match ScalarKind.ofTypeName? mapping.name with
      | none => false
      | some _ => true
    !builtin &&
      match schema.findType mapping.name with
      | some (.scalar _) => true
      | _ => false
  sortBy (fun a b => stringLess a.name b.name)
    (uniqueBy (fun mapping => mapping.name) candidates)

/-- Every enum a schema declares, sorted by GraphQL name. -/
private def schemaEnums (schema : Schema) : List EnumType :=
  let candidates := schema.types.filterMap fun definition =>
    match definition with
    | .enum enum =>
      some { name := enum.name, values := enum.values.map fun value => value.name }
    | _ => none
  sortBy (fun a b => stringLess a.name b.name)
    (uniqueBy (fun enum => enum.name) candidates)

/-- Every input object a schema declares, built in dependency order and sorted deterministically. -/
private def schemaInputObjects (schema : Schema) (mappings : List ScalarMapping) :
    Except String (List InputObject) := do
  let built ← buildSchemaInputObjects schema mappings
  orderInputObjects built.toList

/-- The enum types an output shape mentions. -/
private partial def shapeEnums : OutputShape → List EnumType
  | .enum definition => [definition]
  | .array element => shapeEnums element
  | .nullable inner => shapeEnums inner
  | _ => []

/-- The mapped custom scalars an output shape mentions. -/
private partial def shapeMappings : OutputShape → List ScalarMapping
  | .customScalar mapping => [mapping]
  | .array element => shapeMappings element
  | .nullable inner => shapeMappings inner
  | _ => []

/-- The enum types an input type mentions directly. -/
private partial def inputTypeEnums : InputType → List EnumType
  | .scalar (.enum definition) => [definition]
  | .list element => inputTypeEnums element
  | .nullable inner => inputTypeEnums inner
  | _ => []

/-- The mapped custom scalars an input type mentions directly. -/
private partial def inputTypeMappings : InputType → List ScalarMapping
  | .scalar (.custom mapping) => [mapping]
  | .list element => inputTypeMappings element
  | .nullable inner => inputTypeMappings inner
  | _ => []

/-- The enums an operation reaches through output shapes, variables, and input-object fields. -/
private def operationEnums (operation : TypedOperation) : List EnumType :=
  let outputEnums := operation.objects.toList.flatMap fun object =>
    object.fields.toList.flatMap fun field => shapeEnums field.shape
  let variableEnums := operation.variables.toList.flatMap fun input =>
    inputTypeEnums input.inputType
  let inputObjectEnums := operation.inputObjects.toList.flatMap fun inputObject =>
    inputObject.fields.toList.flatMap fun field => inputTypeEnums field.inputType
  outputEnums ++ variableEnums ++ inputObjectEnums

/-- The mapped custom scalars an operation reaches through output shapes, variables, and
input-object fields. -/
private def operationMappings (operation : TypedOperation) : List ScalarMapping :=
  let outputMappings := operation.objects.toList.flatMap fun object =>
    object.fields.toList.flatMap fun field => shapeMappings field.shape
  let variableMappings := operation.variables.toList.flatMap fun input =>
    inputTypeMappings input.inputType
  let inputObjectMappings := operation.inputObjects.toList.flatMap fun inputObject =>
    inputObject.fields.toList.flatMap fun field => inputTypeMappings field.inputType
  outputMappings ++ variableMappings ++ inputObjectMappings

/-- The union of the operations' input-object definitions, deduplicated by type name. -/
private def mergeInputObjects (operations : List TypedOperation) : List InputObject :=
  operations.foldl (fun accumulated operation =>
    operation.inputObjects.toList.foldl (fun kept inputObject =>
      if kept.any (fun existing => existing.typeName == inputObject.typeName) then kept
      else kept ++ [inputObject]) accumulated) []

/-! ## Module rendering -/

/-- The vocabulary module header: imports, doc comment, namespace, and the opens the shared
declarations need. `importModules` are already sorted and deduplicated. -/
private def vocabularyHeader (vocabularyModule : String)
    (importModules : List String) : List String :=
  [ "import GraphQL.Response" ] ++
  importModules.map (fun moduleName => s!"import {moduleName}") ++
  [ ""
  , "/-!"
  , "Shared schema vocabulary generated from a pinned schema. Regenerate with the codegen"
  , "executable; do not edit this file by hand."
  , "-/"
  , ""
  , s!"namespace {vocabularyModule}"
  , ""
  , "open Lean (Json JsonNumber)"
  , "open GraphQL.Response"
  , "" ]

/-- Render the shared schema vocabulary module. Non-empty `operations` limits emission to the
enums, input objects, and mapped custom scalars reachable from those operations; an empty list
requests schema-wide emission. Refuses recursive input objects and unmapped input-referenced
custom scalars with one diagnostic. -/
def renderVocabulary (vocabularyModule : String) (schema : Schema)
    (operations : List TypedOperation) (scalarMappings : List ScalarMapping) :
    Except String String := do
  validateVocabularyModule vocabularyModule
  let (mappings, enums, inputObjects) ←
    if operations.isEmpty then do
      let mappings := schemaMappedScalars schema scalarMappings
      let enums := schemaEnums schema
      let inputObjects ← schemaInputObjects schema scalarMappings
      .ok (mappings, enums, inputObjects)
    else do
      let mappings := sortBy (fun a b => stringLess a.name b.name)
        (uniqueBy (fun mapping => mapping.name)
          (operations.flatMap operationMappings))
      let enums := sortBy (fun a b => stringLess a.name b.name)
        (uniqueBy (fun enum => enum.name)
          (operations.flatMap operationEnums))
      let inputObjects ← orderInputObjects (mergeInputObjects operations)
      .ok (mappings, enums, inputObjects)
  for mapping in mappings do
    match mapping.importModule with
    | none => pure ()
    | some moduleName =>
      match validateModuleName "import" moduleName with
      | .ok () => pure ()
      | .error message =>
        .error s!"scalar mapping for {mapping.name}: {message}"
  let importModules := sortBy (fun a b => stringLess a b)
    (uniqueBy (fun moduleName => moduleName)
      ((mappings.filterMap fun mapping => mapping.importModule).filter fun moduleName =>
        moduleName != "GraphQL.Response"))
  let lines :=
    vocabularyHeader vocabularyModule importModules ++ helperBlocks ++
      mappings.flatMap mappedScalarBlock ++ enums.flatMap enumBlock ++
      inputObjects.flatMap inputObjectBlock
  let lines := match lines.reverse with
    | "" :: rest => rest.reverse
    | _ => lines
  .ok (String.intercalate "\n" lines ++ "\n")

end Codegen
