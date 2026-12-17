import SchemaModuleCheck.Harness

/-!
# `SchemaModuleCheck.C1`

Behavior-contract scenarios SM1–SM6 for the validation-facts codec `SchemaModule.Facts`:
fixture and introspection round-trips, validation agreement between the parsed and decoded
schemas, the dropped and preserved surfaces, malformed-payload refusals with `decodeOrEmpty`,
and the codec module's dependency imports.

Each scenario binds its operands to tracked fixture reads, public codec calls, and parsed
structure; no scenario reaches into private codec helpers or an external system.
-/

open SchemaModuleCheck
open GraphQL.Schema
open GraphQL.Language (Directive TypeRef Value)
open SchemaModule.Facts

namespace SchemaModuleCheck.C1

/-! ## IO and fixture helpers -/

private def withFixture (path : String) (body : String → Except String Unit) :
    IO (Except String Unit) := do
  match ← readFixture path with
  | .error message => pure (.error message)
  | .ok source => pure (body source)

private def withTwoFixtures (firstPath secondPath : String)
    (body : String → String → Except String Unit) : IO (Except String Unit) := do
  match ← readFixture firstPath with
  | .error message => pure (.error message)
  | .ok first =>
      match ← readFixture secondPath with
      | .error message => pure (.error message)
      | .ok second => pure (body first second)

/-! ## Shared structural helpers -/

private def typeKindName : TypeDefinition → String
  | .scalar _ => "SCALAR"
  | .object _ => "OBJECT"
  | .interface _ => "INTERFACE"
  | .union _ => "UNION"
  | .enum _ => "ENUM"
  | .inputObject _ => "INPUT_OBJECT"

private def typeSignature (definition : TypeDefinition) : String × String :=
  (typeKindName definition, definition.name)

private def typeDescription : TypeDefinition → Option String
  | .scalar definition => definition.description
  | .object definition => definition.description
  | .interface definition => definition.description
  | .union definition => definition.description
  | .enum definition => definition.description
  | .inputObject definition => definition.description

private def typeFields : TypeDefinition → List FieldDefinition
  | .object definition => definition.fields
  | .interface definition => definition.fields
  | _ => []

private def typeEnumValues : TypeDefinition → List EnumValueDefinition
  | .enum definition => definition.values
  | _ => []

private def typeInputFields : TypeDefinition → List InputValueDefinition
  | .inputObject definition => definition.inputFields
  | _ => []

private def findByName {α : Type} (what : String) (nameOf : α → String) (values : List α)
    (name : String) : Except String α :=
  match values.find? (fun value => nameOf value == name) with
  | some value => .ok value
  | none => .error s!"{what}: missing {name}"

private def findTypeByName (what : String) (schema : Schema) (name : String) :
    Except String TypeDefinition :=
  match schema.findType name with
  | some definition => .ok definition
  | none => .error s!"{what}: missing type {name}"

private def containsSubstring (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-! ## SM1 — fixture SDL schema facts round-trip -/

private def checkSm1 (source : String) : Except String Unit := do
  let parsed ← parseSDL "SM1 fixture schema" source
  let _ ← expectEq "SM1 fixture query root inferred" parsed.queryRoot (some "Query")
  let _ ← expectEq "SM1 fixture mutation root inferred" parsed.mutationRoot (some "Mutation")
  let _ ← expectEq "SM1 fixture subscription root absent" parsed.subscriptionRoot
    (none : Option String)
  let encoded := encodeFacts parsed
  let decoded ← decodeFacts encoded
  let _ ← expectFactsIdempotence parsed
  let _ ← expectEq "SM1 decoded query root equals parsed query root"
    decoded.queryRoot parsed.queryRoot
  let _ ← expectEq "SM1 decoded mutation root equals parsed mutation root"
    decoded.mutationRoot parsed.mutationRoot
  let _ ← expectEq "SM1 decoded subscription root equals parsed subscription root"
    decoded.subscriptionRoot parsed.subscriptionRoot
  let _ ← expectEq "SM1 decoded type names and kinds in declaration order"
    (decoded.types.map typeSignature) (parsed.types.map typeSignature)
  pure ()

/-! ## SM2 — introspection fixture schema facts round-trip -/

private def checkSm2 (jsonSource sdlSource : String) : Except String Unit := do
  let converted ← parseIntrospectionJSON "SM2 introspection fixture" jsonSource
  let _ ← expectEq "SM2 introspection fixture type count" converted.types.length 18
  let _ ← expectEq "SM2 introspection fixture query root" converted.queryRoot (some "Query")
  let _ ← expectEq "SM2 introspection fixture mutation root" converted.mutationRoot
    (some "Mutation")
  let _ ← expectEq "SM2 introspection fixture subscription root" converted.subscriptionRoot
    (some "Subscription")
  let encoded := encodeFacts converted
  let decoded ← decodeFacts encoded
  let _ ← expectFactsIdempotence converted
  let _ ← expectEq "SM2 decoded query root equals converted query root"
    decoded.queryRoot converted.queryRoot
  let _ ← expectEq "SM2 decoded mutation root equals converted mutation root"
    decoded.mutationRoot converted.mutationRoot
  let _ ← expectEq "SM2 decoded subscription root equals converted subscription root"
    decoded.subscriptionRoot converted.subscriptionRoot
  let _ ← expectEq "SM2 decoded type names and kinds in declaration order"
    (decoded.types.map typeSignature) (converted.types.map typeSignature)
  let twin ← parseSDL "SM2 SDL twin fixture" sdlSource
  let _ ← expectFactsIdempotence twin
  let twinEncoded := encodeFacts twin
  let _ ← expectEq "SM2 SDL twin facts payload equals introspection facts payload"
    twinEncoded encoded
  pure ()

/-! ## SM3 — decoded fixture facts reproduce SDL-parsed validation outcomes -/

private def expectAccepted (what : String) (schema : Schema) (source : String) :
    Except String Unit := do
  let outcome ← validateSource schema what source
  match outcome with
  | .ok () => pure ()
  | .error validationError =>
      .error s!"{what}: expected acceptance, got validation refusal {repr validationError}"

private def expectRefusedAtLayer (what : String) (schema : Schema) (source : String)
    (expectedLayer : GraphQL.Validation.ValidationLayer) : Except String Unit := do
  let outcome ← validateSource schema what source
  match outcome with
  | .error validationError =>
      expectTrue
        s!"{what}: expected {repr expectedLayer}-layer validation refusal, got {repr validationError}"
        (validationError.layer == expectedLayer)
  | .ok () =>
      .error s!"{what}: expected a validation refusal but the operation was accepted"

private def checkRefusalAgreement (what source : String) (reference candidate : Schema) :
    Except String Unit := do
  let _ ← expectSameValidation what source reference candidate
  let _ ← expectRefusedAtLayer s!"{what} (reference schema)" reference source .fields
  let _ ← expectRefusedAtLayer s!"{what} (candidate schema)" candidate source .fields
  pure ()

private def checkSm3 (source : String) : Except String Unit := do
  let parsed ← parseSDL "SM3 fixture schema" source
  let decoded ← encodeAndDecode parsed
  let validOperation := "query { user(id: \"1\") { id name nickname } }"
  let _ ← expectAccepted "SM3 valid operation (reference schema)" parsed validOperation
  let _ ← expectAccepted "SM3 valid operation (decoded schema)" decoded validOperation
  let unknownField := "query { user(id: \"1\") { missingField } }"
  let _ ← checkRefusalAgreement "SM3 unknown field" unknownField parsed decoded
  let wrongArgumentType := "query { users(first: \"ten\") { id } }"
  let _ ← checkRefusalAgreement "SM3 wrong argument type" wrongArgumentType parsed decoded
  let missingRequiredArgument := "query { event(id: \"1\") { id } }"
  let _ ← checkRefusalAgreement "SM3 missing required argument"
    missingRequiredArgument parsed decoded
  pure ()

/-! ## SM4 — descriptions, default-value contents, presence, and directive applications -/

private def checkSm4Descriptions (source : String) : Except String Unit := do
  let parsed ← parseSDL "SM4 fixture schema" source
  let decoded ← encodeAndDecode parsed
  let sourceFields := parsed.types.flatMap typeFields
  let _ ← expectTrue "SM4 positive control: fixture carries a type description"
    (parsed.types.any fun definition => (typeDescription definition).isSome)
  let _ ← expectTrue "SM4 positive control: fixture carries a field description"
    (sourceFields.any fun field => field.description.isSome)
  let _ ← expectTrue "SM4 positive control: fixture carries an argument description"
    ((sourceFields.flatMap fun field => field.arguments).any fun argument =>
      argument.description.isSome)
  let _ ← expectTrue "SM4 positive control: fixture carries an enum value description"
    ((parsed.types.flatMap typeEnumValues).any fun value => value.description.isSome)
  let _ ← expectTrue "SM4 positive control: fixture carries an input field description"
    ((parsed.types.flatMap typeInputFields).any fun field => field.description.isSome)
  let _ ← expectTrue "SM4 decoded fixture schema description dropped" decoded.description.isNone
  for definition in decoded.types do
    let _ ← expectTrue s!"SM4 decoded type {definition.name} description dropped"
      (typeDescription definition).isNone
    for field in typeFields definition do
      let _ ← expectTrue s!"SM4 decoded field {definition.name}.{field.name} description dropped"
        field.description.isNone
      for argument in field.arguments do
        let _ ← expectTrue
          s!"SM4 decoded argument {definition.name}.{field.name}({argument.name}) description dropped"
          argument.description.isNone
    for value in typeEnumValues definition do
      let _ ← expectTrue s!"SM4 decoded enum value {definition.name}.{value.name} description dropped"
        value.description.isNone
    for field in typeInputFields definition do
      let _ ← expectTrue
        s!"SM4 decoded input field {definition.name}.{field.name} description dropped"
        field.description.isNone
  for directive in decoded.directiveDefinitions do
    let _ ← expectTrue s!"SM4 decoded directive definition {directive.name} description dropped"
      directive.description.isNone
  let describedSource :=
    "\"Schema documentation.\" schema { query: Query }\n" ++
    "\"Root documentation.\" type Query { \"Field documentation.\" f(\"Argument documentation.\" a: Int): Int }\n" ++
    "\"Directive documentation.\" directive @example on FIELD\n"
  let describedParsed ← parseSDL "SM4 described schema" describedSource
  let _ ← expectTrue "SM4 positive control: source schema description present"
    describedParsed.description.isSome
  let _ ← expectTrue "SM4 positive control: source directive definition description present"
    (describedParsed.directiveDefinitions.any fun directive => directive.description.isSome)
  let describedDecoded ← encodeAndDecode describedParsed
  let _ ← expectTrue "SM4 decoded schema description dropped" describedDecoded.description.isNone
  let _ ← expectTrue "SM4 decoded directive definition description dropped"
    (describedDecoded.directiveDefinitions.all fun directive => directive.description.isNone)
  pure ()

private def combinePair (first second : Bool × Bool) : Bool × Bool :=
  (first.1 || second.1, first.2 || second.2)

private def combinePairs (pairs : List (Bool × Bool)) : Bool × Bool :=
  pairs.foldl combinePair (false, false)

private def checkDefaultPair (path : String) (source decoded : InputValueDefinition) :
    Except String (Bool × Bool) := do
  let sourceHas := source.defaultValue.isSome
  let decodedHas := decoded.defaultValue.isSome
  let _ ← expectTrue
    s!"{path}: default-value presence not preserved (source {sourceHas}, decoded {decodedHas})"
    (sourceHas == decodedHas)
  match source.defaultValue, decoded.defaultValue with
  | none, none => pure (false, true)
  | some sourceValue, some decodedValue => do
      let _ ← expectTrue
        s!"{path}: decoded default value is not the null placeholder (got {repr decodedValue})"
        (decodedValue == Value.null)
      let _ ← expectTrue s!"{path}: source written default value was reproduced"
        (decodedValue != sourceValue)
      pure (sourceValue != Value.null, false)
  | _, _ => .error s!"{path}: default-value presence differs between source and decoded"

private def checkFieldDefaults (typeName : String) (sourceFields decodedFields : List FieldDefinition) :
    Except String (Bool × Bool) := do
  let results ← sourceFields.mapM fun sourceField => do
    let decodedField ← findByName s!"type {typeName} field" (fun field => field.name)
      decodedFields sourceField.name
    let argumentResults ← sourceField.arguments.mapM fun sourceArgument => do
      let decodedArgument ←
        findByName s!"type {typeName} field {sourceField.name} argument"
          (fun argument => argument.name) decodedField.arguments sourceArgument.name
      checkDefaultPair s!"{typeName}.{sourceField.name}({sourceArgument.name})"
        sourceArgument decodedArgument
    pure (combinePairs argumentResults)
  pure (combinePairs results)

private def checkTypeDefaults (sourceType decodedType : TypeDefinition) :
    Except String (Bool × Bool) := do
  let path := sourceType.name
  match sourceType, decodedType with
  | .object sourceDefinition, .object decodedDefinition =>
      checkFieldDefaults path sourceDefinition.fields decodedDefinition.fields
  | .interface sourceDefinition, .interface decodedDefinition =>
      checkFieldDefaults path sourceDefinition.fields decodedDefinition.fields
  | .inputObject sourceDefinition, .inputObject decodedDefinition => do
      let results ← sourceDefinition.inputFields.mapM fun sourceField => do
        let decodedField ←
          findByName s!"type {path} input field" (fun field => field.name)
            decodedDefinition.inputFields sourceField.name
        checkDefaultPair s!"{path}.{sourceField.name}" sourceField decodedField
      pure (combinePairs results)
  | .scalar _, .scalar _ => pure (false, false)
  | .union _, .union _ => pure (false, false)
  | .enum _, .enum _ => pure (false, false)
  | _, _ => .error s!"SM4 default check: type {path} kind mismatch between source and decoded"

private def checkSm4Defaults (source : String) : Except String Unit := do
  let parsed ← parseSDL "SM4 defaults fixture schema" source
  let decoded ← encodeAndDecode parsed
  let typeResults ← parsed.types.mapM fun sourceType => do
    let decodedType ← findByName "SM4 decoded schema" (fun definition => definition.name)
      decoded.types sourceType.name
    checkTypeDefaults sourceType decodedType
  let directiveResults ← parsed.directiveDefinitions.mapM fun sourceDirective => do
    let decodedDirective ←
      findByName "SM4 decoded schema directive definitions" (fun directive => directive.name)
        decoded.directiveDefinitions sourceDirective.name
    let argumentResults ← sourceDirective.arguments.mapM fun sourceArgument => do
      let decodedArgument ←
        findByName s!"directive @{sourceDirective.name} argument" (fun argument => argument.name)
          decodedDirective.arguments sourceArgument.name
      checkDefaultPair s!"@{sourceDirective.name}({sourceArgument.name})"
        sourceArgument decodedArgument
    pure (combinePairs argumentResults)
  let totals := combinePairs (typeResults ++ directiveResults)
  let _ ← expectTrue
    "SM4 default-value presence exercised with a written non-null default value"
    totals.1
  let _ ← expectTrue "SM4 default-value presence exercised with an absent default value" totals.2
  pure ()

private def scalarDirectives (what : String) : TypeDefinition → Except String (List Directive)
  | .scalar definition => .ok definition.directives
  | _ => .error s!"{what}: expected a scalar type"

private def inputObjectDirectives (what typeName : String) (schema : Schema) :
    Except String (List Directive) := do
  let definition ← findTypeByName what schema typeName
  match definition with
  | .inputObject inputObject => pure inputObject.directives
  | _ => .error s!"{what}: expected an input object type {typeName}"

private def findFieldDirectives (what typeName : String) (schema : Schema) (fieldName : String) :
    Except String (List Directive) := do
  let definition ← findTypeByName what schema typeName
  match definition with
  | .object objectDefinition => do
      let field ← findByName s!"{what} type {typeName}" (fun field => field.name)
        objectDefinition.fields fieldName
      pure field.directives
  | _ => .error s!"{what}: expected an object type {typeName}"

private def findEnumValueDirectives (what typeName valueName : String) (schema : Schema) :
    Except String (List Directive) := do
  let definition ← findTypeByName what schema typeName
  match definition with
  | .enum enumDefinition => do
      let value ← findByName s!"{what} enum {typeName}" (fun value => value.name)
        enumDefinition.values valueName
      pure value.directives
  | _ => .error s!"{what}: expected an enum type {typeName}"

private def checkSm4Directives (source : String) : Except String Unit := do
  let parsed ← parseSDL "SM4 directives fixture schema" source
  let decoded ← encodeAndDecode parsed
  let sourceTimestamp ← findTypeByName "SM4 source schema" parsed "Timestamp"
  let sourceTimestampDirectives ← scalarDirectives "SM4 source Timestamp" sourceTimestamp
  let _ ← expectTrue "SM4 positive control: source Timestamp carries @specifiedBy"
    (sourceTimestampDirectives.any fun directive => directive.name == "specifiedBy")
  let decodedTimestamp ← findTypeByName "SM4 decoded schema" decoded "Timestamp"
  let decodedTimestampDirectives ← scalarDirectives "SM4 decoded Timestamp" decodedTimestamp
  let _ ← expectTrue "SM4 decoded Timestamp directives dropped"
    decodedTimestampDirectives.isEmpty

  let sourceChoiceDirectives ← inputObjectDirectives "SM4 source schema" "ChoiceInput" parsed
  let _ ← expectTrue "SM4 positive control: source ChoiceInput carries @oneOf"
    (sourceChoiceDirectives.any fun directive => directive.name == "oneOf")
  let decodedChoiceDirectives ← inputObjectDirectives "SM4 decoded schema" "ChoiceInput" decoded
  let oneOfDirective : Directive := { name := "oneOf", arguments := [] }
  let _ ← expectBEq "SM4 decoded ChoiceInput carries @oneOf"
    decodedChoiceDirectives [oneOfDirective]

  let sourcePersonDirectives ←
    findEnumValueDirectives "SM4 source schema" "EntryKind" "PERSON" parsed
  let _ ← expectTrue "SM4 positive control: source EntryKind.PERSON carries @deprecated"
    (sourcePersonDirectives.any fun directive => directive.name == "deprecated")
  let decodedPersonDirectives ←
    findEnumValueDirectives "SM4 decoded schema" "EntryKind" "PERSON" decoded
  let _ ← expectTrue "SM4 decoded EntryKind.PERSON directives dropped"
    decodedPersonDirectives.isEmpty

  let sourceOldNameDirectives ←
    findFieldDirectives "SM4 source schema" "Category" parsed "oldName"
  let _ ← expectTrue "SM4 positive control: source Category.oldName carries @deprecated"
    (sourceOldNameDirectives.any fun directive => directive.name == "deprecated")
  let decodedOldNameDirectives ←
    findFieldDirectives "SM4 decoded schema" "Category" decoded "oldName"
  let _ ← expectTrue "SM4 decoded Category.oldName directives dropped"
    decodedOldNameDirectives.isEmpty

  let _ ← expectTrue "SM4 decoded schema directives list empty" decoded.directives.isEmpty
  let inlineSource :=
    "\"Schema docs\" schema @tag { query: Query }\n" ++
    "type Query { f: Int }\n" ++
    "directive @tag on SCHEMA\n"
  let inlineParsed ← parseSDL "SM4 schema directive source" inlineSource
  let _ ← expectTrue "SM4 positive control: source schema carries an applied directive"
    (inlineParsed.directives.any fun directive => directive.name == "tag")
  let inlineDecoded ← encodeAndDecode inlineParsed
  let _ ← expectTrue "SM4 decoded schema applied directives dropped"
    inlineDecoded.directives.isEmpty
  pure ()

private def checkSm4Invariance : Except String Unit := do
  let plainSource := "type Query { f(a: Int = 1): Int }\ntype Other { g: Int }\n"
  let describedSource :=
    "\"Root docs\" type Query {\n" ++
    "  \"field docs\" f(\"arg docs\" a: Int = 999): Int\n" ++
    "}\n" ++
    "\"Other docs\" type Other { g: Int }\n"
  let plain ← parseSDL "SM4 invariance plain schema" plainSource
  let described ← parseSDL "SM4 invariance described schema" describedSource
  let plainPayload := encodeFacts plain
  let describedPayload := encodeFacts described
  let _ ← expectEq
    "SM4 facts payload invariant under description and default-value content changes"
    describedPayload plainPayload
  let describedQuery ← findTypeByName "SM4 invariance described schema" described "Query"
  let _ ← expectTrue "SM4 invariance positive control: Query type carries a description"
    ((typeDescription describedQuery).isSome)
  let describedFields := typeFields describedQuery
  let _ ← expectTrue "SM4 invariance positive control: field carries a description"
    (describedFields.any fun field => field.description.isSome)
  let _ ← expectTrue "SM4 invariance positive control: argument carries a description"
    ((describedFields.flatMap fun field => field.arguments).any fun argument =>
      argument.description.isSome)
  let plainQuery ← findTypeByName "SM4 invariance plain schema" plain "Query"
  let plainFields := typeFields plainQuery
  let plainField ← findByName "SM4 invariance plain Query" (fun field => field.name)
    plainFields "f"
  let describedField ← findByName "SM4 invariance described Query" (fun field => field.name)
    describedFields "f"
  let plainArgument ← findByName "SM4 invariance plain Query.f" (fun argument => argument.name)
    plainField.arguments "a"
  let describedArgument ←
    findByName "SM4 invariance described Query.f" (fun argument => argument.name)
      describedField.arguments "a"
  let _ ← expectTrue "SM4 invariance positive control: default presence retained in both"
    (plainArgument.defaultValue.isSome && describedArgument.defaultValue.isSome)
  let _ ← expectTrue "SM4 invariance positive control: written default contents differ"
    (plainArgument.defaultValue != describedArgument.defaultValue)
  let noDefault ← parseSDL "SM4 no-default schema" "type Query { f(a: Int): Int }\n"
  let withDefault ← parseSDL "SM4 with-default schema" "type Query { f(a: Int = 1): Int }\n"
  let noDefaultPayload := encodeFacts noDefault
  let withDefaultPayload := encodeFacts withDefault
  let _ ← expectTrue "SM4 default-value presence changes the facts payload"
    (noDefaultPayload != withDefaultPayload)
  pure ()

/-! ## SM5 — malformed facts refusal and `decodeOrEmpty` -/

private def checkDecodeError (what payload : String) (needles : List String) :
    Except String Unit := do
  match decodeFacts payload with
  | .ok _ => .error s!"{what}: expected a decode refusal but decoding succeeded"
  | .error message =>
      for needle in needles do
        let _ ← expectTrue s!"{what}: error {repr message} should name {repr needle}"
          (containsSubstring message needle)
      pure ()

private def checkSm5 : Except String Unit := do
  let _ ← checkDecodeError "SM5 no roots line" "S\tDateTime\n"
    ["facts line 1", "roots record"]
  let _ ← checkDecodeError "SM5 unknown tag on line 2" "R\tQuery\t-\t-\nZ\tT\n"
    ["facts line 2", "unknown record tag", "Z"]
  let _ ← checkDecodeError "SM5 unclosed list type reference"
    "R\tQuery\t-\t-\nO\tQ\t-\nF\tf\t[T\t-\n"
    ["facts line 3", "missing a closing `]`"]
  let _ ← checkDecodeError "SM5 field record outside an object or interface"
    "R\tQuery\t-\t-\nF\tf\tInt\t-\n"
    ["facts line 2", "`F` field record", "outside an object or interface"]

  let empty := decodeOrEmpty "S\tDateTime\n"
  let _ ← expectTrue "SM5 decodeOrEmpty malformed payload types empty" empty.types.isEmpty
  let _ ← expectEq "SM5 decodeOrEmpty malformed payload query root"
    empty.queryRoot (none : Option String)
  let _ ← expectEq "SM5 decodeOrEmpty malformed payload mutation root"
    empty.mutationRoot (none : Option String)
  let _ ← expectEq "SM5 decodeOrEmpty malformed payload subscription root"
    empty.subscriptionRoot (none : Option String)
  let _ ← expectTrue "SM5 decodeOrEmpty malformed payload directives empty"
    empty.directives.isEmpty
  let _ ← expectTrue "SM5 decodeOrEmpty malformed payload directive definitions empty"
    empty.directiveDefinitions.isEmpty

  let valid := "R\tQuery\t-\t-\nS\tDateTime\n"
  match decodeFacts valid with
  | .error message => .error s!"SM5 control: valid minimal payload refused: {message}"
  | .ok decoded => do
      let _ ← expectEq "SM5 control valid payload type count" decoded.types.length 1
      let _ ← match decoded.types with
        | [definition] =>
            match definition with
            | .scalar scalar =>
                expectEq "SM5 control valid payload scalar name" scalar.name "DateTime"
            | _ => .error s!"SM5 control: expected one scalar type, got {repr decoded.types}"
        | _ => .error s!"SM5 control: expected one scalar type, got {repr decoded.types}"
      let _ ← expectEq "SM5 control valid payload query root"
        decoded.queryRoot (some "Query")
      let orEmpty := decodeOrEmpty valid
      let _ ← expectBEq "SM5 decodeOrEmpty valid payload returns decoded schema"
        orEmpty decoded
      let _ ← expectEq "SM5 decodeOrEmpty valid payload type count"
        orEmpty.types.length 1
      pure ()

/-! ## SM6 — the codec module carries no `Lean` meta import -/

private def checkSm6 (source : String) : Except String Unit := do
  let imports := (source.splitOn "\n").filter fun line => line.startsWith "import "
  let _ ← expectTrue "SM6 codec module declares at least one import" (!imports.isEmpty)
  let _ ← expectTrue "SM6 positive control: import GraphQL.Schema.Type is present"
    (imports.contains "import GraphQL.Schema.Type")
  for line in imports do
    let module := (line.drop "import ".length).trimAscii.toString
    let _ ← expectTrue
      s!"SM6 import {repr line} is under GraphQL. (observed module {repr module})"
      (module.startsWith "GraphQL.")
    let _ ← expectTrue s!"SM6 import {repr line} names no Lean meta module"
      (module != "Lean" && !(module.startsWith "Lean."))
  pure ()

/-! ## Case list -/

/-- The C1 scenario cases, one per SM heading (SM4 exercises its four observable outcomes as
separate cases). -/
def cases : IO (Array CaseResult) := do
  let sm1 ← runCase "SM1 fixture SDL schema facts round-trip"
    (withFixture fixtureSchemaPath checkSm1)
  let sm2 ← runCase "SM2 introspection fixture schema facts round-trip"
    (withTwoFixtures serviceNeutralIntrospectionPath serviceNeutralSDLPath checkSm2)
  let sm3 ← runCase "SM3 decoded fixture facts reproduce SDL-parsed validation outcomes"
    (withFixture fixtureSchemaPath checkSm3)
  let sm4Descriptions ← runCase "SM4.1 descriptions dropped from decoded schema"
    (withFixture serviceNeutralSDLPath checkSm4Descriptions)
  let sm4Defaults ← runCase "SM4.2 default-value presence preserved and contents dropped"
    (withFixture serviceNeutralSDLPath checkSm4Defaults)
  let sm4Directives ← runCase "SM4.3 @oneOf preserved and other applied directives dropped"
    (withFixture serviceNeutralSDLPath checkSm4Directives)
  let sm4Invariance :=
    pureCase "SM4.4 facts payload invariant under descriptions and default contents"
      checkSm4Invariance
  let sm5 := pureCase "SM5 malformed facts refused and decodeOrEmpty" checkSm5
  let sm6 ← runCase "SM6 codec module carries no Lean meta import"
    (withFixture "meta/SchemaModule/Facts.lean" checkSm6)
  pure #[sm1, sm2, sm3, sm4Descriptions, sm4Defaults, sm4Directives, sm4Invariance, sm5, sm6]

end SchemaModuleCheck.C1
