import GraphQL.Schema.SDL

/-!
# Schema SDL parser checks

Actor: a downstream Lean consumer parsing SDL.

Boundary: the public `GraphQL.Schema.SDL.parse`.

Most cases supply grammar-valid SDL to `parse` and observe the returned `Schema`: explicit and
defaulted root operation types, every base type definition, descriptions, nested type
references, default literals, attached directive applications, declared order, and built-in
scalar references. The empty document is refused, because a document holds at least one
definition, and the built-in scalar and directive definitions the source omits are absent from
the returned model. One case reads the tracked service-neutral fixture and parses exactly the
source it contains. Malformed-source cases observe the returned `ParseError`: the
structural-conflict cases assert only that parsing is refused, while the syntax, lexical, and
extension cases assert the reported `ParseError.position` line and column. The parser is pure
and deterministic; no clock or network is involved, and the only file read is the tracked local
fixture. Every case runs, and the process exits nonzero only after all of them have reported.
-/

open GraphQL.Schema
open GraphQL.Language (Directive TypeRef Value)

/-! ## Shared helpers -/

/-- Parse a source and report the route's refusal as the case's failure. -/
private def parseSource (what source : String) : Except String Schema :=
  match SDL.parse source with
  | .error error =>
      .error s!"{what}: SDL.parse refused the source: {error.message} at \
        line {error.position.line}, column {error.position.column}"
  | .ok schema => .ok schema

/-- Assert equality for a type with decidable equality. -/
private def expectEq {α : Type} [DecidableEq α] [Repr α]
    (what : String) (actual expected : α) : Except String Unit :=
  if actual = expected then .ok ()
  else .error s!"{what}: observed {repr actual}, expected {repr expected}"

/-- Assert equality for a type with boolean equality. -/
private def expectBEq {α : Type} [BEq α] [Repr α]
    (what : String) (actual expected : α) : Except String Unit :=
  if actual == expected then .ok ()
  else .error s!"{what}: observed {repr actual}, expected {repr expected}"

/-- Retrieve a declared type definition, failing when the name is absent. -/
private def requireType (schema : Schema) (name : String) : Except String TypeDefinition :=
  match schema.findType name with
  | some definition => .ok definition
  | none => .error s!"the parsed schema declares no type named {name}"

/-- Retrieve a declared field definition, failing when the name is absent. -/
private def findField (fields : List FieldDefinition) (name : String) :
    Except String FieldDefinition :=
  match fields.find? (fun field => field.name == name) with
  | some field => .ok field
  | none => .error s!"the definition declares no field named {name}"

/-- Retrieve a declared input value definition, failing when the name is absent. -/
private def findInputValue (values : List InputValueDefinition) (name : String) :
    Except String InputValueDefinition :=
  match values.find? (fun value => value.name == name) with
  | some value => .ok value
  | none => .error s!"the definition declares no input value named {name}"

/-- Retrieve a declared enum value definition, failing when the name is absent. -/
private def findEnumValue (values : List EnumValueDefinition) (name : String) :
    Except String EnumValueDefinition :=
  match values.find? (fun value => value.name == name) with
  | some value => .ok value
  | none => .error s!"the enum declares no value named {name}"

/-- Retrieve a declared directive definition, failing when the name is absent. -/
private def requireDirectiveDefinition (schema : Schema) (name : String) :
    Except String DirectiveDefinition :=
  match schema.findDirectiveDefinition name with
  | some definition => .ok definition
  | none => .error s!"the parsed schema declares no directive definition named {name}"

/-- Assert that a type definition is present. -/
private def expectPresent (schema : Schema) (name : String) : Except String Unit :=
  match schema.findType name with
  | some _ => .ok ()
  | none => .error s!"the parsed schema does not declare the source type {name}"

/-- Assert that no type definition is declared under a built-in name. -/
private def expectTypeAbsent (schema : Schema) (name : String) : Except String Unit :=
  match schema.findType name with
  | none => .ok ()
  | some definition =>
      .error s!"the parsed schema declares {repr definition}, but the source declares no {name}"

/-- Assert that no directive definition is declared under a built-in name. -/
private def expectDirectiveDefinitionAbsent (schema : Schema) (name : String) :
    Except String Unit :=
  match schema.findDirectiveDefinition name with
  | none => .ok ()
  | some definition =>
      .error s!"the parsed schema declares the directive definition {repr definition}, \
        but the source declares no {name}"

/-- Assert that a declaration carries the source description. -/
private def expectDescription (what : String) (actual : Option String) (expected : String) :
    Except String Unit :=
  expectEq what actual (some expected)

/-! ## Roots -/

/-- The grammar-valid schema definition naming every root operation type. -/
private def explicitRootSource : String :=
  "schema { query: RootQuery mutation: RootMutation subscription: RootSubscription }"

/-- The consumer parses the source and observes the schema's root operation type names. -/
private def checkExplicitRoots : Except String Unit :=
  match SDL.parse explicitRootSource with
  | .error error =>
      .error s!"SDL.parse refused the grammar-valid schema definition: {error.message} at \
        line {error.position.line}, column {error.position.column}"
  | .ok schema =>
      let actual := (schema.queryRoot, schema.mutationRoot, schema.subscriptionRoot)
      let expected := (some "RootQuery", some "RootMutation", some "RootSubscription")
      if actual == expected then .ok ()
      else .error s!"the parsed schema binds the roots to {repr actual}, expected {repr expected}"

/-- The consumer parses the empty source and observes a refusal. -/
private def checkEmptyDocument : Except String Unit :=
  match SDL.parse "" with
  | .error _ => .ok ()
  | .ok _ => .error "SDL.parse accepted the empty document, expected a ParseError"

/-- The consumer parses source with no schema definition and observes the inferred roots. -/
private def checkDefaultRoots : Except String Unit := do
  let schema ← parseSource "a document with no schema definition"
    "type Query { read: String } type Mutation { write: String } type Subscription { events: String }"
  let actual := (schema.queryRoot, schema.mutationRoot, schema.subscriptionRoot)
  expectBEq "the roots inferred from the object definitions" actual
    (some "Query", some "Mutation", some "Subscription")

/-! ## Base definitions -/

/-- The consumer parses a scalar definition and observes the scalar type. -/
private def checkScalar : Except String Unit := do
  let schema ← parseSource "a scalar definition" "scalar DateTime"
  let definition ← requireType schema "DateTime"
  match definition with
  | .scalar scalar => do
      expectEq "the scalar's name" scalar.name "DateTime"
      expectEq "the declared type count" schema.types.length 1
  | other => .error s!"the DateTime type is {repr other}, expected a scalar type definition"

/-- The consumer parses an object definition and observes its interfaces and field. -/
private def checkObject : Except String Unit := do
  let schema ← parseSource "an object definition"
    "type User implements & Node { id: Identifier }"
  let definition ← requireType schema "User"
  match definition with
  | .object user => do
      expectEq "the implemented interface names" user.interfaces ["Node"]
      let field ← findField user.fields "id"
      expectEq "the id field's type reference" field.typeRef (.named "Identifier")
  | other => .error s!"the User type is {repr other}, expected an object type definition"

/-- The consumer parses an interface definition and observes its field. -/
private def checkInterface : Except String Unit := do
  let schema ← parseSource "an interface definition" "interface Node { id: Identifier }"
  let definition ← requireType schema "Node"
  match definition with
  | .interface node => do
      let field ← findField node.fields "id"
      expectEq "the id field's type reference" field.typeRef (.named "Identifier")
  | other => .error s!"the Node type is {repr other}, expected an interface type definition"

/-- The consumer parses a union definition and observes its members. -/
private def checkUnion : Except String Unit := do
  let schema ← parseSource "a union definition" "union SearchResult = | User | Photo"
  let definition ← requireType schema "SearchResult"
  match definition with
  | .union union =>
      expectEq "the union's member names" union.members ["User", "Photo"]
  | other => .error s!"the SearchResult type is {repr other}, expected a union type definition"

/-- The consumer parses an enum definition and observes its values. -/
private def checkEnum : Except String Unit := do
  let schema ← parseSource "an enum definition" "enum Color { RED GREEN }"
  let definition ← requireType schema "Color"
  match definition with
  | .enum color =>
      expectEq "the enum's value names" (color.values.map (fun value => value.name))
        ["RED", "GREEN"]
  | other => .error s!"the Color type is {repr other}, expected an enum type definition"

/-- The consumer parses an input-object definition and observes its input field. -/
private def checkInput : Except String Unit := do
  let schema ← parseSource "an input-object definition" "input Filter { term: SearchText }"
  let definition ← requireType schema "Filter"
  match definition with
  | .inputObject filter => do
      let field ← findInputValue filter.inputFields "term"
      expectEq "the term input field's type reference" field.typeRef (.named "SearchText")
  | other => .error s!"the Filter type is {repr other}, expected an input-object type definition"

/-- The consumer parses a directive definition and observes all of its locations. -/
private def checkDirectiveDefinition : Except String Unit := do
  let schema ← parseSource "a directive definition"
    "directive @allLocations on QUERY | MUTATION | SUBSCRIPTION | FIELD | FRAGMENT_DEFINITION | \
     FRAGMENT_SPREAD | INLINE_FRAGMENT | VARIABLE_DEFINITION | SCHEMA | SCALAR | OBJECT | \
     FIELD_DEFINITION | ARGUMENT_DEFINITION | INTERFACE | UNION | ENUM | ENUM_VALUE | \
     INPUT_OBJECT | INPUT_FIELD_DEFINITION | DIRECTIVE_DEFINITION"
  expectEq "the declared directive-definition count" schema.directiveDefinitions.length 1
  let definition ← requireDirectiveDefinition schema "allLocations"
  expectEq "the directive's name" definition.name "allLocations"
  expectEq "the declared locations" definition.locations
    [ .query, .mutation, .subscription, .field, .fragmentDefinition, .fragmentSpread
    , .inlineFragment, .variableDefinition, .schema, .scalar, .object, .fieldDefinition
    , .argumentDefinition, .interface, .union, .enum, .enumValue, .inputObject
    , .inputFieldDefinition, .directiveDefinition ]

/-! ## Preservation -/

/-- The consumer parses described declarations and observes each description in its field. -/
private def checkDescriptions : Except String Unit := do
  let schema ← parseSource "descriptions on every declaration" "\"scalar docs\" scalar LocalScalar \"interface docs\" interface Node { id: Identifier } \"union docs\" union SearchResult = User | Photo \"schema docs\" schema { query: Root } \"root docs\" type Root { \"field docs\" lookup(\"argument docs\" limit: Int): Result } \"input docs\" input Params { \"input field docs\" token: Text } \"enum docs\" enum Mode { \"enum value docs\" QUICK } \"directive docs\" directive @mark(\"directive argument docs\" label: String) on FIELD_DEFINITION"
  expectDescription "the schema's description" schema.description "schema docs"
  let scalarDefinition ← requireType schema "LocalScalar"
  match scalarDefinition with
  | .scalar scalar =>
      expectDescription "the LocalScalar scalar's description" scalar.description "scalar docs"
  | other => .error s!"LocalScalar is {repr other}, expected a scalar type definition"
  let interfaceDefinition ← requireType schema "Node"
  match interfaceDefinition with
  | .interface node =>
      expectDescription "the Node interface's description" node.description "interface docs"
  | other => .error s!"Node is {repr other}, expected an interface type definition"
  let unionDefinition ← requireType schema "SearchResult"
  match unionDefinition with
  | .union union =>
      expectDescription "the SearchResult union's description" union.description "union docs"
  | other => .error s!"SearchResult is {repr other}, expected a union type definition"
  let rootDefinition ← requireType schema "Root"
  match rootDefinition with
  | .object root => do
      expectDescription "the Root type's description" root.description "root docs"
      let field ← findField root.fields "lookup"
      expectDescription "the lookup field's description" field.description "field docs"
      let argument ← findInputValue field.arguments "limit"
      expectDescription "the limit argument's description" argument.description "argument docs"
  | other => .error s!"Root is {repr other}, expected an object type definition"
  let paramsDefinition ← requireType schema "Params"
  match paramsDefinition with
  | .inputObject params => do
      expectDescription "the Params type's description" params.description "input docs"
      let field ← findInputValue params.inputFields "token"
      expectDescription "the token input field's description" field.description "input field docs"
  | other => .error s!"Params is {repr other}, expected an input-object type definition"
  let modeDefinition ← requireType schema "Mode"
  match modeDefinition with
  | .enum mode => do
      expectDescription "the Mode type's description" mode.description "enum docs"
      let value ← findEnumValue mode.values "QUICK"
      expectDescription "the QUICK enum value's description" value.description "enum value docs"
  | other => .error s!"Mode is {repr other}, expected an enum type definition"
  let mark ← requireDirectiveDefinition schema "mark"
  expectDescription "the mark directive's description" mark.description "directive docs"
  let label ← findInputValue mark.arguments "label"
  expectDescription "the label argument's description" label.description "directive argument docs"

/-- The consumer parses nested type references and observes each wrapper. -/
private def checkTypeRefs : Except String Unit := do
  let schema ← parseSource "nested type references"
    "type Lookup { hits(filter: [Key!]!): [Record!]! } input Criteria { key: Key! }"
  let lookupDefinition ← requireType schema "Lookup"
  match lookupDefinition with
  | .object lookup => do
      let hits ← findField lookup.fields "hits"
      expectEq "the hits field's return type" hits.typeRef
        (.nonNull (.list (.nonNull (.named "Record"))))
      let filter ← findInputValue hits.arguments "filter"
      expectEq "the filter argument's type" filter.typeRef
        (.nonNull (.list (.nonNull (.named "Key"))))
  | other => .error s!"Lookup is {repr other}, expected an object type definition"
  let criteriaDefinition ← requireType schema "Criteria"
  match criteriaDefinition with
  | .inputObject criteria => do
      let key ← findInputValue criteria.inputFields "key"
      expectEq "the key input field's type" key.typeRef (.nonNull (.named "Key"))
  | other => .error s!"Criteria is {repr other}, expected an input-object type definition"

/-- The consumer parses defaults at each input-value site and observes each literal. -/
private def checkDefaults : Except String Unit := do
  let schema ← parseSource "default literals at each input-value site"
    "directive @limit(count: Int = 5) on FIELD_DEFINITION input Options { enabled: Boolean = true } type Query { items(count: Int = 2): [Item!]! }"
  let limit ← requireDirectiveDefinition schema "limit"
  let count ← findInputValue limit.arguments "count"
  expectBEq "the limit directive's count default" count.defaultValue (some (.int "5"))
  let optionsDefinition ← requireType schema "Options"
  match optionsDefinition with
  | .inputObject options => do
      let enabled ← findInputValue options.inputFields "enabled"
      expectBEq "the enabled input field's default" enabled.defaultValue (some (.boolean true))
  | other => .error s!"Options is {repr other}, expected an input-object type definition"
  let queryDefinition ← requireType schema "Query"
  match queryDefinition with
  | .object query => do
      let items ← findField query.fields "items"
      let count ← findInputValue items.arguments "count"
      expectBEq "the items field's count default" count.defaultValue (some (.int "2"))
  | other => .error s!"Query is {repr other}, expected an object type definition"

/-- The consumer parses a field application and observes it bound to that field. -/
private def checkFieldDirective : Except String Unit := do
  let schema ← parseSource "an ordinary directive application"
    "type Query { item: Item @tag(code: \"from-field\") }"
  let queryDefinition ← requireType schema "Query"
  match queryDefinition with
  | .object query => do
      let item ← findField query.fields "item"
      expectBEq "the item field's applications" item.directives
        [{ name := "tag", arguments := [{ name := "code", value := .string "from-field" }] }]
  | other => .error s!"Query is {repr other}, expected an object type definition"

/-- The consumer parses applications on a directive definition and observes them in order. -/
private def checkDirectiveDefinitionApplications : Except String Unit := do
  let schema ← parseSource "applications attached to a directive definition"
    "directive @guard @tag(code: \"first\") @tag(code: \"second\") repeatable on FIELD_DEFINITION"
  let guard ← requireDirectiveDefinition schema "guard"
  expectBEq "the guard directive definition's applications" guard.directives
    [ { name := "tag", arguments := [{ name := "code", value := .string "first" }] }
    , { name := "tag", arguments := [{ name := "code", value := .string "second" }] } ]

/-- The consumer parses mixed definitions and observes the declared order of each list. -/
private def checkOrder : Except String Unit := do
  let schema ← parseSource "declared order in model lists" "scalar First scalar Second type Query { first(a: Int, b: Int): Int second: Int } input Options { first: Int second: Int } enum Rank { LOW HIGH } union Result = First | Second directive @alpha on OBJECT directive @beta on OBJECT"
  expectEq "the type order" (schema.types.map (fun definition => definition.name))
    ["First", "Second", "Query", "Options", "Rank", "Result"]
  let queryDefinition ← requireType schema "Query"
  match queryDefinition with
  | .object query => do
      expectEq "the field order" (query.fields.map (fun field => field.name))
        ["first", "second"]
      let first ← findField query.fields "first"
      expectEq "the first field's argument order" (first.arguments.map (fun argument => argument.name))
        ["a", "b"]
  | other => .error s!"Query is {repr other}, expected an object type definition"
  let optionsDefinition ← requireType schema "Options"
  match optionsDefinition with
  | .inputObject options =>
      expectEq "the input-field order" (options.inputFields.map (fun field => field.name))
        ["first", "second"]
  | other => .error s!"Options is {repr other}, expected an input-object type definition"
  let rankDefinition ← requireType schema "Rank"
  match rankDefinition with
  | .enum rank =>
      expectEq "the enum value order" (rank.values.map (fun value => value.name)) ["LOW", "HIGH"]
  | other => .error s!"Rank is {repr other}, expected an enum type definition"
  let resultDefinition ← requireType schema "Result"
  match resultDefinition with
  | .union result =>
      expectEq "the union member order" result.members ["First", "Second"]
  | other => .error s!"Result is {repr other}, expected a union type definition"
  expectEq "the directive-definition order"
    (schema.directiveDefinitions.map (fun definition => definition.name)) ["alpha", "beta"]

/-! ## Built-in scalars -/

/-- The source that references every built-in scalar in output and input positions. -/
private def builtinScalarSource : String :=
  "scalar Local type Data { s: String i: Int f: Float b: Boolean id: ID } input Filter { s: String i: Int f: Float b: Boolean id: ID }"

/-- The consumer parses built-in scalar references and observes each named reference. -/
private def checkReferences : Except String Unit := do
  let schema ← parseSource "built-in scalar references" builtinScalarSource
  let dataDefinition ← requireType schema "Data"
  match dataDefinition with
  | .object data => do
      let s ← findField data.fields "s"
      expectEq "the Data.s field's type reference" s.typeRef (.named "String")
      let i ← findField data.fields "i"
      expectEq "the Data.i field's type reference" i.typeRef (.named "Int")
      let f ← findField data.fields "f"
      expectEq "the Data.f field's type reference" f.typeRef (.named "Float")
      let b ← findField data.fields "b"
      expectEq "the Data.b field's type reference" b.typeRef (.named "Boolean")
      let id ← findField data.fields "id"
      expectEq "the Data.id field's type reference" id.typeRef (.named "ID")
  | other => .error s!"Data is {repr other}, expected an object type definition"
  let filterDefinition ← requireType schema "Filter"
  match filterDefinition with
  | .inputObject filter => do
      let s ← findInputValue filter.inputFields "s"
      expectEq "the Filter.s input field's type reference" s.typeRef (.named "String")
      let i ← findInputValue filter.inputFields "i"
      expectEq "the Filter.i input field's type reference" i.typeRef (.named "Int")
      let f ← findInputValue filter.inputFields "f"
      expectEq "the Filter.f input field's type reference" f.typeRef (.named "Float")
      let b ← findInputValue filter.inputFields "b"
      expectEq "the Filter.b input field's type reference" b.typeRef (.named "Boolean")
      let id ← findInputValue filter.inputFields "id"
      expectEq "the Filter.id input field's type reference" id.typeRef (.named "ID")
  | other => .error s!"Filter is {repr other}, expected an input-object type definition"

/-- The consumer observes that the built-in scalar references add no type definitions. -/
private def checkNoSyntheticTypes : Except String Unit := do
  let schema ← parseSource "absence of undeclared built-in scalar definitions" builtinScalarSource
  expectPresent schema "Local"
  expectTypeAbsent schema "String"
  expectTypeAbsent schema "Int"
  expectTypeAbsent schema "Float"
  expectTypeAbsent schema "Boolean"
  expectTypeAbsent schema "ID"
  expectEq "the declared type count" schema.types.length 3
  expectPresent schema "Data"
  expectPresent schema "Filter"

/-! ## Built-in directives -/

/-- The consumer parses a built-in directive application and observes it on the field. -/
private def checkApplication : Except String Unit := do
  let schema ← parseSource "a built-in directive application"
    "type Query { deprecated: String @deprecated(reason: \"Use current\") }"
  let queryDefinition ← requireType schema "Query"
  match queryDefinition with
  | .object query => do
      let field ← findField query.fields "deprecated"
      expectBEq "the deprecated field's applications" field.directives
        [{ name := "deprecated"
           arguments := [{ name := "reason", value := .string "Use current" }] }]
  | other => .error s!"Query is {repr other}, expected an object type definition"

/-- The consumer observes that omitted built-in directive definitions stay absent. -/
private def checkNoSyntheticDirectiveDefinitions : Except String Unit := do
  let schema ← parseSource "omitted built-in directive definitions"
    "directive @local on FIELD_DEFINITION"
  let definition ← requireDirectiveDefinition schema "local"
  expectEq "the local directive's name" definition.name "local"
  expectDirectiveDefinitionAbsent schema "deprecated"
  expectDirectiveDefinitionAbsent schema "specifiedBy"
  expectDirectiveDefinitionAbsent schema "oneOf"

/-! ## Extensions -/

/-- Assert that the public parser refuses the source, without pinning the refusal's message. -/
private def expectParseError (what source : String) : Except String Unit :=
  match SDL.parse source with
  | .error _ => .ok ()
  | .ok schema =>
      .error s!"{what}: SDL.parse returned a model, expected a ParseError; observed {repr schema}"

/-- The consumer parses a scalar extension and observes the folded application. -/
private def checkScalarExtension : Except String Unit := do
  let schema ← parseSource "a scalar extension" "scalar Stamp extend scalar Stamp @tag"
  expectEq "the declared type count" schema.types.length 1
  let definition ← requireType schema "Stamp"
  match definition with
  | .scalar stamp => do
      expectEq "the scalar's name" stamp.name "Stamp"
      expectBEq "the scalar's applications" stamp.directives
        [{ name := "tag", arguments := [] }]
  | other => .error s!"Stamp is {repr other}, expected a scalar type definition"

/-- The consumer parses an object extension and observes one object with the merged fields. -/
private def checkObjectExtension : Except String Unit := do
  let schema ← parseSource "an object extension"
    "type Item { first: Int } extend type Item { second: String }"
  expectEq "the declared type count" schema.types.length 1
  let definition ← requireType schema "Item"
  match definition with
  | .object item => do
      expectEq "the implemented interface names" item.interfaces []
      expectEq "the ordered field list" (item.fields.map fun field => (field.name, field.typeRef))
        [("first", .named "Int"), ("second", .named "String")]
  | other => .error s!"Item is {repr other}, expected an object type definition"

/-- The consumer parses an interface extension and observes the merged fields. -/
private def checkInterfaceExtension : Except String Unit := do
  let schema ← parseSource "an interface extension"
    "interface Node { id: ID } extend interface Node { label: String }"
  expectEq "the declared type count" schema.types.length 1
  let definition ← requireType schema "Node"
  match definition with
  | .interface node => do
      expectEq "the implemented interface names" node.interfaces []
      expectEq "the ordered field list" (node.fields.map fun field => (field.name, field.typeRef))
        [("id", .named "ID"), ("label", .named "String")]
  | other => .error s!"Node is {repr other}, expected an interface type definition"

/-- The consumer parses a union extension and observes the merged members. -/
private def checkUnionExtension : Except String Unit := do
  let schema ← parseSource "a union extension"
    "union Result = First extend union Result = Second"
  expectEq "the declared type count" schema.types.length 1
  let definition ← requireType schema "Result"
  match definition with
  | .union result => expectEq "the union's member names" result.members ["First", "Second"]
  | other => .error s!"Result is {repr other}, expected a union type definition"

/-- The consumer parses an enum extension and observes the merged values. -/
private def checkEnumExtension : Except String Unit := do
  let schema ← parseSource "an enum extension" "enum Mode { FIRST } extend enum Mode { SECOND }"
  expectEq "the declared type count" schema.types.length 1
  let definition ← requireType schema "Mode"
  match definition with
  | .enum mode =>
      expectEq "the enum's value names" (mode.values.map fun value => value.name)
        ["FIRST", "SECOND"]
  | other => .error s!"Mode is {repr other}, expected an enum type definition"

/-- The consumer parses an input-object extension and observes the merged input fields. -/
private def checkInputExtension : Except String Unit := do
  let schema ← parseSource "an input-object extension"
    "input Filter { first: Int } extend input Filter { second: String }"
  expectEq "the declared type count" schema.types.length 1
  let definition ← requireType schema "Filter"
  match definition with
  | .inputObject filter =>
      expectEq "the ordered input-field list"
        (filter.inputFields.map fun field => (field.name, field.typeRef))
        [("first", .named "Int"), ("second", .named "String")]
  | other => .error s!"Filter is {repr other}, expected an input-object type definition"

/-- The consumer parses a schema extension before its base and observes the written roots. -/
private def checkExplicitSchemaExtension : Except String Unit := do
  let schema ← parseSource "a schema extension before its base"
    "extend schema { mutation: Mutation } schema { query: Query }"
  expectEq "the parsed root operation type names"
    (schema.queryRoot, schema.mutationRoot, schema.subscriptionRoot)
    (some "Query", some "Mutation", none)

/-- The consumer parses a directive-definition extension before its base and observes the
merged applications and the base's locations. -/
private def checkDirectiveExtension : Except String Unit := do
  let schema ← parseSource "a directive-definition extension before its base"
    "extend directive @mark @tag(code: \"extension\") \
     directive @mark @tag(code: \"base\") on FIELD_DEFINITION"
  expectEq "the declared directive-definition count" schema.directiveDefinitions.length 1
  let mark ← requireDirectiveDefinition schema "mark"
  expectEq "the directive's name" mark.name "mark"
  expectEq "the directive's locations" mark.locations [.fieldDefinition]
  expectEq "the directive's repeatability" mark.repeatable false
  expectBEq "the directive definition's applications" mark.directives
    [ { name := "tag", arguments := [{ name := "code", value := .string "extension" }] }
    , { name := "tag", arguments := [{ name := "code", value := .string "base" }] } ]

/-- The consumer parses several non-conflicting extensions and observes one merged type. -/
private def checkMultipleExtensions : Except String Unit := do
  let schema ← parseSource "several non-conflicting extensions"
    "type Item { first: Int } extend type Item { second: String } \
     extend type Item { third: Boolean }"
  expectEq "the declared type count" schema.types.length 1
  let definition ← requireType schema "Item"
  match definition with
  | .object item =>
      expectEq "the ordered field list" (item.fields.map fun field => (field.name, field.typeRef))
        [("first", .named "Int"), ("second", .named "String"), ("third", .named "Boolean")]
  | other => .error s!"Item is {repr other}, expected an object type definition"

/-- The consumer parses extension-before-base contributions and observes the first source
position of each name and the source order of every merged list. -/
private def checkFirstSourceOrder : Except String Unit := do
  let schema ← parseSource "extension-before-base contributions"
    "extend type Item implements Node { first: Int } type Item implements Base { second: String } \
     extend type Item { third: Boolean } \
     extend interface Node implements Entity { first: ID } \
     interface Node implements Other { second: ID } \
     extend union Result = First union Result = Second \
     extend enum Mode { FIRST } enum Mode { SECOND } \
     extend input Filter { first: Int } input Filter { second: String } \
     extend directive @mark @tag(code: \"before\") \
     directive @mark @tag(code: \"base\") on FIELD_DEFINITION \
     extend directive @mark @tag(code: \"after\") directive @other on OBJECT"
  expectEq "the type order" (schema.types.map fun definition => definition.name)
    ["Item", "Node", "Result", "Mode", "Filter"]
  let itemDefinition ← requireType schema "Item"
  match itemDefinition with
  | .object item => do
      expectEq "the Item interface order" item.interfaces ["Node", "Base"]
      expectEq "the Item field order" (item.fields.map fun field => (field.name, field.typeRef))
        [("first", .named "Int"), ("second", .named "String"), ("third", .named "Boolean")]
  | other => .error s!"Item is {repr other}, expected an object type definition"
  let nodeDefinition ← requireType schema "Node"
  match nodeDefinition with
  | .interface node => do
      expectEq "the Node interface order" node.interfaces ["Entity", "Other"]
      expectEq "the Node field order" (node.fields.map fun field => (field.name, field.typeRef))
        [("first", .named "ID"), ("second", .named "ID")]
  | other => .error s!"Node is {repr other}, expected an interface type definition"
  let resultDefinition ← requireType schema "Result"
  match resultDefinition with
  | .union result => expectEq "the union member order" result.members ["First", "Second"]
  | other => .error s!"Result is {repr other}, expected a union type definition"
  let modeDefinition ← requireType schema "Mode"
  match modeDefinition with
  | .enum mode =>
      expectEq "the enum value order" (mode.values.map fun value => value.name)
        ["FIRST", "SECOND"]
  | other => .error s!"Mode is {repr other}, expected an enum type definition"
  let filterDefinition ← requireType schema "Filter"
  match filterDefinition with
  | .inputObject filter =>
      expectEq "the input-field order"
        (filter.inputFields.map fun field => (field.name, field.typeRef))
        [("first", .named "Int"), ("second", .named "String")]
  | other => .error s!"Filter is {repr other}, expected an input-object type definition"
  expectEq "the directive-definition order"
    (schema.directiveDefinitions.map fun definition => definition.name) ["mark", "other"]
  let mark ← requireDirectiveDefinition schema "mark"
  expectBEq "the mark directive definition's application order" mark.directives
    [ { name := "tag", arguments := [{ name := "code", value := .string "before" }] }
    , { name := "tag", arguments := [{ name := "code", value := .string "base" }] }
    , { name := "tag", arguments := [{ name := "code", value := .string "after" }] } ]

/-- The consumer parses a scalar extension before an unrelated scalar and its later base and
observes the extension's first source position and the applications in source order. -/
private def checkScalarFirstSourceOrderAndDirectives : Except String Unit := do
  let schema ← parseSource "a scalar extension before an unrelated scalar and its base"
    "extend scalar Stamp @tag(code: \"extension\") scalar Later scalar Stamp @tag(code: \"base\")"
  expectEq "the declared type order" (schema.types.map fun definition => definition.name)
    ["Stamp", "Later"]
  let definition ← requireType schema "Stamp"
  match definition with
  | .scalar stamp =>
      expectBEq "the scalar's applications" stamp.directives
        [ { name := "tag", arguments := [{ name := "code", value := .string "extension" }] }
        , { name := "tag", arguments := [{ name := "code", value := .string "base" }] } ]
  | other => .error s!"Stamp is {repr other}, expected a scalar type definition"

/-! ## Required bases and structural conflicts -/

/-- The consumer parses a type extension without a base definition and observes a refusal. -/
private def checkMissingTypeBase : Except String Unit :=
  expectParseError "a type extension without a base definition"
    "extend type Orphan { id: ID }"

/-- The consumer parses a directive extension without a base definition and observes a
refusal; no built-in directive definition supplies the base. -/
private def checkMissingDirectiveBase : Except String Unit :=
  expectParseError "a directive extension without a base definition"
    "extend directive @deprecated @tag"

/-- The consumer parses a type extension of a different kind from its base and observes a
refusal. -/
private def checkWrongKindBase : Except String Unit :=
  expectParseError "a type extension of a different kind"
    "interface Entity { id: ID } extend type Entity { label: String }"

/-- The consumer parses two base definitions of one type name and observes a refusal. -/
private def checkDuplicateTypeBases : Except String Unit :=
  expectParseError "two base definitions of one type name"
    "type Item { first: Int } type Item { second: String }"

/-- The consumer parses two base definitions of one name under different kinds and observes a
refusal. -/
private def checkDuplicateCrossKindBases : Except String Unit :=
  expectParseError "two base definitions of one name under different kinds"
    "scalar Same type Same { id: ID }"

/-- The consumer parses two base definitions of one directive name and observes a refusal. -/
private def checkDuplicateDirectiveBases : Except String Unit :=
  expectParseError "two base definitions of one directive name"
    "directive @mark on OBJECT directive @mark on FIELD_DEFINITION"

/-- The consumer parses two schema definitions with distinct root slots and observes a
refusal. -/
private def checkDuplicateSchemaBases : Except String Unit :=
  expectParseError "two schema definitions with distinct root slots"
    "schema { query: Query } extend schema { mutation: Mutation } \
     schema { subscription: Subscription }"

/-- The consumer parses the same explicit root slot twice and observes a refusal. -/
private def checkRepeatedRootSlot : Except String Unit :=
  expectParseError "one explicit root slot written twice"
    "schema { query: Query } extend schema { query: Query }"

/-- The consumer parses duplicate object fields across contributions and within one extension
and observes a refusal. -/
private def checkDuplicateObjectFields : Except String Unit :=
  expectParseError "duplicate object fields across contributions"
    "type Item { value: Int } extend type Item { value: String other: Int other: Int }"

/-- The consumer parses duplicate implemented interfaces across contributions and within one
extension and observes a refusal. -/
private def checkDuplicateObjectInterfaces : Except String Unit :=
  expectParseError "duplicate implemented interfaces on an object"
    "type Item implements Node { id: ID } \
     extend type Item implements Node & Node { extra: Int }"

/-- The consumer parses duplicate interface fields across contributions and within one
extension and observes a refusal. -/
private def checkDuplicateInterfaceFields : Except String Unit :=
  expectParseError "duplicate interface fields across contributions"
    "interface Node { id: ID } extend interface Node { id: ID extra: Int extra: Int }"

/-- The consumer parses duplicate implemented interfaces on an interface across contributions
and within one extension and observes a refusal. -/
private def checkDuplicateInterfaceInterfaces : Except String Unit :=
  expectParseError "duplicate implemented interfaces on an interface"
    "interface Node implements Entity { id: ID } \
     extend interface Node implements Entity & Entity { extra: Int }"

/-- The consumer parses duplicate union members across contributions and within one extension
and observes a refusal. -/
private def checkDuplicateUnionMembers : Except String Unit :=
  expectParseError "duplicate union members across contributions"
    "union Result = First extend union Result = First | Second | Second"

/-- The consumer parses duplicate enum values across contributions and within one extension and
observes a refusal. -/
private def checkDuplicateEnumValues : Except String Unit :=
  expectParseError "duplicate enum values across contributions"
    "enum Mode { FIRST } extend enum Mode { FIRST SECOND SECOND }"

/-- The consumer parses duplicate input fields across contributions and within one extension
and observes a refusal. -/
private def checkDuplicateInputFields : Except String Unit :=
  expectParseError "duplicate input fields across contributions"
    "input Filter { first: Int } extend input Filter { first: Int second: Int second: Int }"

/-! ## Directive preservation -/

/-- The consumer parses applications at every site and observes them preserved exactly, with
no directive-semantic validation. -/
private def checkDirectivePreservation : Except String Unit := do
  let schema ← parseSource "applications preserved without semantic validation"
    "schema @merge(detail: \"base\") { query: Query } extend schema @merge(detail: \"ext\") \
     type Query { ping: String } \
     type Item @base @once { field: String @once(code: \"first\", extra: 1) \
       @once(code: \"second\") } \
     extend type Item @ext { added: Int @ghost } \
     enum Mode @enumBase { FIRST @once } extend enum Mode @enumExt { SECOND @ghost } \
     directive @once on ENUM_VALUE directive @merge(detail: String) on SCHEMA \
     directive @base on OBJECT directive @ext on OBJECT \
     directive @enumBase on ENUM directive @enumExt on ENUM \
     directive @mark @tag(code: \"base\") on FIELD_DEFINITION \
     extend directive @mark @tag(code: \"ext\")"
  expectBEq "the schema's applications" schema.directives
    [ { name := "merge", arguments := [{ name := "detail", value := .string "base" }] }
    , { name := "merge", arguments := [{ name := "detail", value := .string "ext" }] } ]
  let itemDefinition ← requireType schema "Item"
  match itemDefinition with
  | .object item => do
      expectBEq "the Item type's applications" item.directives
        [ { name := "base", arguments := [] }
        , { name := "once", arguments := [] }
        , { name := "ext", arguments := [] } ]
      let field ← findField item.fields "field"
      expectBEq "the field's applications" field.directives
        [ { name := "once"
            arguments :=
              [ { name := "code", value := .string "first" }
              , { name := "extra", value := .int "1" } ] }
        , { name := "once", arguments := [{ name := "code", value := .string "second" }] } ]
      let added ← findField item.fields "added"
      expectBEq "the extension field's undefined application" added.directives
        [{ name := "ghost", arguments := [] }]
  | other => .error s!"Item is {repr other}, expected an object type definition"
  let modeDefinition ← requireType schema "Mode"
  match modeDefinition with
  | .enum mode => do
      expectBEq "the Mode type's applications" mode.directives
        [{ name := "enumBase", arguments := [] }, { name := "enumExt", arguments := [] }]
      let first ← findEnumValue mode.values "FIRST"
      expectBEq "the first enum value's application" first.directives
        [{ name := "once", arguments := [] }]
      let second ← findEnumValue mode.values "SECOND"
      expectBEq "the extension enum value's undefined application" second.directives
        [{ name := "ghost", arguments := [] }]
  | other => .error s!"Mode is {repr other}, expected an enum type definition"
  let mark ← requireDirectiveDefinition schema "mark"
  expectEq "the mark directive's locations" mark.locations [.fieldDefinition]
  expectBEq "the mark directive definition's applications" mark.directives
    [ { name := "tag", arguments := [{ name := "code", value := .string "base" }] }
    , { name := "tag", arguments := [{ name := "code", value := .string "ext" }] } ]

/-! ## Implicit schema roots -/

/-- The consumer parses a schema extension without root clauses over the default-named object
definitions and observes the inferred roots. -/
private def checkImplicitSchemaDefaults : Except String Unit := do
  let schema ← parseSource "a schema extension over implicit default roots"
    "extend schema @tag type Query { a: String } type Mutation { b: String } \
     type Subscription { c: String }"
  expectEq "the roots inferred for the implicit schema"
    (schema.queryRoot, schema.mutationRoot, schema.subscriptionRoot)
    (some "Query", some "Mutation", some "Subscription")

/-- The consumer parses a written extension root over an implicit schema and observes the
written root replacing its inferred value while the other inferred roots remain. -/
private def checkImplicitSchemaOverride : Except String Unit := do
  let schema ← parseSource "a written extension root over implicit default roots"
    "type Query { a: String } type Mutation { b: String } type Subscription { c: String } \
     type CustomMutation { d: String } extend schema { mutation: CustomMutation }"
  expectEq "the written mutation root over the inferred roots"
    (schema.queryRoot, schema.mutationRoot, schema.subscriptionRoot)
    (some "Query", some "CustomMutation", some "Subscription")

/-- The consumer parses a schema extension over a non-object default root name and observes a
refusal. -/
private def checkNoImplicitSchema : Except String Unit :=
  expectParseError "a schema extension without an implicit schema"
    "scalar Query extend schema @tag"

/-! ## Tracked service-neutral fixture -/

/-- The repository-relative path of the tracked service-neutral fixture. -/
private def serviceNeutralFixturePath : String :=
  "fixtures/schema/sdl/service-neutral.graphql"

/-- Assert that a declared type definition is a scalar type definition. -/
private def expectScalarKind (schema : Schema) (name : String) : Except String Unit :=
  match schema.findType name with
  | some (.scalar _) => .ok ()
  | some other => .error s!"{name} is {repr other}, expected a scalar type definition"
  | none => .error s!"the parsed schema declares no type named {name}"

/-- Assert that a declared type definition is an object type definition. -/
private def expectObjectKind (schema : Schema) (name : String) : Except String Unit :=
  match schema.findType name with
  | some (.object _) => .ok ()
  | some other => .error s!"{name} is {repr other}, expected an object type definition"
  | none => .error s!"the parsed schema declares no type named {name}"

/-- Assert that a declared type definition is an interface type definition. -/
private def expectInterfaceKind (schema : Schema) (name : String) : Except String Unit :=
  match schema.findType name with
  | some (.interface _) => .ok ()
  | some other => .error s!"{name} is {repr other}, expected an interface type definition"
  | none => .error s!"the parsed schema declares no type named {name}"

/-- Assert that a declared type definition is a union type definition. -/
private def expectUnionKind (schema : Schema) (name : String) : Except String Unit :=
  match schema.findType name with
  | some (.union _) => .ok ()
  | some other => .error s!"{name} is {repr other}, expected a union type definition"
  | none => .error s!"the parsed schema declares no type named {name}"

/-- Assert that a declared type definition is an enum type definition. -/
private def expectEnumKind (schema : Schema) (name : String) : Except String Unit :=
  match schema.findType name with
  | some (.enum _) => .ok ()
  | some other => .error s!"{name} is {repr other}, expected an enum type definition"
  | none => .error s!"the parsed schema declares no type named {name}"

/-- Assert that a declared type definition is an input-object type definition. -/
private def expectInputObjectKind (schema : Schema) (name : String) : Except String Unit :=
  match schema.findType name with
  | some (.inputObject _) => .ok ()
  | some other => .error s!"{name} is {repr other}, expected an input-object type definition"
  | none => .error s!"the parsed schema declares no type named {name}"

/-- The consumer loads the tracked service-neutral fixture, parses the exact source it reads,
and observes the model that source describes: the schema's description and roots, each type's
kind and the declared order, and the fields, defaults, members, directive definition, and
applications the source writes. -/
private def checkServiceNeutralFixture (source : String) : Except String Unit := do
  let schema ← parseSource "the tracked service-neutral fixture" source
  expectDescription "the fixture schema's description" schema.description
    "An example schema for entries, people, and categories."
  expectEq "the roots the fixture schema declares"
    (schema.queryRoot, schema.mutationRoot, schema.subscriptionRoot)
    (some "Query", some "Mutation", some "Subscription")
  expectEq "the declared type order" (schema.types.map fun definition => definition.name)
    [ "Timestamp", "Node", "Named", "PageInput", "EntryKind", "Category", "Entry", "Person"
    , "EntryPage", "Query", "Mutation", "Subscription", "SearchResult" ]
  expectEq "the declared directive-definition names"
    (schema.directiveDefinitions.map fun definition => definition.name) ["label"]
  expectScalarKind schema "Timestamp"
  expectInterfaceKind schema "Node"
  expectInterfaceKind schema "Named"
  expectInputObjectKind schema "PageInput"
  expectEnumKind schema "EntryKind"
  expectObjectKind schema "Category"
  expectObjectKind schema "Entry"
  expectObjectKind schema "Person"
  expectObjectKind schema "EntryPage"
  expectObjectKind schema "Query"
  expectObjectKind schema "Mutation"
  expectObjectKind schema "Subscription"
  expectUnionKind schema "SearchResult"
  let entryDefinition ← requireType schema "Entry"
  match entryDefinition with
  | .object entry => do
      expectEq "the Entry type's implemented interfaces" entry.interfaces ["Node", "Named"]
      expectEq "the Entry field order" (entry.fields.map fun field => field.name)
        ["id", "name", "createdAt", "category", "metadata", "summary"]
      let id ← findField entry.fields "id"
      expectEq "the Entry.id field's type reference" id.typeRef (.nonNull (.named "ID"))
      let name ← findField entry.fields "name"
      expectEq "the Entry.name field's type reference" name.typeRef
        (.nonNull (.named "String"))
      let createdAt ← findField entry.fields "createdAt"
      expectEq "the Entry.createdAt field's type reference" createdAt.typeRef
        (.nonNull (.named "Timestamp"))
      let summary ← findField entry.fields "summary"
      expectEq "the Entry.summary field's type reference" summary.typeRef (.named "String")
  | other => .error s!"Entry is {repr other}, expected an object type definition"
  let personDefinition ← requireType schema "Person"
  match personDefinition with
  | .object person => do
      let score ← findField person.fields "score"
      expectEq "the Person.score field's type reference" score.typeRef (.named "Float")
  | other => .error s!"Person is {repr other}, expected an object type definition"
  let entryPageDefinition ← requireType schema "EntryPage"
  match entryPageDefinition with
  | .object entryPage => do
      let hasNextPage ← findField entryPage.fields "hasNextPage"
      expectEq "the EntryPage.hasNextPage field's type reference" hasNextPage.typeRef
        (.nonNull (.named "Boolean"))
  | other => .error s!"EntryPage is {repr other}, expected an object type definition"
  let searchResultDefinition ← requireType schema "SearchResult"
  match searchResultDefinition with
  | .union searchResult =>
      expectEq "the SearchResult union's members" searchResult.members ["Entry", "Person"]
  | other => .error s!"SearchResult is {repr other}, expected a union type definition"
  let entryKindDefinition ← requireType schema "EntryKind"
  match entryKindDefinition with
  | .enum entryKind =>
      expectEq "the EntryKind enum's value names"
        (entryKind.values.map fun value => value.name) ["ARTICLE", "PERSON", "CATEGORY"]
  | other => .error s!"EntryKind is {repr other}, expected an enum type definition"
  let pageInputDefinition ← requireType schema "PageInput"
  match pageInputDefinition with
  | .inputObject pageInput => do
      expectEq "the PageInput input-field order"
        (pageInput.inputFields.map fun field => field.name) ["first", "after", "includeEmpty"]
      let first ← findInputValue pageInput.inputFields "first"
      expectBEq "the PageInput.first input field's default" first.defaultValue
        (some (.int "20"))
      let includeEmpty ← findInputValue pageInput.inputFields "includeEmpty"
      expectBEq "the PageInput.includeEmpty input field's default" includeEmpty.defaultValue
        (some (.boolean false))
  | other => .error s!"PageInput is {repr other}, expected an input-object type definition"
  let categoryDefinition ← requireType schema "Category"
  match categoryDefinition with
  | .object category => do
      let entries ← findField category.fields "entries"
      expectEq "the Category.entries field's return type" entries.typeRef
        (.nonNull (.list (.nonNull (.named "Entry"))))
      let page ← findInputValue entries.arguments "page"
      expectBEq "the Category.entries page argument's default" page.defaultValue
        (some (.object [("first", .int "10")]))
  | other => .error s!"Category is {repr other}, expected an object type definition"
  let label ← requireDirectiveDefinition schema "label"
  expectEq "the @label directive's repeatability" label.repeatable true
  expectEq "the @label directive's argument order"
    (label.arguments.map fun argument => argument.name) ["text", "weight"]
  let text ← findInputValue label.arguments "text"
  expectEq "the @label text argument's type reference" text.typeRef
    (.nonNull (.named "String"))
  let weight ← findInputValue label.arguments "weight"
  expectEq "the @label weight argument's type reference" weight.typeRef (.named "Int")
  expectBEq "the @label weight argument's default" weight.defaultValue (some (.int "1"))
  expectEq "the @label directive's locations" label.locations
    [ .schema, .scalar, .object, .fieldDefinition, .argumentDefinition, .interface, .union
    , .enum, .enumValue, .inputObject, .inputFieldDefinition ]
  expectBEq "the schema's applications" schema.directives
    [ { name := "label", arguments := [{ name := "text", value := .string "schema" }] }
    , { name := "label"
        arguments := [{ name := "text", value := .string "schema extension" }] } ]

/-! ## Exact parse-error positions -/

/-- Assert that the public parser refuses the source, reporting exactly the expected position. -/
private def expectParseErrorPosition (what source : String) (line column : Nat) :
    Except String Unit :=
  match SDL.parse source with
  | .ok schema =>
      .error s!"{what}: SDL.parse returned a model, expected a ParseError; observed {repr schema}"
  | .error error =>
      expectEq s!"{what}: the reported source position"
        (error.position.line, error.position.column) (line, column)

/-- The consumer parses multiline source whose missing colon makes a token after an astral
scalar unexpected and observes that token's position. -/
private def checkSyntaxPosition : Except String Unit :=
  expectParseErrorPosition "multiline syntax after an astral scalar"
    "type Query {\r\n  \"\"\"😀\"\"\" field String\r\n}" 2 17

/-- The consumer parses source with an invalid astral scalar and observes the character's
position. -/
private def checkLexicalPosition : Except String Unit :=
  expectParseErrorPosition "an invalid scalar character" "\nscalar Foo 😀" 2 12

/-- The consumer parses an empty scalar extension before a trailing comment and observes the
end-of-input position. -/
private def checkEmptyScalarExtensionPosition : Except String Unit :=
  expectParseErrorPosition "an empty scalar extension at the end of its input"
    "\nextend scalar Foo # 😀" 2 22

/-- The consumer parses an empty object extension before a trailing comment and observes the
end-of-input position. -/
private def checkEmptyObjectExtensionPosition : Except String Unit :=
  expectParseErrorPosition "an empty object extension at the end of its input"
    "\nextend type Foo # 😀" 2 20

/-- The consumer parses an empty interface extension before a trailing comment and observes
the end-of-input position. -/
private def checkEmptyInterfaceExtensionPosition : Except String Unit :=
  expectParseErrorPosition "an empty interface extension at the end of its input"
    "\nextend interface Foo # 😀" 2 25

/-- The consumer parses an empty union extension before a trailing comment and observes the
end-of-input position. -/
private def checkEmptyUnionExtensionPosition : Except String Unit :=
  expectParseErrorPosition "an empty union extension at the end of its input"
    "\nextend union Foo # 😀" 2 21

/-- The consumer parses an empty enum extension before a trailing comment and observes the
end-of-input position. -/
private def checkEmptyEnumExtensionPosition : Except String Unit :=
  expectParseErrorPosition "an empty enum extension at the end of its input"
    "\nextend enum Foo # 😀" 2 20

/-- The consumer parses an empty input-object extension before a trailing comment and observes
the end-of-input position. -/
private def checkEmptyInputExtensionPosition : Except String Unit :=
  expectParseErrorPosition "an empty input-object extension at the end of its input"
    "\nextend input Foo # 😀" 2 21

/-- The consumer parses an empty directive extension before a trailing comment and observes
the end-of-input position. -/
private def checkEmptyDirectiveExtensionPosition : Except String Unit :=
  expectParseErrorPosition "an empty directive extension at the end of its input"
    "\nextend directive @foo # 😀" 2 26

/-- The consumer parses an empty scalar extension followed by another definition and observes
the following definition's first token position. -/
private def checkEmptyScalarExtensionNextTokenPosition : Except String Unit :=
  expectParseErrorPosition "an empty scalar extension before another definition"
    "\nextend scalar Foo\nscalar Bar" 3 1

/-! ## Printed form of the tracked service-neutral fixture -/

/-- The consumer prints the schema parsed from the tracked service-neutral fixture, reparses
exactly the text the printer returned, and observes the same schema model and a printed form
that is a fixed point. -/
private def checkRoundTrip (source : String) : Except String Unit := do
  let schema ← parseSource "the tracked service-neutral fixture" source
  let printed := SDL.print schema
  let reparsed ← parseSource "the text printed from the service-neutral fixture" printed
  expectBEq "the schema reparsed from its printed text" reparsed schema
  expectEq "the printed form of the reparsed schema" (SDL.print reparsed) printed

/-- The consumer parses source that attaches two ordered applications to a directive definition
and declares all twenty locations, prints the schema, reparses exactly the returned text, and
observes the same model and a printed form that is a fixed point. -/
private def checkDirectiveDefinitionRoundTrip : Except String Unit := do
  let source : String :=
    "directive @tag(code: String!) repeatable on DIRECTIVE_DEFINITION\n" ++
    "directive @allLocations\n" ++
    "  @tag(code: \"first\")\n" ++
    "  @tag(code: \"second\")\n" ++
    "  repeatable on QUERY | MUTATION | SUBSCRIPTION | FIELD | FRAGMENT_DEFINITION | " ++
    "FRAGMENT_SPREAD | INLINE_FRAGMENT | VARIABLE_DEFINITION | SCHEMA | SCALAR | OBJECT | " ++
    "FIELD_DEFINITION | ARGUMENT_DEFINITION | INTERFACE | UNION | ENUM | ENUM_VALUE | " ++
    "INPUT_OBJECT | INPUT_FIELD_DEFINITION | DIRECTIVE_DEFINITION"
  let schema ← parseSource "a directive definition with applications and all twenty locations"
    source
  let allLocations ← requireDirectiveDefinition schema "allLocations"
  expectBEq "the allLocations directive definition's applications" allLocations.directives
    [ { name := "tag", arguments := [{ name := "code", value := .string "first" }] }
    , { name := "tag", arguments := [{ name := "code", value := .string "second" }] } ]
  expectEq "the allLocations directive definition's locations" allLocations.locations
    [ .query, .mutation, .subscription, .field, .fragmentDefinition, .fragmentSpread
    , .inlineFragment, .variableDefinition, .schema, .scalar, .object, .fieldDefinition
    , .argumentDefinition, .interface, .union, .enum, .enumValue, .inputObject
    , .inputFieldDefinition, .directiveDefinition ]
  let printed := SDL.print schema
  let reparsed ← parseSource "the text printed from the directive-definition source" printed
  expectBEq "the schema reparsed from its printed text" reparsed schema
  expectEq "the printed form of the reparsed schema" (SDL.print reparsed) printed

def main : IO Unit := do
  let serviceNeutralSource ← IO.FS.readFile serviceNeutralFixturePath
  let checks : List (String × Except String Unit) :=
    [ ("An explicit schema definition binds every declared root operation type name",
        checkExplicitRoots)
    , ("An empty document is refused", checkEmptyDocument)
    , ("A document without a schema definition infers its roots from the object definitions",
        checkDefaultRoots)
    , ("A scalar definition parses into a scalar type", checkScalar)
    , ("An object definition parses into an object type with its interfaces and field",
        checkObject)
    , ("An interface definition parses into an interface type with its field", checkInterface)
    , ("A union definition parses into a union type with its members", checkUnion)
    , ("An enum definition parses into an enum type with its values", checkEnum)
    , ("An input-object definition parses into an input-object type with its input field",
        checkInput)
    , ("A directive definition parses with all twenty locations", checkDirectiveDefinition)
    , ("Descriptions bind to their declarations", checkDescriptions)
    , ("Nested type references preserve their wrappers", checkTypeRefs)
    , ("Default literals bind at each input-value site", checkDefaults)
    , ("A field-bound directive application is preserved", checkFieldDirective)
    , ("Applications on a directive definition are preserved in order",
        checkDirectiveDefinitionApplications)
    , ("Declared order is preserved in every model list", checkOrder)
    , ("Built-in scalar references remain usable in output and input positions",
        checkReferences)
    , ("Built-in scalar references add no type definitions", checkNoSyntheticTypes)
    , ("A built-in directive application is preserved on its field", checkApplication)
    , ("Omitted built-in directive definitions stay absent",
        checkNoSyntheticDirectiveDefinitions)
    , ("A scalar extension folds into its base definition", checkScalarExtension)
    , ("An object extension folds into its base definition", checkObjectExtension)
    , ("An interface extension folds into its base definition", checkInterfaceExtension)
    , ("A union extension folds into its base definition", checkUnionExtension)
    , ("An enum extension folds into its base definition", checkEnumExtension)
    , ("An input-object extension folds into its base definition", checkInputExtension)
    , ("A schema extension contributes its written root operation type",
        checkExplicitSchemaExtension)
    , ("A directive-definition extension appends its applications to the base",
        checkDirectiveExtension)
    , ("Several non-conflicting extensions merge into one type", checkMultipleExtensions)
    , ("Extensions reserve the first source position and preserve source order",
        checkFirstSourceOrder)
    , ("A scalar extension before an unrelated scalar keeps its first position and application
        order", checkScalarFirstSourceOrderAndDirectives)
    , ("A type extension without a base definition is refused", checkMissingTypeBase)
    , ("A directive extension without a base definition is refused", checkMissingDirectiveBase)
    , ("A type extension of a different kind is refused", checkWrongKindBase)
    , ("Duplicate type base definitions are refused", checkDuplicateTypeBases)
    , ("Duplicate type bases of different kinds are refused", checkDuplicateCrossKindBases)
    , ("Duplicate directive base definitions are refused", checkDuplicateDirectiveBases)
    , ("Duplicate schema base definitions are refused", checkDuplicateSchemaBases)
    , ("A repeated explicit root operation slot is refused", checkRepeatedRootSlot)
    , ("Duplicate object fields across contributions are refused", checkDuplicateObjectFields)
    , ("Duplicate implemented interfaces are refused", checkDuplicateObjectInterfaces)
    , ("Duplicate interface fields across contributions are refused",
        checkDuplicateInterfaceFields)
    , ("Duplicate interface implementations are refused", checkDuplicateInterfaceInterfaces)
    , ("Duplicate union members across contributions are refused", checkDuplicateUnionMembers)
    , ("Duplicate enum values across contributions are refused", checkDuplicateEnumValues)
    , ("Duplicate input fields across contributions are refused", checkDuplicateInputFields)
    , ("Directive applications are preserved without semantic validation",
        checkDirectivePreservation)
    , ("An extension over an implicit default schema keeps the inferred roots",
        checkImplicitSchemaDefaults)
    , ("A written extension root replaces the inferred root", checkImplicitSchemaOverride)
    , ("An extension cannot form an implicit schema without object defaults",
        checkNoImplicitSchema)
    , ("The tracked service-neutral fixture parses into the expected model",
        checkServiceNeutralFixture serviceNeutralSource)
    , ("Multiline syntax after an astral scalar reports the unexpected token's position",
        checkSyntaxPosition)
    , ("An invalid scalar character reports its position", checkLexicalPosition)
    , ("An empty scalar extension reports the end of its input",
        checkEmptyScalarExtensionPosition)
    , ("An empty object extension reports the end of its input",
        checkEmptyObjectExtensionPosition)
    , ("An empty interface extension reports the end of its input",
        checkEmptyInterfaceExtensionPosition)
    , ("An empty union extension reports the end of its input",
        checkEmptyUnionExtensionPosition)
    , ("An empty enum extension reports the end of its input",
        checkEmptyEnumExtensionPosition)
    , ("An empty input-object extension reports the end of its input",
        checkEmptyInputExtensionPosition)
    , ("An empty directive extension reports the end of its input",
        checkEmptyDirectiveExtensionPosition)
    , ("An empty scalar extension reports the following token's position",
        checkEmptyScalarExtensionNextTokenPosition)
    , ("C9-ROUNDTRIP — a parsed snapshot prints to a canonical fixed point",
        checkRoundTrip serviceNeutralSource)
    , ("C9-DIRECTIVE-DEFINITION-ROUNDTRIP — a directive definition with applications prints to
        a canonical fixed point", checkDirectiveDefinitionRoundTrip)
    ]
  let mut failures := 0
  for (label, result) in checks do
    match result with
    | .ok () => IO.println s!"ok   {label}"
    | .error message =>
        failures := failures + 1
        IO.println s!"FAIL {label}: {message}"
  if failures == 0 then
    IO.println "all schema SDL checks passed"
  else
    IO.println s!"{failures} schema SDL check(s) failed"
    IO.Process.exit 1
