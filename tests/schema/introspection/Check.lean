import GraphQL.Schema.Introspection
import GraphQL.Schema.SDL
import GraphQL.Language.Located
import GraphQL.Validation
import Lean.Data.Json

/-!
# Schema introspection conversion checks

Actor: a downstream Lean consumer decoding a GraphQL introspection result.

Boundary: the public `GraphQL.Schema.Introspection.fromIntrospection` and its typed
`IntrospectionError` diagnostics, checked against `GraphQL.Schema.SDL.parse` and
`GraphQL.Validation.validate`.

The breadth case supplies one inline introspection document covering all six type kinds, fields
and arguments, implemented interfaces, union members, enum values with and without a deprecation
reason, input fields with defaults, directive definitions with every location and repeatability,
descriptions, deprecation, specified-by and one-of attachments, root operation types, nested type
references, and object-literal default values, and observes the converted `Schema` equal to a
hand-written expected model. The document-shape case observes the response-envelope and
`__schema`-wrapper forms. The fixture-agreement case reads the tracked service-neutral
introspection document and its SDL twin and observes the converted schema equal to the
SDL-parsed one. The validation-agreement case parses a valid and an invalid operation from the
fixture's surface with `GraphQL.Language.parseLocated` and observes that
`GraphQL.Validation.validate` accepts the valid operation under both schemas and reports the
same refusal for the invalid one. The refusal cases observe the exact `IntrospectionError`
constructor and JSON location for a missing `__schema`, a non-object document, an unknown type
kind, an unresolved type reference, and an unparseable default-value string. The conversion is
pure and deterministic; no clock or network is involved, and the only file reads are the two
tracked local fixtures. Every case runs, and the process exits nonzero only after all of them
have reported.
-/

open GraphQL.Schema
open GraphQL.Schema.Introspection
open GraphQL.Language (Directive LocatedDocument TypeRef Value)
open Lean (Json)

/-! ## Shared helpers -/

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

/-- Parse an inline JSON document, reporting a parse failure as the case's failure. -/
private def parseJson (what text : String) : Except String Json :=
  match Json.parse text with
  | .error message => .error s!"{what}: the inline JSON does not parse: {message}"
  | .ok json => .ok json

/-- Convert an inline introspection document and report a refusal as the case's failure. -/
private def convertDocument (what text : String) : Except String Schema := do
  let json ← parseJson what text
  match fromIntrospection json with
  | .ok schema => .ok schema
  | .error error => .error s!"{what}: fromIntrospection refused the document: {error.message}"

/-- Convert an inline introspection document and return the refusal it produces. -/
private def convertRefused (what text : String) : Except String IntrospectionError := do
  let json ← parseJson what text
  match fromIntrospection json with
  | .ok schema => .error s!"{what}: conversion succeeded with {repr schema}, expected a refusal"
  | .error error => .ok error

/-- The tracked service-neutral introspection fixture path, relative to the repository root. -/
private def introspectionFixturePath : String :=
  "fixtures/schema/introspection/service-neutral.json"

/-- The tracked SDL twin fixture path, relative to the repository root. -/
private def sdlFixturePath : String :=
  "fixtures/schema/introspection/service-neutral.graphql"

/-- Read a tracked fixture, reporting an unreadable file as the case's failure. -/
private def readFixture (path : String) : IO (Except String String) := do
  try
    let text ← IO.FS.readFile path
    pure (.ok text)
  catch error =>
    pure (.error s!"could not read the fixture {path}: {error}")

/-- The attached directive application for a deprecated member with `reason`. -/
private def deprecatedWith (reason : String) : Directive :=
  { name := "deprecated", arguments := [{ name := "reason", value := .string reason }] }

/-- Every directive location name of the specification, in canonical order. -/
private def allDirectiveLocations : List DirectiveLocation :=
  [ .query, .mutation, .subscription, .field, .fragmentDefinition, .fragmentSpread
  , .inlineFragment, .variableDefinition, .schema, .scalar, .object, .fieldDefinition
  , .argumentDefinition, .interface, .union, .enum, .enumValue, .inputObject
  , .inputFieldDefinition, .directiveDefinition ]

/-! ## Breadth -/

/-- One inline introspection document covering every carried surface. -/
private def broadIntrospectionJson : String :=
  r#"{
  "data": {
    "__schema": {
      "description": "Broad test schema.",
      "queryType": {"name": "Query"},
      "mutationType": {"name": "Mutation"},
      "subscriptionType": {"name": "Subscription"},
      "types": [
        {"kind": "SCALAR", "name": "ID"},
        {"kind": "SCALAR", "name": "String"},
        {"kind": "SCALAR", "name": "Int"},
        {"kind": "SCALAR", "name": "Boolean"},
        {"kind": "SCALAR", "name": "DateTime",
         "description": "An RFC 3339 timestamp.",
         "specifiedByURL": "https://example.com/datetime"},
        {"kind": "INTERFACE", "name": "Node",
         "description": "An object with a stable identifier.",
         "interfaces": [],
         "fields": [
           {"name": "id", "description": "The stable identifier.", "args": [],
            "type": {"kind": "NON_NULL", "ofType": {"kind": "SCALAR", "name": "ID"}},
            "isDeprecated": false, "deprecationReason": null}
         ]},
        {"kind": "OBJECT", "name": "Entry",
         "description": "A searchable entry.",
         "interfaces": [{"kind": "INTERFACE", "name": "Node"}],
         "fields": [
           {"name": "id", "description": "The stable identifier.", "args": [],
            "type": {"kind": "NON_NULL", "ofType": {"kind": "SCALAR", "name": "ID"}},
            "isDeprecated": false, "deprecationReason": null},
           {"name": "title", "description": null, "args": [],
            "type": {"kind": "SCALAR", "name": "String"},
            "isDeprecated": false, "deprecationReason": null},
           {"name": "oldTitle", "description": null, "args": [],
            "type": {"kind": "SCALAR", "name": "String"},
            "isDeprecated": true, "deprecationReason": "use title"},
           {"name": "children", "description": "Nested children.",
            "args": [
              {"name": "limit", "description": "Maximum children.",
               "type": {"kind": "SCALAR", "name": "Int"},
               "defaultValue": "3", "isDeprecated": false, "deprecationReason": null},
              {"name": "filter", "description": null,
               "type": {"kind": "INPUT_OBJECT", "name": "Filter"},
               "defaultValue": "{term: \"needle\", active: true}",
               "isDeprecated": false, "deprecationReason": null},
              {"name": "mode", "description": null,
               "type": {"kind": "ENUM", "name": "Mode"},
               "defaultValue": "FAST", "isDeprecated": false, "deprecationReason": null},
              {"name": "oldLimit", "description": null,
               "type": {"kind": "SCALAR", "name": "Int"},
               "defaultValue": null, "isDeprecated": true,
               "deprecationReason": "use limit"}
            ],
            "type": {"kind": "NON_NULL", "ofType": {"kind": "LIST", "ofType":
              {"kind": "NON_NULL", "ofType": {"kind": "OBJECT", "name": "Entry"}}}},
            "isDeprecated": false, "deprecationReason": null},
           {"name": "createdAt", "description": null, "args": [],
            "type": {"kind": "NON_NULL", "ofType": {"kind": "SCALAR", "name": "DateTime"}},
            "isDeprecated": false, "deprecationReason": null}
         ]},
        {"kind": "UNION", "name": "SearchResult",
         "description": "An object returned by a search.",
         "possibleTypes": [{"kind": "OBJECT", "name": "Entry"}]},
        {"kind": "ENUM", "name": "Mode",
         "description": "A conversion mode.",
         "enumValues": [
           {"name": "FAST", "description": "Quick mode.",
            "isDeprecated": false, "deprecationReason": null},
           {"name": "SLOW", "description": null,
            "isDeprecated": true, "deprecationReason": "use FAST"},
           {"name": "OLD", "description": null,
            "isDeprecated": true, "deprecationReason": null}
         ]},
        {"kind": "INPUT_OBJECT", "name": "Filter",
         "description": "A search filter.",
         "inputFields": [
           {"name": "term", "description": "Search text.",
            "type": {"kind": "SCALAR", "name": "String"},
            "defaultValue": null, "isDeprecated": false, "deprecationReason": null},
           {"name": "active", "description": null,
            "type": {"kind": "SCALAR", "name": "Boolean"},
            "defaultValue": "true", "isDeprecated": false, "deprecationReason": null},
           {"name": "old", "description": null,
            "type": {"kind": "SCALAR", "name": "Boolean"},
            "defaultValue": null, "isDeprecated": true, "deprecationReason": "unused"}
         ]},
        {"kind": "INPUT_OBJECT", "name": "Choice",
         "description": null, "isOneOf": true,
         "inputFields": [
           {"name": "text", "description": null,
            "type": {"kind": "SCALAR", "name": "String"},
            "defaultValue": null, "isDeprecated": false, "deprecationReason": null}
         ]},
        {"kind": "OBJECT", "name": "Query", "description": null,
         "interfaces": [],
         "fields": [
           {"name": "entries", "description": null, "args": [],
            "type": {"kind": "LIST", "ofType":
              {"kind": "NON_NULL", "ofType": {"kind": "OBJECT", "name": "Entry"}}},
            "isDeprecated": false, "deprecationReason": null}
         ]},
        {"kind": "OBJECT", "name": "Mutation", "description": null,
         "interfaces": [],
         "fields": [
           {"name": "touch", "description": null, "args": [],
            "type": {"kind": "SCALAR", "name": "Boolean"},
            "isDeprecated": false, "deprecationReason": null}
         ]},
        {"kind": "OBJECT", "name": "Subscription", "description": null,
         "interfaces": [],
         "fields": [
           {"name": "updated", "description": null, "args": [],
            "type": {"kind": "OBJECT", "name": "Entry"},
            "isDeprecated": false, "deprecationReason": null}
         ]}
      ],
      "directives": [
        {"name": "tag", "description": "Tags a field.",
         "locations": ["QUERY", "MUTATION", "SUBSCRIPTION", "FIELD",
           "FRAGMENT_DEFINITION", "FRAGMENT_SPREAD", "INLINE_FRAGMENT",
           "VARIABLE_DEFINITION", "SCHEMA", "SCALAR", "OBJECT",
           "FIELD_DEFINITION", "ARGUMENT_DEFINITION", "INTERFACE", "UNION",
           "ENUM", "ENUM_VALUE", "INPUT_OBJECT", "INPUT_FIELD_DEFINITION",
           "DIRECTIVE_DEFINITION"],
         "args": [
           {"name": "label", "description": "Tag label.",
            "type": {"kind": "SCALAR", "name": "String"},
            "defaultValue": "\"none\"", "isDeprecated": false,
            "deprecationReason": null}
         ],
         "isRepeatable": true},
        {"name": "local", "description": null,
         "locations": ["FIELD_DEFINITION", "FIELD"], "args": [],
         "isRepeatable": false}
      ]
    }
  }
}"#

/-- The hand-written schema model the broad inline document converts to. -/
private def expectedBroadSchema : Schema :=
  { description := some "Broad test schema."
    queryRoot := some "Query"
    mutationRoot := some "Mutation"
    subscriptionRoot := some "Subscription"
    directives := []
    types :=
      [ .scalar { name := "ID" }
      , .scalar { name := "String" }
      , .scalar { name := "Int" }
      , .scalar { name := "Boolean" }
      , .scalar
          { name := "DateTime"
            description := some "An RFC 3339 timestamp."
            directives :=
              [{ name := "specifiedBy"
                 arguments :=
                   [{ name := "url", value := .string "https://example.com/datetime" }] }] }
      , .interface
          { name := "Node"
            description := some "An object with a stable identifier."
            fields :=
              [{ name := "id"
                 typeRef := .nonNull (.named "ID")
                 description := some "The stable identifier." }] }
      , .object
          { name := "Entry"
            description := some "A searchable entry."
            interfaces := ["Node"]
            fields :=
              [ { name := "id"
                  typeRef := .nonNull (.named "ID")
                  description := some "The stable identifier." }
              , { name := "title"
                  typeRef := .named "String" }
              , { name := "oldTitle"
                  typeRef := .named "String"
                  directives := [deprecatedWith "use title"] }
              , { name := "children"
                  typeRef := .nonNull (.list (.nonNull (.named "Entry")))
                  description := some "Nested children."
                  arguments :=
                    [ { name := "limit"
                        typeRef := .named "Int"
                        description := some "Maximum children."
                        defaultValue := some (.int "3") }
                    , { name := "filter"
                        typeRef := .named "Filter"
                        defaultValue :=
                          some
                            (.object
                              [("term", .string "needle"), ("active", .boolean true)]) }
                    , { name := "mode"
                        typeRef := .named "Mode"
                        defaultValue := some (.enum "FAST") }
                    , { name := "oldLimit"
                        typeRef := .named "Int"
                        directives := [deprecatedWith "use limit"] } ] }
              , { name := "createdAt"
                  typeRef := .nonNull (.named "DateTime") } ] }
      , .union
          { name := "SearchResult"
            description := some "An object returned by a search."
            members := ["Entry"] }
      , .enum
          { name := "Mode"
            description := some "A conversion mode."
            values :=
              [ { name := "FAST"
                  description := some "Quick mode." }
              , { name := "SLOW"
                  directives := [deprecatedWith "use FAST"] }
              , { name := "OLD"
                  directives := [deprecatedWith "No longer supported"] } ] }
      , .inputObject
          { name := "Filter"
            description := some "A search filter."
            inputFields :=
              [ { name := "term"
                  typeRef := .named "String"
                  description := some "Search text." }
              , { name := "active"
                  typeRef := .named "Boolean"
                  defaultValue := some (.boolean true) }
              , { name := "old"
                  typeRef := .named "Boolean"
                  directives := [deprecatedWith "unused"] } ] }
      , .inputObject
          { name := "Choice"
            inputFields :=
              [ { name := "text", typeRef := .named "String" } ]
            directives := [{ name := "oneOf", arguments := [] }] }
      , .object
          { name := "Query"
            fields :=
              [ { name := "entries"
                  typeRef := .list (.nonNull (.named "Entry")) } ] }
      , .object
          { name := "Mutation"
            fields :=
              [ { name := "touch", typeRef := .named "Boolean" } ] }
      , .object
          { name := "Subscription"
            fields :=
              [ { name := "updated", typeRef := .named "Entry" } ] }
      ]
    directiveDefinitions :=
      [ { name := "tag"
          description := some "Tags a field."
          arguments :=
            [ { name := "label"
                typeRef := .named "String"
                description := some "Tag label."
                defaultValue := some (.string "none") } ]
          repeatable := true
          locations := allDirectiveLocations }
      , { name := "local"
          locations := [.fieldDefinition, .field] } ] }

/-- The consumer converts the broad inline document and observes every carried surface. -/
private def checkBroadConversion : Except String Unit := do
  let schema ← convertDocument "the broad inline introspection document"
    broadIntrospectionJson
  expectBEq "the converted broad schema" schema expectedBroadSchema

/-! ## Document shapes -/

/-- A minimal schema object with one object type and one scalar type. -/
private def minimalSchemaObjectJson : String :=
  r#"{"queryType": {"name": "Query"}, "types": [{"kind": "OBJECT", "name": "Query", "fields": [{"name": "ok", "args": [], "type": {"kind": "SCALAR", "name": "Boolean"}}]}, {"kind": "SCALAR", "name": "Boolean"}]}"#

/-- The consumer observes the envelope and wrapper document shapes convert alike. -/
private def checkDocumentShapes : Except String Unit := do
  let expected : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .object
            { name := "Query"
              fields := [{ name := "ok", typeRef := .named "Boolean" }] }
        , .scalar { name := "Boolean" } ] }
  let wrapped := "{\"__schema\": " ++ minimalSchemaObjectJson ++ "}"
  let enveloped := "{\"data\": {\"__schema\": " ++ minimalSchemaObjectJson ++ "}}"
  let wrappedSchema ← convertDocument "a __schema wrapper" wrapped
  let envelopedSchema ← convertDocument "a data.__schema envelope" enveloped
  expectBEq "the __schema wrapper document" wrappedSchema expected
  expectBEq "the data.__schema envelope document" envelopedSchema expected

/-! ## Fixture agreement -/

/-- Convert the tracked introspection fixture and parse its SDL twin, reporting either refusal
as the case's failure. -/
private def convertAndParseFixtures (jsonText sdlText : String) :
    Except String (Schema × Schema) := do
  let json ← parseJson "the tracked introspection fixture" jsonText
  let converted ←
    match fromIntrospection json with
    | .ok schema => .ok schema
    | .error error =>
        .error s!"the tracked introspection fixture was refused: {error.message}"
  let parsed ←
    match SDL.parse sdlText with
    | .error error =>
        .error s!"the tracked SDL twin was refused: {error.message} at line \
          {error.position.line}, column {error.position.column}"
    | .ok schema => .ok schema
  .ok (converted, parsed)

/-- The consumer reads the tracked introspection document and SDL twin and observes their
schemas are equal. -/
private def checkServiceNeutralFixtures (jsonText sdlText : String) : Except String Unit := do
  let (converted, parsed) ← convertAndParseFixtures jsonText sdlText
  expectBEq "the introspection fixture's schema against its SDL twin" converted parsed

/-! ## Validation agreement -/

/-- A valid fixture operation exercising the fixture surface: a one-of selector argument, an
object-literal variable default, a nested list return, and fields from the converted model. -/
private def validFixtureOperation : String :=
  r#"query LookupEntry(
  $choice: ChoiceInput!
  $filter: FilterInput = {term: "all", active: true}
) {
  lookup(choice: $choice) {
    id
    name
    kind
  }
  entries(filter: $filter) {
    id
    createdAt
    category { id name }
  }
}"#

/-- An invalid fixture operation selecting a field the fixture schema does not declare. -/
private def invalidFixtureOperation : String :=
  r#"query InvalidQuery {
  missingField
}"#

/-- Parse a located operation, reporting a parse failure as the case's failure. -/
private def parseOperation (what source : String) : Except String LocatedDocument :=
  match GraphQL.Language.parseLocated source with
  | .error error =>
      .error s!"{what}: parseLocated refused the operation: {error.message} at line \
        {error.position.line}, column {error.position.column}"
  | .ok located => .ok located

/-- The consumer observes validation agrees under the converted and SDL-parsed schemas for a
valid operation and for an invalid operation. -/
private def checkValidationAgreement (jsonText sdlText : String) : Except String Unit := do
  let (converted, parsed) ← convertAndParseFixtures jsonText sdlText
  let validLocated ← parseOperation "the valid fixture operation" validFixtureOperation
  match GraphQL.Validation.validate converted validLocated,
      GraphQL.Validation.validate parsed validLocated with
  | .ok (), .ok () => .ok ()
  | .error error, _ =>
      .error s!"the valid fixture operation was refused under the converted schema: \
        {repr error}"
  | _, .error error =>
      .error s!"the valid fixture operation was refused under the SDL-parsed schema: \
        {repr error}"
  let invalidLocated ← parseOperation "the invalid fixture operation" invalidFixtureOperation
  match GraphQL.Validation.validate converted invalidLocated,
      GraphQL.Validation.validate parsed invalidLocated with
  | .error convertedError, .error parsedError =>
      expectEq "the invalid fixture operation's refusal under both schemas"
        convertedError parsedError
  | .ok (), _ =>
      .error "the invalid fixture operation was accepted under the converted schema"
  | _, .ok () =>
      .error "the invalid fixture operation was accepted under the SDL-parsed schema"

/-! ## Typed refusals -/

/-- The consumer observes a document without `__schema` is refused as `missingSchema`. -/
private def checkMissingSchema : Except String Unit := do
  let error ← convertRefused "a document whose data lacks __schema" "{\"data\": {}}"
  match error with
  | .missingSchema location =>
      expectEq "the data document's missing-schema location" location "data"
  | other => .error s!"observed refusal {repr other}, expected missingSchema"
  let error ← convertRefused "an empty object document" "{}"
  match error with
  | .missingSchema location => do
      expectEq "the empty document's missing-schema location" location "document"
      expectEq "the missing-schema diagnostic message" error.message
        "document: __schema is missing"
  | other => .error s!"observed refusal {repr other}, expected missingSchema"
  let error ← convertRefused "a bare schema object with no __schema wrapper"
    minimalSchemaObjectJson
  match error with
  | .missingSchema location =>
      expectEq "the bare schema object's missing-schema location" location "document"
  | other => .error s!"observed refusal {repr other}, expected missingSchema"

/-- The consumer observes a non-object document is refused as `notObject`. -/
private def checkNonObjectDocument : Except String Unit := do
  let error ← convertRefused "an array document" "[]"
  match error with
  | .notObject location => do
      expectEq "the non-object document location" location "document"
      expectEq "the non-object document diagnostic message" error.message
        "document: expected a JSON object"
  | other => .error s!"observed refusal {repr other}, expected notObject"

/-- The consumer observes an unknown type definition kind is refused as `badTypeKind`. -/
private def checkUnknownTypeKind : Except String Unit := do
  let document :=
    r#"{"__schema": {"types": [{"kind": "WEIRD", "name": "Widget"}]}}"#
  let error ← convertRefused "a document declaring an unknown type kind" document
  match error with
  | .badTypeKind location kind => do
      expectEq "the unknown kind's location" location "__schema.types[0].kind"
      expectEq "the refused kind" kind "WEIRD"
  | other => .error s!"observed refusal {repr other}, expected badTypeKind"

/-- The consumer observes a reference to an undeclared type is refused as
`unresolvedReference`. -/
private def checkUnresolvedReference : Except String Unit := do
  let document :=
    r#"{"__schema": {"queryType": {"name": "Query"}, "types": [{"kind": "OBJECT", "name": "Query", "fields": [{"name": "widget", "args": [], "type": {"kind": "OBJECT", "name": "Widget"}}]}]}}"#
  let error ← convertRefused "a document referencing an undeclared type" document
  match error with
  | .unresolvedReference location name => do
      expectEq "the unresolved reference's location" location
        "__schema.types[0].fields[0].type"
      expectEq "the unresolved reference's name" name "Widget"
  | other => .error s!"observed refusal {repr other}, expected unresolvedReference"

/-- The consumer observes a default-value string that does not parse is refused as
`malformedValue`. -/
private def checkMalformedDefaultValue : Except String Unit := do
  let document :=
    r#"{"__schema": {"types": [{"kind": "INPUT_OBJECT", "name": "Filter", "inputFields": [{"name": "term", "type": {"kind": "SCALAR", "name": "String"}, "defaultValue": "["}]}, {"kind": "SCALAR", "name": "String"}]}}"#
  let error ← convertRefused "a document with an unparseable default value" document
  match error with
  | .malformedValue location text => do
      expectEq "the malformed default's location" location
        "__schema.types[0].inputFields[0].defaultValue"
      expectEq "the malformed default's text" text "["
  | other => .error s!"observed refusal {repr other}, expected malformedValue"

def main : IO Unit := do
  let jsonFixture ← readFixture introspectionFixturePath
  let sdlFixture ← readFixture sdlFixturePath
  let fixtureCases : Except String Unit × Except String Unit :=
    match jsonFixture with
    | .error message => (.error message, .error message)
    | .ok jsonText =>
        match sdlFixture with
        | .error message => (.error message, .error message)
        | .ok sdlText =>
            (checkServiceNeutralFixtures jsonText sdlText,
             checkValidationAgreement jsonText sdlText)
  let checks : List (String × Except String Unit) :=
    [ ("An inline introspection document covering every carried surface converts to the expected
        schema", checkBroadConversion)
    , ("The envelope and wrapper document shapes convert to the same schema",
        checkDocumentShapes)
    , ("The tracked service-neutral introspection fixture agrees with its SDL twin",
        fixtureCases.1)
    , ("Validation agrees under the converted and SDL-parsed schemas", fixtureCases.2)
    , ("A document without __schema is refused as missingSchema", checkMissingSchema)
    , ("A non-object document is refused as notObject", checkNonObjectDocument)
    , ("An unknown type kind is refused as badTypeKind", checkUnknownTypeKind)
    , ("An unresolved type reference is refused as unresolvedReference",
        checkUnresolvedReference)
    , ("An unparseable default-value string is refused as malformedValue",
        checkMalformedDefaultValue)
    ]
  let mut failures := 0
  for (label, result) in checks do
    match result with
    | .ok () => IO.println s!"ok   {label}"
    | .error message =>
        failures := failures + 1
        IO.println s!"FAIL {label}: {message}"
  if failures == 0 then
    IO.println "all schema introspection checks passed"
  else
    IO.println s!"{failures} schema introspection check(s) failed"
    IO.Process.exit 1
