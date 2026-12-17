import GraphQL.Schema.Type

/-!
# `GraphQL.Schema.Builtins`

The GraphQL specification's built-in directive definitions and the effective lookup a schema
uses for them.

A schema need not declare the specification's built-in directives. `builtinDirectiveDefinitions`
holds the five specification definitions — `skip`, `include`, `deprecated`, `specifiedBy`, and
`oneOf` — with their specified arguments, defaults, locations, and repeatability.
`effectiveDirectiveDefinition` resolves a directive name against the schema's declared
definitions first and this table second, so a schema that declares a built-in keeps its own
declaration entirely.

The table is not part of `Schema.directiveDefinitions`, so parsing schema definition language
synthesizes no directive definitions and a schema's declared list stays exactly what was written.
-/

namespace GraphQL.Schema

/-- The built-in `@skip`, `@include`, `@deprecated`, `@specifiedBy`, and `@oneOf` directive
definitions, matching the specification. -/
def builtinDirectiveDefinitions : List DirectiveDefinition :=
  [ { name := "skip"
      arguments := [{ name := "if", typeRef := .nonNull (.named "Boolean") }]
      repeatable := false
      locations := [.field, .fragmentSpread, .inlineFragment] }
  , { name := "include"
      arguments := [{ name := "if", typeRef := .nonNull (.named "Boolean") }]
      repeatable := false
      locations := [.field, .fragmentSpread, .inlineFragment] }
  , { name := "deprecated"
      arguments :=
        [ { name := "reason"
            typeRef := .nonNull (.named "String")
            defaultValue := some (.string "No longer supported") } ]
      repeatable := false
      locations :=
        [ .fieldDefinition
        , .argumentDefinition
        , .inputFieldDefinition
        , .enumValue
        , .directiveDefinition ] }
  , { name := "specifiedBy"
      arguments := [{ name := "url", typeRef := .nonNull (.named "String") }]
      repeatable := false
      locations := [.scalar] }
  , { name := "oneOf"
      repeatable := false
      locations := [.inputObject] }
  ]

/-- The effective directive definition for `name`: the schema's declared definition when it
declares one under that name, and the specification's built-in definition otherwise. A declared
definition wins entirely — its locations, repeatability, and arguments govern. -/
def effectiveDirectiveDefinition (schema : Schema) (name : String) : Option DirectiveDefinition :=
  match schema.findDirectiveDefinition name with
  | some definition => some definition
  | none =>
    builtinDirectiveDefinitions.find? fun definition => definition.name == name
