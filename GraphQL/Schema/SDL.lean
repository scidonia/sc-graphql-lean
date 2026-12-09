import GraphQL.Schema.Type
import GraphQL.Language.Parser

/-!
# `GraphQL.Schema.SDL`

The schema definition language parser.

`parse` accepts SDL source text, lexes it with the language lexer, and returns the schema model
or a `ParseError` carrying the one-based line and column at which parsing stopped. A document
holds at least one definition, so an input with no definitions is a parse error rather than a
document that takes every default.

The parser accepts a document's type-system definitions: schema definitions, scalar, object,
interface, union, enum, and input-object type definitions, and directive definitions. A
definition contributes its description, its attached directive applications, and its nested
fields, arguments, input fields, and enum values, all in source order. A directive application
on a directive definition is parsed like every other application, in constant context, and a
location list accepts every directive location name of the specification.

A schema definition supplies the schema's description, its attached directive applications, and
the root operation type names it declares. The root operation type definitions may appear in any
order, and a repeated operation type is refused because the model holds one root per operation
type. A root the definition does not name stays `none`; whether a schema needs a query root is a
well-formedness question, not a parsing one. A document may declare at most one schema
definition, because the model holds a single schema.

When a document writes no schema definition, the roots come from
`Schema.defaultRootOperationTypes` over the assembled type definitions, so the model keeps the
single source of the GraphQL default root names.

Only directive definitions the document writes are materialized: the parser does not synthesize
the built-in directive definitions. It does not synthesize definitions for the built-in scalar
names either; a reference to one is the ordinary named type reference the source wrote, and a
built-in directive application is the ordinary parsed application.

Type-system extensions are not parsed yet, so a document that writes `extend` is refused.

The parser is pure and total. It carries an explicit step budget derived from the token count,
so totality does not depend on termination proofs.
-/
namespace GraphQL.Schema.SDL

open GraphQL.Language

/-- The schema definition a document wrote: its description, its attached directive
applications, and the root operation type names it declares. A root is `none` when the
definition did not name that operation type. -/
private structure SchemaDefinition where
  /-- The description preceding the definition, when one was written. -/
  description : Option String := none
  /-- Directive applications attached to the definition, in declared order. -/
  directives : List Directive := []
  /-- The query root operation type's name, when one was named. -/
  queryRoot : Option String := none
  /-- The mutation root operation type's name, when one was named. -/
  mutationRoot : Option String := none
  /-- The subscription root operation type's name, when one was named. -/
  subscriptionRoot : Option String := none
deriving Repr, BEq

/-- The definitions a document wrote, accumulated in source order for the type and directive
lists. -/
private structure ParsedDocument where
  /-- The schema definition, when the document wrote one. -/
  schemaDefinition : Option SchemaDefinition := none
  /-- The type definitions, in reverse source order while parsing. -/
  types : List TypeDefinition := []
  /-- The directive definitions, in reverse source order while parsing. -/
  directiveDefinitions : List DirectiveDefinition := []

/-- Consume a name token, describing what was expected when it is not one. -/
private def parseName (tokens : List Token) (expected : String) :
    Except ParseError (String × List Token) :=
  match tokens with
  | [] => .error ⟨s!"expected {expected}, found the end of the document", SourcePosition.start⟩
  | token :: rest =>
      match token.kind with
      | .name value => .ok (value, rest)
      | _ => .error (unexpectedToken token expected)

/-- Consume a colon. -/
private def parseColon (tokens : List Token) : Except ParseError (List Token) :=
  match tokens with
  | [] => .error ⟨"expected ':'", SourcePosition.start⟩
  | token :: rest =>
      if token.isPunctuator ':' then .ok rest
      else .error (unexpectedToken token "':'")

/-- Consume a description string when one is next, and report nothing otherwise. -/
private def parseOptionalDescription (tokens : List Token) : Option String × List Token :=
  match tokens with
  | token :: rest =>
      match token.kind with
      | .string value => (some value, rest)
      | _ => (none, tokens)
  | [] => (none, [])

/-- Parse one input value definition: an optional description, a name, a type reference, an
optional default value, and attached directive applications. -/
private def parseInputValueDefinition :
    Nat → List Token → Except ParseError (InputValueDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens => do
      let (description, rest) := parseOptionalDescription tokens
      let (name, rest₁) ← parseName rest "an input value name"
      let rest₂ ← parseColon rest₁
      let (typeRef, rest₃) ← parseType n rest₂
      let (defaultValue, rest₄) ← parseOptionalDefaultValue n rest₃
      let (directives, rest₅) ← parseDirectives n true rest₄
      .ok
        ({ name := name
           typeRef := typeRef
           description := description
           defaultValue := defaultValue
           directives := directives },
          rest₅)

/-- Parse further input value definitions up to the closing parenthesis. -/
private def parseArgumentsDefinitionTail :
    Nat → List Token → List InputValueDefinition →
      Except ParseError (List InputValueDefinition × List Token)
  | 0, _, _ => .error (parserBudgetError [])
  | n + 1, tokens, arguments =>
      match tokens with
      | [] => .error ⟨"unterminated argument definitions", SourcePosition.start⟩
      | token :: rest =>
          if token.isPunctuator ')' then .ok (arguments.reverse, rest)
          else do
            let (argument, rest₁) ← parseInputValueDefinition n tokens
            parseArgumentsDefinitionTail n rest₁ (argument :: arguments)

/-- Parse an argument-definition list when one starts with an opening parenthesis. The
grammar requires at least one input value, so an empty list is refused. -/
private def parseArgumentsDefinition :
    Nat → List Token → Except ParseError (List InputValueDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      match tokens with
      | [] => .ok ([], [])
      | token :: rest =>
          if token.isPunctuator '(' then do
            let (argument, rest₁) ← parseInputValueDefinition n rest
            parseArgumentsDefinitionTail n rest₁ [argument]
          else .ok ([], tokens)

/-- Parse one field definition: an optional description, a name, its argument definitions,
a type reference, and attached directive applications. -/
private def parseFieldDefinition :
    Nat → List Token → Except ParseError (FieldDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens => do
      let (description, rest) := parseOptionalDescription tokens
      let (name, rest₁) ← parseName rest "a field name"
      let (arguments, rest₂) ← parseArgumentsDefinition n rest₁
      let rest₃ ← parseColon rest₂
      let (typeRef, rest₄) ← parseType n rest₃
      let (directives, rest₅) ← parseDirectives n true rest₄
      .ok
        ({ name := name
           typeRef := typeRef
           description := description
           arguments := arguments
           directives := directives },
          rest₅)

/-- Parse further field definitions up to the closing brace. -/
private def parseFieldsDefinitionTail :
    Nat → List Token → List FieldDefinition →
      Except ParseError (List FieldDefinition × List Token)
  | 0, _, _ => .error (parserBudgetError [])
  | n + 1, tokens, fields =>
      match tokens with
      | [] => .error ⟨"unterminated field definitions", SourcePosition.start⟩
      | token :: rest =>
          if token.isPunctuator '}' then .ok (fields.reverse, rest)
          else do
            let (field, rest₁) ← parseFieldDefinition n tokens
            parseFieldsDefinitionTail n rest₁ (field :: fields)

/-- Parse a field-definition list when one starts with an opening brace. The grammar requires
at least one field, so an empty list is refused. -/
private def parseFieldsDefinition :
    Nat → List Token → Except ParseError (List FieldDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      match tokens with
      | [] => .ok ([], [])
      | token :: rest =>
          if token.isPunctuator '{' then do
            let (field, rest₁) ← parseFieldDefinition n rest
            parseFieldsDefinitionTail n rest₁ [field]
          else .ok ([], tokens)

/-- Parse a nonempty sequence of interface names separated by `&`. -/
private def parseInterfaceNames :
    Nat → List Token → List String → Except ParseError (List String × List Token)
  | 0, _, _ => .error (parserBudgetError [])
  | n + 1, tokens, names =>
      match tokens with
      | [] => .error ⟨"expected an interface name", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name name =>
              match rest with
              | amp :: rest' =>
                  if amp.isPunctuator '&' then
                    parseInterfaceNames n rest' (name :: names)
                  else .ok ((name :: names).reverse, rest)
              | [] => .ok ((name :: names).reverse, rest)
          | _ => .error (unexpectedToken token "an interface name")

/-- Parse an implementation list when the `implements` keyword is next. The grammar permits
one leading `&` and requires at least one interface name. -/
private def parseImplementsInterfaces :
    Nat → List Token → Except ParseError (List String × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      match tokens with
      | [] => .ok ([], [])
      | token :: rest =>
          match token.kind with
          | .name "implements" =>
              let rest₁ :=
                match rest with
                | amp :: rest' => if amp.isPunctuator '&' then rest' else rest
                | [] => rest
              parseInterfaceNames n rest₁ []
          | _ => .ok ([], tokens)

/-- Parse a scalar type definition after its description. `tokens` begins with the `scalar`
keyword. -/
private def parseScalarTypeDefinition :
    Nat → Option String → List Token → Except ParseError (ScalarTypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, description, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'scalar'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "scalar" => do
              let (name, rest₁) ← parseName rest "a scalar type name"
              let (directives, rest₂) ← parseDirectives n true rest₁
              .ok
                ({ name := name, description := description, directives := directives }, rest₂)
          | _ => .error (unexpectedToken token "'scalar'")

/-- Parse an object type definition after its description. `tokens` begins with the `type`
keyword. -/
private def parseObjectTypeDefinition :
    Nat → Option String → List Token → Except ParseError (ObjectTypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, description, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'type'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "type" => do
              let (name, rest₁) ← parseName rest "an object type name"
              let (interfaces, rest₂) ← parseImplementsInterfaces n rest₁
              let (directives, rest₃) ← parseDirectives n true rest₂
              let (fields, rest₄) ← parseFieldsDefinition n rest₃
              .ok
                ({ name := name
                   description := description
                   interfaces := interfaces
                   fields := fields
                   directives := directives },
                  rest₄)
          | _ => .error (unexpectedToken token "'type'")

/-- Parse an interface type definition after its description. `tokens` begins with the
`interface` keyword. -/
private def parseInterfaceTypeDefinition :
    Nat → Option String → List Token → Except ParseError (InterfaceTypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, description, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'interface'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "interface" => do
              let (name, rest₁) ← parseName rest "an interface type name"
              let (interfaces, rest₂) ← parseImplementsInterfaces n rest₁
              let (directives, rest₃) ← parseDirectives n true rest₂
              let (fields, rest₄) ← parseFieldsDefinition n rest₃
              .ok
                ({ name := name
                   description := description
                   interfaces := interfaces
                   fields := fields
                   directives := directives },
                  rest₄)
          | _ => .error (unexpectedToken token "'interface'")

/-- Parse further union member type names separated by `|`. -/
private def parseUnionMemberNames :
    Nat → List Token → List String → Except ParseError (List String × List Token)
  | 0, _, _ => .error (parserBudgetError [])
  | n + 1, tokens, members =>
      match tokens with
      | [] => .ok (members.reverse, [])
      | token :: rest =>
          if token.isPunctuator '|' then do
            let (name, rest₁) ← parseName rest "a union member type name"
            parseUnionMemberNames n rest₁ (name :: members)
          else .ok (members.reverse, tokens)

/-- Parse a union member list when one starts with `=`. The grammar permits one leading `|`
and requires at least one member name. -/
private def parseUnionMemberTypes :
    Nat → List Token → Except ParseError (List String × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      match tokens with
      | [] => .ok ([], [])
      | token :: rest =>
          if token.isPunctuator '=' then
            let rest₁ :=
              match rest with
              | bar :: rest' => if bar.isPunctuator '|' then rest' else rest
              | [] => rest
            do
              let (member, rest₂) ← parseName rest₁ "a union member type name"
              parseUnionMemberNames n rest₂ [member]
          else .ok ([], tokens)

/-- Parse a union type definition after its description. `tokens` begins with the `union`
keyword. -/
private def parseUnionTypeDefinition :
    Nat → Option String → List Token → Except ParseError (UnionTypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, description, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'union'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "union" => do
              let (name, rest₁) ← parseName rest "a union type name"
              let (directives, rest₂) ← parseDirectives n true rest₁
              let (members, rest₃) ← parseUnionMemberTypes n rest₂
              .ok
                ({ name := name
                   description := description
                   members := members
                   directives := directives },
                  rest₃)
          | _ => .error (unexpectedToken token "'union'")

/-- Parse one enum value definition: an optional description, an enum value name, and attached
directive applications. `true`, `false`, and `null` are not enum value names. -/
private def parseEnumValueDefinition :
    Nat → List Token → Except ParseError (EnumValueDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      let (description, rest) := parseOptionalDescription tokens
      match rest with
      | [] => .error ⟨"expected an enum value name", SourcePosition.start⟩
      | token :: rest' =>
          match token.kind with
          | .name name =>
              if name = "true" || name = "false" || name = "null" then
                .error ⟨s!"'{name}' is not an enum value name", token.position⟩
              else do
                let (directives, rest₂) ← parseDirectives n true rest'
                .ok
                  ({ name := name, description := description, directives := directives }, rest₂)
          | _ => .error (unexpectedToken token "an enum value name")

/-- Parse further enum value definitions up to the closing brace. -/
private def parseEnumValuesDefinitionTail :
    Nat → List Token → List EnumValueDefinition →
      Except ParseError (List EnumValueDefinition × List Token)
  | 0, _, _ => .error (parserBudgetError [])
  | n + 1, tokens, values =>
      match tokens with
      | [] => .error ⟨"unterminated enum value definitions", SourcePosition.start⟩
      | token :: rest =>
          if token.isPunctuator '}' then .ok (values.reverse, rest)
          else do
            let (value, rest₁) ← parseEnumValueDefinition n tokens
            parseEnumValuesDefinitionTail n rest₁ (value :: values)

/-- Parse an enum value list when one starts with an opening brace. The grammar requires at
least one value, so an empty list is refused. -/
private def parseEnumValuesDefinition :
    Nat → List Token → Except ParseError (List EnumValueDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      match tokens with
      | [] => .ok ([], [])
      | token :: rest =>
          if token.isPunctuator '{' then do
            let (value, rest₁) ← parseEnumValueDefinition n rest
            parseEnumValuesDefinitionTail n rest₁ [value]
          else .ok ([], tokens)

/-- Parse an enum type definition after its description. `tokens` begins with the `enum`
keyword. -/
private def parseEnumTypeDefinition :
    Nat → Option String → List Token → Except ParseError (EnumTypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, description, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'enum'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "enum" => do
              let (name, rest₁) ← parseName rest "an enum type name"
              let (directives, rest₂) ← parseDirectives n true rest₁
              let (values, rest₃) ← parseEnumValuesDefinition n rest₂
              .ok
                ({ name := name
                   description := description
                   values := values
                   directives := directives },
                  rest₃)
          | _ => .error (unexpectedToken token "'enum'")

/-- Parse further input-object field definitions up to the closing brace. -/
private def parseInputFieldsDefinitionTail :
    Nat → List Token → List InputValueDefinition →
      Except ParseError (List InputValueDefinition × List Token)
  | 0, _, _ => .error (parserBudgetError [])
  | n + 1, tokens, fields =>
      match tokens with
      | [] => .error ⟨"unterminated input field definitions", SourcePosition.start⟩
      | token :: rest =>
          if token.isPunctuator '}' then .ok (fields.reverse, rest)
          else do
            let (field, rest₁) ← parseInputValueDefinition n tokens
            parseInputFieldsDefinitionTail n rest₁ (field :: fields)

/-- Parse an input-object field list when one starts with an opening brace. The grammar
requires at least one input value, so an empty list is refused. -/
private def parseInputFieldsDefinition :
    Nat → List Token → Except ParseError (List InputValueDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      match tokens with
      | [] => .ok ([], [])
      | token :: rest =>
          if token.isPunctuator '{' then do
            let (field, rest₁) ← parseInputValueDefinition n rest
            parseInputFieldsDefinitionTail n rest₁ [field]
          else .ok ([], tokens)

/-- Parse an input object type definition after its description. `tokens` begins with the
`input` keyword. -/
private def parseInputObjectTypeDefinition :
    Nat → Option String → List Token →
      Except ParseError (InputObjectTypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, description, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'input'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "input" => do
              let (name, rest₁) ← parseName rest "an input object type name"
              let (directives, rest₂) ← parseDirectives n true rest₁
              let (inputFields, rest₃) ← parseInputFieldsDefinition n rest₂
              .ok
                ({ name := name
                   description := description
                   inputFields := inputFields
                   directives := directives },
                  rest₃)
          | _ => .error (unexpectedToken token "'input'")

/-- Map a directive location name token to its model location. -/
private def parseDirectiveLocation (token : Token) : Except ParseError DirectiveLocation :=
  match token.kind with
  | .name "QUERY" => .ok .query
  | .name "MUTATION" => .ok .mutation
  | .name "SUBSCRIPTION" => .ok .subscription
  | .name "FIELD" => .ok .field
  | .name "FRAGMENT_DEFINITION" => .ok .fragmentDefinition
  | .name "FRAGMENT_SPREAD" => .ok .fragmentSpread
  | .name "INLINE_FRAGMENT" => .ok .inlineFragment
  | .name "VARIABLE_DEFINITION" => .ok .variableDefinition
  | .name "SCHEMA" => .ok .schema
  | .name "SCALAR" => .ok .scalar
  | .name "OBJECT" => .ok .object
  | .name "FIELD_DEFINITION" => .ok .fieldDefinition
  | .name "ARGUMENT_DEFINITION" => .ok .argumentDefinition
  | .name "INTERFACE" => .ok .interface
  | .name "UNION" => .ok .union
  | .name "ENUM" => .ok .enum
  | .name "ENUM_VALUE" => .ok .enumValue
  | .name "INPUT_OBJECT" => .ok .inputObject
  | .name "INPUT_FIELD_DEFINITION" => .ok .inputFieldDefinition
  | .name "DIRECTIVE_DEFINITION" => .ok .directiveDefinition
  | _ => .error (unexpectedToken token "a directive location")

/-- Parse further directive locations separated by `|`. -/
private def parseDirectiveLocationsTail :
    Nat → List Token → List DirectiveLocation →
      Except ParseError (List DirectiveLocation × List Token)
  | 0, _, _ => .error (parserBudgetError [])
  | n + 1, tokens, locations =>
      match tokens with
      | [] => .ok (locations.reverse, [])
      | token :: rest =>
          if token.isPunctuator '|' then
            match rest with
            | [] => .error ⟨"expected a directive location after '|'", SourcePosition.start⟩
            | next :: rest' => do
                let location ← parseDirectiveLocation next
                parseDirectiveLocationsTail n rest' (location :: locations)
          else .ok (locations.reverse, tokens)

/-- Parse a directive location list. The grammar permits one leading `|` and requires at
least one location. -/
private def parseDirectiveLocations :
    Nat → List Token → Except ParseError (List DirectiveLocation × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      let tokens :=
        match tokens with
        | bar :: rest => if bar.isPunctuator '|' then rest else tokens
        | [] => []
      match tokens with
      | [] => .error ⟨"expected a directive location", SourcePosition.start⟩
      | token :: rest => do
          let location ← parseDirectiveLocation token
          parseDirectiveLocationsTail n rest [location]

/-- Consume `repeatable` when it is next. -/
private def parseOptionalRepeatable (tokens : List Token) : Bool × List Token :=
  match tokens with
  | token :: rest =>
      match token.kind with
      | .name "repeatable" => (true, rest)
      | _ => (false, tokens)
  | [] => (false, [])

/-- Consume the `on` keyword that introduces a directive's location list. -/
private def parseOnKeyword (tokens : List Token) : Except ParseError (List Token) :=
  match tokens with
  | [] => .error ⟨"expected 'on'", SourcePosition.start⟩
  | token :: rest =>
      match token.kind with
      | .name "on" => .ok rest
      | _ => .error (unexpectedToken token "'on'")

/-- Parse a directive definition after its description. `tokens` begins with the `directive`
keyword. -/
private def parseDirectiveDefinition :
    Nat → Option String → List Token →
      Except ParseError (DirectiveDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, description, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'directive'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "directive" =>
              match rest with
              | atToken :: rest₁ =>
                  if atToken.isPunctuator '@' then do
                    let (name, rest₂) ← parseName rest₁ "a directive name"
                    let (arguments, rest₃) ← parseArgumentsDefinition n rest₂
                    let (directives, rest₄) ← parseDirectives n true rest₃
                    let (repeatable, rest₅) := parseOptionalRepeatable rest₄
                    let rest₆ ← parseOnKeyword rest₅
                    let (locations, rest₇) ← parseDirectiveLocations n rest₆
                    .ok
                      ({ name := name
                         description := description
                         arguments := arguments
                         repeatable := repeatable
                         locations := locations
                         directives := directives },
                        rest₇)
                  else .error (unexpectedToken atToken "'@'")
              | [] => .error ⟨"expected '@' after 'directive'", SourcePosition.start⟩
          | _ => .error (unexpectedToken token "'directive'")

/-- Record one root operation type, or return `none` when the definition already named that
operation type. The caller has already checked that `operation` is an operation type name. -/
private def setRoot (definition : SchemaDefinition) (operation : String) (typeName : String) :
    Option SchemaDefinition :=
  match operation with
  | "query" =>
      if definition.queryRoot.isSome then none
      else some { definition with queryRoot := some typeName }
  | "mutation" =>
      if definition.mutationRoot.isSome then none
      else some { definition with mutationRoot := some typeName }
  | "subscription" =>
      if definition.subscriptionRoot.isSome then none
      else some { definition with subscriptionRoot := some typeName }
  | _ => none

/-- Parse one root operation type definition: an operation type name, a colon, and the name of
the type serving as that root. -/
private def parseRootOperationType (definition : SchemaDefinition) :
    List Token → Except ParseError (SchemaDefinition × List Token)
  | [] => .error ⟨"expected a root operation type", SourcePosition.start⟩
  | token :: rest =>
      match token.kind with
      | .name operation =>
          if operation = "query" || operation = "mutation" || operation = "subscription" then
            match rest with
            | colon :: rest' =>
                if colon.isPunctuator ':' then
                  match rest' with
                  | nameToken :: rest'' =>
                      match nameToken.kind with
                      | .name typeName =>
                          match setRoot definition operation typeName with
                          | some definition' => .ok (definition', rest'')
                          | none =>
                              .error
                                ⟨s!"the '{operation}' root operation type is defined more than once",
                                  token.position⟩
                      | _ => .error (unexpectedToken nameToken "a type name")
                  | [] => .error ⟨"expected a type name after ':'", SourcePosition.start⟩
                else .error (unexpectedToken colon "':'")
            | [] => .error ⟨"expected ':' after a root operation type name", SourcePosition.start⟩
          else .error (unexpectedToken token "'query', 'mutation', or 'subscription'")
      | _ => .error (unexpectedToken token "a root operation type name")

/-- Parse root operation types up to the closing brace, starting from a definition that already
holds at least one root. -/
private def parseRootOperationTypesTail :
    Nat → List Token → SchemaDefinition → Except ParseError (SchemaDefinition × List Token)
  | 0, _, _ => .error (parserBudgetError ([]))
  | n + 1, tokens, definition =>
      match tokens with
      | [] => .error ⟨"unterminated root operation types", SourcePosition.start⟩
      | token :: rest =>
          if token.isPunctuator '}' then .ok (definition, rest)
          else do
            let (definition', rest') ← parseRootOperationType definition tokens
            parseRootOperationTypesTail n rest' definition'

/-- Parse the root operation types after their opening brace. The grammar requires at least one,
so an empty list is refused. -/
private def parseRootOperationTypesAfterOpen :
    Nat → List Token → SchemaDefinition → Except ParseError (SchemaDefinition × List Token)
  | 0, tokens, _ => .error (parserBudgetError tokens)
  | n + 1, tokens, definition =>
      match tokens with
      | [] => .error ⟨"unterminated root operation types", SourcePosition.start⟩
      | token :: _ =>
          if token.isPunctuator '}' then
            .error ⟨"expected at least one root operation type", token.position⟩
          else do
            let (definition', rest') ← parseRootOperationType definition tokens
            parseRootOperationTypesTail n rest' definition'

/-- Parse a schema definition after any description. `tokens` begins with the `schema` keyword. -/
private def parseSchemaDefinition :
    Nat → Option String → List Token → Except ParseError (SchemaDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, description, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'schema'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "schema" => do
              let (directives, rest₁) ← parseDirectives n true rest
              match rest₁ with
              | brace :: rest₂ =>
                  if brace.isPunctuator '{' then
                    parseRootOperationTypesAfterOpen n rest₂
                      ({ description := description, directives := directives } : SchemaDefinition)
                  else .error (unexpectedToken brace "'{'")
              | [] => .error ⟨"expected '{' after 'schema'", SourcePosition.start⟩
          | _ => .error (unexpectedToken token "'schema'")

/-- Parse one type-system definition and add it to the document being assembled. -/
private def parseDefinition :
    Nat → List Token → ParsedDocument → Except ParseError (ParsedDocument × List Token)
  | 0, tokens, _ => .error (parserBudgetError tokens)
  | n + 1, tokens, document =>
      let (description, rest) := parseOptionalDescription tokens
      match rest with
      | [] => .error ⟨"expected a type-system definition", SourcePosition.start⟩
      | token :: _ =>
          match token.kind with
          | .name "schema" => do
              let (definition, rest₁) ← parseSchemaDefinition n description rest
              match document.schemaDefinition with
              | some _ =>
                  .error ⟨"a document may declare only one schema definition", token.position⟩
              | none =>
                  .ok ({ document with schemaDefinition := some definition }, rest₁)
          | .name "scalar" => do
              let (definition, rest₁) ← parseScalarTypeDefinition n description rest
              .ok ({ document with types := .scalar definition :: document.types }, rest₁)
          | .name "type" => do
              let (definition, rest₁) ← parseObjectTypeDefinition n description rest
              .ok ({ document with types := .object definition :: document.types }, rest₁)
          | .name "interface" => do
              let (definition, rest₁) ← parseInterfaceTypeDefinition n description rest
              .ok ({ document with types := .interface definition :: document.types }, rest₁)
          | .name "union" => do
              let (definition, rest₁) ← parseUnionTypeDefinition n description rest
              .ok ({ document with types := .union definition :: document.types }, rest₁)
          | .name "enum" => do
              let (definition, rest₁) ← parseEnumTypeDefinition n description rest
              .ok ({ document with types := .enum definition :: document.types }, rest₁)
          | .name "input" => do
              let (definition, rest₁) ← parseInputObjectTypeDefinition n description rest
              .ok ({ document with types := .inputObject definition :: document.types }, rest₁)
          | .name "directive" => do
              let (definition, rest₁) ← parseDirectiveDefinition n description rest
              .ok
                ({ document with
                   directiveDefinitions := definition :: document.directiveDefinitions },
                  rest₁)
          | .name "extend" =>
              .error ⟨"type-system extensions are not supported", token.position⟩
          | _ => .error (unexpectedToken token "a type-system definition")

/-- Parse the document's definitions up to the end-of-input token. -/
private def parseDocument :
    Nat → List Token → ParsedDocument → Except ParseError (ParsedDocument × List Token)
  | 0, tokens, _ => .error (parserBudgetError tokens)
  | n + 1, tokens, document =>
      match tokens with
      | [] => .ok (document, [])
      | token :: _ =>
          if token.kind = .eof then .ok (document, tokens)
          else do
            let (document', rest) ← parseDefinition n tokens document
            parseDocument n rest document'

/-- Build the model schema from the document's definitions. The type and directive-definition
lists are restored to source order. A schema definition supplies the roots directly; without
one, the model's default root operation types are resolved over the assembled types. -/
private def assemble (document : ParsedDocument) : Schema :=
  let types := document.types.reverse
  let directiveDefinitions := document.directiveDefinitions.reverse
  match document.schemaDefinition with
  | some definition =>
      { description := definition.description
        queryRoot := definition.queryRoot
        mutationRoot := definition.mutationRoot
        subscriptionRoot := definition.subscriptionRoot
        directives := definition.directives
        types := types
        directiveDefinitions := directiveDefinitions }
  | none =>
      let schema : Schema := { types := types, directiveDefinitions := directiveDefinitions }
      match Schema.defaultRootOperationTypes schema with
      | some roots =>
          { schema with
            queryRoot := some roots.query
            mutationRoot := roots.mutation
            subscriptionRoot := roots.subscription }
      | none => schema

/-- Parse an SDL document into a schema. The result is the schema model, or a `ParseError`
carrying the one-based line and column at which parsing stopped. -/
def parse (source : String) : Except ParseError Schema := do
  let tokens ← lex source
  match tokens with
  | [] =>
      .error ⟨"expected a definition, found the end of the document", SourcePosition.start⟩
  | first :: _ =>
      if first.kind = .eof then
        .error ⟨"expected a definition, found the end of the document", first.position⟩
      else do
        let (document, rest) ← parseDocument (tokens.length * 16 + 1024) tokens {}
        match rest with
        | [] => .error ⟨"the token stream has no end-of-input token", SourcePosition.start⟩
        | token :: _ =>
            if token.kind = .eof then .ok (assemble document)
            else .error (unexpectedToken token "the end of the document")

end GraphQL.Schema.SDL
