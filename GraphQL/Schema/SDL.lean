import GraphQL.Schema.Type
import GraphQL.Language.Parser
import GraphQL.Language.Printer

/-!
# `GraphQL.Schema.SDL`

The SDL module parses schema definitions and prints parser-produced schema models as canonical SDL.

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

The parser accepts the type-system extensions of the September 2026 edition: schema, scalar,
object, interface, union, enum, and input-object extensions, and directive-definition
extensions. An extension is folded into exactly one matching base definition of the same kind;
no separate extension value is kept and no base is synthesized. A type or directive definition
takes the first source position of its base definition or any extension, and every merged
member and directive-application list keeps source order across the base and all extensions, so
an extension written before its base still contributes where it was written. A missing or
wrong-kind base, a duplicate base, a repeated explicit schema root-operation slot, and a
repeated structural member — field, implemented interface, union member, enum value, or input
field — are refused. A schema extension without an explicit schema definition starts from
`Schema.defaultRootOperationTypes` over the collected base types, so an explicitly written
extension root replaces the inferred root for that operation.

Directive applications are preserved exactly as written, in source order. The parser checks
only what merging requires: it does not validate directive existence, repeatability, locations,
or arguments, nor interface field compatibility, union-member kinds, or `@oneOf`. Those are
well-formedness or validation questions rather than parsing ones.

The parser is pure and total. It carries an explicit step budget derived from the token count,
so totality does not depend on termination proofs.

The public `print` function writes a schema model as canonical SDL in stable model order,
normalizing merged extensions to base definitions. For a schema returned by `parse`, parsing
the printed text returns an equal model, and printing that reparsed model yields the same text.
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

/-- A schema extension: the directive applications attached to it and the root operation type
names it writes. An extension production carries no description. -/
private structure SchemaExtension where
  /-- Directive applications attached to the extension, in declared order. -/
  directives : List Directive := []
  /-- The query root operation type's name, when the extension wrote one. -/
  queryRoot : Option String := none
  /-- The mutation root operation type's name, when the extension wrote one. -/
  mutationRoot : Option String := none
  /-- The subscription root operation type's name, when the extension wrote one. -/
  subscriptionRoot : Option String := none
deriving Repr, BEq

/-- A directive-definition extension: the directive it extends and the applications it adds. -/
private structure DirectiveExtension where
  /-- The extended directive's name, without the `@`. -/
  name : String
  /-- Directive applications attached to the extension, in declared order. -/
  directives : List Directive := []
deriving Repr, BEq

/-- One source entry of a document: a definition or an extension, in source order. -/
private inductive Entry where
  /-- A schema definition and the position of its `schema` keyword. -/
  | schemaDefinition (position : SourcePosition) (definition : SchemaDefinition)
  /-- A schema extension and the position of its `extend` keyword. -/
  | schemaExtension (position : SourcePosition) (extension : SchemaExtension)
  /-- A type definition and the position of its kind keyword. -/
  | typeDefinition (position : SourcePosition) (definition : TypeDefinition)
  /-- A type extension and the position of its `extend` keyword. -/
  | typeExtension (position : SourcePosition) (extension : TypeDefinition)
  /-- A directive definition and the position of its `directive` keyword. -/
  | directiveDefinition (position : SourcePosition) (definition : DirectiveDefinition)
  /-- A directive-definition extension and the position of its `extend` keyword. -/
  | directiveExtension (position : SourcePosition) (extension : DirectiveExtension)

/-- The entries a document wrote, accumulated in reverse source order while parsing. -/
private structure ParsedDocument where
  /-- The document's definitions and extensions, in reverse source order while parsing. -/
  entries : List Entry := []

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

/-- Parse a schema extension after its `extend schema` head. The grammar requires at least one
root operation type or at least one directive. -/
private def parseSchemaExtension :
    Nat → List Token → Except ParseError (SchemaExtension × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens => do
      let (directives, rest) ← parseDirectives n true tokens
      match rest with
      | brace :: rest' =>
          if brace.isPunctuator '{' then do
            let (definition, rest'') ←
              parseRootOperationTypesAfterOpen n rest'
                ({ directives := directives } : SchemaDefinition)
            .ok
              ({ directives := definition.directives
                 queryRoot := definition.queryRoot
                 mutationRoot := definition.mutationRoot
                 subscriptionRoot := definition.subscriptionRoot },
                rest'')
          else
            if directives.isEmpty then
              .error
                ⟨"a schema extension must add a root operation type or a directive",
                  brace.position⟩
            else .ok ({ directives := directives }, rest)
      | [] =>
          if directives.isEmpty then
            .error
              ⟨"a schema extension must add a root operation type or a directive",
                SourcePosition.start⟩
          else .ok ({ directives := directives }, [])

/-- The position where a construct stopped before its required continuation. Every token list
ends with the end-of-input token, so a construct that ends at the input reports just past its
last character rather than the keyword that began it. -/
private def stoppedPosition (tokens : List Token) (fallback : SourcePosition) : SourcePosition :=
  match tokens with
  | token :: _ => token.position
  | [] => fallback

/-- Parse a scalar extension after its `extend scalar` head. The grammar requires at least one
directive. -/
private def parseScalarTypeExtension :
    Nat → SourcePosition → List Token → Except ParseError (TypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, position, tokens => do
      let (name, rest₁) ← parseName tokens "a scalar type name"
      let (directives, rest₂) ← parseDirectives n true rest₁
      if directives.isEmpty then
        .error
          ⟨"a scalar type extension must add at least one directive",
            stoppedPosition rest₂ position⟩
      else .ok (.scalar { name := name, directives := directives }, rest₂)

/-- Parse an object type extension after its `extend type` head. The grammar requires at least
one field, at least one directive, or at least one interface. -/
private def parseObjectTypeExtension :
    Nat → SourcePosition → List Token → Except ParseError (TypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, position, tokens => do
      let (name, rest₁) ← parseName tokens "an object type name"
      let (interfaces, rest₂) ← parseImplementsInterfaces n rest₁
      let (directives, rest₃) ← parseDirectives n true rest₂
      let (fields, rest₄) ← parseFieldsDefinition n rest₃
      if interfaces.isEmpty && directives.isEmpty && fields.isEmpty then
        .error
          ⟨"an object type extension must add an interface, a directive, or a field",
            stoppedPosition rest₄ position⟩
      else
        .ok
          (.object
            { name := name
              interfaces := interfaces
              fields := fields
              directives := directives },
            rest₄)

/-- Parse an interface type extension after its `extend interface` head. The grammar requires
at least one field, at least one directive, or at least one interface. -/
private def parseInterfaceTypeExtension :
    Nat → SourcePosition → List Token → Except ParseError (TypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, position, tokens => do
      let (name, rest₁) ← parseName tokens "an interface type name"
      let (interfaces, rest₂) ← parseImplementsInterfaces n rest₁
      let (directives, rest₃) ← parseDirectives n true rest₂
      let (fields, rest₄) ← parseFieldsDefinition n rest₃
      if interfaces.isEmpty && directives.isEmpty && fields.isEmpty then
        .error
          ⟨"an interface type extension must add an interface, a directive, or a field",
            stoppedPosition rest₄ position⟩
      else
        .ok
          (.interface
            { name := name
              interfaces := interfaces
              fields := fields
              directives := directives },
            rest₄)

/-- Parse a union type extension after its `extend union` head. The grammar requires at least
one member type or at least one directive. -/
private def parseUnionTypeExtension :
    Nat → SourcePosition → List Token → Except ParseError (TypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, position, tokens => do
      let (name, rest₁) ← parseName tokens "a union type name"
      let (directives, rest₂) ← parseDirectives n true rest₁
      let (members, rest₃) ← parseUnionMemberTypes n rest₂
      if directives.isEmpty && members.isEmpty then
        .error
          ⟨"a union type extension must add a member type or a directive",
            stoppedPosition rest₃ position⟩
      else .ok (.union { name := name, members := members, directives := directives }, rest₃)

/-- Parse an enum type extension after its `extend enum` head. The grammar requires at least
one enum value or at least one directive. -/
private def parseEnumTypeExtension :
    Nat → SourcePosition → List Token → Except ParseError (TypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, position, tokens => do
      let (name, rest₁) ← parseName tokens "an enum type name"
      let (directives, rest₂) ← parseDirectives n true rest₁
      let (values, rest₃) ← parseEnumValuesDefinition n rest₂
      if directives.isEmpty && values.isEmpty then
        .error
          ⟨"an enum type extension must add an enum value or a directive",
            stoppedPosition rest₃ position⟩
      else .ok (.enum { name := name, values := values, directives := directives }, rest₃)

/-- Parse an input-object type extension after its `extend input` head. The grammar requires
at least one input field or at least one directive. -/
private def parseInputObjectTypeExtension :
    Nat → SourcePosition → List Token → Except ParseError (TypeDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, position, tokens => do
      let (name, rest₁) ← parseName tokens "an input object type name"
      let (directives, rest₂) ← parseDirectives n true rest₁
      let (inputFields, rest₃) ← parseInputFieldsDefinition n rest₂
      if directives.isEmpty && inputFields.isEmpty then
        .error
          ⟨"an input object type extension must add an input field or a directive",
            stoppedPosition rest₃ position⟩
      else
        .ok
          (.inputObject
            { name := name
              inputFields := inputFields
              directives := directives },
            rest₃)

/-- Parse a directive-definition extension after its `extend directive` head. The grammar
requires at least one directive application. -/
private def parseDirectiveExtension :
    Nat → SourcePosition → List Token → Except ParseError (DirectiveExtension × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, position, tokens =>
      match tokens with
      | atToken :: rest =>
          if atToken.isPunctuator '@' then do
            let (name, rest₁) ← parseName rest "a directive name"
            let (directives, rest₂) ← parseDirectives n true rest₁
            if directives.isEmpty then
              .error
                ⟨"a directive extension must add at least one directive application",
                  stoppedPosition rest₂ position⟩
            else .ok ({ name := name, directives := directives }, rest₂)
          else .error (unexpectedToken atToken "'@'")
      | [] => .error ⟨"expected '@' after 'extend directive'", SourcePosition.start⟩

/-- Parse a type-system extension. `tokens` begins with the `extend` keyword. An extension
production carries no description, so the caller refuses one. -/
private def parseExtension :
    Nat → List Token → Except ParseError (Entry × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      match tokens with
      | [] => .error ⟨"expected 'extend'", SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .name "extend" =>
              let position := token.position
              match rest with
              | [] => .error ⟨"expected an extension kind after 'extend'", SourcePosition.start⟩
              | kindToken :: rest' =>
                  match kindToken.kind with
                  | .name "schema" => do
                      let (extension, rest'') ← parseSchemaExtension n rest'
                      .ok (.schemaExtension position extension, rest'')
                  | .name "scalar" => do
                      let (extension, rest'') ← parseScalarTypeExtension n position rest'
                      .ok (.typeExtension position extension, rest'')
                  | .name "type" => do
                      let (extension, rest'') ← parseObjectTypeExtension n position rest'
                      .ok (.typeExtension position extension, rest'')
                  | .name "interface" => do
                      let (extension, rest'') ← parseInterfaceTypeExtension n position rest'
                      .ok (.typeExtension position extension, rest'')
                  | .name "union" => do
                      let (extension, rest'') ← parseUnionTypeExtension n position rest'
                      .ok (.typeExtension position extension, rest'')
                  | .name "enum" => do
                      let (extension, rest'') ← parseEnumTypeExtension n position rest'
                      .ok (.typeExtension position extension, rest'')
                  | .name "input" => do
                      let (extension, rest'') ← parseInputObjectTypeExtension n position rest'
                      .ok (.typeExtension position extension, rest'')
                  | .name "directive" => do
                      let (extension, rest'') ← parseDirectiveExtension n position rest'
                      .ok (.directiveExtension position extension, rest'')
                  | _ =>
                      .error
                        (unexpectedToken kindToken
                          "'schema', 'scalar', 'type', 'interface', 'union', 'enum', 'input', \
                            or 'directive'")
          | _ => .error (unexpectedToken token "'extend'")

/-- Parse one type-system definition and add it to the document being assembled. -/
private def parseDefinition :
    Nat → List Token → ParsedDocument → Except ParseError (ParsedDocument × List Token)
  | 0, tokens, _ => .error (parserBudgetError tokens)
  | n + 1, tokens, document =>
      let (description, rest) := parseOptionalDescription tokens
      match rest with
      | [] => .error ⟨"expected a type-system definition or extension", SourcePosition.start⟩
      | token :: _ =>
          match token.kind with
          | .name "schema" => do
              let (definition, rest₁) ← parseSchemaDefinition n description rest
              if document.entries.any (fun entry =>
                  match entry with
                  | .schemaDefinition _ _ => true
                  | _ => false) then
                .error ⟨"a document may declare only one schema definition", token.position⟩
              else
                .ok
                  ({ document with
                     entries :=
                       .schemaDefinition token.position definition :: document.entries },
                    rest₁)
          | .name "scalar" => do
              let (definition, rest₁) ← parseScalarTypeDefinition n description rest
              .ok
                ({ document with
                   entries :=
                     .typeDefinition token.position (.scalar definition) :: document.entries },
                  rest₁)
          | .name "type" => do
              let (definition, rest₁) ← parseObjectTypeDefinition n description rest
              .ok
                ({ document with
                   entries :=
                     .typeDefinition token.position (.object definition) :: document.entries },
                  rest₁)
          | .name "interface" => do
              let (definition, rest₁) ← parseInterfaceTypeDefinition n description rest
              .ok
                ({ document with
                   entries :=
                     .typeDefinition token.position (.interface definition) :: document.entries },
                  rest₁)
          | .name "union" => do
              let (definition, rest₁) ← parseUnionTypeDefinition n description rest
              .ok
                ({ document with
                   entries :=
                     .typeDefinition token.position (.union definition) :: document.entries },
                  rest₁)
          | .name "enum" => do
              let (definition, rest₁) ← parseEnumTypeDefinition n description rest
              .ok
                ({ document with
                   entries :=
                     .typeDefinition token.position (.enum definition) :: document.entries },
                  rest₁)
          | .name "input" => do
              let (definition, rest₁) ← parseInputObjectTypeDefinition n description rest
              .ok
                ({ document with
                   entries :=
                     .typeDefinition token.position (.inputObject definition) ::
                       document.entries },
                  rest₁)
          | .name "directive" => do
              let (definition, rest₁) ← parseDirectiveDefinition n description rest
              .ok
                ({ document with
                   entries :=
                     .directiveDefinition token.position definition :: document.entries },
                  rest₁)
          | .name "extend" =>
              match description with
              | some _ =>
                  .error
                    ⟨"a description cannot precede a type-system extension", token.position⟩
              | none => do
                  let (entry, rest₁) ← parseExtension n rest
                  .ok ({ document with entries := entry :: document.entries }, rest₁)
          | _ => .error (unexpectedToken token "a type-system definition or extension")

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

/-- Whether two type definitions are the same kind. -/
private def sameTypeKind : TypeDefinition → TypeDefinition → Bool
  | .scalar _, .scalar _ => true
  | .object _, .object _ => true
  | .interface _, .interface _ => true
  | .union _, .union _ => true
  | .enum _, .enum _ => true
  | .inputObject _, .inputObject _ => true
  | _, _ => false

/-- The source-word name of a type definition's kind, for an error message. -/
private def typeKindName : TypeDefinition → String
  | .scalar _ => "scalar"
  | .object _ => "object"
  | .interface _ => "interface"
  | .union _ => "union"
  | .enum _ => "enum"
  | .inputObject _ => "input object"

/-- One type-definition or type-extension contribution to a type, in source order. -/
private structure TypeContribution where
  /-- The position of the contribution's keyword. -/
  position : SourcePosition
  /-- Whether the contribution is a definition rather than an extension. -/
  isDefinition : Bool
  /-- The definition or extension payload. -/
  definition : TypeDefinition

/-- One directive-definition or directive-extension contribution, in source order. -/
private structure DirectiveContribution where
  /-- The position of the contribution's keyword. -/
  position : SourcePosition
  /-- Whether the contribution is a definition rather than an extension. -/
  isDefinition : Bool
  /-- The definition or extension payload. -/
  definition : DirectiveDefinition

/-- One schema-definition or schema-extension contribution, in source order. -/
private structure SchemaContribution where
  /-- The position of the contribution's keyword. -/
  position : SourcePosition
  /-- Whether the contribution is a definition rather than an extension. -/
  isDefinition : Bool
  /-- The description the contribution wrote; only a definition can supply one. -/
  description : Option String
  /-- Directive applications attached to the contribution, in declared order. -/
  directives : List Directive
  /-- The query root operation type name the contribution wrote, if any. -/
  queryRoot : Option String
  /-- The mutation root operation type name the contribution wrote, if any. -/
  mutationRoot : Option String
  /-- The subscription root operation type name the contribution wrote, if any. -/
  subscriptionRoot : Option String

/-- Find the first repeated projected name among positioned items. -/
private def findDuplicateFrom {α : Type} (project : α → String) (seen : List String)
    (items : List (SourcePosition × α)) : Option (String × SourcePosition) :=
  match items with
  | [] => none
  | (position, item) :: rest =>
      let key := project item
      if seen.contains key then some (key, position)
      else findDuplicateFrom project (key :: seen) rest

/-- Find the first repeated projected name among positioned items. -/
private def findDuplicate {α : Type} (project : α → String)
    (items : List (SourcePosition × α)) : Option (String × SourcePosition) :=
  findDuplicateFrom project [] items

/-- Refuse a repeated projected name, describing the conflict on failure. -/
private def ensureUnique {α : Type} (describe : String → String) (project : α → String)
    (items : List (SourcePosition × α)) : Except ParseError Unit :=
  match findDuplicate project items with
  | some (key, position) => .error ⟨describe key, position⟩
  | none => .ok ()

/-- The name a type entry contributes, when the entry contributes a type. -/
private def entryTypeName? : Entry → Option String
  | .typeDefinition _ definition => some definition.name
  | .typeExtension _ extension => some extension.name
  | _ => none

/-- The name a directive entry contributes, when the entry contributes a directive. -/
private def entryDirectiveName? : Entry → Option String
  | .directiveDefinition _ definition => some definition.name
  | .directiveExtension _ extension => some extension.name
  | _ => none

/-- The first-occurrence order of the optional names entries contribute. -/
private def firstNamesFrom (project : Entry → Option String) (seen names : List String)
    (entries : List Entry) : List String :=
  match entries with
  | [] => names.reverse
  | entry :: rest =>
      match project entry with
      | some name =>
          if seen.contains name then firstNamesFrom project seen names rest
          else firstNamesFrom project (name :: seen) (name :: names) rest
      | none => firstNamesFrom project seen names rest

/-- The first-occurrence order of the optional names entries contribute. -/
private def firstNames (project : Entry → Option String) (entries : List Entry) : List String :=
  firstNamesFrom project [] [] entries

/-- The type contributions to `name`, in source order. -/
private def typeContributions (entries : List Entry) (name : String) :
    List TypeContribution :=
  entries.filterMap fun entry =>
    match entry with
    | .typeDefinition position definition =>
        if definition.name = name then
          some { position := position, isDefinition := true, definition := definition }
        else none
    | .typeExtension position extension =>
        if extension.name = name then
          some { position := position, isDefinition := false, definition := extension }
        else none
    | _ => none

/-- The directive-definition contributions to `name`, in source order. -/
private def directiveContributions (entries : List Entry) (name : String) :
    List DirectiveContribution :=
  entries.filterMap fun entry =>
    match entry with
    | .directiveDefinition position definition =>
        if definition.name = name then
          some { position := position, isDefinition := true, definition := definition }
        else none
    | .directiveExtension position extension =>
        if extension.name = name then
          some
            { position := position
              isDefinition := false
              definition :=
                { name := extension.name, directives := extension.directives } }
        else none
    | _ => none

/-- The schema-definition and schema-extension contributions, in source order. -/
private def schemaContributions (entries : List Entry) : List SchemaContribution :=
  entries.filterMap fun entry =>
    match entry with
    | .schemaDefinition position definition =>
        some
          { position := position
            isDefinition := true
            description := definition.description
            directives := definition.directives
            queryRoot := definition.queryRoot
            mutationRoot := definition.mutationRoot
            subscriptionRoot := definition.subscriptionRoot }
    | .schemaExtension position extension =>
        some
          { position := position
            isDefinition := false
            description := none
            directives := extension.directives
            queryRoot := extension.queryRoot
            mutationRoot := extension.mutationRoot
            subscriptionRoot := extension.subscriptionRoot }
    | _ => none

/-- Refuse a repeated type or directive-definition name in the document. -/
private def ensureUniqueDefinitions (entries : List Entry) : Except ParseError Unit := do
  ensureUnique
    (fun name => s!"the type '{name}' is defined more than once")
    (fun name => name)
    (entries.filterMap fun entry =>
      match entry with
      | .typeDefinition position definition => some (position, definition.name)
      | _ => none)
  ensureUnique
    (fun name => s!"the directive definition '@{name}' is defined more than once")
    (fun name => name)
    (entries.filterMap fun entry =>
      match entry with
      | .directiveDefinition position definition => some (position, definition.name)
      | _ => none)

/-- Refuse a contribution whose type kind differs from the base definition's kind. -/
private def ensureSameKind (name : String) (base : TypeDefinition)
    (contributions : List TypeContribution) : Except ParseError Unit :=
  match contributions.find? (fun contribution => !sameTypeKind base contribution.definition) with
  | some contribution =>
      .error
        ⟨s!"the type '{name}' is extended as a {typeKindName contribution.definition} but \
            defined as a {typeKindName base}",
          contribution.position⟩
  | none => .ok ()

/-- Merge the contributions to one type, refusing duplicate structural members. The source order
of the base and every extension is preserved in each merged list. -/
private def assembleType (entries : List Entry) (name : String) :
    Except ParseError TypeDefinition := do
  let contributions := typeContributions entries name
  let base ←
    match contributions.find? (fun contribution => contribution.isDefinition) with
    | some contribution => .ok contribution
    | none =>
        match contributions.head? with
        | some contribution =>
            .error ⟨s!"the type '{name}' is extended but never defined", contribution.position⟩
        | none => .error ⟨s!"the type '{name}' is missing", SourcePosition.start⟩
  ensureSameKind name base.definition contributions
  match base.definition with
  | .scalar baseDefinition =>
      let parts : List (SourcePosition × ScalarTypeDefinition) :=
        contributions.filterMap fun contribution =>
          match contribution.definition with
          | .scalar definition => some (contribution.position, definition)
          | _ => none
      .ok
        (.scalar
          { name := baseDefinition.name
            description := baseDefinition.description
            directives := parts.flatMap (fun (_, definition) => definition.directives) })
  | .object baseDefinition =>
      let parts : List (SourcePosition × ObjectTypeDefinition) :=
        contributions.filterMap fun contribution =>
          match contribution.definition with
          | .object definition => some (contribution.position, definition)
          | _ => none
      ensureUnique
        (fun field => s!"the field '{field}' is declared more than once on type '{name}'")
        FieldDefinition.name
        (parts.flatMap fun (position, definition) =>
          definition.fields.map fun field => (position, field))
      ensureUnique
        (fun interfaceName =>
          s!"the interface '{interfaceName}' is implemented more than once by '{name}'")
        (fun interfaceName => interfaceName)
        (parts.flatMap fun (position, definition) =>
          definition.interfaces.map fun interfaceName => (position, interfaceName))
      .ok
        (.object
          { name := baseDefinition.name
            description := baseDefinition.description
            interfaces := parts.flatMap (fun (_, definition) => definition.interfaces)
            fields := parts.flatMap (fun (_, definition) => definition.fields)
            directives := parts.flatMap (fun (_, definition) => definition.directives) })
  | .interface baseDefinition =>
      let parts : List (SourcePosition × InterfaceTypeDefinition) :=
        contributions.filterMap fun contribution =>
          match contribution.definition with
          | .interface definition => some (contribution.position, definition)
          | _ => none
      ensureUnique
        (fun field => s!"the field '{field}' is declared more than once on type '{name}'")
        FieldDefinition.name
        (parts.flatMap fun (position, definition) =>
          definition.fields.map fun field => (position, field))
      ensureUnique
        (fun interfaceName =>
          s!"the interface '{interfaceName}' is implemented more than once by '{name}'")
        (fun interfaceName => interfaceName)
        (parts.flatMap fun (position, definition) =>
          definition.interfaces.map fun interfaceName => (position, interfaceName))
      .ok
        (.interface
          { name := baseDefinition.name
            description := baseDefinition.description
            interfaces := parts.flatMap (fun (_, definition) => definition.interfaces)
            fields := parts.flatMap (fun (_, definition) => definition.fields)
            directives := parts.flatMap (fun (_, definition) => definition.directives) })
  | .union baseDefinition =>
      let parts : List (SourcePosition × UnionTypeDefinition) :=
        contributions.filterMap fun contribution =>
          match contribution.definition with
          | .union definition => some (contribution.position, definition)
          | _ => none
      ensureUnique
        (fun member => s!"the union member '{member}' is declared more than once on '{name}'")
        (fun member => member)
        (parts.flatMap fun (position, definition) =>
          definition.members.map fun member => (position, member))
      .ok
        (.union
          { name := baseDefinition.name
            description := baseDefinition.description
            members := parts.flatMap (fun (_, definition) => definition.members)
            directives := parts.flatMap (fun (_, definition) => definition.directives) })
  | .enum baseDefinition =>
      let parts : List (SourcePosition × EnumTypeDefinition) :=
        contributions.filterMap fun contribution =>
          match contribution.definition with
          | .enum definition => some (contribution.position, definition)
          | _ => none
      ensureUnique
        (fun value => s!"the enum value '{value}' is declared more than once on type '{name}'")
        EnumValueDefinition.name
        (parts.flatMap fun (position, definition) =>
          definition.values.map fun value => (position, value))
      .ok
        (.enum
          { name := baseDefinition.name
            description := baseDefinition.description
            values := parts.flatMap (fun (_, definition) => definition.values)
            directives := parts.flatMap (fun (_, definition) => definition.directives) })
  | .inputObject baseDefinition =>
      let parts : List (SourcePosition × InputObjectTypeDefinition) :=
        contributions.filterMap fun contribution =>
          match contribution.definition with
          | .inputObject definition => some (contribution.position, definition)
          | _ => none
      ensureUnique
        (fun field => s!"the input field '{field}' is declared more than once on type '{name}'")
        InputValueDefinition.name
        (parts.flatMap fun (position, definition) =>
          definition.inputFields.map fun field => (position, field))
      .ok
        (.inputObject
          { name := baseDefinition.name
            description := baseDefinition.description
            inputFields := parts.flatMap (fun (_, definition) => definition.inputFields)
            directives := parts.flatMap (fun (_, definition) => definition.directives) })

/-- Merge the contributions to one directive definition, preserving application order. -/
private def assembleDirectiveDefinition (entries : List Entry) (name : String) :
    Except ParseError DirectiveDefinition := do
  let contributions := directiveContributions entries name
  let definition ←
    match contributions.find? (fun contribution => contribution.isDefinition) with
    | some contribution => .ok contribution.definition
    | none =>
        match contributions.head? with
        | some contribution =>
            .error
              ⟨s!"the directive '@{name}' is extended but never defined", contribution.position⟩
        | none =>
            .error ⟨s!"the directive definition '@{name}' is missing", SourcePosition.start⟩
  .ok
    { definition with
      directives := contributions.flatMap fun contribution => contribution.definition.directives }

/-- Add one explicitly written root operation type name, refusing a second write. -/
private def mergeRootSlot (slot : String) (current written : Option String)
    (position : SourcePosition) : Except ParseError (Option String) :=
  match written with
  | none => .ok current
  | some value =>
      match current with
      | some _ =>
          .error ⟨s!"the '{slot}' root operation type is defined more than once", position⟩
      | none => .ok (some value)

/-- The explicitly written value of one schema root across the definition and extensions. -/
private def explicitRootFrom (slot : String) (project : SchemaContribution → Option String)
    (current : Option String) (contributions : List SchemaContribution) :
    Except ParseError (Option String) :=
  match contributions with
  | [] => .ok current
  | contribution :: rest => do
      let next ← mergeRootSlot slot current (project contribution) contribution.position
      explicitRootFrom slot project next rest

/-- The explicitly written value of one schema root across the definition and extensions. -/
private def explicitRoot (slot : String) (project : SchemaContribution → Option String)
    (contributions : List SchemaContribution) : Except ParseError (Option String) :=
  explicitRootFrom slot project none contributions

/-- The value an explicit source wrote, falling back to an inferred value when it wrote none. -/
private def preferExplicit (explicit fallback : Option String) : Option String :=
  match explicit with
  | some _ => explicit
  | none => fallback

/-- Build the schema from its definition and extensions. Without an explicit schema definition,
the default root operation types are inferred from the merged types; a schema extension then
writes over the inferred roots it names. -/
private def assembleSchema (entries : List Entry) (types : List TypeDefinition)
    (directiveDefinitions : List DirectiveDefinition) : Except ParseError Schema := do
  let contributions := schemaContributions entries
  let definition := contributions.find? (fun contribution => contribution.isDefinition)
  let directives := contributions.flatMap fun contribution => contribution.directives
  let queryRoot ← explicitRoot "query" (fun contribution => contribution.queryRoot) contributions
  let mutationRoot ←
    explicitRoot "mutation" (fun contribution => contribution.mutationRoot) contributions
  let subscriptionRoot ←
    explicitRoot "subscription" (fun contribution => contribution.subscriptionRoot)
      contributions
  match definition with
  | some definition =>
      .ok
        { description := definition.description
          queryRoot := queryRoot
          mutationRoot := mutationRoot
          subscriptionRoot := subscriptionRoot
          directives := directives
          types := types
          directiveDefinitions := directiveDefinitions }
  | none =>
      let schema : Schema := { types := types, directiveDefinitions := directiveDefinitions }
      if contributions.isEmpty then
        match Schema.defaultRootOperationTypes schema with
        | some roots =>
            .ok
              { schema with
                queryRoot := some roots.query
                mutationRoot := roots.mutation
                subscriptionRoot := roots.subscription }
        | none => .ok schema
      else
        match Schema.defaultRootOperationTypes schema with
        | some roots =>
            .ok
              { schema with
                directives := directives
                queryRoot := preferExplicit queryRoot (some roots.query)
                mutationRoot := preferExplicit mutationRoot roots.mutation
                subscriptionRoot := preferExplicit subscriptionRoot roots.subscription }
        | none =>
            match contributions.head? with
            | some contribution =>
                .error
                  ⟨"a schema extension requires an explicit or implicit schema definition",
                    contribution.position⟩
            | none =>
                .error ⟨"a schema extension requires a schema definition", SourcePosition.start⟩

/-- Build the model schema from the document's entries. The type and directive-definition lists
keep each final entry at the first source occurrence of its base definition or any extension. -/
private def assemble (document : ParsedDocument) : Except ParseError Schema := do
  let entries := document.entries.reverse
  ensureUniqueDefinitions entries
  let types ← (firstNames entryTypeName? entries).mapM (assembleType entries)
  let directiveDefinitions ←
    (firstNames entryDirectiveName? entries).mapM (assembleDirectiveDefinition entries)
  assembleSchema entries types directiveDefinitions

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
            if token.kind = .eof then assemble document
            else .error (unexpectedToken token "the end of the document")

/-- The source name of a directive location. -/
private def printDirectiveLocation : DirectiveLocation → String
  | .query => "QUERY"
  | .mutation => "MUTATION"
  | .subscription => "SUBSCRIPTION"
  | .field => "FIELD"
  | .fragmentDefinition => "FRAGMENT_DEFINITION"
  | .fragmentSpread => "FRAGMENT_SPREAD"
  | .inlineFragment => "INLINE_FRAGMENT"
  | .variableDefinition => "VARIABLE_DEFINITION"
  | .schema => "SCHEMA"
  | .scalar => "SCALAR"
  | .object => "OBJECT"
  | .fieldDefinition => "FIELD_DEFINITION"
  | .argumentDefinition => "ARGUMENT_DEFINITION"
  | .interface => "INTERFACE"
  | .union => "UNION"
  | .enum => "ENUM"
  | .enumValue => "ENUM_VALUE"
  | .inputObject => "INPUT_OBJECT"
  | .inputFieldDefinition => "INPUT_FIELD_DEFINITION"
  | .directiveDefinition => "DIRECTIVE_DEFINITION"

/-- A directive location list, separated by `|`. -/
private def printDirectiveLocations (locations : List DirectiveLocation) : String :=
  String.intercalate " | " (locations.map printDirectiveLocation)

/-- The line a description occupies, indented at a nesting depth. A block-string description
keeps its internal lines as `GraphQL.Language.Printer.printString` wrote them. -/
private def printDescription (depth : Nat) (description : Option String) : String :=
  match description with
  | none => ""
  | some description => indent depth ++ printString description ++ "\n"

/-- The name, type reference, optional default value, and attached directive applications of an
input value definition. -/
private def printInputValue (definition : InputValueDefinition) : String :=
  definition.name ++ ": " ++ printType definition.typeRef
    ++ (match definition.defaultValue with
        | some value => " = " ++ printValue value
        | none => "")
    ++ printDirectives definition.directives

/-- An input value definition with its description on the same line, for an argument list. -/
private def printInlineInputValue (definition : InputValueDefinition) : String :=
  (match definition.description with
    | some description => printString description ++ " "
    | none => "")
    ++ printInputValue definition

/-- An argument-definition list, or nothing when it holds no definitions. The grammar refuses
an explicitly empty list. -/
private def printArgumentsDefinition (arguments : List InputValueDefinition) : String :=
  match arguments with
  | [] => ""
  | _ => "(" ++ String.intercalate ", " (arguments.map printInlineInputValue) ++ ")"

/-- One field definition at the nesting depth of a type body. -/
private def printFieldDefinition (field : FieldDefinition) : String :=
  printDescription 1 field.description
    ++ indent 1 ++ field.name ++ printArgumentsDefinition field.arguments
      ++ ": " ++ printType field.typeRef ++ printDirectives field.directives

/-- A field-definition body, or nothing when the type holds no fields. The grammar refuses an
explicitly empty body. -/
private def printFieldsDefinition (fields : List FieldDefinition) : String :=
  match fields with
  | [] => ""
  | _ => " {\n" ++ String.intercalate "\n" (fields.map printFieldDefinition) ++ "\n}"

/-- One enum value definition at the nesting depth of an enum body. -/
private def printEnumValueDefinition (value : EnumValueDefinition) : String :=
  printDescription 1 value.description
    ++ indent 1 ++ value.name ++ printDirectives value.directives

/-- An enum value body, or nothing when the enum holds no values. The grammar refuses an
explicitly empty body. -/
private def printEnumValuesDefinition (values : List EnumValueDefinition) : String :=
  match values with
  | [] => ""
  | _ => " {\n" ++ String.intercalate "\n" (values.map printEnumValueDefinition) ++ "\n}"

/-- One input-object field definition at the nesting depth of an input body. -/
private def printInputFieldDefinition (field : InputValueDefinition) : String :=
  printDescription 1 field.description ++ indent 1 ++ printInputValue field

/-- An input-field body, or nothing when the input object holds no fields. The grammar refuses
an explicitly empty body. -/
private def printInputFieldsDefinition (fields : List InputValueDefinition) : String :=
  match fields with
  | [] => ""
  | _ => " {\n" ++ String.intercalate "\n" (fields.map printInputFieldDefinition) ++ "\n}"

/-- The `implements` clause of an object or interface definition, or nothing when it implements
no interfaces. -/
private def printImplementsInterfaces (interfaces : List String) : String :=
  match interfaces with
  | [] => ""
  | _ => " implements " ++ String.intercalate " & " interfaces

/-- One scalar type definition. -/
private def printScalarTypeDefinition (definition : ScalarTypeDefinition) : String :=
  printDescription 0 definition.description
    ++ "scalar " ++ definition.name ++ printDirectives definition.directives

/-- One object type definition. -/
private def printObjectTypeDefinition (definition : ObjectTypeDefinition) : String :=
  printDescription 0 definition.description
    ++ "type " ++ definition.name
    ++ printImplementsInterfaces definition.interfaces
    ++ printDirectives definition.directives
    ++ printFieldsDefinition definition.fields

/-- One interface type definition. -/
private def printInterfaceTypeDefinition (definition : InterfaceTypeDefinition) : String :=
  printDescription 0 definition.description
    ++ "interface " ++ definition.name
    ++ printImplementsInterfaces definition.interfaces
    ++ printDirectives definition.directives
    ++ printFieldsDefinition definition.fields

/-- One union type definition, with its member list omitted when it holds no members. -/
private def printUnionTypeDefinition (definition : UnionTypeDefinition) : String :=
  printDescription 0 definition.description
    ++ "union " ++ definition.name
    ++ printDirectives definition.directives
    ++ (match definition.members with
        | [] => ""
        | members => " = " ++ String.intercalate " | " members)

/-- One enum type definition. -/
private def printEnumTypeDefinition (definition : EnumTypeDefinition) : String :=
  printDescription 0 definition.description
    ++ "enum " ++ definition.name
    ++ printDirectives definition.directives
    ++ printEnumValuesDefinition definition.values

/-- One input-object type definition. -/
private def printInputObjectTypeDefinition (definition : InputObjectTypeDefinition) : String :=
  printDescription 0 definition.description
    ++ "input " ++ definition.name
    ++ printDirectives definition.directives
    ++ printInputFieldsDefinition definition.inputFields

/-- One directive definition. Its attached directive applications follow its arguments and
precede `repeatable on`; a location list is omitted only when the model holds none. -/
private def printDirectiveDefinition (definition : DirectiveDefinition) : String :=
  printDescription 0 definition.description
    ++ "directive @" ++ definition.name
    ++ printArgumentsDefinition definition.arguments
    ++ printDirectives definition.directives
    ++ (if definition.repeatable then " repeatable" else "")
    ++ (match definition.locations with
        | [] => ""
        | locations => " on " ++ printDirectiveLocations locations)

/-- One type definition of a schema, printed as a single base definition. -/
private def printTypeDefinition : TypeDefinition → String
  | .scalar definition => printScalarTypeDefinition definition
  | .object definition => printObjectTypeDefinition definition
  | .interface definition => printInterfaceTypeDefinition definition
  | .union definition => printUnionTypeDefinition definition
  | .enum definition => printEnumTypeDefinition definition
  | .inputObject definition => printInputObjectTypeDefinition definition

/-- One root-operation clause of a schema definition, or nothing when the root is absent. -/
private def printRootOperation (operation : String) (root : Option String) : List String :=
  match root with
  | some name => [indent 1 ++ operation ++ ": " ++ name]
  | none => []

/-- The schema definition, or nothing when the model represents no schema description, no
attached directive applications, and no root. Parsed schemas that represent any of those also
declare at least one root, so the emitted definition has a root-operation body. -/
private def printSchemaDefinition (schema : Schema) : Option String :=
  let roots :=
    printRootOperation "query" schema.queryRoot
      ++ printRootOperation "mutation" schema.mutationRoot
      ++ printRootOperation "subscription" schema.subscriptionRoot
  if schema.description.isNone && schema.directives.isEmpty && roots.isEmpty then
    none
  else
    some
      (printDescription 0 schema.description
        ++ "schema" ++ printDirectives schema.directives
        ++ (match roots with
            | [] => " {\n}"
            | _ => " {\n" ++ String.intercalate "\n" roots ++ "\n}"))

/-- Print a schema model as canonical SDL. For a value returned by `parse`, parsing the result
returns the same model, and printing the reparsed model yields the same text. -/
def print (schema : Schema) : String :=
  let definitions :=
    (match printSchemaDefinition schema with
      | some definition => [definition]
      | none => [])
    ++ schema.types.map printTypeDefinition
    ++ schema.directiveDefinitions.map printDirectiveDefinition
  String.intercalate "\n\n" definitions

end GraphQL.Schema.SDL
