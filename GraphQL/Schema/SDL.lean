import GraphQL.Schema.Type
import GraphQL.Language.Parser

/-!
# `GraphQL.Schema.SDL`

The schema definition language parser.

`parse` accepts SDL source text, lexes it with the language lexer, and returns the schema model
or a `ParseError` carrying the one-based line and column at which parsing stopped. A document
holds at least one definition, so an input with no definitions is a parse error rather than a
document that takes every default.

A schema definition supplies the schema's description, its attached directive applications, and
the root operation type names it declares. The root operation type definitions may appear in any
order, and a repeated operation type is refused because the model holds one root per operation
type. A root the definition does not name stays `none`; whether a schema needs a query root is a
well-formedness question, not a parsing one.

When a document writes no schema definition, the roots come from
`Schema.defaultRootOperationTypes`, so the model keeps the single source of the GraphQL default
root names. A document may declare at most one schema definition, because the model holds a
single schema.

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

/-- Parse one definition. A description may precede a schema definition. -/
private def parseDefinition : Nat → List Token → Except ParseError (SchemaDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
      match tokens with
      | [] => .error ⟨"expected a schema definition, found the end of the document",
                      SourcePosition.start⟩
      | token :: rest =>
          match token.kind with
          | .string description => parseSchemaDefinition n (some description) rest
          | .name "schema" => parseSchemaDefinition n none tokens
          | _ => .error (unexpectedToken token "a schema definition")

/-- Parse the document's definitions up to the end-of-input token, collecting the schema
definition when one is written. -/
private def parseDefinitions :
    Nat → List Token → Option SchemaDefinition →
      Except ParseError (Option SchemaDefinition × List Token)
  | 0, tokens, _ => .error (parserBudgetError tokens)
  | n + 1, tokens, definition =>
      match tokens with
      | [] => .ok (definition, [])
      | token :: _ =>
          if token.kind = .eof then .ok (definition, tokens)
          else do
            let (parsed, rest) ← parseDefinition n tokens
            match definition with
            | some _ =>
                .error ⟨"a document may declare only one schema definition", token.position⟩
            | none => parseDefinitions n rest (some parsed)

/-- Build the model schema from the document's schema definition, or from the model's default
root operation types when the document wrote no schema definition. -/
private def assemble (definition : Option SchemaDefinition) : Schema :=
  match definition with
  | some definition =>
      { description := definition.description
        queryRoot := definition.queryRoot
        mutationRoot := definition.mutationRoot
        subscriptionRoot := definition.subscriptionRoot
        directives := definition.directives }
  | none =>
      let schema : Schema := {}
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
        let (definition, rest) ← parseDefinitions (tokens.length * 16 + 1024) tokens none
        match rest with
        | [] => .error ⟨"the token stream has no end-of-input token", SourcePosition.start⟩
        | token :: _ =>
            if token.kind = .eof then .ok (assemble definition)
            else .error (unexpectedToken token "the end of the document")

end GraphQL.Schema.SDL
