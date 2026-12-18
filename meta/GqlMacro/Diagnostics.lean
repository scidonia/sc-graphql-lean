import Lean
import GraphQL.Language
import GraphQL.Validation

/-!
# `GqlMacro.Diagnostics`

Raw-string document handling and GraphQL parse/validation diagnostics for the elaboration-time
quotation macro. GraphQL source positions map through the raw string literal's content span into
the invoking Lean source position.
-/

namespace GqlMacro

open Lean
open GraphQL.Language
open GraphQL.Validation

/-- A raw-string literal's decoded content and the Lean source byte position where its content
begins. -/
structure RawDocument where
  /-- The decoded raw-string content. -/
  content : String
  /-- The Lean source byte position of the content's first byte. -/
  contentStart : String.Pos.Raw

private def countHashes : List Char → Nat
  | '#' :: rest => 1 + countHashes rest
  | _ => 0

/-- Extract the content and mapped content start of a raw string literal, refusing a literal
whose content span cannot be mapped into the Lean source. -/
def rawDocumentInfo (litStx : Syntax) : Except String RawDocument := do
  let tokenText ← match Syntax.isLit? strLitKind litStx with
    | some text => pure text
    | none => throw "gql% expects a string literal for the GraphQL document"
  let content ← match Syntax.isStrLit? litStx with
    | some content => pure content
    | none => throw "gql% expects a well-formed string literal for the GraphQL document"
  match tokenText.toList with
  | 'r' :: rest =>
      let hashes := countHashes rest
      match rest.drop hashes with
      | '"' :: _ =>
          let range ← match litStx.getRange? with
            | some range => pure range
            | none => throw "gql% could not read the raw string literal's source range"
          let contentStart := range.start.byteIdx + 1 + hashes + 1
          let contentBytes := content.utf8ByteSize
          if range.stop.byteIdx < contentStart + contentBytes + hashes + 1 then
            throw "gql% could not map the raw string literal's content span into the Lean source"
          pure { content := content, contentStart := ⟨contentStart⟩ }
      | _ => throw "gql% expects a raw string literal starting with `r#\"`"
  | _ =>
      throw "gql% requires a raw string literal `r#\"...\"#` for the GraphQL document so GraphQL positions map into the Lean source"

private def charByteSize (c : Char) : Nat :=
  c.toString.utf8ByteSize

/-- The byte offset within `content` of a one-based GraphQL line/column position. Columns count
Unicode scalar values and `\r\n`, `\r`, and `\n` each advance one line, matching the GraphQL
lexer's position rules. -/
def offsetOfGraphQLPosition (content : String) (position : SourcePosition) : Option Nat :=
  let rec go (chars : List Char) (line col bytes : Nat) : Option Nat :=
    if line == position.line && col == position.column then
      some bytes
    else
      match chars with
      | [] => none
      | '\r' :: '\n' :: rest => go rest (line + 1) 1 (bytes + 2)
      | '\r' :: rest => go rest (line + 1) 1 (bytes + 1)
      | '\n' :: rest => go rest (line + 1) 1 (bytes + 1)
      | c :: rest => go rest line (col + 1) (bytes + charByteSize c)
  go content.toList 1 1 0

/-- Map a one-based GraphQL source position through a raw document's content span into a Lean
source byte position. -/
def leanPositionOfGraphQL (raw : RawDocument) (position : SourcePosition) :
    Option String.Pos.Raw := do
  let offset ← offsetOfGraphQLPosition raw.content position
  pure ⟨raw.contentStart.byteIdx + offset⟩

/-- Throw an elaboration error carrying the GraphQL position and, when it maps, the corresponding
Lean source position inside the raw string literal. -/
def throwGraphQLError {m : Type → Type} [Monad m] [MonadError m] [MonadRef m]
    [MonadFileMap m] [MonadOptions m] [AddMessageContext m] [MonadLog m]
    (litStx : Syntax) (raw : RawDocument) (position? : Option SourcePosition)
    (message : MessageData) : m α := do
  match position? with
  | none => throwErrorAt litStx message
  | some position =>
      let full := message ++ m!" (GraphQL {position.line}:{position.column})"
      match leanPositionOfGraphQL raw position with
      | none => throwErrorAt litStx full
      | some pos =>
          let ref := Syntax.atom (SourceInfo.synthetic pos pos true) "gql"
          throwErrorAt ref full

/-- Extract a raw document, reporting a non-raw or unmappable literal at the literal. -/
def prepareRawDocument {m : Type → Type} [Monad m] [MonadError m] [MonadRef m]
    [MonadFileMap m] [MonadOptions m] [AddMessageContext m] [MonadLog m]
    (litStx : Syntax) : m RawDocument := do
  match rawDocumentInfo litStx with
  | .ok raw => pure raw
  | .error message => throwErrorAt litStx m!"{message}"

private def layerName : ValidationLayer → String
  | .fields => "field"
  | .variables => "variable"
  | .fragments => "fragment"

private def fieldRuleName : FieldRule → String
  | .fieldExists => "fieldExists"
  | .argumentExists => "argumentExists"
  | .duplicateArgument => "duplicateArgument"
  | .requiredArgument => "requiredArgument"
  | .argumentType => "argumentType"
  | .selectionShape => "selectionShape"
  | .fieldMerge => "fieldMerge"
  | .directiveLocation => "directiveLocation"
  | .duplicateDirective => "duplicateDirective"
  | .directiveArgumentExists => "directiveArgumentExists"
  | .duplicateDirectiveArgument => "duplicateDirectiveArgument"
  | .requiredDirectiveArgument => "requiredDirectiveArgument"
  | .directiveArgumentType => "directiveArgumentType"
  | .operationRoot => "operationRoot"

private def variableRuleName : VariableRule → String
  | .duplicateVariable => "duplicateVariable"
  | .nonInputType => "nonInputType"
  | .nonConstantDefault => "nonConstantDefault"
  | .defaultType => "defaultType"
  | .duplicateParameter => "duplicateParameter"
  | .nonInputParameterType => "nonInputParameterType"
  | .nonConstantParameterDefault => "nonConstantParameterDefault"
  | .parameterDefaultType => "parameterDefaultType"
  | .undefinedVariable => "undefinedVariable"
  | .unusedVariable => "unusedVariable"
  | .disallowedPosition => "disallowedPosition"

private def fragmentRuleName : FragmentRule → String
  | .typeCondition => "typeCondition"
  | .spreadPossible => "spreadPossible"
  | .fragmentNameUnique => "fragmentNameUnique"
  | .spreadTargetExists => "spreadTargetExists"
  | .fragmentUsed => "fragmentUsed"
  | .fragmentCycle => "fragmentCycle"
  | .fieldMerge => "fieldMerge"
  | .spreadArgumentExists => "spreadArgumentExists"
  | .duplicateSpreadArgument => "duplicateSpreadArgument"
  | .requiredParameter => "requiredParameter"
  | .spreadArgumentType => "spreadArgumentType"
  | .unusedParameter => "unusedParameter"

private def validationRuleName : ValidationError → String
  | .fields error => fieldRuleName error.rule
  | .variables error => variableRuleName error.rule
  | .fragments error => fragmentRuleName error.rule
  | .locationPathFailure _ _ => "locationPathFailure"

private def validationErrorPosition : ValidationError → Option SourcePosition
  | .fields error => some error.position
  | .variables error => some error.position
  | .fragments error => some error.position
  | .locationPathFailure _ _ => none

/-- Parse a GraphQL document, reporting parse errors at the mapped position inside the raw string
literal. -/
def parseDocument {m : Type → Type} [Monad m] [MonadError m] [MonadRef m]
    [MonadFileMap m] [MonadOptions m] [AddMessageContext m] [MonadLog m]
    (litStx : Syntax) (raw : RawDocument) : m LocatedDocument := do
  match GraphQL.Language.parseLocated raw.content with
  | .error error =>
      throwGraphQLError litStx raw (some error.position)
        m!"gql%: GraphQL parse error: {error.message}"
  | .ok located => pure located

/-- Validate a parsed GraphQL document against `schema`, reporting validation errors at the mapped
position inside the raw string literal. -/
def validateDocument {m : Type → Type} [Monad m] [MonadError m] [MonadRef m]
    [MonadFileMap m] [MonadOptions m] [AddMessageContext m] [MonadLog m]
    (schema : GraphQL.Schema.Schema) (litStx : Syntax) (raw : RawDocument)
    (located : LocatedDocument) : m Unit := do
  match GraphQL.Validation.validate schema located with
  | .ok () => pure ()
  | .error error =>
      let message :=
        m!"gql%: GraphQL validation failed in the {layerName error.layer} rules ({validationRuleName error}): {repr error}"
      throwGraphQLError litStx raw (validationErrorPosition error) message

/-- Parse and validate a GraphQL document against `schema`, reporting parse and validation
errors at the mapped position inside the raw string literal. -/
def parseAndValidate {m : Type → Type} [Monad m] [MonadError m] [MonadRef m]
    [MonadFileMap m] [MonadOptions m] [AddMessageContext m] [MonadLog m]
    (schema : GraphQL.Schema.Schema) (litStx : Syntax) (raw : RawDocument) :
    m LocatedDocument := do
  let located ← parseDocument litStx raw
  validateDocument schema litStx raw located
  pure located

end GqlMacro
