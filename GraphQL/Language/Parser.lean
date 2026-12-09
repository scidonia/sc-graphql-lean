import GraphQL.Language.Source
import GraphQL.Language.Ast
import GraphQL.Language.Lexer

/-!
The GraphQL executable-document parser.

`parse` accepts a source text and produces a `Document`, or a `ParseError`
carrying the one-based line and column at which parsing stopped. It accepts the
complete executable grammar: operation definitions (including the shorthand
selection set), variable definitions with default values and directives,
selection sets of fields, fragment spreads, and inline fragments, arguments,
directives, every value form, and type references. Fragment definitions accept
a fragment name other than `on`.

Every parser function carries an explicit step budget, so totality does not
depend on termination proofs. The budget handed to the parser is derived from
the token count, which bounds both nesting depth and the number of
non-consuming delegations between tokens.
-/
namespace GraphQL.Language

/-- A budget error. It is reachable only if the budget bound is wrong, which
would be a defect rather than a property of the source text. -/
def parserBudgetError (tokens : List Token) : ParseError :=
  { message := "parser step budget exhausted"
    position := (tokens.head?.map (fun token => token.position)).getD SourcePosition.start }

/-- A short description of a token kind, for an error message. -/
def describeTokenKind : TokenKind → String
  | .punctuator c => s!"'{c}'"
  | .spread => "'...'"
  | .name value => s!"the name \"{value}\""
  | .int _ => "an integer literal"
  | .float _ => "a float literal"
  | .string _ => "a string literal"
  | .eof => "the end of the document"

/-- The error for a token that did not fit its position. -/
def unexpectedToken (token : Token) (expected : String) : ParseError :=
  { message := s!"expected {expected}, found {describeTokenKind token.kind}"
    position := token.position }

/-- Split an operation's optional name from the tokens that follow its
keyword. -/
def consumeOperationName (tokens : List Token) : Option String × List Token :=
  match tokens with
  | token :: rest =>
      match token.kind with
      | .name value => (some value, rest)
      | _ => (none, tokens)
  | [] => (none, tokens)

mutual

/-- Parse a sequence of definitions up to the end-of-input token. -/
def parseDocument : Nat → List Token → Except ParseError (List Definition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .ok ([], [])
    | token :: _ =>
        if token.kind = .eof then .ok ([], tokens)
        else do
          let (definition, rest') ← parseDefinition n tokens
          let (definitions, rest'') ← parseDocument n rest'
          .ok (definition :: definitions, rest'')

/-- Parse one definition. -/
def parseDefinition : Nat → List Token → Except ParseError (Definition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .error ⟨"expected a definition, found the end of the document", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .punctuator '{' => do
            let (selectionSet, rest') ← parseSelectionSetAfterOpen n rest
            .ok (.operation ⟨.query, none, [], [], selectionSet⟩, rest')
        | .name "query" => do
            let (definition, rest') ← parseOperationDefinition n .query rest
            .ok (.operation definition, rest')
        | .name "mutation" => do
            let (definition, rest') ← parseOperationDefinition n .mutation rest
            .ok (.operation definition, rest')
        | .name "subscription" => do
            let (definition, rest') ← parseOperationDefinition n .subscription rest
            .ok (.operation definition, rest')
        | .name "fragment" => do
            let (definition, rest') ← parseFragmentDefinition n rest
            .ok (.fragment definition, rest')
        | _ => .error (unexpectedToken token "a definition")

/-- Parse an operation definition after its operation keyword. -/
def parseOperationDefinition :
    Nat → OperationType → List Token → Except ParseError (OperationDefinition × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, operationType, tokens =>
      match consumeOperationName tokens with
      | (name, tokens₁) => do
          let (variableDefinitions, tokens₂) ←
            match tokens₁ with
            | token :: rest =>
                if token.isPunctuator '(' then parseVariableDefinitions n rest
                else .ok ([], tokens₁)
            | [] => .ok ([], [])
          let (directives, tokens₃) ← parseDirectives n false tokens₂
          let (selectionSet, tokens₄) ← parseSelectionSet n tokens₃
          .ok (⟨operationType, name, variableDefinitions, directives, selectionSet⟩, tokens₄)

/-- Parse a fragment definition after the `fragment` keyword. -/
def parseFragmentDefinition : Nat → List Token → Except ParseError (FragmentDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .error ⟨"expected a fragment name", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .name name =>
            if name = "on" then
              .error ⟨"'on' is not a valid fragment name", token.position⟩
            else
              match rest with
              | onToken :: rest' =>
                  match onToken.kind with
                  | .name "on" =>
                      match rest' with
                      | typeToken :: rest'' =>
                          match typeToken.kind with
                          | .name typeName => do
                              let (directives, rest''') ← parseDirectives n false rest''
                              let (selectionSet, rest4) ← parseSelectionSet n rest'''
                              .ok (⟨name, typeName, directives, selectionSet⟩, rest4)
                          | _ => .error (unexpectedToken typeToken "a type name after 'on'")
                      | [] => .error ⟨"expected a type name after 'on'", SourcePosition.start⟩
                  | _ => .error (unexpectedToken onToken "the 'on' keyword")
              | [] => .error ⟨"expected 'on' after the fragment name", SourcePosition.start⟩
        | _ => .error (unexpectedToken token "a fragment name")

/-- Parse the variable definitions after their opening parenthesis. -/
def parseVariableDefinitions :
    Nat → List Token → Except ParseError (List VariableDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens => do
      let (definition, rest) ← parseVariableDefinition n tokens
      parseVariableDefinitionsTail n rest [definition]

/-- Parse further variable definitions up to the closing parenthesis. -/
def parseVariableDefinitionsTail :
    Nat → List Token → List VariableDefinition → Except ParseError (List VariableDefinition × List Token)
  | 0, _, _ => .error (parserBudgetError ([]))
  | n + 1, tokens, acc =>
    match tokens with
    | [] => .error ⟨"unterminated variable definitions", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator ')' then .ok (acc.reverse, rest)
        else do
          let (definition, rest') ← parseVariableDefinition n tokens
          parseVariableDefinitionsTail n rest' (definition :: acc)

/-- Parse one variable definition. -/
def parseVariableDefinition :
    Nat → List Token → Except ParseError (VariableDefinition × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .error ⟨"expected a variable definition", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '$' then
          match rest with
          | nameToken :: rest' =>
              match nameToken.kind with
              | .name name =>
                  match rest' with
                  | colon :: rest'' =>
                      if colon.isPunctuator ':' then do
                        let (typeRef, rest3) ← parseType n rest''
                        let (defaultValue, rest4) ← parseOptionalDefaultValue n rest3
                        let (directives, rest5) ← parseDirectives n true rest4
                        .ok (⟨name, typeRef, defaultValue, directives⟩, rest5)
                      else .error (unexpectedToken colon "':'")
                  | [] => .error ⟨"expected ':' after a variable name", SourcePosition.start⟩
              | _ => .error (unexpectedToken nameToken "a variable name after '$'")
          | [] => .error ⟨"expected a variable name after '$'", SourcePosition.start⟩
        else .error (unexpectedToken token "'$'")

/-- Parse the optional `= value` of a variable definition. -/
def parseOptionalDefaultValue :
    Nat → List Token → Except ParseError (Option Value × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .ok (none, [])
    | token :: rest =>
        if token.isPunctuator '=' then do
          let (value, rest') ← parseValue n true rest
          .ok (some value, rest')
        else .ok (none, tokens)

/-- Parse a type reference. -/
def parseType : Nat → List Token → Except ParseError (TypeRef × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .error ⟨"expected a type", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .punctuator '[' => do
            let (element, rest') ← parseType n rest
            match rest' with
            | close :: rest'' =>
                if close.isPunctuator ']' then
                  match rest'' with
                  | bang :: rest''' =>
                      if bang.isPunctuator '!' then .ok (.nonNull (.list element), rest''')
                      else .ok (.list element, rest'')
                  | [] => .ok (.list element, [])
                else .error (unexpectedToken close "']'")
            | [] => .error ⟨"expected ']' to close a list type", SourcePosition.start⟩
        | .name name =>
            match rest with
            | bang :: rest' =>
                if bang.isPunctuator '!' then .ok (.nonNull (.named name), rest')
                else .ok (.named name, rest)
            | [] => .ok (.named name, [])
        | _ => .error (unexpectedToken token "a type")

/-- Parse a directive list, possibly empty. -/
def parseDirectives :
    Nat → Bool → List Token → Except ParseError (List Directive × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, isConst, tokens =>
    match tokens with
    | [] => .ok ([], [])
    | token :: rest =>
        if token.isPunctuator '@' then
          match rest with
          | nameToken :: rest' =>
              match nameToken.kind with
              | .name name => do
                  let (arguments, rest'') ← parseArgumentsOptional n isConst rest'
                  let (directives, rest''') ← parseDirectives n isConst rest''
                  .ok (⟨name, arguments⟩ :: directives, rest''')
              | _ => .error (unexpectedToken nameToken "a directive name after '@'")
          | [] => .error ⟨"expected a directive name after '@'", SourcePosition.start⟩
        else .ok ([], tokens)

/-- Parse an argument list when the next token is `(`, and nothing otherwise. -/
def parseArgumentsOptional :
    Nat → Bool → List Token → Except ParseError (List Argument × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, isConst, tokens =>
    match tokens with
    | [] => .ok ([], [])
    | token :: rest =>
        if token.isPunctuator '(' then parseArguments n isConst rest
        else .ok ([], tokens)

/-- Parse an argument list after its opening parenthesis. -/
def parseArguments :
    Nat → Bool → List Token → Except ParseError (List Argument × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, isConst, tokens => do
      let (argument, rest) ← parseArgument n isConst tokens
      parseArgumentsTail n isConst rest [argument]

/-- Parse further arguments up to the closing parenthesis. -/
def parseArgumentsTail :
    Nat → Bool → List Token → List Argument → Except ParseError (List Argument × List Token)
  | 0, _, _, _ => .error (parserBudgetError ([]))
  | n + 1, isConst, tokens, acc =>
    match tokens with
    | [] => .error ⟨"unterminated argument list", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator ')' then .ok (acc.reverse, rest)
        else do
          let (argument, rest') ← parseArgument n isConst tokens
          parseArgumentsTail n isConst rest' (argument :: acc)

/-- Parse one argument. -/
def parseArgument :
    Nat → Bool → List Token → Except ParseError (Argument × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"expected an argument name", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .name name =>
            match rest with
            | colon :: rest' =>
                if colon.isPunctuator ':' then do
                  let (value, rest'') ← parseValue n isConst rest'
                  .ok (⟨name, value⟩, rest'')
                else .error (unexpectedToken colon "':'")
            | [] => .error ⟨"expected ':' after an argument name", SourcePosition.start⟩
        | _ => .error (unexpectedToken token "an argument name")

/-- Parse a value. A constant context rejects a variable reference. -/
def parseValue :
    Nat → Bool → List Token → Except ParseError (Value × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"expected a value", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .punctuator '$' =>
            if isConst then
              .error ⟨"a variable is not allowed in a constant value", token.position⟩
            else
              match rest with
              | nameToken :: rest' =>
                  match nameToken.kind with
                  | .name name => .ok (.variable name, rest')
                  | _ => .error (unexpectedToken nameToken "a variable name after '$'")
              | [] => .error ⟨"expected a variable name after '$'", SourcePosition.start⟩
        | .punctuator '[' => parseListValuesAfterOpen n isConst rest
        | .punctuator '{' => parseObjectValuesAfterOpen n isConst rest
        | .name "true" => .ok (.boolean true, rest)
        | .name "false" => .ok (.boolean false, rest)
        | .name "null" => .ok (.null, rest)
        | .name name => .ok (.enum name, rest)
        | .int value => .ok (.int value, rest)
        | .float value => .ok (.float value, rest)
        | .string value => .ok (.string value, rest)
        | _ => .error (unexpectedToken token "a value")

/-- Parse a list value after its opening bracket. -/
def parseListValuesAfterOpen :
    Nat → Bool → List Token → Except ParseError (Value × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"unterminated list value", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator ']' then .ok (.list [], rest)
        else do
          let (value, rest') ← parseValue n isConst tokens
          let (values, rest'') ← parseListValuesTail n isConst rest' [value]
          .ok (.list values, rest'')

/-- Parse further list elements up to the closing bracket. -/
def parseListValuesTail :
    Nat → Bool → List Token → List Value → Except ParseError (List Value × List Token)
  | 0, _, _, _ => .error (parserBudgetError ([]))
  | n + 1, isConst, tokens, acc =>
    match tokens with
    | [] => .error ⟨"unterminated list value", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator ']' then .ok (acc.reverse, rest)
        else do
          let (value, rest') ← parseValue n isConst tokens
          parseListValuesTail n isConst rest' (value :: acc)

/-- Parse an object value after its opening brace. -/
def parseObjectValuesAfterOpen :
    Nat → Bool → List Token → Except ParseError (Value × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"unterminated object value", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '}' then .ok (.object [], rest)
        else do
          let (field, rest') ← parseObjectField n isConst tokens
          let (fields, rest'') ← parseObjectValuesTail n isConst rest' [field]
          .ok (.object fields, rest'')

/-- Parse further object fields up to the closing brace. -/
def parseObjectValuesTail :
    Nat → Bool → List Token → List ObjectField → Except ParseError (List ObjectField × List Token)
  | 0, _, _, _ => .error (parserBudgetError ([]))
  | n + 1, isConst, tokens, acc =>
    match tokens with
    | [] => .error ⟨"unterminated object value", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '}' then .ok (acc.reverse, rest)
        else do
          let (field, rest') ← parseObjectField n isConst tokens
          parseObjectValuesTail n isConst rest' (field :: acc)

/-- Parse one object-literal field. -/
def parseObjectField :
    Nat → Bool → List Token → Except ParseError (ObjectField × List Token)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"expected an object field name", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .name name =>
            match rest with
            | colon :: rest' =>
                if colon.isPunctuator ':' then do
                  let (value, rest'') ← parseValue n isConst rest'
                  .ok (⟨name, value⟩, rest'')
                else .error (unexpectedToken colon "':'")
            | [] => .error ⟨"expected ':' after an object field name", SourcePosition.start⟩
        | _ => .error (unexpectedToken token "an object field name")

/-- Parse a selection set starting with its opening brace. -/
def parseSelectionSet : Nat → List Token → Except ParseError (SelectionSet × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .error ⟨"expected a selection set", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '{' then parseSelectionSetAfterOpen n rest
        else .error (unexpectedToken token "'{'")

/-- Parse a selection set after its opening brace. An empty set is accepted. -/
def parseSelectionSetAfterOpen :
    Nat → List Token → Except ParseError (SelectionSet × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .error ⟨"unterminated selection set", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '}' then .ok ([], rest)
        else do
          let (selection, rest') ← parseSelection n tokens
          let (selections, rest'') ← parseSelectionSetTail n rest' [selection]
          .ok (selections, rest'')

/-- Parse further selections up to the closing brace. -/
def parseSelectionSetTail :
    Nat → List Token → List Selection → Except ParseError (List Selection × List Token)
  | 0, _, _ => .error (parserBudgetError ([]))
  | n + 1, tokens, acc =>
    match tokens with
    | [] => .error ⟨"unterminated selection set", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '}' then .ok (acc.reverse, rest)
        else do
          let (selection, rest') ← parseSelection n tokens
          parseSelectionSetTail n rest' (selection :: acc)

/-- Parse one selection. -/
def parseSelection : Nat → List Token → Except ParseError (Selection × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .error ⟨"expected a selection", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .spread =>
            match rest with
            | next :: rest' =>
                match next.kind with
                | .name "on" =>
                    match rest' with
                    | typeToken :: rest'' =>
                        match typeToken.kind with
                        | .name typeName => do
                            let (directives, rest''') ← parseDirectives n false rest''
                            let (selectionSet, rest4) ← parseSelectionSet n rest'''
                            .ok (.inlineFragment (some typeName) directives selectionSet, rest4)
                        | _ => .error (unexpectedToken typeToken "a type name after 'on'")
                    | [] => .error ⟨"expected a type name after 'on'", SourcePosition.start⟩
                | .name fragmentName => do
                    let (directives, rest'') ← parseDirectives n false rest'
                    .ok (.fragmentSpread ⟨fragmentName, directives⟩, rest'')
                | .punctuator '@' => do
                    let (directives, rest'') ← parseDirectives n false rest
                    let (selectionSet, rest''') ← parseSelectionSet n rest''
                    .ok (.inlineFragment none directives selectionSet, rest''')
                | .punctuator '{' => do
                    let (selectionSet, rest'') ← parseSelectionSet n rest
                    .ok (.inlineFragment none [] selectionSet, rest'')
                | _ => .error (unexpectedToken next "a fragment name, 'on', '@', or '{'")
            | [] => .error ⟨"expected a fragment name, 'on', '@', or '{' after '...'", SourcePosition.start⟩
        | _ => parseField n tokens

/-- Parse a field selection. -/
def parseField : Nat → List Token → Except ParseError (Selection × List Token)
  | 0, tokens => .error (parserBudgetError tokens)
  | n + 1, tokens =>
    match tokens with
    | [] => .error ⟨"expected a field name", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .name first =>
            match rest with
            | colon :: rest' =>
                if colon.isPunctuator ':' then
                  match rest' with
                  | nameToken :: rest'' =>
                      match nameToken.kind with
                      | .name fieldName => parseFieldTail n (some first) fieldName rest''
                      | _ => .error (unexpectedToken nameToken "a field name after the alias ':'")
                  | [] => .error ⟨"expected a field name after the alias ':'", SourcePosition.start⟩
                else parseFieldTail n none first rest
            | _ => parseFieldTail n none first rest
        | _ => .error (unexpectedToken token "a field name or alias")

/-- Parse the arguments, directives, and selection set of a field whose name
and optional alias are known. -/
def parseFieldTail :
    Nat → Option String → String → List Token → Except ParseError (Selection × List Token)
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, alias, name, tokens => do
      let (arguments, rest₁) ← parseArgumentsOptional n false tokens
      let (directives, rest₂) ← parseDirectives n false rest₁
      match rest₂ with
      | token :: rest₃ =>
          if token.isPunctuator '{' then do
            let (selectionSet, rest₄) ← parseSelectionSetAfterOpen n rest₃
            .ok (.field alias name arguments directives (some selectionSet), rest₄)
          else .ok (.field alias name arguments directives none, rest₂)
      | [] => .ok (.field alias name arguments directives none, [])

end

/-- Parse a GraphQL executable document. -/
def parse (source : String) : Except ParseError Document := do
  let tokens ← lex source
  match tokens with
  | [] =>
      .error ⟨"expected a definition, found the end of the document", SourcePosition.start⟩
  | first :: _ =>
      if first.kind = .eof then
        .error ⟨"expected a definition, found the end of the document", first.position⟩
      else do
        let (definitions, rest) ← parseDocument (tokens.length * 16 + 1024) tokens
        match rest with
        | [] => .error ⟨"the token stream has no end-of-input token", SourcePosition.start⟩
        | last :: _ =>
            if last.kind = .eof then .ok ⟨definitions⟩
            else .error (unexpectedToken last "the end of the document")

end GraphQL.Language
