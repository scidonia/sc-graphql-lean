import GraphQL.Language.Source
import GraphQL.Language.Ast
import GraphQL.Language.Lexer
import Std.Data.HashMap

/-!
The GraphQL executable-document parser.

`parse` accepts a source text and produces a `Document`, or a `ParseError`
carrying the one-based line and column at which parsing stopped. It accepts the
complete executable grammar: operation definitions (including the shorthand
selection set), variable definitions with default values and directives,
selection sets of fields, fragment spreads, and inline fragments, arguments,
directives, every value form, and type references. Fragment definitions accept
a fragment name other than `on`. Under the draft fragment-arguments proposal
(graphql-spec#1081), outside every released edition, a fragment definition
accepts an optional parameter list between its name and `on`; the parameter
grammar is the variable-definition grammar. A fragment spread accepts an
optional argument list between the fragment name and its directives.

Every parser function carries an explicit step budget, so totality does not
depend on termination proofs. The budget handed to the parser is derived from
the token count, which bounds both nesting depth and the number of
non-consuming delegations between tokens.

The grammar also carries an optional capture mode. With capture enabled it
records the one-based position of each node's first syntactic token, keyed by
the structural path from the document root; with capture disabled it builds no
position records. The structural entry point runs with capture disabled.
-/
namespace GraphQL.Language

/-- One step of a structural path into an executable document. All indices are
zero-based and a path runs from the document root to the node. -/
inductive LocationStep where
  /-- The definition at `index` in the document. -/
  | definition (index : Nat)
  /-- The selection set of an operation, fragment definition, field, or inline
  fragment. -/
  | selectionSet
  /-- The selection at `index` in a selection set. -/
  | selection (index : Nat)
  /-- The argument at `index` of a field, directive, or fragment spread. -/
  | argument (index : Nat)
  /-- The directive at `index` of a definition, selection, variable definition,
  or fragment parameter. -/
  | directive (index : Nat)
  /-- The value of an argument or object field. A variable or parameter
  definition's default is reached by `.defaultValue` directly. -/
  | value
  /-- The variable definition at `index` of an operation. -/
  | variableDefinition (index : Nat)
  /-- The parameter at `index` of a fragment definition. -/
  | parameter (index : Nat)
  /-- The declared type of a variable or parameter definition. -/
  | typeRef
  /-- The type nested inside a list or non-null type. -/
  | innerType
  /-- The default value of a variable or parameter definition. -/
  | defaultValue
  /-- The element at `index` of a list value. -/
  | listItem (index : Nat)
  /-- The object-literal field at `index` of an object value. -/
  | objectField (index : Nat)
deriving Repr, DecidableEq, Hashable

/-- The private shape of captured positions: a persistent tree that composes
in constant time. `node` anchors the current value, `under` prefixes one step,
and `append` concatenates two captures. -/
private inductive CaptureTree where
  | empty
  | node (position : SourcePosition) (children : CaptureTree)
  | under (step : LocationStep) (inner : CaptureTree)
  | append (left right : CaptureTree)

/-- Node positions captured relative to the root of a parsed value. The tree
itself is private; a client cannot inspect a capture. `none` is an empty
capture, so the capture-off path allocates nothing. -/
private abbrev Capture := Option CaptureTree

namespace Capture

/-- An empty capture. -/
private def empty : Capture := none

/-- A node anchored at `position` with the given child positions. -/
private def node (position : SourcePosition) (children : Capture) : Capture :=
  some (.node position (children.getD .empty))

/-- Shift every captured path under one further step. -/
private def under (step : LocationStep) (inner : Capture) : Capture :=
  match inner with
  | none => none
  | some tree => some (.under step tree)

/-- Concatenate two captures without copying their entries. -/
private def append (left right : Capture) : Capture :=
  match left, right with
  | none, none => none
  | some left, none => some left
  | none, some right => some right
  | some left, some right => some (.append left right)

/-- The number of constructors in a capture tree, used as the termination
measure of the work-list flatten. -/
private def captureTreeSize : CaptureTree → Nat
  | .empty => 1
  | .node _ children => 1 + captureTreeSize children
  | .under _ inner => 1 + captureTreeSize inner
  | .append left right => 1 + captureTreeSize left + captureTreeSize right

/-- The total size of the pending flatten work. -/
private def captureWorkSize : List (CaptureTree × List LocationStep) → Nat
  | [] => 0
  | (tree, _) :: rest => captureTreeSize tree + captureWorkSize rest

/-- Flatten a capture tree into an index keyed by reversed paths, threading the
index through an explicit work list. The recursion depth does not grow with
the number of siblings, no intermediate entry list is built, and the path to
the current node is carried in reverse so a step is a constant-time `cons`. -/
private def flattenWork :
    List (CaptureTree × List LocationStep) →
      Std.HashMap (List LocationStep) SourcePosition →
        Std.HashMap (List LocationStep) SourcePosition
  | work, index =>
      match work with
      | [] => index
      | (tree, reversedPath) :: rest =>
          match tree with
          | .empty => flattenWork rest index
          | .node position children =>
              flattenWork ((children, reversedPath) :: rest)
                (index.insert reversedPath position)
          | .under step inner => flattenWork ((inner, step :: reversedPath) :: rest) index
          | .append left right =>
              flattenWork ((left, reversedPath) :: (right, reversedPath) :: rest) index
termination_by work _ => captureWorkSize work
decreasing_by
  all_goals simp [captureWorkSize, captureTreeSize]
  all_goals omega

/-- Flatten a capture once into an index keyed by reversed paths. A lookup
reverses its request and hashes that path. -/
private def index (capture : Capture) : Std.HashMap (List LocationStep) SourcePosition :=
  match capture with
  | none => Std.HashMap.emptyWithCapacity
  | some tree => flattenWork [(tree, [])] Std.HashMap.emptyWithCapacity

end Capture

/-- The result of a parser function: the structural value, the captured
positions (empty when capture is disabled), and the remaining tokens. -/
private abbrev ParseResult (α : Type) := α × Capture × List Token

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

namespace Parser

mutual

/-- Parse a sequence of definitions up to the end-of-input token. `index` is
the position of the next definition in the document. -/
private def parseDocument :
    Nat → Bool → Nat → List Token → Except ParseError (ParseResult (List Definition))
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, index, tokens =>
    match tokens with
    | [] => .ok ([], Capture.empty, [])
    | token :: _ =>
        if token.kind = .eof then .ok ([], Capture.empty, tokens)
        else do
          let (definition, definitionPositions, rest') ← parseDefinition n capture tokens
          let (definitions, positions, rest'') ←
            parseDocument n capture (if capture then index + 1 else index) rest'
          let positions' :=
            if capture then
              Capture.append (.under (.definition index) definitionPositions) positions
            else Capture.empty
          .ok (definition :: definitions, positions', rest'')

/-- Parse one definition. -/
private def parseDefinition :
    Nat → Bool → List Token → Except ParseError (ParseResult Definition)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens =>
    match tokens with
    | [] => .error ⟨"expected a definition, found the end of the document", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .punctuator '{' => do
            let (selectionSet, selectionPositions, rest') ← parseSelectionSetAfterOpen n capture rest
            let positions :=
              if capture then
                Capture.node token.position
                  (.under .selectionSet (Capture.node token.position selectionPositions))
              else Capture.empty
            .ok (.operation ⟨.query, none, [], [], selectionSet⟩, positions, rest')
        | .name "query" => do
            let (definition, positions, rest') ←
              parseOperationDefinition n capture token.position .query rest
            .ok (.operation definition, positions, rest')
        | .name "mutation" => do
            let (definition, positions, rest') ←
              parseOperationDefinition n capture token.position .mutation rest
            .ok (.operation definition, positions, rest')
        | .name "subscription" => do
            let (definition, positions, rest') ←
              parseOperationDefinition n capture token.position .subscription rest
            .ok (.operation definition, positions, rest')
        | .name "fragment" => do
            let (definition, positions, rest') ←
              parseFragmentDefinition n capture token.position rest
            .ok (.fragment definition, positions, rest')
        | _ => .error (unexpectedToken token "a definition")

/-- Parse an operation definition after its operation keyword. -/
private def parseOperationDefinition :
    Nat → Bool → SourcePosition → OperationType → List Token →
      Except ParseError (ParseResult OperationDefinition)
  | 0, _, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, start, operationType, tokens =>
      match consumeOperationName tokens with
      | (name, tokens₁) => do
          let (variableDefinitions, variablePositions, tokens₂) ←
            match tokens₁ with
            | token :: rest =>
                if token.isPunctuator '(' then
                  parseVariableDefinitions (fun index => .variableDefinition index) n capture rest
                else .ok ([], Capture.empty, tokens₁)
            | [] => .ok ([], Capture.empty, [])
          let (directives, directivePositions, tokens₃) ←
            parseDirectives n capture false 0 tokens₂
          let (selectionSet, selectionPositions, tokens₄) ←
            parseSelectionSet n capture tokens₃
          let positions :=
            if capture then
              Capture.node start
                (Capture.append variablePositions
                  (Capture.append directivePositions
                    (.under .selectionSet selectionPositions)))
            else Capture.empty
          .ok (⟨operationType, name, variableDefinitions, directives, selectionSet⟩, positions, tokens₄)

/-- Parse a fragment definition after the `fragment` keyword. -/
private def parseFragmentDefinition :
    Nat → Bool → SourcePosition → List Token →
      Except ParseError (ParseResult FragmentDefinition)
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, start, tokens =>
    match tokens with
    | [] => .error ⟨"expected a fragment name", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .name name =>
            if name = "on" then
              .error ⟨"'on' is not a valid fragment name", token.position⟩
            else do
              let (parameters, parameterPositions, afterParameters) ←
                match rest with
                | token :: parameterRest =>
                    if token.isPunctuator '(' then
                      parseVariableDefinitions (fun index => .parameter index)
                        n capture parameterRest
                    else .ok ([], Capture.empty, rest)
                | [] => .ok ([], Capture.empty, [])
              match afterParameters with
              | onToken :: rest' =>
                  match onToken.kind with
                  | .name "on" =>
                      match rest' with
                      | typeToken :: rest'' =>
                          match typeToken.kind with
                          | .name typeName => do
                              let (directives, directivePositions, rest''') ←
                                parseDirectives n capture false 0 rest''
                              let (selectionSet, selectionPositions, rest4) ←
                                parseSelectionSet n capture rest'''
                              let positions :=
                                if capture then
                                  Capture.node start
                                    (Capture.append parameterPositions
                                      (Capture.append directivePositions
                                        (.under .selectionSet selectionPositions)))
                                else Capture.empty
                              .ok (⟨name, parameters, typeName, directives, selectionSet⟩,
                                positions, rest4)
                          | _ => .error (unexpectedToken typeToken "a type name after 'on'")
                      | [] => .error ⟨"expected a type name after 'on'", SourcePosition.start⟩
                  | _ => .error (unexpectedToken onToken "the 'on' keyword")
              | [] => .error ⟨"expected 'on' after the fragment name", SourcePosition.start⟩
        | _ => .error (unexpectedToken token "a fragment name")

/-- Parse a variable-definition or fragment-parameter list after its opening
parenthesis. `step` builds the capture step for an entry at `index`: a
`.variableDefinition` for an operation or a `.parameter` for a fragment. -/
private def parseVariableDefinitions (step : Nat → LocationStep) :
    Nat → Bool → List Token → Except ParseError (ParseResult (List VariableDefinition))
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens => do
      let (definition, definitionPositions, rest) ← parseVariableDefinition n capture tokens
      let positions :=
        if capture then .under (step 0) definitionPositions else Capture.empty
      parseVariableDefinitionsTail step n capture rest [definition] positions
        (if capture then 1 else 0)

/-- Parse further variable definitions or fragment parameters up to the closing
parenthesis. -/
private def parseVariableDefinitionsTail (step : Nat → LocationStep) :
    Nat → Bool → List Token → List VariableDefinition → Capture → Nat →
      Except ParseError (ParseResult (List VariableDefinition))
  | 0, _, _, _, _, _ => .error (parserBudgetError ([]))
  | n + 1, capture, tokens, acc, positions, index =>
    match tokens with
    | [] => .error ⟨"unterminated variable definitions", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator ')' then .ok (acc.reverse, positions, rest)
        else do
          let (definition, definitionPositions, rest') ←
            parseVariableDefinition n capture tokens
          let positions' :=
            if capture then
              Capture.append positions (.under (step index) definitionPositions)
            else positions
          parseVariableDefinitionsTail step n capture rest' (definition :: acc) positions'
            (if capture then index + 1 else index)

/-- Parse one variable definition. -/
private def parseVariableDefinition :
    Nat → Bool → List Token → Except ParseError (ParseResult VariableDefinition)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens =>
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
                        let (typeRef, typePositions, rest3) ← parseType n capture rest''
                        let (defaultValue, defaultPositions, rest4) ←
                          parseOptionalDefaultValue n capture rest3
                        let (directives, directivePositions, rest5) ←
                          parseDirectives n capture true 0 rest4
                        let positions :=
                          if capture then
                            Capture.node token.position
                              (Capture.append (.under .typeRef typePositions)
                                (Capture.append (.under .defaultValue defaultPositions)
                                  directivePositions))
                          else Capture.empty
                        .ok (⟨name, typeRef, defaultValue, directives⟩, positions, rest5)
                      else .error (unexpectedToken colon "':'")
                  | [] => .error ⟨"expected ':' after a variable name", SourcePosition.start⟩
              | _ => .error (unexpectedToken nameToken "a variable name after '$'")
          | [] => .error ⟨"expected a variable name after '$'", SourcePosition.start⟩
        else .error (unexpectedToken token "'$'")

/-- Parse the optional `= value` of a variable definition. -/
private def parseOptionalDefaultValue :
    Nat → Bool → List Token → Except ParseError (ParseResult (Option Value))
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens =>
    match tokens with
    | [] => .ok (none, Capture.empty, [])
    | token :: rest =>
        if token.isPunctuator '=' then do
          let (value, valuePositions, rest') ← parseValue n capture true rest
          .ok (some value, valuePositions, rest')
        else .ok (none, Capture.empty, tokens)

/-- Parse a type reference. -/
private def parseType : Nat → Bool → List Token → Except ParseError (ParseResult TypeRef)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens =>
    match tokens with
    | [] => .error ⟨"expected a type", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .punctuator '[' => do
            let (element, elementPositions, rest') ← parseType n capture rest
            match rest' with
            | close :: rest'' =>
                if close.isPunctuator ']' then
                  let listPositions :=
                    if capture then
                      Capture.node token.position (.under .innerType elementPositions)
                    else Capture.empty
                  match rest'' with
                  | bang :: rest''' =>
                      if bang.isPunctuator '!' then
                        .ok (.nonNull (.list element),
                          (if capture then
                            Capture.node token.position (.under .innerType listPositions)
                           else Capture.empty),
                          rest''')
                      else .ok (.list element, listPositions, rest'')
                  | [] => .ok (.list element, listPositions, [])
                else .error (unexpectedToken close "']'")
            | [] => .error ⟨"expected ']' to close a list type", SourcePosition.start⟩
        | .name name =>
            let namedPositions :=
              if capture then Capture.node token.position Capture.empty else Capture.empty
            match rest with
            | bang :: rest' =>
                if bang.isPunctuator '!' then
                  .ok (.nonNull (.named name),
                    (if capture then
                      Capture.node token.position (.under .innerType namedPositions)
                     else Capture.empty),
                    rest')
                else .ok (.named name, namedPositions, rest)
            | [] => .ok (.named name, namedPositions, [])
        | _ => .error (unexpectedToken token "a type")

/-- Parse a directive list, possibly empty. `index` is the position of the
next directive in the enclosing node. -/
private def parseDirectives :
    Nat → Bool → Bool → Nat → List Token → Except ParseError (ParseResult (List Directive))
  | 0, _, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, isConst, index, tokens =>
    match tokens with
    | [] => .ok ([], Capture.empty, [])
    | token :: rest =>
        if token.isPunctuator '@' then
          match rest with
          | nameToken :: rest' =>
              match nameToken.kind with
              | .name name => do
                  let (arguments, argumentPositions, rest'') ←
                    parseArgumentsOptional n capture isConst rest'
                  let (directives, directivePositions, rest''') ←
                    parseDirectives n capture isConst
                      (if capture then index + 1 else index) rest''
                  let positions :=
                    if capture then
                      Capture.append
                        (.under (.directive index)
                          (Capture.node token.position argumentPositions))
                        directivePositions
                    else Capture.empty
                  .ok (⟨name, arguments⟩ :: directives, positions, rest''')
              | _ => .error (unexpectedToken nameToken "a directive name after '@'")
          | [] => .error ⟨"expected a directive name after '@'", SourcePosition.start⟩
        else .ok ([], Capture.empty, tokens)

/-- Parse an argument list when the next token is `(`, and nothing otherwise. -/
private def parseArgumentsOptional :
    Nat → Bool → Bool → List Token → Except ParseError (ParseResult (List Argument))
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, isConst, tokens =>
    match tokens with
    | [] => .ok ([], Capture.empty, [])
    | token :: rest =>
        if token.isPunctuator '(' then parseArguments n capture isConst rest
        else .ok ([], Capture.empty, tokens)

/-- Parse an argument list after its opening parenthesis. -/
private def parseArguments :
    Nat → Bool → Bool → List Token → Except ParseError (ParseResult (List Argument))
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, isConst, tokens => do
      let (argument, argumentPositions, rest) ← parseArgument n capture isConst tokens
      let positions :=
        if capture then .under (.argument 0) argumentPositions else Capture.empty
      parseArgumentsTail n capture isConst rest [argument] positions
        (if capture then 1 else 0)

/-- Parse further arguments up to the closing parenthesis. -/
private def parseArgumentsTail :
    Nat → Bool → Bool → List Token → List Argument → Capture → Nat →
      Except ParseError (ParseResult (List Argument))
  | 0, _, _, _, _, _, _ => .error (parserBudgetError ([]))
  | n + 1, capture, isConst, tokens, acc, positions, index =>
    match tokens with
    | [] => .error ⟨"unterminated argument list", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator ')' then .ok (acc.reverse, positions, rest)
        else do
          let (argument, argumentPositions, rest') ← parseArgument n capture isConst tokens
          let positions' :=
            if capture then Capture.append positions (.under (.argument index) argumentPositions)
            else positions
          parseArgumentsTail n capture isConst rest' (argument :: acc) positions'
            (if capture then index + 1 else index)

/-- Parse one argument. -/
private def parseArgument :
    Nat → Bool → Bool → List Token → Except ParseError (ParseResult Argument)
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"expected an argument name", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .name name =>
            match rest with
            | colon :: rest' =>
                if colon.isPunctuator ':' then do
                  let (value, valuePositions, rest'') ← parseValue n capture isConst rest'
                  let positions :=
                    if capture then Capture.node token.position (.under .value valuePositions)
                    else Capture.empty
                  .ok (⟨name, value⟩, positions, rest'')
                else .error (unexpectedToken colon "':'")
            | [] => .error ⟨"expected ':' after an argument name", SourcePosition.start⟩
        | _ => .error (unexpectedToken token "an argument name")

/-- Parse a value. A constant context rejects a variable reference. -/
private def parseValue :
    Nat → Bool → Bool → List Token → Except ParseError (ParseResult Value)
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, isConst, tokens =>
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
                  | .name name =>
                      .ok (.variable name,
                        (if capture then Capture.node token.position Capture.empty
                         else Capture.empty), rest')
                  | _ => .error (unexpectedToken nameToken "a variable name after '$'")
              | [] => .error ⟨"expected a variable name after '$'", SourcePosition.start⟩
        | .punctuator '[' => do
            let (value, itemPositions, rest') ← parseListValuesAfterOpen n capture isConst rest
            .ok (value,
              (if capture then Capture.node token.position itemPositions else Capture.empty),
              rest')
        | .punctuator '{' => do
            let (value, fieldPositions, rest') ← parseObjectValuesAfterOpen n capture isConst rest
            .ok (value,
              (if capture then Capture.node token.position fieldPositions else Capture.empty),
              rest')
        | .name "true" =>
            .ok (.boolean true,
              (if capture then Capture.node token.position Capture.empty else Capture.empty),
              rest)
        | .name "false" =>
            .ok (.boolean false,
              (if capture then Capture.node token.position Capture.empty else Capture.empty),
              rest)
        | .name "null" =>
            .ok (.null,
              (if capture then Capture.node token.position Capture.empty else Capture.empty),
              rest)
        | .name name =>
            .ok (.enum name,
              (if capture then Capture.node token.position Capture.empty else Capture.empty),
              rest)
        | .int value =>
            .ok (.int value,
              (if capture then Capture.node token.position Capture.empty else Capture.empty),
              rest)
        | .float value =>
            .ok (.float value,
              (if capture then Capture.node token.position Capture.empty else Capture.empty),
              rest)
        | .string value =>
            .ok (.string value,
              (if capture then Capture.node token.position Capture.empty else Capture.empty),
              rest)
        | _ => .error (unexpectedToken token "a value")

/-- Parse a list value after its opening bracket. -/
private def parseListValuesAfterOpen :
    Nat → Bool → Bool → List Token → Except ParseError (ParseResult Value)
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"unterminated list value", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator ']' then .ok (.list [], Capture.empty, rest)
        else do
          let (value, valuePositions, rest') ← parseValue n capture isConst tokens
          let positions :=
            if capture then .under (.listItem 0) valuePositions else Capture.empty
          let (values, itemPositions, rest'') ←
            parseListValuesTail n capture isConst rest' [value] positions
              (if capture then 1 else 0)
          .ok (.list values, itemPositions, rest'')

/-- Parse further list elements up to the closing bracket. -/
private def parseListValuesTail :
    Nat → Bool → Bool → List Token → List Value → Capture → Nat →
      Except ParseError (List Value × Capture × List Token)
  | 0, _, _, _, _, _, _ => .error (parserBudgetError ([]))
  | n + 1, capture, isConst, tokens, acc, positions, index =>
    match tokens with
    | [] => .error ⟨"unterminated list value", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator ']' then .ok (acc.reverse, positions, rest)
        else do
          let (value, valuePositions, rest') ← parseValue n capture isConst tokens
          let positions' :=
            if capture then Capture.append positions (.under (.listItem index) valuePositions)
            else positions
          parseListValuesTail n capture isConst rest' (value :: acc) positions'
            (if capture then index + 1 else index)

/-- Parse an object value after its opening brace. -/
private def parseObjectValuesAfterOpen :
    Nat → Bool → Bool → List Token → Except ParseError (ParseResult Value)
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"unterminated object value", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '}' then .ok (.object [], Capture.empty, rest)
        else do
          let (field, fieldPositions, rest') ← parseObjectField n capture isConst tokens
          let positions :=
            if capture then .under (.objectField 0) fieldPositions else Capture.empty
          let (fields, memberPositions, rest'') ←
            parseObjectValuesTail n capture isConst rest' [field] positions
              (if capture then 1 else 0)
          .ok (.object fields, memberPositions, rest'')

/-- Parse further object fields up to the closing brace. -/
private def parseObjectValuesTail :
    Nat → Bool → Bool → List Token → List ObjectField → Capture → Nat →
      Except ParseError (List ObjectField × Capture × List Token)
  | 0, _, _, _, _, _, _ => .error (parserBudgetError ([]))
  | n + 1, capture, isConst, tokens, acc, positions, index =>
    match tokens with
    | [] => .error ⟨"unterminated object value", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '}' then .ok (acc.reverse, positions, rest)
        else do
          let (field, fieldPositions, rest') ← parseObjectField n capture isConst tokens
          let positions' :=
            if capture then Capture.append positions (.under (.objectField index) fieldPositions)
            else positions
          parseObjectValuesTail n capture isConst rest' (field :: acc) positions'
            (if capture then index + 1 else index)

/-- Parse one object-literal field. -/
private def parseObjectField :
    Nat → Bool → Bool → List Token → Except ParseError (ParseResult ObjectField)
  | 0, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, isConst, tokens =>
    match tokens with
    | [] => .error ⟨"expected an object field name", SourcePosition.start⟩
    | token :: rest =>
        match token.kind with
        | .name name =>
            match rest with
            | colon :: rest' =>
                if colon.isPunctuator ':' then do
                  let (value, valuePositions, rest'') ← parseValue n capture isConst rest'
                  let positions :=
                    if capture then Capture.node token.position (.under .value valuePositions)
                    else Capture.empty
                  .ok (⟨name, value⟩, positions, rest'')
                else .error (unexpectedToken colon "':'")
            | [] => .error ⟨"expected ':' after an object field name", SourcePosition.start⟩
        | _ => .error (unexpectedToken token "an object field name")

/-- Parse a selection set starting with its opening brace. -/
private def parseSelectionSet :
    Nat → Bool → List Token → Except ParseError (ParseResult SelectionSet)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens =>
    match tokens with
    | [] => .error ⟨"expected a selection set", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '{' then do
          let (selectionSet, selectionPositions, rest') ←
            parseSelectionSetAfterOpen n capture rest
          .ok (selectionSet,
            (if capture then Capture.node token.position selectionPositions
             else Capture.empty), rest')
        else .error (unexpectedToken token "'{'")

/-- Parse a selection set after its opening brace. An empty set is accepted. -/
private def parseSelectionSetAfterOpen :
    Nat → Bool → List Token → Except ParseError (ParseResult SelectionSet)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens =>
    match tokens with
    | [] => .error ⟨"unterminated selection set", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '}' then .ok ([], Capture.empty, rest)
        else do
          let (selection, selectionPositions, rest') ← parseSelection n capture tokens
          let positions :=
            if capture then .under (.selection 0) selectionPositions else Capture.empty
          let (selections, memberPositions, rest'') ←
            parseSelectionSetTail n capture rest' [selection] positions
              (if capture then 1 else 0)
          .ok (selections, memberPositions, rest'')

/-- Parse further selections up to the closing brace. -/
private def parseSelectionSetTail :
    Nat → Bool → List Token → List Selection → Capture → Nat →
      Except ParseError (ParseResult (List Selection))
  | 0, _, _, _, _, _ => .error (parserBudgetError ([]))
  | n + 1, capture, tokens, acc, positions, index =>
    match tokens with
    | [] => .error ⟨"unterminated selection set", SourcePosition.start⟩
    | token :: rest =>
        if token.isPunctuator '}' then .ok (acc.reverse, positions, rest)
        else do
          let (selection, selectionPositions, rest') ← parseSelection n capture tokens
          let positions' :=
            if capture then Capture.append positions (.under (.selection index) selectionPositions)
            else positions
          parseSelectionSetTail n capture rest' (selection :: acc) positions'
            (if capture then index + 1 else index)

/-- Parse one selection. -/
private def parseSelection :
    Nat → Bool → List Token → Except ParseError (ParseResult Selection)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens =>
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
                            let (directives, directivePositions, rest''') ←
                              parseDirectives n capture false 0 rest''
                            let (selectionSet, selectionPositions, rest4) ←
                              parseSelectionSet n capture rest'''
                            let positions :=
                              if capture then
                                Capture.node token.position
                                  (Capture.append directivePositions
                                    (.under .selectionSet selectionPositions))
                              else Capture.empty
                            .ok (.inlineFragment (some typeName) directives selectionSet,
                              positions, rest4)
                        | _ => .error (unexpectedToken typeToken "a type name after 'on'")
                    | [] => .error ⟨"expected a type name after 'on'", SourcePosition.start⟩
                | .name fragmentName => do
                    let (arguments, argumentPositions, afterArguments) ←
                      parseArgumentsOptional n capture false rest'
                    let (directives, directivePositions, rest'') ←
                      parseDirectives n capture false 0 afterArguments
                    .ok (.fragmentSpread ⟨fragmentName, arguments, directives⟩,
                      (if capture then
                        Capture.node token.position
                          (Capture.append argumentPositions directivePositions)
                       else Capture.empty),
                      rest'')
                | .punctuator '@' => do
                    let (directives, directivePositions, rest'') ←
                      parseDirectives n capture false 0 rest
                    let (selectionSet, selectionPositions, rest''') ←
                      parseSelectionSet n capture rest''
                    let positions :=
                      if capture then
                        Capture.node token.position
                          (Capture.append directivePositions
                            (.under .selectionSet selectionPositions))
                      else Capture.empty
                    .ok (.inlineFragment none directives selectionSet, positions, rest''')
                | .punctuator '{' => do
                    let (selectionSet, selectionPositions, rest'') ←
                      parseSelectionSet n capture rest
                    .ok (.inlineFragment none [] selectionSet,
                      (if capture then
                        Capture.node token.position (.under .selectionSet selectionPositions)
                       else Capture.empty),
                      rest'')
                | _ => .error (unexpectedToken next "a fragment name, 'on', '@', or '{'")
            | [] => .error ⟨"expected a fragment name, 'on', '@', or '{' after '...'", SourcePosition.start⟩
        | _ => parseField n capture tokens

/-- Parse a field selection. -/
private def parseField : Nat → Bool → List Token → Except ParseError (ParseResult Selection)
  | 0, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, tokens =>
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
                      | .name fieldName =>
                          parseFieldTail n capture token.position (some first) fieldName rest''
                      | _ => .error (unexpectedToken nameToken "a field name after the alias ':'")
                  | [] => .error ⟨"expected a field name after the alias ':'", SourcePosition.start⟩
                else parseFieldTail n capture token.position none first rest
            | _ => parseFieldTail n capture token.position none first rest
        | _ => .error (unexpectedToken token "a field name or alias")

/-- Parse the arguments, directives, and selection set of a field whose name
and optional alias are known. `start` is the position of the field's first
token, the alias when one is written. -/
private def parseFieldTail :
    Nat → Bool → SourcePosition → Option String → String → List Token →
      Except ParseError (ParseResult Selection)
  | 0, _, _, _, _, tokens => .error (parserBudgetError tokens)
  | n + 1, capture, start, alias, name, tokens => do
      let (arguments, argumentPositions, rest₁) ←
        parseArgumentsOptional n capture false tokens
      let (directives, directivePositions, rest₂) ←
        parseDirectives n capture false 0 rest₁
      match rest₂ with
      | token :: rest₃ =>
          if token.isPunctuator '{' then do
            let (selectionSet, selectionPositions, rest₄) ←
              parseSelectionSetAfterOpen n capture rest₃
            let positions :=
              if capture then
                Capture.node start
                  (Capture.append argumentPositions
                    (Capture.append directivePositions
                      (.under .selectionSet
                        (Capture.node token.position selectionPositions))))
              else Capture.empty
            .ok (.field alias name arguments directives (some selectionSet), positions, rest₄)
          else
            .ok (.field alias name arguments directives none,
              (if capture then
                Capture.node start
                  (Capture.append argumentPositions directivePositions)
               else Capture.empty),
              rest₂)
      | [] =>
          .ok (.field alias name arguments directives none,
            (if capture then
              Capture.node start
                (Capture.append argumentPositions directivePositions)
             else Capture.empty),
            [])

end

end Parser

/-! ## Structural low-level parser interface

Each function below is the parser's original public entry point. It runs the
shared capture-aware grammar with position capture disabled and returns the
structural value together with the remaining tokens. -/

/-- Project the structural value and remaining tokens from a parse result. -/
private def structuralResult {α : Type} (result : Except ParseError (ParseResult α)) :
    Except ParseError (α × List Token) :=
  match result with
  | .ok (value, _, rest) => .ok (value, rest)
  | .error error => .error error

/-- Parse a sequence of definitions up to the end-of-input token. -/
def parseDocument : Nat → List Token → Except ParseError (List Definition × List Token) :=
  fun n tokens => structuralResult (Parser.parseDocument n false 0 tokens)

/-- Parse one definition. -/
def parseDefinition : Nat → List Token → Except ParseError (Definition × List Token) :=
  fun n tokens => structuralResult (Parser.parseDefinition n false tokens)

/-- Parse an operation definition after its operation keyword. -/
def parseOperationDefinition :
    Nat → OperationType → List Token → Except ParseError (OperationDefinition × List Token) :=
  fun n operationType tokens =>
    structuralResult
      (Parser.parseOperationDefinition n false SourcePosition.start operationType tokens)

/-- Parse a fragment definition after the `fragment` keyword. -/
def parseFragmentDefinition :
    Nat → List Token → Except ParseError (FragmentDefinition × List Token) :=
  fun n tokens =>
    structuralResult (Parser.parseFragmentDefinition n false SourcePosition.start tokens)

/-- Parse the variable definitions after their opening parenthesis. -/
def parseVariableDefinitions :
    Nat → List Token → Except ParseError (List VariableDefinition × List Token) :=
  fun n tokens =>
    structuralResult
      (Parser.parseVariableDefinitions (fun index => .variableDefinition index) n false tokens)

/-- Parse further variable definitions up to the closing parenthesis. -/
def parseVariableDefinitionsTail :
    Nat → List Token → List VariableDefinition →
      Except ParseError (List VariableDefinition × List Token) :=
  fun n tokens acc =>
    structuralResult
      (Parser.parseVariableDefinitionsTail (fun index => .variableDefinition index)
        n false tokens acc Capture.empty 0)

/-- Parse one variable definition. -/
def parseVariableDefinition :
    Nat → List Token → Except ParseError (VariableDefinition × List Token) :=
  fun n tokens => structuralResult (Parser.parseVariableDefinition n false tokens)

/-- Parse the optional `= value` of a variable definition. -/
def parseOptionalDefaultValue :
    Nat → List Token → Except ParseError (Option Value × List Token) :=
  fun n tokens => structuralResult (Parser.parseOptionalDefaultValue n false tokens)

/-- Parse a type reference. -/
def parseType : Nat → List Token → Except ParseError (TypeRef × List Token) :=
  fun n tokens => structuralResult (Parser.parseType n false tokens)

/-- Parse a directive list, possibly empty. -/
def parseDirectives :
    Nat → Bool → List Token → Except ParseError (List Directive × List Token) :=
  fun n isConst tokens => structuralResult (Parser.parseDirectives n false isConst 0 tokens)

/-- Parse an argument list when the next token is `(`, and nothing otherwise. -/
def parseArgumentsOptional :
    Nat → Bool → List Token → Except ParseError (List Argument × List Token) :=
  fun n isConst tokens =>
    structuralResult (Parser.parseArgumentsOptional n false isConst tokens)

/-- Parse an argument list after its opening parenthesis. -/
def parseArguments :
    Nat → Bool → List Token → Except ParseError (List Argument × List Token) :=
  fun n isConst tokens => structuralResult (Parser.parseArguments n false isConst tokens)

/-- Parse further arguments up to the closing parenthesis. -/
def parseArgumentsTail :
    Nat → Bool → List Token → List Argument →
      Except ParseError (List Argument × List Token) :=
  fun n isConst tokens acc =>
    structuralResult (Parser.parseArgumentsTail n false isConst tokens acc Capture.empty 0)

/-- Parse one argument. -/
def parseArgument :
    Nat → Bool → List Token → Except ParseError (Argument × List Token) :=
  fun n isConst tokens => structuralResult (Parser.parseArgument n false isConst tokens)

/-- Parse a value. A constant context rejects a variable reference. -/
def parseValue :
    Nat → Bool → List Token → Except ParseError (Value × List Token) :=
  fun n isConst tokens => structuralResult (Parser.parseValue n false isConst tokens)

/-- Parse a list value after its opening bracket. -/
def parseListValuesAfterOpen :
    Nat → Bool → List Token → Except ParseError (Value × List Token) :=
  fun n isConst tokens =>
    structuralResult (Parser.parseListValuesAfterOpen n false isConst tokens)

/-- Parse further list elements up to the closing bracket. -/
def parseListValuesTail :
    Nat → Bool → List Token → List Value →
      Except ParseError (List Value × List Token) :=
  fun n isConst tokens acc =>
    structuralResult (Parser.parseListValuesTail n false isConst tokens acc Capture.empty 0)

/-- Parse an object value after its opening brace. -/
def parseObjectValuesAfterOpen :
    Nat → Bool → List Token → Except ParseError (Value × List Token) :=
  fun n isConst tokens =>
    structuralResult (Parser.parseObjectValuesAfterOpen n false isConst tokens)

/-- Parse further object fields up to the closing brace. -/
def parseObjectValuesTail :
    Nat → Bool → List Token → List ObjectField →
      Except ParseError (List ObjectField × List Token) :=
  fun n isConst tokens acc =>
    structuralResult (Parser.parseObjectValuesTail n false isConst tokens acc Capture.empty 0)

/-- Parse one object-literal field. -/
def parseObjectField :
    Nat → Bool → List Token → Except ParseError (ObjectField × List Token) :=
  fun n isConst tokens => structuralResult (Parser.parseObjectField n false isConst tokens)

/-- Parse a selection set starting with its opening brace. -/
def parseSelectionSet :
    Nat → List Token → Except ParseError (SelectionSet × List Token) :=
  fun n tokens => structuralResult (Parser.parseSelectionSet n false tokens)

/-- Parse a selection set after its opening brace. An empty set is accepted. -/
def parseSelectionSetAfterOpen :
    Nat → List Token → Except ParseError (SelectionSet × List Token) :=
  fun n tokens => structuralResult (Parser.parseSelectionSetAfterOpen n false tokens)

/-- Parse further selections up to the closing brace. -/
def parseSelectionSetTail :
    Nat → List Token → List Selection →
      Except ParseError (List Selection × List Token) :=
  fun n tokens acc =>
    structuralResult (Parser.parseSelectionSetTail n false tokens acc Capture.empty 0)

/-- Parse one selection. -/
def parseSelection : Nat → List Token → Except ParseError (Selection × List Token) :=
  fun n tokens => structuralResult (Parser.parseSelection n false tokens)

/-- Parse a field selection. -/
def parseField : Nat → List Token → Except ParseError (Selection × List Token) :=
  fun n tokens => structuralResult (Parser.parseField n false tokens)

/-- Parse the arguments, directives, and selection set of a field whose name
and optional alias are known. -/
def parseFieldTail :
    Nat → Option String → String → List Token →
      Except ParseError (Selection × List Token) :=
  fun n alias name tokens =>
    structuralResult (Parser.parseFieldTail n false SourcePosition.start alias name tokens)

/-- Parse a document, optionally capturing node positions. -/
private def parseDocumentWith (capture : Bool) (source : String) :
    Except ParseError (Document × Capture) := do
  let tokens ← lex source
  match tokens with
  | [] =>
      .error ⟨"expected a definition, found the end of the document", SourcePosition.start⟩
  | first :: _ =>
      if first.kind = .eof then
        .error ⟨"expected a definition, found the end of the document", first.position⟩
      else do
        let (definitions, positions, rest) ←
          Parser.parseDocument (tokens.length * 16 + 1024) capture 0 tokens
        match rest with
        | [] => .error ⟨"the token stream has no end-of-input token", SourcePosition.start⟩
        | last :: _ =>
            if last.kind = .eof then
              .ok (⟨definitions⟩,
                (if capture then Capture.node first.position positions else positions))
            else .error (unexpectedToken last "the end of the document")

/-- Parse a GraphQL executable document. -/
def parse (source : String) : Except ParseError Document :=
  match parseDocumentWith false source with
  | .ok (document, _) => .ok document
  | .error error => .error error

namespace Parser

/-- Parse an executable document and return a lookup for the captured source
positions, keyed by structural path. The empty path is the document root. The
lookup reverses its request path and hashes it; the capture tree and the index
stay private. -/
def parsePositionLookup (source : String) :
    Except ParseError (Document × (List LocationStep → Option SourcePosition)) :=
  match parseDocumentWith true source with
  | .ok (document, capture) =>
      let index := Capture.index capture
      .ok (document, fun path => index.get? path.reverse)
  | .error error => .error error

end Parser

/-! ## Acceptance of a concrete executable document -/

private abbrev queryQIdEof : Token := { kind := .eof, position := ⟨1, 45⟩ }

private abbrev queryQIdTokens : List Token :=
  [ { kind := .name "query", position := ⟨1, 1⟩ }
  , { kind := .name "Q", position := ⟨1, 7⟩ }
  , { kind := .punctuator '(', position := ⟨1, 8⟩ }
  , { kind := .punctuator '$', position := ⟨1, 9⟩ }
  , { kind := .name "id", position := ⟨1, 10⟩ }
  , { kind := .punctuator ':', position := ⟨1, 12⟩ }
  , { kind := .name "Int", position := ⟨1, 14⟩ }
  , { kind := .punctuator '!', position := ⟨1, 17⟩ }
  , { kind := .punctuator ')', position := ⟨1, 18⟩ }
  , { kind := .punctuator '{', position := ⟨1, 20⟩ }
  , { kind := .name "search", position := ⟨1, 22⟩ }
  , { kind := .punctuator '(', position := ⟨1, 28⟩ }
  , { kind := .name "required", position := ⟨1, 29⟩ }
  , { kind := .punctuator ':', position := ⟨1, 37⟩ }
  , { kind := .punctuator '$', position := ⟨1, 39⟩ }
  , { kind := .name "id", position := ⟨1, 40⟩ }
  , { kind := .punctuator ')', position := ⟨1, 42⟩ }
  , { kind := .punctuator '}', position := ⟨1, 44⟩ }
  , queryQIdEof ]

private abbrev queryQIdOperation : OperationDefinition :=
  { operationType := .query
    name := some "Q"
    variableDefinitions :=
      [{ name := "id", typeRef := .nonNull (.named "Int"), defaultValue := none,
         directives := [] }]
    directives := []
    selectionSet :=
      [.field none "search" [{ name := "required", value := .variable "id" }] [] none] }

private abbrev queryQIdDocument : Document :=
  { definitions := [.operation queryQIdOperation] }

private theorem bindOk {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

private theorem queryQId_lex :
    lex "query Q($id: Int!) { search(required: $id) }" = .ok queryQIdTokens := by
  rfl

private theorem queryQId_parseDefinition :
    Parser.parseDocument 1328 false 0 queryQIdTokens =
      .ok ([.operation queryQIdOperation], Capture.empty, [queryQIdEof]) := by
  rfl

set_option maxHeartbeats 800000 in
/-- The parser accepts `query Q($id: Int!) { search(required: $id) }` and produces the `Q`
operation with the `id` variable declaration and the `search(required: $id)` selection. -/
theorem parse_query_Q_id :
    parse "query Q($id: Int!) { search(required: $id) }" =
      .ok { definitions :=
        [ .operation
            { operationType := .query
              name := some "Q"
              variableDefinitions :=
                [{ name := "id", typeRef := .nonNull (.named "Int"), defaultValue := none,
                   directives := [] }]
              directives := []
              selectionSet :=
                [.field none "search" [{ name := "required", value := .variable "id" }]
                  [] none] } ] } := by
  have hdoc : parseDocumentWith false "query Q($id: Int!) { search(required: $id) }" =
      .ok (queryQIdDocument, Capture.empty) := by
    unfold parseDocumentWith
    rw [queryQId_lex]
    simp only [bindOk]
    simp
    rw [queryQId_parseDefinition]
    rfl
  unfold parse
  rw [hdoc]

end GraphQL.Language
