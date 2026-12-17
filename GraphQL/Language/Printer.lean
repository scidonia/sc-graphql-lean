import GraphQL.Language.Source
import GraphQL.Language.Ast

/-!
The canonical GraphQL printer.

The printer renders a document the parser produced as text that the parser
accepts again, in a stable layout:

- definitions are separated by one blank line and the document ends without a
  trailing newline;
- a selection set is printed one selection per line, indented by two spaces
  per level, with its closing brace at the level of the selection that owns it;
- an empty selection set is printed `{}`;
- a shorthand query is printed as an explicit `query` operation;
- arguments, directives, list values, and object values are separated by a
  comma and a space, matching the usual GraphQL style;
- a string whose value contains a line break and whose lines are printable is
  printed as a block string; any other string is printed with escapes.

Number literals are printed with the spelling the parser checked, so their text
survives a parse and print unchanged. Block-string spelling and source
positions are not stored in the AST, so a document parsed from one layout prints
in this layout; parsing the printed text yields an equal document.
-/
namespace GraphQL.Language

/-- The indentation for a nesting level, two spaces per level. -/
def indent (depth : Nat) : String :=
  String.ofList (List.replicate (depth * 2) ' ')

/-- A lowercase hexadecimal digit. -/
def hexDigitChar (n : Nat) : Char :=
  Nat.digitChar (n % 16)

/-- Four hexadecimal digits, used by a quote-string escape. -/
def hex4 (n : Nat) : String :=
  String.ofList
    [hexDigitChar (n / 0x1000), hexDigitChar (n / 0x100), hexDigitChar (n / 0x10), hexDigitChar n]

/-- The escape for one character of a quoted string. -/
def escapeQuotedChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else if c.toNat = 8 then ['\\', 'b']
  else if c.toNat = 12 then ['\\', 'f']
  else if c.toNat < 0x20 then '\\' :: 'u' :: (hex4 c.toNat).toList
  else [c]

/-- The escaped body of a quoted string. -/
def escapeQuoted (value : String) : String :=
  String.ofList ((value.toList.map escapeQuotedChar).flatten)

/-- Whether the text contains the block-string terminator. -/
def containsTripleQuote : List Char → Bool
  | '"' :: '"' :: '"' :: _ => true
  | _ :: rest => containsTripleQuote rest
  | [] => false

/-- Whether a string can be printed as a block string and read back unchanged.

The guards keep the block-string value algorithm from changing the text: no
line may begin with indentation whitespace or be blank, the value may not begin
or end with a line break, `"""` may not appear, and the value may end with
neither `"` nor `\`, which would run into the closing delimiter. Every
character must be printable as a source character.
-/
def isBlockPrintable (value : String) : Bool :=
  let chars := value.toList
  let lines := value.splitOn "\n"
  lines.length >= 2
    && (value.endsWith "\"" = false)
    && (value.endsWith "\\" = false)
    && (containsTripleQuote chars = false)
    && chars.all (fun c => c.toNat >= 0x20 || c = '\n')
    && lines.all (fun line =>
        match line.toList with
        | [] => false
        | c :: _ => c ≠ ' ' && c ≠ '\t')

/-- Print a string as a GraphQL string literal. -/
def printString (value : String) : String :=
  if isBlockPrintable value then "\"\"\"" ++ value ++ "\"\"\""
  else "\"" ++ escapeQuoted value ++ "\""

mutual
/-- Print a value. -/
def printValue (value : Value) : String :=
  match value with
  | .variable name => "$" ++ name
  | .int text => text
  | .float text => text
  | .string text => printString text
  | .boolean truth => if truth then "true" else "false"
  | .null => "null"
  | .enum name => name
  | .list values => "[" ++ String.intercalate ", " (printValues values) ++ "]"
  | .object fields => "{" ++ String.intercalate ", " (printObjectFields fields) ++ "}"
termination_by sizeOf value
decreasing_by all_goals (simp_wf <;> simp_all +arith <;> omega)

/-- Print the elements of a list value. -/
def printValues (values : List Value) : List String :=
  match values with
  | [] => []
  | value :: rest => printValue value :: printValues rest
termination_by sizeOf values
decreasing_by all_goals (simp_wf <;> simp_all +arith <;> omega)

/-- Print the fields of an object value. -/
def printObjectFields (fields : List ObjectField) : List String :=
  match fields with
  | [] => []
  | ⟨name, value⟩ :: rest => (name ++ ": " ++ printValue value) :: printObjectFields rest
termination_by sizeOf fields
decreasing_by all_goals (simp_wf <;> simp_all +arith <;> omega)
end

/-- Print a type reference. -/
def printType : TypeRef → String
  | .named name => name
  | .list element => "[" ++ printType element ++ "]"
  | .nonNull inner => printType inner ++ "!"

/-- Print one argument. -/
def printArgument (argument : Argument) : String :=
  argument.name ++ ": " ++ printValue argument.value

/-- Print an argument list, or nothing when there are no arguments. -/
def printArguments : List Argument → String
  | [] => ""
  | arguments => "(" ++ String.intercalate ", " (arguments.map printArgument) ++ ")"

/-- Print one directive application. -/
def printDirective (directive : Directive) : String :=
  "@" ++ directive.name ++ printArguments directive.arguments

/-- Print a directive list with a leading space per directive, or nothing when
there are no directives. -/
def printDirectives : List Directive → String
  | [] => ""
  | directives => " " ++ String.intercalate " " (directives.map printDirective)

/-- Print one variable definition. -/
def printVariableDefinition (definition : VariableDefinition) : String :=
  "$" ++ definition.name ++ ": " ++ printType definition.typeRef
    ++ (match definition.defaultValue with
        | some value => " = " ++ printValue value
        | none => "")
    ++ printDirectives definition.directives

mutual
/-- Print one selection without its leading indentation. -/
def printSelection (depth : Nat) (selection : Selection) : String :=
  match selection with
  | .field alias name arguments directives selectionSet =>
      (match alias with
        | some aliasName => aliasName ++ ": "
        | none => "")
        ++ name ++ printArguments arguments ++ printDirectives directives
        ++ (match selectionSet with
            | some selections => " " ++ printSelectionSet depth selections
            | none => "")
  | .fragmentSpread spread =>
      "..." ++ spread.name ++ printArguments spread.arguments ++ printDirectives spread.directives
  | .inlineFragment typeCondition directives selectionSet =>
      "..."
        ++ (match typeCondition with
            | some typeName => " on " ++ typeName
            | none => "")
        ++ printDirectives directives
        ++ " " ++ printSelectionSet depth selectionSet
termination_by sizeOf selection
decreasing_by all_goals (simp_wf <;> simp_all +arith <;> omega)

/-- Print a selection set at a nesting depth. -/
def printSelectionSet (depth : Nat) (selections : List Selection) : String :=
  match selections with
  | [] => "{}"
  | first :: rest =>
      "{\n" ++ indent (depth + 1) ++ printSelection (depth + 1) first
        ++ printSelectionRest (depth + 1) rest
        ++ "\n" ++ indent depth ++ "}"
termination_by sizeOf selections
decreasing_by all_goals (simp_wf <;> simp_all +arith <;> omega)

/-- Print the selections after the first line of a selection set, each on its
own line. -/
def printSelectionRest (depth : Nat) (selections : List Selection) : String :=
  match selections with
  | [] => ""
  | first :: rest =>
      "\n" ++ indent depth ++ printSelection depth first ++ printSelectionRest depth rest
termination_by sizeOf selections
decreasing_by all_goals (simp_wf <;> simp_all +arith <;> omega)
end

/-- Print an operation type. -/
def printOperationType : OperationType → String
  | .query => "query"
  | .mutation => "mutation"
  | .subscription => "subscription"

/-- Print an operation definition. A shorthand query is printed with its
explicit `query` keyword. -/
def printOperation (definition : OperationDefinition) : String :=
  printOperationType definition.operationType
    ++ (match definition.name with
        | some name => " " ++ name
        | none => "")
    ++ (match definition.variableDefinitions with
        | [] => ""
        | definitions =>
            "(" ++ String.intercalate ", " (definitions.map printVariableDefinition) ++ ")")
    ++ printDirectives definition.directives
    ++ " " ++ printSelectionSet 0 definition.selectionSet

/-- Print a fragment definition. -/
def printFragment (definition : FragmentDefinition) : String :=
  "fragment " ++ definition.name
    ++ (match definition.parameters with
        | [] => ""
        | parameters =>
            "(" ++ String.intercalate ", " (parameters.map printVariableDefinition) ++ ")")
    ++ " on " ++ definition.typeCondition
    ++ printDirectives definition.directives
    ++ " " ++ printSelectionSet 0 definition.selectionSet

/-- Print one definition. -/
def printDefinition : Definition → String
  | .operation definition => printOperation definition
  | .fragment definition => printFragment definition

/-- Print an executable document. Definitions are separated by one blank line
and the text ends without a trailing newline. -/
def printDocument (document : Document) : String :=
  String.intercalate "\n\n" (document.definitions.map printDefinition)

end GraphQL.Language
