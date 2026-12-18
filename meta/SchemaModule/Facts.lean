import GraphQL.Schema.Type

/-!
# `SchemaModule.Facts`

The validation-facts codec for a GraphQL schema.

A schema carries far more than validation reads: descriptions on definitions, fields, arguments,
enum values, input fields, and directive definitions; the contents of default values; and
applied directive applications other than an input object's `@oneOf`. This module encodes the
validation-fact surface as a compact, deterministic, tab-separated line format and decodes it
back into the schema model.

Actor: a generated schema module holding the encoded payload and asking for the `Schema` that
validation reads. Boundary: `encodeFacts` and `decodeFacts` (plus `decodeOrEmpty` for the
generated module's `schema` constant), all pure and total.

## Validation-fact surface

The encoded facts preserve:

* the query, mutation, and subscription root type names;
* declared types in declaration order: scalars, objects with implemented interfaces and fields,
  interfaces with implemented interfaces and fields, unions with member names, enums with value
  names, and input objects with their `@oneOf` flag and input fields;
* every field's arguments, every argument's type reference and default-value presence, and every
  input field's type reference and default-value presence;
* directive definitions with their arguments, locations, and repeatability flag.

The facts drop descriptions everywhere, default-value contents, applied directive applications
other than an input object's `@oneOf`, and schema descriptions and applied directives. A present
default value decodes as the placeholder `some .null`, so `isSome` remains true while the written
value is not recoverable. Validation reads default-value presence only.

## Line format

Each record is one line of tab-separated fields; lines end with LF and the payload ends with a
trailing LF. Lists are comma-separated with `-` for an empty list, and type references use
GraphQL's written syntax (`T`, `T!`, `[T]`, `[T]!`). Argument entries are
`name:typeRef:defaultPresence` where `defaultPresence` is `0` or `1`. The records are:

* `R\t<query|->\t<mutation|->\t<subscription|->` — the roots line, always first;
* `S\t<name>` — a scalar type;
* `O\t<name>\t<interfaces>` — an object type, followed by its `F` records;
* `I\t<name>\t<interfaces>` — an interface type, followed by its `F` records;
* `F\t<name>\t<typeRef>\t<arguments>` — an object or interface field;
* `U\t<name>\t<members>` — a union type;
* `E\t<name>\t<values>` — an enum type;
* `N\t<name>\t<oneOf 0|1>` — an input object type, followed by its `f` records;
* `f\t<name>\t<typeRef>\t<defaultPresence 0|1>` — an input-object field;
* `D\t<name>\t<locations>\t<repeatable 0|1>\t<arguments>` — a directive definition, with
  locations named in camelCase (`query`, `fieldDefinition`, `inputFieldDefinition`, ...).

`encodeFacts` is deterministic. `decodeFacts` preserves declaration and member order, reconstructs
only the carried surface, and refuses malformed input with a labelled line-and-shape error.
`decodeOrEmpty` returns the empty schema `{}` when the payload does not decode.

This module imports only `GraphQL.Schema.Type` and the language types it re-exports; it carries
no `Lean` meta dependency.
-/

namespace SchemaModule.Facts

open GraphQL.Schema
open GraphQL.Language (Directive TypeRef Value)

/-! ## String helpers -/

/-- Split `text` on a single character, preserving empty entries (including a trailing one). -/
private def splitOnCharAux (sep : Char) (chars : List Char) (current : List Char)
    (parts : List String) : List String :=
  match chars with
  | [] => String.ofList current.reverse :: parts
  | c :: rest =>
      if c == sep then
        splitOnCharAux sep rest [] (String.ofList current.reverse :: parts)
      else
        splitOnCharAux sep rest (c :: current) parts

private def splitOnChar (sep : Char) (text : String) : List String :=
  (splitOnCharAux sep text.toList [] []).reverse

private def isNameStart (c : Char) : Bool :=
  c == '_' || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

private def isNameContinue (c : Char) : Bool :=
  isNameStart c || ('0' <= c && c <= '9')

/-- Whether `text` is a GraphQL name: an ASCII letter or `_`, followed by ASCII letters, digits,
or `_`. -/
private def isName (text : String) : Bool :=
  match text.toList with
  | [] => false
  | c :: rest => isNameStart c && rest.all isNameContinue

/-- Split a type reference into its leading name characters and the remaining characters. -/
private def splitTypeName : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
      if isNameContinue c then
        let (head, tail) := splitTypeName rest
        (c :: head, tail)
      else
        ([], c :: rest)

/-! ## Encoding -/

private def encodeTypeRef : TypeRef → String
  | .named name => name
  | .list element => "[" ++ encodeTypeRef element ++ "]"
  | .nonNull inner => encodeTypeRef inner ++ "!"

private def bit (value : Bool) : String :=
  if value then "1" else "0"

private def joinNames (names : List String) : String :=
  if names.isEmpty then "-" else String.intercalate "," names

private def encodeArguments (arguments : List InputValueDefinition) : String :=
  if arguments.isEmpty then "-"
  else
    String.intercalate ","
      (arguments.map fun argument =>
        argument.name ++ ":" ++ encodeTypeRef argument.typeRef ++ ":"
          ++ bit argument.defaultValue.isSome)

private def locationName : DirectiveLocation → String
  | .query => "query"
  | .mutation => "mutation"
  | .subscription => "subscription"
  | .field => "field"
  | .fragmentDefinition => "fragmentDefinition"
  | .fragmentSpread => "fragmentSpread"
  | .inlineFragment => "inlineFragment"
  | .variableDefinition => "variableDefinition"
  | .schema => "schema"
  | .scalar => "scalar"
  | .object => "object"
  | .fieldDefinition => "fieldDefinition"
  | .argumentDefinition => "argumentDefinition"
  | .interface => "interface"
  | .union => "union"
  | .enum => "enum"
  | .enumValue => "enumValue"
  | .inputObject => "inputObject"
  | .inputFieldDefinition => "inputFieldDefinition"
  | .directiveDefinition => "directiveDefinition"

private def encodeField (field : FieldDefinition) : String :=
  "F\t" ++ field.name ++ "\t" ++ encodeTypeRef field.typeRef ++ "\t"
    ++ encodeArguments field.arguments

private def encodeTypeDefinition (definition : TypeDefinition) : List String :=
  match definition with
  | .scalar scalar => ["S\t" ++ scalar.name]
  | .object object =>
      ("O\t" ++ object.name ++ "\t" ++ joinNames object.interfaces)
        :: object.fields.map encodeField
  | .interface interface =>
      ("I\t" ++ interface.name ++ "\t" ++ joinNames interface.interfaces)
        :: interface.fields.map encodeField
  | .union union => ["U\t" ++ union.name ++ "\t" ++ joinNames union.members]
  | .enum enumDef =>
      ["E\t" ++ enumDef.name ++ "\t" ++ joinNames (enumDef.values.map fun value => value.name)]
  | .inputObject inputObject =>
      let oneOf := bit (inputObject.directives.any fun directive => directive.name == "oneOf")
      ("N\t" ++ inputObject.name ++ "\t" ++ oneOf)
        :: inputObject.inputFields.map fun field =>
          "f\t" ++ field.name ++ "\t" ++ encodeTypeRef field.typeRef ++ "\t"
            ++ bit field.defaultValue.isSome

private def encodeDirectiveDefinition (definition : DirectiveDefinition) : String :=
  "D\t" ++ definition.name
    ++ "\t" ++ joinNames (definition.locations.map locationName)
    ++ "\t" ++ bit definition.repeatable
    ++ "\t" ++ encodeArguments definition.arguments

/-- Encode the validation-fact surface of `schema` as the deterministic tab-separated facts
payload. Descriptions, default-value contents, schema descriptions and applied directives, and
applied directive applications other than input-object `@oneOf` are dropped; default-value
presence is kept. -/
def encodeFacts (schema : Schema) : String :=
  let rootLine :=
    "R\t" ++ schema.queryRoot.getD "-"
      ++ "\t" ++ schema.mutationRoot.getD "-"
      ++ "\t" ++ schema.subscriptionRoot.getD "-"
  let lines :=
    rootLine
      :: (schema.types.flatMap encodeTypeDefinition
          ++ schema.directiveDefinitions.map encodeDirectiveDefinition)
  String.intercalate "\n" lines ++ "\n"

/-! ## Decoding -/

private def locationByName (name : String) : Option DirectiveLocation :=
  match name with
  | "query" => some .query
  | "mutation" => some .mutation
  | "subscription" => some .subscription
  | "field" => some .field
  | "fragmentDefinition" => some .fragmentDefinition
  | "fragmentSpread" => some .fragmentSpread
  | "inlineFragment" => some .inlineFragment
  | "variableDefinition" => some .variableDefinition
  | "schema" => some .schema
  | "scalar" => some .scalar
  | "object" => some .object
  | "fieldDefinition" => some .fieldDefinition
  | "argumentDefinition" => some .argumentDefinition
  | "interface" => some .interface
  | "union" => some .union
  | "enum" => some .enum
  | "enumValue" => some .enumValue
  | "inputObject" => some .inputObject
  | "inputFieldDefinition" => some .inputFieldDefinition
  | "directiveDefinition" => some .directiveDefinition
  | _ => none

private def parseBit (context label text : String) : Except String Bool := do
  match text with
  | "0" => pure false
  | "1" => pure true
  | _ => throw s!"{context}: invalid {label} bit {repr text} (expected 0 or 1)"

private def parseNameList (context label column : String) : Except String (List String) := do
  if column == "-" then
    pure []
  else if column.isEmpty then
    throw s!"{context}: {label} list is empty; use `-` for an empty list"
  else
    (splitOnChar ',' column).mapM fun entry =>
      if isName entry then pure entry
      else throw s!"{context}: {label} list contains invalid name {repr entry}"

private def parseLocationList (context : String) (column : String) :
    Except String (List DirectiveLocation) := do
  if column == "-" then
    pure []
  else if column.isEmpty then
    throw s!"{context}: directive location list is empty; use `-` for an empty list"
  else
    (splitOnChar ',' column).mapM fun entry =>
      match locationByName entry with
      | some location => pure location
      | none => throw s!"{context}: unknown directive location {repr entry}"

private def parseTypeRefChars (context : String) : List Char → Except String (TypeRef × List Char)
  | '[' :: rest => do
      let (element, afterElement) ← parseTypeRefChars context rest
      match afterElement with
      | ']' :: afterClose =>
          let listRef := TypeRef.list element
          match afterClose with
          | '!' :: tail => pure (TypeRef.nonNull listRef, tail)
          | _ => pure (listRef, afterClose)
      | _ => throw s!"{context}: type reference is missing a closing `]`"
  | chars => do
      let (nameChars, rest) := splitTypeName chars
      let name := String.ofList nameChars
      if !isName name then
        throw s!"{context}: invalid name {repr name} in type reference"
      let base := TypeRef.named name
      match rest with
      | '!' :: tail => pure (TypeRef.nonNull base, tail)
      | _ => pure (base, rest)

private def parseTypeRef (context text : String) : Except String TypeRef := do
  let (typeRef, rest) ← parseTypeRefChars context text.toList
  match rest with
  | [] => pure typeRef
  | _ =>
      throw s!"{context}: unexpected trailing characters {repr (String.ofList rest)} in type reference {repr text}"

private def parseArguments (context : String) (column : String) :
    Except String (List InputValueDefinition) := do
  if column == "-" then
    pure []
  else if column.isEmpty then
    throw s!"{context}: argument list is empty; use `-` for no arguments"
  else
    (splitOnChar ',' column).mapM fun entry => do
      match splitOnChar ':' entry with
      | [name, typeText, defaultBit] => do
          if !isName name then
            throw s!"{context}: invalid argument name {repr name}"
          let argumentContext := s!"{context}: argument {repr name}"
          let typeRef ← parseTypeRef argumentContext typeText
          let defaultValue ←
            match defaultBit with
            | "0" => pure (none : Option Value)
            | "1" => pure (some Value.null)
            | _ =>
                throw s!"{argumentContext}: invalid default-presence bit {repr defaultBit} (expected 0 or 1)"
          pure ({
            name := name
            typeRef := typeRef
            defaultValue := defaultValue
          } : InputValueDefinition)
      | _ =>
          throw s!"{context}: malformed argument entry {repr entry} (expected name:typeRef:0|1)"

private def parseRoot (context label text : String) : Except String (Option String) := do
  if text == "-" then
    pure none
  else if isName text then
    pure (some text)
  else
    throw s!"{context}: invalid {label} root name {repr text} (expected a GraphQL name or `-`)"

private def parseRoots (line : String) :
    Except String (Option String × Option String × Option String) := do
  let context := "facts line 1"
  match splitOnChar '\t' line with
  | ["R", queryText, mutationText, subscriptionText] => do
      let query ← parseRoot context "query" queryText
      let mutation ← parseRoot context "mutation" mutationText
      let subscription ← parseRoot context "subscription" subscriptionText
      pure (query, mutation, subscription)
  | parts =>
      throw s!"{context}: expected a roots record `R` with query, mutation, and subscription columns, got {parts.length} tab-separated field(s)"

private inductive PendingType where
  | none
  | object (name : String) (interfaces : List String) (fields : List FieldDefinition)
  | interface (name : String) (interfaces : List String) (fields : List FieldDefinition)
  | inputObject (name : String) (oneOf : Bool) (fields : List InputValueDefinition)

private structure DecodeState where
  types : List TypeDefinition := []
  directives : List DirectiveDefinition := []
  pending : PendingType := .none

private def closePending (state : DecodeState) : DecodeState :=
  match state.pending with
  | .none => state
  | .object name interfaces fields =>
      { state with
        types := .object { name := name, interfaces := interfaces, fields := fields.reverse }
          :: state.types
        pending := .none }
  | .interface name interfaces fields =>
      { state with
        types := .interface { name := name, interfaces := interfaces, fields := fields.reverse }
          :: state.types
        pending := .none }
  | .inputObject name oneOf fields =>
      let directives : List Directive :=
        if oneOf then [{ name := "oneOf", arguments := [] }] else []
      { state with
        types := .inputObject {
          name := name
          inputFields := fields.reverse
          directives := directives
        } :: state.types
        pending := .none }

private def stepLine (lineNumber : Nat) (state : DecodeState) (line : String) :
    Except String DecodeState := do
  let context := s!"facts line {lineNumber}"
  if line.isEmpty then
    throw s!"{context}: empty line"
  let parts := splitOnChar '\t' line
  match parts with
  | tag :: _ =>
      match tag with
      | "R" =>
          throw s!"{context}: roots record `R` may appear only on line 1"
      | "S" =>
          match parts with
          | [_, name] => do
              if !isName name then
                throw s!"{context}: invalid type name {repr name}"
              let state := closePending state
              pure { state with types := .scalar { name := name } :: state.types }
          | _ =>
              throw s!"{context}: `S` record expects 2 tab-separated fields, got {parts.length}"
      | "O" =>
          match parts with
          | [_, name, interfacesText] => do
              if !isName name then
                throw s!"{context}: invalid type name {repr name}"
              let interfaces ← parseNameList context "implemented interface" interfacesText
              let state := closePending state
              pure { state with pending := .object name interfaces [] }
          | _ =>
              throw s!"{context}: `O` record expects 3 tab-separated fields, got {parts.length}"
      | "I" =>
          match parts with
          | [_, name, interfacesText] => do
              if !isName name then
                throw s!"{context}: invalid type name {repr name}"
              let interfaces ← parseNameList context "implemented interface" interfacesText
              let state := closePending state
              pure { state with pending := .interface name interfaces [] }
          | _ =>
              throw s!"{context}: `I` record expects 3 tab-separated fields, got {parts.length}"
      | "U" =>
          match parts with
          | [_, name, membersText] => do
              if !isName name then
                throw s!"{context}: invalid type name {repr name}"
              let members ← parseNameList context "union member" membersText
              let state := closePending state
              pure { state with
                types := .union { name := name, members := members } :: state.types }
          | _ =>
              throw s!"{context}: `U` record expects 3 tab-separated fields, got {parts.length}"
      | "E" =>
          match parts with
          | [_, name, valuesText] => do
              if !isName name then
                throw s!"{context}: invalid type name {repr name}"
              let valueNames ← parseNameList context "enum value" valuesText
              let values := valueNames.map fun valueName =>
                ({ name := valueName } : EnumValueDefinition)
              let state := closePending state
              pure { state with
                types := .enum { name := name, values := values } :: state.types }
          | _ =>
              throw s!"{context}: `E` record expects 3 tab-separated fields, got {parts.length}"
      | "N" =>
          match parts with
          | [_, name, oneOfText] => do
              if !isName name then
                throw s!"{context}: invalid type name {repr name}"
              let oneOf ← parseBit context "oneOf" oneOfText
              let state := closePending state
              pure { state with pending := .inputObject name oneOf [] }
          | _ =>
              throw s!"{context}: `N` record expects 3 tab-separated fields, got {parts.length}"
      | "F" =>
          match parts with
          | [_, name, typeText, argumentsText] => do
              if !isName name then
                throw s!"{context}: invalid field name {repr name}"
              let fieldContext := s!"{context}: field {repr name}"
              let typeRef ← parseTypeRef fieldContext typeText
              let arguments ← parseArguments fieldContext argumentsText
              let field : FieldDefinition := {
                name := name
                typeRef := typeRef
                arguments := arguments
              }
              match state.pending with
              | .object ownerName interfaces fields =>
                  pure { state with
                    pending := .object ownerName interfaces (field :: fields) }
              | .interface ownerName interfaces fields =>
                  pure { state with
                    pending := .interface ownerName interfaces (field :: fields) }
              | _ =>
                  throw s!"{context}: `F` field record appears outside an object or interface type"
          | _ =>
              throw s!"{context}: `F` record expects 4 tab-separated fields, got {parts.length}"
      | "f" =>
          match parts with
          | [_, name, typeText, defaultText] => do
              if !isName name then
                throw s!"{context}: invalid input field name {repr name}"
              let fieldContext := s!"{context}: input field {repr name}"
              let typeRef ← parseTypeRef fieldContext typeText
              let hasDefault ← parseBit fieldContext "default-presence" defaultText
              let field : InputValueDefinition := {
                name := name
                typeRef := typeRef
                defaultValue := if hasDefault then some Value.null else none
              }
              match state.pending with
              | .inputObject ownerName oneOf fields =>
                  pure { state with
                    pending := .inputObject ownerName oneOf (field :: fields) }
              | _ =>
                  throw s!"{context}: `f` input-field record appears outside an input object type"
          | _ =>
              throw s!"{context}: `f` record expects 4 tab-separated fields, got {parts.length}"
      | "D" =>
          match parts with
          | [_, name, locationsText, repeatableText, argumentsText] => do
              if !isName name then
                throw s!"{context}: invalid directive name {repr name}"
              let directiveContext := s!"{context}: directive {repr name}"
              let locations ← parseLocationList directiveContext locationsText
              let repeatable ← parseBit directiveContext "repeatable" repeatableText
              let arguments ← parseArguments directiveContext argumentsText
              let definition : DirectiveDefinition := {
                name := name
                arguments := arguments
                repeatable := repeatable
                locations := locations
              }
              let state := closePending state
              pure { state with directives := definition :: state.directives }
          | _ =>
              throw s!"{context}: `D` record expects 5 tab-separated fields, got {parts.length}"
      | _ =>
          throw s!"{context}: unknown record tag {repr tag}"
  | [] =>
      throw s!"{context}: empty line"

private def decodeLines (lines : List String) (lineNumber : Nat) (state : DecodeState) :
    Except String DecodeState :=
  match lines with
  | [] => pure state
  | line :: rest => do
      let next ← stepLine lineNumber state line
      decodeLines rest (lineNumber + 1) next

/-- Decode a validation-facts payload into a schema. The decoded schema preserves type and member
order, carries only the validation-fact surface (descriptions dropped, default values as the
presence placeholder `some .null` when present), and reports malformed input as a labelled
line-and-shape error. -/
def decodeFacts (source : String) : Except String Schema := do
  let rawLines := splitOnChar '\n' source
  let lines :=
    match rawLines.reverse with
    | "" :: rest => rest.reverse
    | _ => rawLines
  match lines with
  | [] => throw "facts line 1: missing roots record `R`"
  | rootLine :: rest => do
      let (query, mutation, subscription) ← parseRoots rootLine
      let state ← decodeLines rest 2 {}
      let state := closePending state
      pure {
        description := none
        queryRoot := query
        mutationRoot := mutation
        subscriptionRoot := subscription
        directives := []
        types := state.types.reverse
        directiveDefinitions := state.directives.reverse
      }

/-- Decode a validation-facts payload, returning the empty schema `{}` when the payload does not
decode. Generated schema modules use this for their `schema` constant; their payloads decode
cleanly. -/
def decodeOrEmpty (source : String) : Schema :=
  match decodeFacts source with
  | .ok schema => schema
  | .error _ => {}

end SchemaModule.Facts
