import GraphQL.Language

/-!
# Located language behavior checks

Actor: a downstream Lean GraphQL validator preparing source-level diagnostics.

Boundary: `GraphQL.Language.parseLocated`, `LocatedDocument.document`, and
`LocatedDocument.positionAt?`. The structural `GraphQL.Language.parse` is the compatibility control.

Each scenario prints one result per assertion and the run exits nonzero when any assertion does not
hold. Every source is inline; no clock, network, or file access is involved.
-/

open GraphQL.Language

private def describePosition (position : SourcePosition) : String :=
  s!"line {position.line}, column {position.column}"

/-- The assertion that `actual` is `expected`. -/
private def expectPosition (label : String) (expected : SourcePosition)
    (actual : Option SourcePosition) : String × Except String Unit :=
  ( label
  , match actual with
    | none => .error s!"resolved no position, expected {describePosition expected}"
    | some position =>
      if position = expected then .ok ()
      else .error s!"resolved {describePosition position}, expected {describePosition expected}" )

/-- The assertion that `path` resolves to `expected`. -/
private def expectPath (located : LocatedDocument) (label : String)
    (path : List LocationStep) (expected : SourcePosition) : String × Except String Unit :=
  expectPosition label expected (located.positionAt? path)

/-- The assertion that `actual` is `none`. -/
private def expectNoPosition (label : String) (actual : Option SourcePosition) :
    String × Except String Unit :=
  ( label
  , match actual with
    | none => .ok ()
    | some position => .error s!"resolved {describePosition position}, expected no position" )

/-- The assertion that both entry points report the same `ParseError`. -/
private def expectSameError (label : String) (source : String) : String × Except String Unit :=
  ( label
  , match parseLocated source, parse source with
    | .error locatedError, .error parseError =>
      if locatedError = parseError then .ok ()
      else
        let locatedReport :=
          s!"parseLocated reported {describePosition locatedError.position}: {locatedError.message}"
        let parseReport :=
          s!"parse reported {describePosition parseError.position}: {parseError.message}"
        .error s!"{locatedReport}; {parseReport}"
    | .ok _, .error _ => .error "parseLocated accepted a source that parse rejects"
    | .error _, .ok _ => .error "parse rejected a source that parseLocated accepts"
    | .ok _, .ok _ => .error "both entry points accepted a source expected to be rejected" )

private def loc1Source : String :=
  "# π\r\nquery Q($v: [Int!]! = [1, {x: 2}] @vd) @op {\r\n  alias: f(arg: {key: [1, \"π\"], tail: $v, flag: true, status: ACTIVE, nothing: null, ratio: 1.5}) @fd { repeat }\r\n  ...Frag @sd(flag: true)\r\n  ... on T @ifd { x }\r\n}\r\nfragment Frag on T @fragD { z }"

/-- Scenario LOC1: a located document resolves executable-document paths to token positions.

Given an executable document whose first line is a Unicode comment ending in CRLF, followed by an
operation and a fragment definition, with nested list/non-null types, a list/object default and
directives, directive-bearing selections, and an aliased field whose arguments cover every value
form; when a validator calls `parseLocated`; then `.document` equals `parse` of the same source and
every root-to-leaf path resolves the one-based position of its node's first token, out-of-range
paths resolve no position, and lexer and parser failures match `parse`. -/
private def checkLoc1 : List (String × Except String Unit) :=
  match parseLocated loc1Source with
  | .error error =>
    [ ( "the source parses through the located entry point"
      , .error s!"parseLocated failed at {describePosition error.position}: {error.message}" ) ]
  | .ok located =>
    let documentMatches : Except String Unit :=
      match parse loc1Source with
      | .error error => .error s!"parse failed at {describePosition error.position}: {error.message}"
      | .ok document =>
        if located.document == document then .ok ()
        else .error "the located document differs from the structural parse"
    [ ("the located document equals the structural parse", documentMatches)
    , expectPath located "the aliased selection is anchored at its alias"
        [.definition 0, .selectionSet, .selection 0] ⟨3, 3⟩
    , expectPath located "the document root is the first non-ignored token" [] ⟨2, 1⟩
    , expectPath located "the operation definition is at its keyword"
        [.definition 0] ⟨2, 1⟩
    , expectPath located "the fragment definition is at its keyword"
        [.definition 1] ⟨7, 1⟩
    , expectPath located "the variable definition is anchored at its dollar"
        [.definition 0, .variableDefinition 0] ⟨2, 9⟩
    , expectPath located "the variable type is at its outer list bracket"
        [.definition 0, .variableDefinition 0, .typeRef] ⟨2, 13⟩
    , expectPath located "the list type inside the non-null wrapper shares its bracket"
        [.definition 0, .variableDefinition 0, .typeRef, .innerType] ⟨2, 13⟩
    , expectPath located "the non-null element type is at its named type"
        [.definition 0, .variableDefinition 0, .typeRef, .innerType, .innerType] ⟨2, 14⟩
    , expectPath located "the named element type is at its name"
        [.definition 0, .variableDefinition 0, .typeRef, .innerType, .innerType, .innerType] ⟨2, 14⟩
    , expectPath located "the variable default is at its list bracket"
        [.definition 0, .variableDefinition 0, .defaultValue] ⟨2, 23⟩
    , expectPath located "the first default list item is at its integer"
        [.definition 0, .variableDefinition 0, .defaultValue, .listItem 0] ⟨2, 24⟩
    , expectPath located "the second default list item is at its object brace"
        [.definition 0, .variableDefinition 0, .defaultValue, .listItem 1] ⟨2, 27⟩
    , expectPath located "the default object field is at its name"
        [.definition 0, .variableDefinition 0, .defaultValue, .listItem 1, .objectField 0]
        ⟨2, 28⟩
    , expectPath located "the default object field value is at its integer"
        [.definition 0, .variableDefinition 0, .defaultValue, .listItem 1, .objectField 0,
          .value] ⟨2, 31⟩
    , expectPath located "the variable definition directive is at its at-sign"
        [.definition 0, .variableDefinition 0, .directive 0] ⟨2, 35⟩
    , expectPath located "the operation directive is at its at-sign"
        [.definition 0, .directive 0] ⟨2, 40⟩
    , expectPath located "the operation selection set is at its opening brace"
        [.definition 0, .selectionSet] ⟨2, 44⟩
    , expectPath located "the fragment spread selection is at its spread"
        [.definition 0, .selectionSet, .selection 1] ⟨4, 3⟩
    , expectPath located "the inline fragment selection is at its spread"
        [.definition 0, .selectionSet, .selection 2] ⟨5, 3⟩
    , expectPath located "the field argument is at its name"
        [.definition 0, .selectionSet, .selection 0, .argument 0] ⟨3, 12⟩
    , expectPath located "the field argument value is at its opening brace"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value] ⟨3, 17⟩
    , expectPath located "the first object field is at its name"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 0]
        ⟨3, 18⟩
    , expectPath located "the first object field value is at its list bracket"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 0,
          .value] ⟨3, 23⟩
    , expectPath located "the list integer item is at its digits"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 0,
          .value, .listItem 0] ⟨3, 24⟩
    , expectPath located "the list string item is at its opening quote"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 0,
          .value, .listItem 1] ⟨3, 27⟩
    , expectPath located "the tail object field is at its name"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 1]
        ⟨3, 33⟩
    , expectPath located "the tail object field value is at its dollar"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 1,
          .value] ⟨3, 39⟩
    , expectPath located "the boolean object field is at its name"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 2]
        ⟨3, 43⟩
    , expectPath located "the boolean object field value is at its keyword"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 2,
          .value] ⟨3, 49⟩
    , expectPath located "the enum object field is at its name"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 3]
        ⟨3, 55⟩
    , expectPath located "the enum object field value is at its name"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 3,
          .value] ⟨3, 63⟩
    , expectPath located "the null object field is at its name"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 4]
        ⟨3, 71⟩
    , expectPath located "the null object field value is at its keyword"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 4,
          .value] ⟨3, 80⟩
    , expectPath located "the float object field is at its name"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 5]
        ⟨3, 86⟩
    , expectPath located "the float object field value is at its digits"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 5,
          .value] ⟨3, 93⟩
    , expectPath located "the field directive is at its at-sign"
        [.definition 0, .selectionSet, .selection 0, .directive 0] ⟨3, 99⟩
    , expectPath located "the field selection set is at its opening brace"
        [.definition 0, .selectionSet, .selection 0, .selectionSet] ⟨3, 103⟩
    , expectPath located "the nested child selection is at its name"
        [.definition 0, .selectionSet, .selection 0, .selectionSet, .selection 0] ⟨3, 105⟩
    , expectPath located "the spread directive is at its at-sign"
        [.definition 0, .selectionSet, .selection 1, .directive 0] ⟨4, 11⟩
    , expectPath located "the spread directive argument is at its name"
        [.definition 0, .selectionSet, .selection 1, .directive 0, .argument 0] ⟨4, 15⟩
    , expectPath located "the spread directive argument value is at its keyword"
        [.definition 0, .selectionSet, .selection 1, .directive 0, .argument 0, .value] ⟨4, 21⟩
    , expectPath located "the inline fragment directive is at its at-sign"
        [.definition 0, .selectionSet, .selection 2, .directive 0] ⟨5, 12⟩
    , expectPath located "the inline fragment selection set is at its opening brace"
        [.definition 0, .selectionSet, .selection 2, .selectionSet] ⟨5, 17⟩
    , expectPath located "the inline fragment nested selection is at its name"
        [.definition 0, .selectionSet, .selection 2, .selectionSet, .selection 0] ⟨5, 19⟩
    , expectPath located "the fragment definition directive is at its at-sign"
        [.definition 1, .directive 0] ⟨7, 20⟩
    , expectPath located "the fragment definition selection set is at its opening brace"
        [.definition 1, .selectionSet] ⟨7, 27⟩
    , expectPath located "the fragment definition selection is at its name"
        [.definition 1, .selectionSet, .selection 0] ⟨7, 29⟩
    , expectNoPosition "an out-of-range selection resolves no position"
        (located.positionAt? [.definition 0, .selectionSet, .selection 3])
    , expectSameError "a lexical failure reports the same ParseError through both entry points"
        "query { f(arg: \"unterminated) }"
    , expectSameError "a syntax failure reports the same ParseError through both entry points"
        "query { f(arg: ) }"
    ]

/-- Scenario LOC2: Unicode and CRLF retain source-coordinate semantics.

Given the inline document with a leading comment terminated by CRLF and a `π` scalar before the
`tail` object field on the same line; when a validator calls `parseLocated`; then the document root
is at line 2, column 1 and the object field after `π` is at line 3, column 33, counted in Unicode
scalar values rather than UTF-8 bytes. -/
private def checkLoc2 : List (String × Except String Unit) :=
  match parseLocated loc1Source with
  | .error error =>
    [ ( "the source parses through the located entry point"
      , .error s!"parseLocated failed at {describePosition error.position}: {error.message}" ) ]
  | .ok located =>
    [ expectPath located "the document root follows the CRLF-terminated comment" [] ⟨2, 1⟩
    , expectPath located "the object field after the π scalar counts Unicode scalar columns"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value, .objectField 1]
        ⟨3, 33⟩
    ]

private def loc3Source : String :=
  "query {\n  left { repeated }\n  right { repeated }\n}"

/-- Scenario LOC3: equal path suffixes under different parents remain distinct.

Given two sibling fields that both select a field named `repeated`; when a validator calls
`parseLocated`; then the nested selection under the first sibling resolves line 2, column 10 and the
nested selection under the second sibling resolves line 3, column 11, each bound to its complete
root-to-leaf path. -/
private def checkLoc3 : List (String × Except String Unit) :=
  match parseLocated loc3Source with
  | .error error =>
    [ ( "the source parses through the located entry point"
      , .error s!"parseLocated failed at {describePosition error.position}: {error.message}" ) ]
  | .ok located =>
    [ expectPath located "the first repeated field is located under its own parent"
        [.definition 0, .selectionSet, .selection 0, .selectionSet, .selection 0] ⟨2, 10⟩
    , expectPath located "the second repeated field is located under its own parent"
        [.definition 0, .selectionSet, .selection 1, .selectionSet, .selection 0] ⟨3, 11⟩
    ]

private def loc4Plain : String := "{ item }"

private def loc4Commented : String := "# note\r\n{ item }"

/-- Scenario LOC4: equivalent source layouts keep their own position projection.

Given the sources `{ item }` and `# note\r\n{ item }`, which parse as the same shorthand query
document; when a validator calls `parseLocated` on each; then the two `.document` values are equal,
while the selection under the definition resolves line 1, column 3 for the first source and line 2,
column 3 for the second. -/
private def checkLoc4 : List (String × Except String Unit) :=
  match parseLocated loc4Plain, parseLocated loc4Commented with
  | .ok plain, .ok commented =>
    let documentsEqual : Except String Unit :=
      if plain.document == commented.document then .ok ()
      else .error "the two layouts parsed to different documents"
    [ ("the two layouts parse to equal documents", documentsEqual)
    , expectPath plain "the plain shorthand query positions its selection"
        [.definition 0, .selectionSet, .selection 0] ⟨1, 3⟩
    , expectPath commented "the comment-prefixed shorthand query positions its selection"
        [.definition 0, .selectionSet, .selection 0] ⟨2, 3⟩
    ]
  | .error error, _ =>
    [ ( "the plain layout parses through the located entry point"
      , .error s!"parseLocated failed at {describePosition error.position}: {error.message}" ) ]
  | _, .error error =>
    [ ( "the comment-prefixed layout parses through the located entry point"
      , .error s!"parseLocated failed at {describePosition error.position}: {error.message}" ) ]

private def loc5Source : String :=
  "query {\n  ...Card(email: true, flag: $flag)\n  ...Bio\n}\n\nfragment Card($email: Boolean! = false, $flag: Boolean! = true) on User {\n  name @skip(if: $flag)\n  ...Bio(show: $flag)\n}\n\nfragment Bio($show: Boolean!) on User {\n  bio\n}"

/-- Scenario LOC5: fragment parameters and spread arguments anchor their token positions.

Given an executable document whose query spreads `Card(email: true, flag: $flag)` and `Bio`, whose
`Card` fragment declares the parameters `$email: Boolean! = false` and `$flag: Boolean! = true`, and
whose `Bio` spread inside `Card` supplies `show: $flag`; when a validator calls `parseLocated`; then
the `.parameter` paths resolve the `$` of the first parameter, its default, and the second
parameter's named type, the spread `.argument` values resolve `true` and `$flag`, and a parameter
index past the declared list resolves no position. -/
private def checkLoc5 : List (String × Except String Unit) :=
  match parseLocated loc5Source with
  | .error error =>
    [ ( "the source parses through the located entry point"
      , .error s!"parseLocated failed at {describePosition error.position}: {error.message}" ) ]
  | .ok located =>
    [ expectPath located "the first fragment parameter is anchored at its dollar"
        [.definition 1, .parameter 0] ⟨6, 15⟩
    , expectPath located "the first parameter default is at its boolean keyword"
        [.definition 1, .parameter 0, .defaultValue] ⟨6, 34⟩
    , expectPath located "the second parameter type is at its named type"
        [.definition 1, .parameter 1, .typeRef] ⟨6, 48⟩
    , expectPath located "the first spread argument value is at its boolean keyword"
        [.definition 0, .selectionSet, .selection 0, .argument 0, .value] ⟨2, 18⟩
    , expectPath located "the second spread argument value is at its dollar"
        [.definition 0, .selectionSet, .selection 0, .argument 1, .value] ⟨2, 30⟩
    , expectNoPosition "a parameter index past the declared parameters resolves no position"
        (located.positionAt? [.definition 1, .parameter 2])
    ]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) :=
    [ ("LOC1 — A located document resolves executable-document paths to token positions",
        checkLoc1)
    , ("LOC2 — Unicode and CRLF retain source-coordinate semantics", checkLoc2)
    , ("LOC3 — Equal path suffixes under different parents remain distinct", checkLoc3)
    , ("LOC4 — Equivalent source layouts keep their own position projection", checkLoc4)
    , ("LOC5 — Fragment parameters and spread arguments anchor their token positions", checkLoc5)
    ]
  let mut failures := 0
  for (scenario, observations) in checks do
    IO.println s!"-- {scenario}"
    for (label, result) in observations do
      match result with
      | .ok () => IO.println s!"ok   {label}"
      | .error message =>
        failures := failures + 1
        IO.println s!"FAIL {label}: {message}"
  if failures == 0 then
    IO.println "all located language checks passed"
  else
    IO.println s!"{failures} located language check(s) failed"
    IO.Process.exit 1
