import GraphQL.Language

/-!
# Language behavior checks

Actor: a downstream Lean client that parses and prints executable GraphQL documents.

Boundary: `GraphQL.Language.parse`, and `GraphQL.Language.printDocument` for the round-trip case.

Each case prints one result and the run exits nonzero when any case does not hold. The fixtures are
tracked under `tests/language/fixtures/`; no clock or network is involved.
-/

open GraphQL.Language

private def describePosition (error : ParseError) : String :=
  s!"line {error.position.line}, column {error.position.column}"

/-- The document the canonical fixture denotes, with every string escape decoded. -/
private def expectedDocument : Document :=
  { definitions :=
      [ .operation
          { operationType := .query
            name := some "Hero"
            variableDefinitions :=
              [ { name := "ep", typeRef := .nonNull (.named "Episode")
                  defaultValue := none, directives := [] }
              , { name := "first", typeRef := .named "Int"
                  defaultValue := some (.int "2"), directives := [] }
              , { name := "ids", typeRef := .nonNull (.list (.nonNull (.named "ID")))
                  defaultValue := none, directives := [] }
              , { name := "filter", typeRef := .named "Filter"
                  defaultValue := some (.object [("limit", .int "10"), ("active", .boolean true)])
                  directives := [] }
              , { name := "withFriends", typeRef := .nonNull (.named "Boolean")
                  defaultValue := none, directives := [] }
              ]
            directives := [{ name := "cached", arguments := [{ name := "ttl", value := .int "60" }] }]
            selectionSet :=
              [ .field none "hero"
                  [{ name := "episode", value := .variable "ep" }] []
                  (some
                    [ .field none "name" [] [] none
                    , .field (some "alias") "nickname" [] [] none
                    , .field none "stats"
                        [ { name := "ratio", value := .float "1.5" }
                        , { name := "status", value := .enum "ACTIVE" }
                        , { name := "weights", value := .list [.int "1", .float "2.5"] }
                        , { name := "nothing", value := .null } ]
                        [] none
                    , .field none "friendsConnection"
                        [ { name := "first", value := .variable "first" }
                        , { name := "after", value := .string "cursoré" }
                        , { name := "note", value := .string "alpha\nbeta" } ]
                        []
                        (some
                          [ .field none "totalCount" [] [] none
                          , .field none "edges" [] []
                              (some
                                [ .field none "node" [] []
                                    (some
                                      [ .field none "id" [] [] none
                                      , .field none "greeting"
                                          [{ name := "text"
                                             value := .string "line\nbreak\ttab \"q\" \\ slash / \x08 \x0c é 😀 π" }]
                                          [] none
                                      ])
                                ])
                          ])
                    , .inlineFragment (some "Character") []
                        [.field none "appearsIn" [] [] none]
                    , .fragmentSpread
                        { name := "HeroDetails"
                          arguments := []
                          directives :=
                            [{ name := "include"
                               arguments := [{ name := "if", value := .variable "withFriends" }] }] }
                    ])
              ]
          }
      , .fragment
          { name := "HeroDetails"
            parameters := []
            typeCondition := "Character"
            directives := []
            selectionSet :=
              [.field none "id" [] [] none, .field none "tags" [] [] none] }
      ]
  }

/-- The canonical text the printer must emit for `expectedDocument`. -/
private def canonicalText : String :=
  "query Hero($ep: Episode!, $first: Int = 2, $ids: [ID!]!, $filter: Filter = {limit: 10, active: true}, $withFriends: Boolean!) @cached(ttl: 60) {\n  hero(episode: $ep) {\n    name\n    alias: nickname\n    stats(ratio: 1.5, status: ACTIVE, weights: [1, 2.5], nothing: null)\n    friendsConnection(first: $first, after: \"cursoré\", note: \"\"\"alpha\nbeta\"\"\") {\n      totalCount\n      edges {\n        node {\n          id\n          greeting(text: \"line\\nbreak\\ttab \\\"q\\\" \\\\ slash / \\b \\f é 😀 π\")\n        }\n      }\n    }\n    ... on Character {\n      appearsIn\n    }\n    ...HeroDetails @include(if: $withFriends)\n  }\n}\n\nfragment HeroDetails on Character {\n  id\n  tags\n}"

private def parseOrFail (source : String) : Except String Document :=
  match parse source with
  | .ok document => .ok document
  | .error error => .error s!"parse failed at {describePosition error}: {error.message}"

/-- Actor: a downstream Lean client parsing and printing an executable document.
Boundary: `GraphQL.Language.parse` and `GraphQL.Language.printDocument`.
Outcome: the parsed tree equals the explicit AST with decoded values, the printer emits the exact
canonical text, reparsing that text yields the same tree, and reprinting it is unchanged. -/
private def checkRoundTrip (source : String) : List (String × Except String Unit) :=
  let parsed := parseOrFail source
  let reparsed := parseOrFail canonicalText
  let astMatches : Except String Unit :=
    match parsed with
    | .error message => .error message
    | .ok document =>
      if document == expectedDocument then .ok ()
      else .error s!"parsed {repr document}\nexpected {repr expectedDocument}"
  let printsCanonically : Except String Unit :=
    match parsed with
    | .error message => .error message
    | .ok document =>
      let printed := printDocument document
      if printed == canonicalText then .ok ()
      else .error s!"printed {repr printed}, expected {repr canonicalText}"
  let reparseMatches : Except String Unit :=
    match reparsed with
    | .error message => .error message
    | .ok document =>
      if document == expectedDocument then .ok ()
      else .error "the reparsed AST does not equal the expected AST"
  let reprintStable : Except String Unit :=
    match reparsed with
    | .error message => .error message
    | .ok document =>
      let printed := printDocument document
      if printed == canonicalText then .ok ()
      else .error s!"reprinted {repr printed}, expected {repr canonicalText}"
  [ ("the parsed AST equals the expected AST", astMatches)
  , ("the printed text equals the canonical text", printsCanonically)
  , ("reparsing the canonical text yields the same AST", reparseMatches)
  , ("reprinting the reparsed document is unchanged", reprintStable)
  ]

/-- Actor: a downstream Lean client parsing a document with a braced Unicode escape.
Boundary: `GraphQL.Language.parse`.
Outcome: the source is rejected with a `ParseError` at line 2, column 31, never accepted as a
`Document`. -/
private def checkBracedEscape (source : String) : List (String × Except String Unit) :=
  let outcome : Except String Unit :=
    match parse source with
    | .ok _ => .error "parse accepted a braced Unicode escape as a Document"
    | .error error =>
      if error.position.line = 2 && error.position.column = 31 then .ok ()
      else .error s!"rejected at {describePosition error}, expected line 2, column 31"
  [("a braced Unicode escape is rejected at line 2, column 31", outcome)]

/-- Actor: a downstream Lean client parsing a document with an isolated `\uXXXX` surrogate.
Boundary: `GraphQL.Language.parse`.
Outcome: both the leading and the trailing isolated surrogate are rejected with a `ParseError`,
never accepted as a `Document`. -/
private def checkLoneSurrogates (leading trailing : String) : List (String × Except String Unit) :=
  let reject (label : String) (source : String) : String × Except String Unit :=
    let outcome : Except String Unit :=
      match parse source with
      | .ok _ => .error "parse accepted a lone surrogate as a Document"
      | .error _ => .ok ()
    (label, outcome)
  [ reject "a lone leading surrogate is rejected" leading
  , reject "a lone trailing surrogate is rejected" trailing
  ]

/-- Actor: a downstream Lean client parsing a document with a malformed escape.
Boundary: `GraphQL.Language.parse`.
Outcome: the source is rejected with a `ParseError` at line 2, column 31, never accepted as a
`Document`. The multibyte prefix distinguishes scalar columns from byte columns. -/
private def checkMalformedEscape (source : String) : List (String × Except String Unit) :=
  let outcome : Except String Unit :=
    match parse source with
    | .ok _ => .error "parse accepted a malformed escape as a Document"
    | .error error =>
      if error.position.line = 2 && error.position.column = 31 then .ok ()
      else .error s!"rejected at {describePosition error}, expected line 2, column 31"
  [("a malformed escape is rejected at line 2, column 31", outcome)]

/-- Actor: a downstream Lean client parsing and printing an executable document whose operation
variable is referenced by a fragment-definition directive.
Boundary: `GraphQL.Language.parse` and `GraphQL.Language.printDocument`.
Outcome: the document has exactly one operation and one fragment, the operation declares the
variable `enabled`, the fragment definition's `auth` directive argument named `if` is a variable
whose name is that declared variable's name, and canonical printing followed by reparsing
preserves that same directive-argument/declaration relation. -/
private def checkFragmentDirectiveVariable : List (String × Except String Unit) :=
  let source : String :=
    "query Q($enabled: Boolean!) { ...F } fragment F on User @auth(if: $enabled) { id }"
  let bindsVariable (document : Document) : Except String Unit :=
    match document.definitions with
    | [.operation operation, .fragment fragment] =>
      match fragment.directives with
      | [directive] =>
        if directive.name = "auth" then
          match directive.arguments with
          | [argument] =>
            if argument.name = "if" then
              match argument.value with
              | .variable reference =>
                match
                  (operation.variableDefinitions.filter fun definition =>
                    definition.name == reference) with
                | [definition] =>
                  if definition.name = "enabled" then .ok ()
                  else
                    .error
                      s!"the fragment directive references the declared variable `{definition.name}`, expected `enabled`"
                | [] =>
                  .error
                    s!"the fragment directive references `{reference}`, which the operation does not declare"
                | _ =>
                  .error
                    s!"the operation declares the variable `{reference}` more than once"
              | value => .error s!"the `if` argument is {repr value}, expected variable `enabled`"
            else .error s!"the fragment directive's argument is `{argument.name}`, expected `if`"
          | _ => .error "the fragment directive does not have exactly one argument"
        else .error s!"the fragment directive is `{directive.name}`, expected `auth`"
      | _ => .error "the fragment definition does not have exactly one directive"
    | _ => .error "the document does not have exactly one operation and one fragment definition"
  let outcome : Except String Unit :=
    match parse source with
    | .error error => .error s!"parse failed at {describePosition error}: {error.message}"
    | .ok document => do
        bindsVariable document
        let printed := printDocument document
        match parse printed with
        | .error error =>
            .error s!"reparsing the printed document failed at {describePosition error}: {error.message}"
        | .ok reparsed => bindsVariable reparsed
  [("a fragment-definition directive binds its variable through print and reparse", outcome)]

/-- Actor: a downstream Lean client parsing and printing a document with fragment parameters and
spread arguments.
Boundary: `GraphQL.Language.parse` and `GraphQL.Language.printDocument`.
Outcome: `parse` accepts a document whose fragment definition declares parameters and whose
fragment spreads supply arguments, and printing that document followed by reparsing yields a
document equal to the first parse. -/
private def checkFragmentArguments : List (String × Except String Unit) :=
  let source : String :=
    "query {\n  ...Card(email: true, flag: $flag)\n  ...Bio\n}\n\nfragment Card($email: Boolean! = false, $flag: Boolean! = true) on User {\n  name @skip(if: $flag)\n  ...Bio(show: $flag)\n}\n\nfragment Bio($show: Boolean!) on User {\n  bio\n}"
  let parsed := parseOrFail source
  let accepted : Except String Unit :=
    match parsed with
    | .ok _ => .ok ()
    | .error message => .error message
  let roundTrips : Except String Unit :=
    match parsed with
    | .error message => .error message
    | .ok document =>
      let printed := printDocument document
      match parse printed with
      | .error error =>
          .error
            s!"reparsing the printed document failed at {describePosition error}: {error.message}; printed {repr printed}"
      | .ok reparsed =>
          if reparsed == document then .ok ()
          else
            .error
              s!"the reparsed document differs from the parsed document; printed {repr printed}"
  [ ("a document with fragment parameters and spread arguments parses", accepted)
  , ("printing and reparsing that document preserves the parsed document", roundTrips)
  ]

/-- Actor: a downstream Lean client parsing a fragment definition whose parameter default is a
variable.
Boundary: `GraphQL.Language.parse`.
Outcome: the source is rejected with the parser's constant-value error at line 1, column 26, the
`$y` token, never accepted as a `Document`. -/
private def checkFragmentParameterDefaultConstant : List (String × Except String Unit) :=
  let source : String := "fragment A($x: Boolean = $y) on User { name }"
  let outcome : Except String Unit :=
    match parse source with
    | .ok _ => .error "parse accepted a variable as a fragment parameter default"
    | .error error =>
      if error.message = "a variable is not allowed in a constant value"
          && error.position.line = 1
          && error.position.column = 26 then
        .ok ()
      else
        .error
          s!"rejected at {describePosition error} with `{error.message}`, expected line 1, column 26 with `a variable is not allowed in a constant value`"
  [("a fragment parameter default variable is rejected as a constant value at line 1, column 26",
      outcome)]

def main : IO Unit := do
  let canonicalSource ← IO.FS.readFile "tests/language/fixtures/canonical.graphql"
  let bracedSource ← IO.FS.readFile "tests/language/fixtures/braced-escape.graphql"
  let leadingSource ← IO.FS.readFile "tests/language/fixtures/lone-leading-surrogate.graphql"
  let trailingSource ← IO.FS.readFile "tests/language/fixtures/lone-trailing-surrogate.graphql"
  let malformedEscapeSource :=
    "query Search {\r\n  search(text: \"café π values!\\q\")\r\n}"
  let checks : List (String × List (String × Except String Unit)) :=
    [ ("An executable document parses, prints canonically, and round-trips",
        checkRoundTrip canonicalSource)
    , ("A braced Unicode escape is rejected at its line and column",
        checkBracedEscape bracedSource)
    , ("A lone surrogate escape is rejected", checkLoneSurrogates leadingSource trailingSource)
    , ("A malformed escape is rejected at its Unicode-scalar line and column",
        checkMalformedEscape malformedEscapeSource)
    , ("A fragment-definition directive binds a variable through print and reparse",
        checkFragmentDirectiveVariable)
    , ("A document with fragment parameters and spread arguments parses and round-trips",
        checkFragmentArguments)
    , ("A fragment parameter default variable is rejected as a constant value",
        checkFragmentParameterDefaultConstant)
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
    IO.println "all language checks passed"
  else
    IO.println s!"{failures} language check(s) failed"
    IO.Process.exit 1
