import GraphQL.Language.Source

/-!
The GraphQL lexer.

The lexer turns source text into the token sequence the parser consumes. It
accepts the grammar's ignored tokens — whitespace, line terminators, commas,
and comments — and produces punctuators, names, number literals, and string
literals with their decoded values.

A position counts Unicode scalar values. `\r\n` is one line terminator, so the
pair advances the line once. A string literal decodes every escape: the named
escapes, `\uXXXX`, and a surrogate pair written as two `\uXXXX` escapes. A
lone surrogate, an escape outside the scalar range, or a raw line terminator
inside a quoted string is an error. A block string is dedented and joined with
`\n`; `\"""` is the only escape it admits.
-/
namespace GraphQL.Language

/-- A lexical token, with the kind and the position of its first character. -/
inductive TokenKind where
  /-- A single-character punctuator. -/
  | punctuator (value : Char)
  /-- The three-dot spread punctuator. -/
  | spread
  /-- A name, such as a field name or a keyword. -/
  | name (value : String)
  /-- An integer literal's spelling. -/
  | int (value : String)
  /-- A float literal's spelling. -/
  | float (value : String)
  /-- A string literal's decoded value. -/
  | string (value : String)
  /-- The end of the token sequence. -/
  | eof
deriving Repr, DecidableEq

/-- One token of a source text. -/
structure Token where
  /-- The token kind. -/
  kind : TokenKind
  /-- The position of the token's first character. -/
  position : SourcePosition
deriving Repr, DecidableEq

/-- Whether `token` is the punctuator `c`. -/
def Token.isPunctuator (token : Token) (c : Char) : Bool :=
  match token.kind with
  | .punctuator value => value = c
  | _ => false

/-- Whether `c` may begin a GraphQL name. -/
def isNameStart (c : Char) : Bool :=
  c = '_' || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

/-- Whether `c` may continue a GraphQL name. -/
def isNameContinue (c : Char) : Bool :=
  isNameStart c || ('0' <= c && c <= '9')

/-- Whether `c` is a decimal digit. -/
def isDigit (c : Char) : Bool := '0' <= c && c <= '9'

/-- The value of a hexadecimal digit, or `none`. -/
def hexValue (c : Char) : Option Nat :=
  if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
  else if 'a' <= c && c <= 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' <= c && c <= 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The character for a Unicode scalar value, or `none` when `n` is a surrogate
or lies outside the scalar range. -/
def charOfScalar (n : Nat) : Option Char :=
  if h : n.isValidChar then some (Char.ofNatAux n h) else none

/-- The position after consuming `chars`. -/
def advanceChars (position : SourcePosition) : List Char → SourcePosition
  | [] => position
  | c :: rest => advanceChars (SourcePosition.advance position c) rest

/-- Skip whitespace, commas, line terminators, and comments. The boolean
records whether scanning is inside a comment. A `\r\n` pair is one line
terminator. -/
def skipIgnored : List Char → Bool → SourcePosition → List Char × SourcePosition
  | [], _, position => ([], position)
  | '\r' :: '\n' :: rest, _, position => skipIgnored rest false ⟨position.line + 1, 1⟩
  | '\r' :: rest, _, position => skipIgnored rest false ⟨position.line + 1, 1⟩
  | c :: rest, inComment, position =>
      if inComment then
        if c = '\n' then skipIgnored rest false ⟨position.line + 1, 1⟩
        else skipIgnored rest true (SourcePosition.advance position c)
      else if c = ' ' || c = '\t' || c = ',' || c = '\uFEFF' then
        skipIgnored rest false (SourcePosition.advance position c)
      else if c = '\n' then
        skipIgnored rest false ⟨position.line + 1, 1⟩
      else if c = '#' then
        skipIgnored rest true (SourcePosition.advance position c)
      else
        (c :: rest, position)

/-- Read a name starting at the head of `chars`, which must begin a name. -/
def scanName (position : SourcePosition) : List Char → List Char → String × List Char × SourcePosition
  | c :: rest, acc =>
      if isNameContinue c then
        scanName (SourcePosition.advance position c) rest (c :: acc)
      else
        (String.ofList acc.reverse, c :: rest, position)
  | [], acc => (String.ofList acc.reverse, [], position)

/-- Consume decimal digits, returning them in order, the remaining input, and
the position after the digits. -/
def takeDigits (position : SourcePosition) : List Char → List Char → List Char × List Char × SourcePosition
  | c :: rest, acc =>
      if isDigit c then takeDigits (SourcePosition.advance position c) rest (c :: acc)
      else (acc.reverse, c :: rest, position)
  | [], acc => (acc.reverse, [], position)

/-- Finish a number once its spelling is complete. A name may not begin inside
a number literal: `1abc` is a lexical error rather than a number and a name. -/
def finishNumber (kind : TokenKind) (position : SourcePosition) :
    List Char → Except ParseError (TokenKind × List Char × SourcePosition)
  | [] => .ok (kind, [], position)
  | chars@(c :: _) =>
      if isNameStart c then
        .error ⟨"a name may not begin inside a number literal", position⟩
      else .ok (kind, chars, position)

/-- Read an exponent part. `chars` begins with the `e` or `E`. -/
def scanNumberExponent (mantissa : List Char) (position : SourcePosition) :
    List Char → Except ParseError (TokenKind × List Char × SourcePosition)
  | [] => .error ⟨"expected a digit in the exponent", position⟩
  | c :: rest =>
      let position' := SourcePosition.advance position c
      let (sign, rest', position'') :=
        match rest with
        | s :: r =>
            if s = '+' || s = '-' then ([s], r, SourcePosition.advance position' s)
            else ([], rest, position')
        | [] => ([], [], position')
      match takeDigits position'' rest' [] with
      | ([], _, _) => .error ⟨"expected a digit in the exponent", position⟩
      | (digits, rest'', position''') =>
          finishNumber (.float (String.ofList (mantissa ++ [c] ++ sign ++ digits))) position''' rest''

/-- Read a number after its integer part. `chars` is the remaining input. -/
def scanNumberSuffix (sign integer : List Char) (position : SourcePosition) :
    List Char → Except ParseError (TokenKind × List Char × SourcePosition)
  | [] => .ok (.int (String.ofList (sign ++ integer)), [], position)
  | '.' :: rest =>
      match takeDigits (SourcePosition.advance position '.') rest [] with
      | ([], _, _) => .error ⟨"expected a digit after the decimal point", position⟩
      | (fraction, rest', position') =>
          let mantissa := sign ++ integer ++ ['.'] ++ fraction
          match rest' with
          | c :: tail =>
              if c = 'e' || c = 'E' then scanNumberExponent mantissa position' (c :: tail)
              else finishNumber (.float (String.ofList mantissa)) position' rest'
          | [] => .ok (.float (String.ofList mantissa), [], position')
  | c :: rest =>
      if c = 'e' || c = 'E' then
        scanNumberExponent (sign ++ integer) position (c :: rest)
      else
        finishNumber (.int (String.ofList (sign ++ integer))) position (c :: rest)

/-- Read a number literal. `sign` is `-` for a negative literal, `position` is
the position of the first digit, and `chars` begins with that digit. -/
def scanNumber (sign : List Char) (start : SourcePosition) (position : SourcePosition)
    (chars : List Char) : Except ParseError (TokenKind × List Char × SourcePosition) :=
  match chars with
  | [] => .error ⟨"expected a digit to begin a number literal", start⟩
  | c :: rest =>
      if isDigit c then
        if c = '0' then
          match rest with
          | d :: _ =>
              if isDigit d then
                .error ⟨"a digit may not follow a leading zero", position⟩
              else
                scanNumberSuffix sign ['0'] (SourcePosition.advance position '0') rest
          | [] => .ok (.int (String.ofList (sign ++ ['0'])), [], SourcePosition.advance position '0')
        else
          match takeDigits position (c :: rest) [] with
          | (integer, rest', position') => scanNumberSuffix sign integer position' rest'
      else
        .error ⟨"expected a digit to begin a number literal", start⟩

/-- Read a Unicode escape after its `u`. `chars` is the remaining input and the
position is the one just after the `u`. A `\uXXXX` followed by `\uXXXX` is
combined into one scalar when the first is a leading surrogate and the second a
trailing one. -/
def scanUnicodeEscape (backslash : SourcePosition) :
    List Char → SourcePosition → Except ParseError (Char × List Char × SourcePosition)
  | [], _ => .error ⟨"unterminated Unicode escape", backslash⟩
  | c1 :: c2 :: c3 :: c4 :: rest, position =>
      match hexValue c1, hexValue c2, hexValue c3, hexValue c4 with
      | some h1, some h2, some h3, some h4 =>
          let value := h1 * 0x1000 + h2 * 0x100 + h3 * 0x10 + h4
          let position' := advanceChars position [c1, c2, c3, c4]
          if value >= 0xD800 && value <= 0xDBFF then
            match rest with
            | '\\' :: 'u' :: l1 :: l2 :: l3 :: l4 :: rest' =>
                match hexValue l1, hexValue l2, hexValue l3, hexValue l4 with
                | some g1, some g2, some g3, some g4 =>
                    let low := g1 * 0x1000 + g2 * 0x100 + g3 * 0x10 + g4
                    if low >= 0xDC00 && low <= 0xDFFF then
                      match charOfScalar (0x10000 + (value - 0xD800) * 0x400 + (low - 0xDC00)) with
                      | some char =>
                          .ok (char, rest', advanceChars position' ['\\', 'u', l1, l2, l3, l4])
                      | none => .error ⟨"invalid surrogate pair", backslash⟩
                    else
                      .error ⟨"invalid trailing surrogate in a surrogate pair", backslash⟩
                | _, _, _, _ =>
                    .error ⟨"invalid Unicode escape in a surrogate pair", backslash⟩
            | _ => .error ⟨"lone leading surrogate", backslash⟩
          else if value >= 0xDC00 && value <= 0xDFFF then
            .error ⟨"lone trailing surrogate", backslash⟩
          else
            match charOfScalar value with
            | some char => .ok (char, rest, position')
            | none => .error ⟨"invalid Unicode escape", backslash⟩
      | _, _, _, _ =>
          .error ⟨"invalid Unicode escape: expected four hexadecimal digits", backslash⟩
  | _, _ => .error ⟨"invalid Unicode escape: expected four hexadecimal digits", backslash⟩

/-- Read one escape sequence. `chars` is the input after the backslash and the
position is the one just after it. -/
def scanEscape (backslash : SourcePosition) :
    List Char → SourcePosition → Except ParseError (Char × List Char × SourcePosition)
  | [], _ => .error ⟨"unterminated escape sequence", backslash⟩
  | c :: rest, position =>
      match c with
      | '"' => .ok ('"', rest, SourcePosition.advance position c)
      | '\\' => .ok ('\\', rest, SourcePosition.advance position c)
      | '/' => .ok ('/', rest, SourcePosition.advance position c)
      | 'b' => .ok ('\x08', rest, SourcePosition.advance position c)
      | 'f' => .ok ('\x0c', rest, SourcePosition.advance position c)
      | 'n' => .ok ('\n', rest, SourcePosition.advance position c)
      | 'r' => .ok ('\r', rest, SourcePosition.advance position c)
      | 't' => .ok ('\t', rest, SourcePosition.advance position c)
      | 'u' => scanUnicodeEscape backslash rest (SourcePosition.advance position c)
      | _ => .error ⟨"invalid escape sequence", backslash⟩

/-- Read the body of a quoted string. The opening quote has been consumed, and
`start` is its position. The budget is the number of remaining characters plus
one; every step consumes a character. -/
def scanQuotedStringBody (start : SourcePosition) :
    Nat → List Char → SourcePosition → List Char →
      Except ParseError (String × List Char × SourcePosition)
  | _, [], _, _ => .error ⟨"unterminated string literal", start⟩
  | 0, _, _, _ => .error ⟨"string literal exceeds the scan budget", start⟩

  | budget + 1, c :: rest, position, acc =>
      if c = '"' then
        .ok (String.ofList acc.reverse, rest, SourcePosition.advance position c)
      else if c = '\\' then
        match scanEscape position rest (SourcePosition.advance position c) with
        | .error error => .error error
        | .ok (char, rest', position') =>
            scanQuotedStringBody start budget rest' position' (char :: acc)
      else if c = '\n' || c = '\r' then
        .error ⟨"line terminator inside a string literal", position⟩
      else if c.toNat < 0x20 && c ≠ '\t' then
        .error ⟨"control character inside a string literal", position⟩
      else
        scanQuotedStringBody start budget rest (SourcePosition.advance position c) (c :: acc)

/-- Whether `c` is whitespace for block-string indentation. -/
def isIndentChar (c : Char) : Bool := c = ' ' || c = '\t'

/-- Whether a line contains only indentation whitespace. -/
def isBlankLine (line : String) : Bool := line.toList.all isIndentChar

/-- The number of leading indentation whitespace characters. -/
def leadingIndent : List Char → Nat
  | c :: rest => if isIndentChar c then 1 + leadingIndent rest else 0
  | [] => 0

/-- Drop at most `count` leading characters. -/
def dropIndent (count : Nat) (line : String) : String :=
  String.ofList (line.toList.drop count)

/-- Drop leading blank lines. -/
def dropBlankLines : List String → List String
  | line :: rest => if isBlankLine line then dropBlankLines rest else line :: rest
  | [] => []

/-- Apply the block-string value algorithm: dedent every line after the first
by the common indentation of the non-blank lines, drop leading and trailing
blank lines, and join with `\n`. -/
def blockStringValue (raw : String) : String :=
  match raw.splitOn "\n" with
  | [] => ""
  | first :: rest =>
      let indents := (rest.filter (fun line => isBlankLine line = false)).map (fun line => leadingIndent line.toList)
      let common := indents.foldl Nat.min (indents.head?.getD 0)
      let stripped := first :: rest.map (dropIndent common)
      let withoutLeading := dropBlankLines stripped
      let withoutTrailing := dropBlankLines withoutLeading.reverse |>.reverse
      String.intercalate "\n" withoutTrailing

/-- Read the body of a block string. The opening `"""` has been consumed, and
`start` is its position. The budget is the number of remaining characters plus
one; every step consumes a character. -/
def scanBlockStringBody (start : SourcePosition) :
    Nat → List Char → SourcePosition → List Char →
      Except ParseError (String × List Char × SourcePosition)
  | _, [], _, _ => .error ⟨"unterminated block string", start⟩
  | 0, _, _, _ => .error ⟨"block string exceeds the scan budget", start⟩

  | _budget + 1, '"' :: '"' :: '"' :: rest, position, acc =>
      .ok (blockStringValue (String.ofList acc.reverse), rest, advanceChars position ['"', '"', '"'])
  | budget + 1, '\\' :: '"' :: '"' :: '"' :: rest, position, acc =>
      scanBlockStringBody start budget rest (advanceChars position ['\\', '"', '"', '"'])
        ('"' :: '"' :: '"' :: acc)
  | budget + 1, c :: rest, position, acc =>
      if c = '\n' then
        scanBlockStringBody start budget rest ⟨position.line + 1, 1⟩ ('\n' :: acc)
      else if c = '\r' then
        match rest with
        | '\n' :: rest' => scanBlockStringBody start budget rest' ⟨position.line + 1, 1⟩ ('\n' :: acc)
        | _ => scanBlockStringBody start budget rest ⟨position.line + 1, 1⟩ ('\n' :: acc)
      else if c.toNat < 0x20 && c ≠ '\t' then
        .error ⟨"control character inside a block string", position⟩
      else
        scanBlockStringBody start budget rest (SourcePosition.advance position c) (c :: acc)

/-- Read one token. The input is nonempty and starts at a non-ignored
character. -/
def scanToken (position : SourcePosition) :
    List Char → Except ParseError (Token × List Char × SourcePosition)
  | [] => .ok (⟨.eof, position⟩, [], position)
  | c :: rest =>
      match c with
      | '!' | '$' | '&' | '(' | ')' | ':' | '=' | '@' | '[' | ']' | '{' | '|' | '}' =>
          .ok (⟨.punctuator c, position⟩, rest, SourcePosition.advance position c)
      | '.' =>
          match rest with
          | '.' :: '.' :: rest' =>
              .ok (⟨.spread, position⟩, rest', advanceChars position ['.', '.', '.'])
          | _ => .error ⟨"expected '...' after a '.'", position⟩
      | '"' =>
          match rest with
          | '"' :: '"' :: rest' =>
              match scanBlockStringBody position (rest'.length + 1) rest'
                  (advanceChars position ['"', '"', '"']) [] with
              | .error error => .error error
              | .ok (value, rest'', position') =>
                  .ok (⟨.string value, position⟩, rest'', position')
          | _ =>
              match scanQuotedStringBody position (rest.length + 1) rest
                  (SourcePosition.advance position '"') [] with
              | .error error => .error error
              | .ok (value, rest', position') =>
                  .ok (⟨.string value, position⟩, rest', position')
      | _ =>
          if isNameStart c then
            let (value, rest', position') := scanName position (c :: rest) []
            .ok (⟨.name value, position⟩, rest', position')
          else if c = '-' then
            match scanNumber ['-'] position (SourcePosition.advance position c) rest with
            | .error error => .error error
            | .ok (kind, rest', position') => .ok (⟨kind, position⟩, rest', position')
          else if isDigit c then
            match scanNumber [] position position (c :: rest) with
            | .error error => .error error
            | .ok (kind, rest', position') => .ok (⟨kind, position⟩, rest', position')
          else
            .error ⟨s!"unexpected character {repr c}", position⟩

/-- Read tokens from `chars`, emitting a final end-of-input token. The budget
is the number of characters plus one: every token consumes at least one
character, so a valid source never exhausts it. -/
def lexTokens : Nat → List Char → SourcePosition → Except ParseError (List Token)
  | _, [], position => .ok [⟨.eof, position⟩]
  | 0, _ :: _, position => .error ⟨"source text exceeds the token budget", position⟩
  | budget + 1, chars, position =>
      let (chars', position') := skipIgnored chars false position
      match chars' with
      | [] => .ok [⟨.eof, position'⟩]
      | _ =>
          match scanToken position' chars' with
          | .error error => .error error
          | .ok (token, chars'', position'') =>
              match lexTokens budget chars'' position'' with
              | .error error => .error error
              | .ok tokens => .ok (token :: tokens)

/-- Lex a source text into tokens ending with an end-of-input token. -/
def lex (source : String) : Except ParseError (List Token) :=
  let chars := source.toList
  lexTokens (chars.length + 1) chars SourcePosition.start

end GraphQL.Language
