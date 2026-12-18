import SchemaModule.Facts
import GraphQL.Schema.SDL
import GraphQL.Schema.Introspection
import Lean

/-!
# The `schema-module-gen` executable

Generates a deterministic Lean module carrying the validation facts of a pinned GraphQL schema.

Commands:

* `schema-module-gen sdl <schema.graphql> <output.lean> <namespace>`
* `schema-module-gen introspection <introspection.json> <output.lean> <namespace>`
* `schema-module-gen --help` / `-h`

SDL mode parses with `GraphQL.Schema.SDL.parse`; introspection mode parses the JSON with
`Lean.Data.Json.parse` and converts it with `GraphQL.Schema.Introspection.fromIntrospection`.
The namespace must be dotted ASCII Lean identifier components.

The emitted module imports only `SchemaModule.Facts`, defines `encoded`, `decode`, and `schema`
in the requested namespace, and depends only on the encoded facts and namespace: there are no
timestamps, paths, or tool versions in the output. A refusal prints one `error: ...` line on
stderr, exits 1, and writes no output file.
-/

namespace SchemaModuleGen

open Lean (Json)

private def usage : String :=
  "usage: schema-module-gen sdl <schema.graphql> <output.lean> <namespace>\n" ++
  "       schema-module-gen introspection <introspection.json> <output.lean> <namespace>\n" ++
  "       schema-module-gen --help | -h\n" ++
  "\n" ++
  "Write a deterministic Lean module exposing the validation facts of a pinned GraphQL schema.\n" ++
  "\n" ++
  "Modes:\n" ++
  "  sdl            parse SDL source with GraphQL.Schema.SDL.parse\n" ++
  "  introspection  parse GraphQL introspection JSON and convert it with\n" ++
  "                 GraphQL.Schema.Introspection.fromIntrospection\n" ++
  "\n" ++
  "Arguments:\n" ++
  "  input          tracked schema SDL or introspection JSON source\n" ++
  "  output.lean    output Lean module path; written only on success\n" ++
  "  namespace      dotted ASCII Lean identifier namespace, for example My.Schema\n" ++
  "\n" ++
  "Options:\n" ++
  "  --help, -h     print this usage and exit 0"

/-! ## Namespace validation -/

private def isAsciiLetter (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

private def isComponentStart (c : Char) : Bool :=
  isAsciiLetter c || c == '_'

private def isComponentContinue (c : Char) : Bool :=
  isComponentStart c || ('0' <= c && c <= '9') || c == '\''

/-- Lean command and term keywords a namespace component must not be. -/
private def reservedComponents : List String :=
  [ "def", "theorem", "lemma", "axiom", "inductive", "coinductive", "structure", "class"
  , "instance", "abbrev", "opaque", "example", "constant", "constants", "partial", "unsafe"
  , "private", "protected", "noncomputable", "namespace", "section", "end", "open", "import"
  , "export", "variable", "variables", "universe", "universes", "set_option", "attribute"
  , "local", "scoped", "macro", "syntax", "elab", "deriving", "mutual", "where", "with"
  , "fun", "let", "have", "show", "do", "if", "then", "else", "match", "calc", "by", "at"
  , "from", "in", "for", "while", "return", "continue", "break", "sorry", "admit", "Type"
  , "Prop", "Sort", "true", "false", "and", "or", "not", "exists", "forall", "infix"
  , "infixl", "infixr", "prefix", "postfix", "notation", "precedence", "macro_rules"
  , "elab_rules", "declare_syntax_cat", "register_option", "initialize"
  , "builtin_initialize", "add_decl_doc", "run_cmd", "run_elab", "run_meta" ]

private def validComponent (component : String) : Bool :=
  component != "_" && !reservedComponents.contains component &&
    match component.toList with
    | [] => false
    | c :: rest => isComponentStart c && rest.all isComponentContinue

/-- Whether `namespaceName` is one or more dot-separated ASCII Lean identifier components. -/
private def validNamespace (namespaceName : String) : Bool :=
  if namespaceName.isEmpty then
    false
  else
    let chars := namespaceName.toList
    let rec check (atStart : Bool) (component : List Char) (rest : List Char) : Bool :=
      match rest with
      | [] =>
          !component.isEmpty && validComponent (String.ofList component.reverse)
      | '.' :: tail =>
          !component.isEmpty && validComponent (String.ofList component.reverse)
            && check true [] tail
      | c :: tail =>
          if atStart then
            isComponentStart c && check false [c] tail
          else
            isComponentContinue c && check false (c :: component) tail
    check true [] chars

/-! ## Template -/

/-- The generated module source for `namespaceName` and the encoded facts `payload`. Pure ASCII
with LF line endings and a trailing newline. -/
private def moduleSource (namespaceName payload : String) : String :=
  "import SchemaModule.Facts\n\n" ++
  "/-!\n" ++
  "# Validation-facts schema module `" ++ namespaceName ++ "`\n\n" ++
  "This module embeds the compact validation facts of a pinned GraphQL schema, encoded by\n" ++
  "`SchemaModule.Facts`. Its public surface is:\n\n" ++
  "* `encoded : String` - the encoded validation-facts payload;\n" ++
  "* `decode : Except String GraphQL.Schema.Schema` - `SchemaModule.Facts.decodeFacts encoded`,\n" ++
  "  reporting a labelled facts-decode error;\n" ++
  "* `schema : GraphQL.Schema.Schema` - `SchemaModule.Facts.decodeOrEmpty encoded`, the decoded\n" ++
  "  schema constant.\n\n" ++
  "Validation-fact boundary: descriptions and default-value contents are outside the\n" ++
  "validation-fact surface and are dropped; default-value presence is preserved, and a present\n" ++
  "default decodes as the placeholder `some .null`. The facts preserve roots, type kinds and\n" ++
  "names, implemented interfaces, union members, fields, arguments, type references, enum\n" ++
  "values, input fields with default-value presence, directive definitions, and input-object\n" ++
  "`@oneOf`.\n\n" ++
  "Elaboration-time access shape for the M4 `gql%` macro: resolve the `" ++ namespaceName ++ ".schema`\n" ++
  "constant, read the payload string literal of its sibling `" ++ namespaceName ++ ".encoded`\n" ++
  "constant, and decode that payload with `SchemaModule.Facts.decodeFacts`; key the decode cache on\n" ++
  "the resolved `" ++ namespaceName ++ ".schema` constant name. The `schema` definition remains\n" ++
  "`SchemaModule.Facts.decodeOrEmpty encoded` for consumers. This module imports only\n" ++
  "`SchemaModule.Facts`, which carries no `Lean` meta dependency, and requires no `maxRecDepth` or\n" ++
  "`maxHeartbeats` option.\n" ++
  "-/\n\n" ++
  "namespace " ++ namespaceName ++ "\n\n" ++
  "/-- The encoded validation-facts payload for this pinned schema. -/\n" ++
  "def encoded : String := " ++ reprStr payload ++ "\n\n" ++
  "/-- The decoded schema, or the labelled facts-decode error for `encoded`. -/\n" ++
  "def decode : Except String GraphQL.Schema.Schema := SchemaModule.Facts.decodeFacts encoded\n\n" ++
  "/-- The decoded schema constant; the empty schema `{}` when `encoded` does not decode. -/\n" ++
  "def schema : GraphQL.Schema.Schema := SchemaModule.Facts.decodeOrEmpty encoded\n\n" ++
  "end " ++ namespaceName ++ "\n"

/-! ## Commands -/

private def readInput (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch error =>
    pure (.error s!"cannot read {path}: {error}")

private def writeOutput (path : String) (source : String) : IO (Except String Unit) := do
  try
    IO.FS.writeFile path source
    pure (.ok ())
  catch error =>
    pure (.error s!"cannot write {path}: {error}")

private def parseSchema (mode source : String) : Except String GraphQL.Schema.Schema :=
  match mode with
  | "sdl" =>
      match GraphQL.Schema.SDL.parse source with
      | .ok schema => .ok schema
      | .error error =>
          .error s!"SDL parse error at {error.position.line}:{error.position.column}: {error.message}"
  | "introspection" =>
      match Json.parse source with
      | .error message => .error s!"introspection JSON parse error: {message}"
      | .ok json =>
          match GraphQL.Schema.Introspection.fromIntrospection json with
          | .ok schema => .ok schema
          | .error error =>
              .error s!"introspection conversion error: {error.message}"
  | _ =>
      .error s!"unknown mode {repr mode}; expected sdl or introspection"

private def run (args : List String) : IO (Except String Unit) := do
  match args with
  | ["--help"] =>
      IO.println usage
      pure (.ok ())
  | ["-h"] =>
      IO.println usage
      pure (.ok ())
  | [mode, inputPath, outputPath, namespaceName] => do
      if mode != "sdl" && mode != "introspection" then
        return .error s!"unknown mode {repr mode}; expected sdl or introspection"
      if !validNamespace namespaceName then
        return .error s!"invalid namespace {repr namespaceName}; expected dotted ASCII Lean identifier components"
      match ← readInput inputPath with
      | .error message => pure (.error message)
      | .ok source =>
          match parseSchema mode source with
          | .error message => pure (.error message)
          | .ok schema =>
              let payload := SchemaModule.Facts.encodeFacts schema
              let source := moduleSource namespaceName payload
              match ← writeOutput outputPath source with
              | .error message => pure (.error message)
              | .ok () => pure (.ok ())
  | _ =>
      pure (.error
        "wrong arguments; usage: schema-module-gen (--help | -h | sdl <schema.graphql> <output.lean> <namespace> | introspection <introspection.json> <output.lean> <namespace>)")

end SchemaModuleGen

def main (args : List String) : IO UInt32 := do
  let outcome ← try SchemaModuleGen.run args catch error => pure (.error error.toString)
  match outcome with
  | .ok () => pure 0
  | .error message =>
      let oneLine := ((message.replace "\r" " ").replace "\n" " ").trimAscii.toString
      IO.eprintln s!"error: {oneLine}"
      pure 1
