import GraphQL.Language
import GraphQL.Schema.SDL
import GraphQL.Validation
import Codegen
import CodegenCorpus.Corpus

/-!
# `CodegenCorpus.Classify`

The per-case pipeline and its refusal taxonomy. A conformance case runs `SDL.parse` on its
schema file and `parseLocated` on its query file; a TLA case splits its mixed document and runs
the same stages on the type-system and executable parts. Every stage records whether it accepted
or refused the case, and the first refusal stops the pipeline. A refusal carries the diagnostic
text it was derived from, and its category is chosen by deterministic pattern matching on that
text; an unmapped diagnostic stays a classified `other` refusal. An unexpected exception in the
per-case IO wrapper is classified `unhandled`, which the check treats as a failure rather than a
refusal.
-/

namespace CodegenCorpus

open GraphQL.Language
open GraphQL.Schema

inductive Stage where
  | schemaParse
  | opParse
  | validation
  | modelBuild
  | render
deriving Repr, BEq, DecidableEq

def Stage.label : Stage → String
  | .schemaParse => "schemaParse"
  | .opParse => "opParse"
  | .validation => "validation"
  | .modelBuild => "modelBuild"
  | .render => "render"

def Stage.all : List Stage :=
  [.schemaParse, .opParse, .validation, .modelBuild, .render]

def Stage.rank : Stage → Nat
  | .schemaParse => 0
  | .opParse => 1
  | .validation => 2
  | .modelBuild => 3
  | .render => 4

inductive Category where
  | enums
  | customScalars
  | interfacesUnions
  | inlineFragments
  | inputObjects
  | listNestedVariables
  | anonymousMultipleOperations
  | mutations
  | other
deriving Repr, BEq, DecidableEq

def Category.label : Category → String
  | .enums => "enums"
  | .customScalars => "custom scalars"
  | .interfacesUnions => "interfaces/unions"
  | .inlineFragments => "inline fragments"
  | .inputObjects => "input objects"
  | .listNestedVariables => "list/nested variables"
  | .anonymousMultipleOperations => "anonymous/multiple operations"
  | .mutations => "mutations"
  | .other => "other"

def Category.all : List Category :=
  [.enums, .customScalars, .interfacesUnions, .inlineFragments, .inputObjects,
    .listNestedVariables, .anonymousMultipleOperations, .mutations, .other]

inductive Outcome where
  | success
  | refused (stage : Stage) (category : Category) (diagnostic : String)
  | unhandled (diagnostic : String)
deriving Repr

structure CaseResult where
  caseId : String
  outcome : Outcome
  /-- The rendered Lean module for a success, if the render stage produced one. -/
  rendered : Option String
  /-- The rendered shared vocabulary module for a success, if the render stage produced one. -/
  renderedVocabulary : Option String
deriving Repr

private def containsSubstring (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Map a library diagnostic to the refusal taxonomy by deterministic pattern matching on its
lower-cased text. The specific feature phrases are checked before the generic ones so a message
that names one unsupported construct does not also match another word in the same sentence. -/
def classifyDiagnostic (diagnostic : String) : Category :=
  let lower := diagnostic.toLower
  let has (needle : String) := containsSubstring lower needle
  if has "inline fragment" || has "inlinefragment" then
    .inlineFragments
  else if has "more than one operation" || has "anonymous" || has "declares no operation" then
    .anonymousMultipleOperations
  else if has "mutation" || has "subscription" then
    .mutations
  else if has "list type" || has "nested non-null" then
    .listNestedVariables
  else if has "variable type" && has "not a supported built-in scalar" then
    -- `requireScalar` reports one generic message for every unsupported variable type, naming
    -- enums, input objects, custom scalars, and lists together without saying which one the
    -- declared type is; the message itself cannot distinguish them.
    .other
  else if has "enum" || has "enumtype" then
    .enums
  else if has "custom scalar" || has "customscalar" then
    .customScalars
  else if has "interface" || has "union" then
    .interfacesUnions
  else if has "input object" || has "inputobject" then
    .inputObjects
  else
    .other

private def validationLayerName : GraphQL.Validation.ValidationLayer → String
  | .fields => "field"
  | .variables => "variable"
  | .fragments => "fragment"

/-- Pick the operation name passed to `buildOperation` from the document's operations: the sole
operation's declared name (or `""` when that operation is anonymous), the first named operation
when several operations are present, and `""` when no operation is named or none is declared.
`buildOperation` then applies its own selection and anonymous/ambiguous-operation refusal rules:
several named operations select the first named; an anonymous operation alongside named ones, or
several anonymous operations, are refused; a sole anonymous operation passes `""` and reaches the
requested-name refusal. -/
private def operationNameFor (document : Document) : String :=
  let operations := document.definitions.filterMap fun definition =>
    match definition with
    | .operation operation => some operation
    | .fragment _ => none
  match operations with
  | [operation] => operation.name.getD ""
  | _ =>
    match operations.findSome? (fun operation => operation.name) with
    | some name => name
    | none => ""

private def runPipeline (schemaSource operationSource : String) :
    Outcome × Option String × Option String :=
  match SDL.parse schemaSource with
  | .error error =>
    let diagnostic :=
      s!"schema parse error at {error.position.line}:{error.position.column}: {error.message}"
    (.refused .schemaParse (classifyDiagnostic diagnostic) diagnostic, none, none)
  | .ok schema =>
    match parseLocated operationSource with
    | .error error =>
      let diagnostic :=
        s!"operation parse error at {error.position.line}:{error.position.column}: {error.message}"
      (.refused .opParse (classifyDiagnostic diagnostic) diagnostic, none, none)
    | .ok located =>
      match GraphQL.Validation.validate schema located with
      | .error error =>
        let diagnostic :=
          s!"operation validation failed in the {validationLayerName error.layer} rules: {repr error}"
        (.refused .validation (classifyDiagnostic diagnostic) diagnostic, none, none)
      | .ok () =>
        let name := operationNameFor located.document
        match Codegen.buildOperation schema located.document name with
        | .error message =>
          (.refused .modelBuild (classifyDiagnostic message) message, none, none)
        | .ok operation =>
          match Codegen.renderVocabulary "GeneratedVocabulary" schema [operation] [] with
          | .error message =>
            (.refused .render (classifyDiagnostic message) message, none, none)
          | .ok renderedVocabulary =>
            let rendered := Codegen.render operation "GeneratedVocabulary"
            (.success, some rendered, some renderedVocabulary)

private def runMixed (source : String) : Outcome × Option String × Option String :=
  match splitMixed source with
  | .error message =>
    (.refused .schemaParse (classifyDiagnostic message) message, none, none)
  | .ok (schemaSource, operationSource) =>
    runPipeline schemaSource operationSource

/-- Run one corpus case's pipeline, turning any unexpected IO exception into an `unhandled`
classification. -/
def runCase (case : CorpusCase) : IO CaseResult := do
  try
    match case.source with
    | .conformance schemaPath operationPath =>
      let schemaSource ← IO.FS.readFile schemaPath
      let operationSource ← IO.FS.readFile operationPath
      let (outcome, rendered, renderedVocabulary) := runPipeline schemaSource operationSource
      pure { caseId := case.caseId, outcome := outcome, rendered := rendered,
             renderedVocabulary := renderedVocabulary }
    | .tla path =>
      let source ← IO.FS.readFile path
      let (outcome, rendered, renderedVocabulary) := runMixed source
      pure { caseId := case.caseId, outcome := outcome, rendered := rendered,
             renderedVocabulary := renderedVocabulary }
  catch error =>
    pure { caseId := case.caseId, outcome := .unhandled s!"unexpected exception: {error}",
           rendered := none, renderedVocabulary := none }

end CodegenCorpus
