import Http.Value
import Lean.Data.Json
import GraphQL.Language.Ast
import GraphQL.Language.Parser
import GraphQL.Protocol.Http

/-!
# `GraphQL.Protocol.Operation`

A parameterized GraphQL operation: an executable document, the operation name a
request selects when one is named, and a typed variables encoder.

`Operation` is generic over its variables type, so a caller's variables value is
encoded by the encoder the caller supplies rather than through a fixed runtime
representation. `request` turns an operation and its variables into a
`GraphQL.Protocol.Http.Request`: the document is carried unchanged, and the
encoded JSON value is bound to the request's `variables` member. `postRequest`
then composes that request with `GraphQL.Protocol.Http.postRequest` so the
caller's endpoint yields the POST `Http.Request`. A refusal by the variables
encoder produces `OperationError.encode` and no request.

`ofText?` builds an operation bundle from document text by parsing it with
`GraphQL.Language.parse`; canonical text, in the layout
`GraphQL.Language.printDocument` produces, prints again as the same text, and
unparsable text yields `OperationError.parse` carrying the parser's error.

The module is pure: it performs no printing or rewriting of the document and
never interpolates variable values into it. It names no session, engine, or
transport adapter.
-/
namespace GraphQL.Protocol.Operation

open Lean (Json)
open GraphQL.Language

/-- A parameterized GraphQL operation: the executable document, the operation
name the request selects when one is named, and the typed variables encoder. -/
structure Operation (Vars : Type) where
  /-- The executable document, carried unchanged. -/
  document : Document
  /-- The operation the request selects, when one is named. -/
  operationName : Option String := none
  /-- The typed variables encoder, producing the JSON `variables` value or a
  refusal message. -/
  encodeVariables : Vars → Except String Json

/-- Why an operation could not be built from text or turned into a request. -/
inductive OperationError where
  /-- The document text could not be parsed. -/
  | parse (error : ParseError)
  /-- The variables encoder refused its input. -/
  | encode (message : String)
deriving Repr, DecidableEq

/-- Turn an operation and its variables value into a GraphQL-over-HTTP request.
The document is carried unchanged; an encoder refusal yields
`OperationError.encode` and builds no request. -/
def request {Vars : Type} (op : Operation Vars) (vars : Vars) :
    Except OperationError GraphQL.Protocol.Http.Request :=
  match op.encodeVariables vars with
  | .error message => .error (.encode message)
  | .ok variables =>
    .ok { document := op.document
          operationName := op.operationName
          variables := some variables }

/-- Map an operation and its variables value to a POST `Http.Request` at the
caller's endpoint. An encoder refusal propagates with no request built;
otherwise the request is composed with `GraphQL.Protocol.Http.postRequest`. -/
def postRequest {Vars : Type} (endpoint : _root_.Http.Url) (op : Operation Vars)
    (vars : Vars) : Except OperationError _root_.Http.Request :=
  match request op vars with
  | .error error => .error error
  | .ok req => .ok (GraphQL.Protocol.Http.postRequest endpoint req)

/-- Build an operation bundle from document text. The document is parsed with
`GraphQL.Language.parse`, so canonical text in the layout
`GraphQL.Language.printDocument` produces prints the same text again; an
unparsable text yields `OperationError.parse` carrying the parser's error. -/
def ofText? {Vars : Type} (operationName : Option String) (documentText : String)
    (encodeVariables : Vars → Except String Json) :
    Except OperationError (Operation Vars) :=
  match GraphQL.Language.parse documentText with
  | .error error => .error (.parse error)
  | .ok document =>
    .ok { document := document
          operationName := operationName
          encodeVariables := encodeVariables }
