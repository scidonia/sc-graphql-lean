import GraphQL.Protocol.Http

/-!
# `GraphQL.Protocol`

The GraphQL-over-HTTP protocol layer.

The mappings live in `GraphQL.Protocol.Http` and `GraphQL.Protocol.Sse` and operate on the
pure `Http.Value` request and response types. They name no `Http.Session`, `Http.Engine`, or transport adapter, and they open
no socket: a server or client adapter converts its own exchange to and from these values, so a
mapping can be built and read without a network.
-/
