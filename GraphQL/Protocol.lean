import GraphQL.Protocol.Http
import GraphQL.Protocol.Multipart

/-!
# `GraphQL.Protocol`

The GraphQL-over-HTTP and GraphQL-over-WebSocket protocol layers.

The mappings live in `GraphQL.Protocol.Http`, `GraphQL.Protocol.Sse`, and
`GraphQL.Protocol.Multipart` and operate on the pure `Http.Value` request and response types;
`GraphQL.Protocol.Ws` is the pure `graphql-transport-ws` message codec and connection state
machine and `GraphQL.Protocol.Operation` is the parameterized operation bundle and its request
helper, both imported directly rather than re-exported here. They name no `Http.Session`, `Http.Engine`,
or transport adapter, and they open no socket: a server or client adapter converts its own
exchange to and from these values, so a mapping can be built and read without a network.
-/
