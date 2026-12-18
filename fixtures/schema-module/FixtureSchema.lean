import SchemaModule.Facts

/-!
# Validation-facts schema module `FixtureSchema`

This module embeds the compact validation facts of a pinned GraphQL schema, encoded by
`SchemaModule.Facts`. Its public surface is:

* `encoded : String` - the encoded validation-facts payload;
* `decode : Except String GraphQL.Schema.Schema` - `SchemaModule.Facts.decodeFacts encoded`,
  reporting a labelled facts-decode error;
* `schema : GraphQL.Schema.Schema` - `SchemaModule.Facts.decodeOrEmpty encoded`, the decoded
  schema constant.

Validation-fact boundary: descriptions and default-value contents are outside the
validation-fact surface and are dropped; default-value presence is preserved, and a present
default decodes as the placeholder `some .null`. The facts preserve roots, type kinds and
names, implemented interfaces, union members, fields, arguments, type references, enum
values, input fields with default-value presence, directive definitions, and input-object
`@oneOf`.

Elaboration-time access shape for the M4 `gql%` macro: resolve the `FixtureSchema.schema`
constant, read the payload string literal of its sibling `FixtureSchema.encoded`
constant, and decode that payload with `SchemaModule.Facts.decodeFacts`; key the decode cache on
the resolved `FixtureSchema.schema` constant name. The `schema` definition remains
`SchemaModule.Facts.decodeOrEmpty encoded` for consumers. This module imports only
`SchemaModule.Facts`, which carries no `Lean` meta dependency, and requires no `maxRecDepth` or
`maxHeartbeats` option.
-/

namespace FixtureSchema

/-- The encoded validation-facts payload for this pinned schema. -/
def encoded : String := "R\tQuery\tMutation\t-\nS\tDateTime\nE\tEventStatus\tSCHEDULED,LIVE,CONCLUDED\nO\tUser\t-\nF\tid\tID!\t-\nF\tname\tString!\t-\nF\tnickname\tString\t-\nF\tfriends\t[User]\t-\nF\tbestFriend\tUser\t-\nO\tEvent\t-\nF\tid\tID!\t-\nF\ttitle\tString!\t-\nF\tstartsAt\tDateTime!\t-\nF\trecordedAt\tDateTime\t-\nF\tmilestones\t[DateTime!]\t-\nF\tstatus\tEventStatus!\t-\nF\tpreviousStatus\tEventStatus\t-\nF\tstatusHistory\t[EventStatus!]\t-\nF\ttags\t[EventStatus!]\t-\nN\tEventWindow\t0\nf\tstartsAt\tDateTime!\t0\nf\tendsAt\tDateTime\t0\nN\tEventFilter\t0\nf\tstatus\tEventStatus!\t0\nf\ttags\t[String!]\t1\nf\twindows\t[EventWindow!]!\t0\nf\tstatuses\t[EventStatus!]\t0\nf\tlimit\tInt!\t1\nf\tnote\tString\t0\nf\twhen\tDateTime\t0\nO\tQuery\t-\nF\tuser\tUser\tid:ID!:0\nF\tusers\t[User]\tfirst:Int:1,status:String:0\nF\tevent\tEvent\tid:ID!:0,since:DateTime:0,until:DateTime!:0\nF\tevents\t[Event!]!\tstatus:EventStatus:0,requiredStatus:EventStatus!:0\nF\teventsByIds\t[Event!]!\tids:[ID!]!:0,tags:[String]:0,matrix:[[Int!]]:0,statuses:[EventStatus!]:0,windows:[DateTime!]:0\nF\tfilterEvents\t[Event!]\tfilter:EventFilter!:0,alt:EventWindow:0\nO\tMutation\t-\nF\tcreateEvent\tEvent\ttitle:String!:0,window:EventWindow!:0,tags:[EventStatus!]:1\nD\tinclude\tfield,fragmentSpread,inlineFragment\t0\tif:Boolean!:0\nD\tskip\tfield,fragmentSpread,inlineFragment\t0\tif:Boolean!:0\n"

/-- The decoded schema, or the labelled facts-decode error for `encoded`. -/
def decode : Except String GraphQL.Schema.Schema := SchemaModule.Facts.decodeFacts encoded

/-- The decoded schema constant; the empty schema `{}` when `encoded` does not decode. -/
def schema : GraphQL.Schema.Schema := SchemaModule.Facts.decodeOrEmpty encoded

end FixtureSchema
