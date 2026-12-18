import SchemaModule.Facts

/-!
# Validation-facts schema module `ServiceNeutralSchema`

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

Elaboration-time access shape for the M4 `gql%` macro: resolve the `ServiceNeutralSchema.schema`
constant, read the payload string literal of its sibling `ServiceNeutralSchema.encoded`
constant, and decode that payload with `SchemaModule.Facts.decodeFacts`; key the decode cache on
the resolved `ServiceNeutralSchema.schema` constant name. The `schema` definition remains
`SchemaModule.Facts.decodeOrEmpty encoded` for consumers. This module imports only
`SchemaModule.Facts`, which carries no `Lean` meta dependency, and requires no `maxRecDepth` or
`maxHeartbeats` option.
-/

namespace ServiceNeutralSchema

/-- The encoded validation-facts payload for this pinned schema. -/
def encoded : String := "R\tQuery\tMutation\tSubscription\nS\tID\nS\tString\nS\tInt\nS\tFloat\nS\tBoolean\nS\tTimestamp\nI\tNode\t-\nF\tid\tID!\t-\nI\tNamed\tNode\nF\tid\tID!\t-\nF\tname\tString!\t-\nN\tPageInput\t0\nf\tfirst\tInt\t1\nf\tafter\tString\t0\nN\tFilterInput\t0\nf\tterm\tString\t0\nf\tactive\tBoolean\t1\nN\tChoiceInput\t1\nf\tbyId\tID\t0\nf\tbyName\tString\t0\nE\tEntryKind\tARTICLE,PERSON,ARCHIVED\nO\tCategory\tNode,Named\nF\tid\tID!\t-\nF\tname\tString!\t-\nF\tentries\t[Entry!]!\tpage:PageInput:1,kind:EntryKind:0\nF\toldName\tString\t-\nO\tEntry\tNode,Named\nF\tid\tID!\t-\nF\tname\tString!\t-\nF\tcreatedAt\tTimestamp!\t-\nF\tcategory\tCategory\t-\nF\tmetadata\t[String!]\t-\nF\tkind\tEntryKind\t-\nU\tSearchResult\tEntry,Category\nO\tQuery\t-\nF\tentry\tEntry\tid:ID!:0\nF\tentries\t[Entry!]!\tpage:PageInput:0,kind:EntryKind:0,filter:FilterInput:1\nF\tsearch\t[SearchResult!]!\tterm:String!:0\nF\tnode\tNode\tid:ID!:0\nF\tlookup\tEntry\tchoice:ChoiceInput!:0\nO\tMutation\t-\nF\tcreateEntry\tEntry!\tname:String!:0\nO\tSubscription\t-\nF\tentryCreated\tEntry!\t-\nD\tskip\tfield,fragmentSpread,inlineFragment\t0\tif:Boolean!:0\nD\tinclude\tfield,fragmentSpread,inlineFragment\t0\tif:Boolean!:0\nD\tdeprecated\tfieldDefinition,argumentDefinition,inputFieldDefinition,enumValue,directiveDefinition\t0\treason:String!:1\nD\tspecifiedBy\tscalar\t0\turl:String!:0\n"

/-- The decoded schema, or the labelled facts-decode error for `encoded`. -/
def decode : Except String GraphQL.Schema.Schema := SchemaModule.Facts.decodeFacts encoded

/-- The decoded schema constant; the empty schema `{}` when `encoded` does not decode. -/
def schema : GraphQL.Schema.Schema := SchemaModule.Facts.decodeOrEmpty encoded

end ServiceNeutralSchema
