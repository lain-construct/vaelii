# KB sync: the theory root and semantic keys

- **Covers:** the theory a KB asserts, the canonical EDN writer, the per-record digest,
  the SHA-256 Merkle root, the content-digest index family, the store-side root cache,
  semantic keys, the indexed lookup by key, equality-requirement resolution, and the
  `lein cli theory-root` command.
- **Not here:** the content digest of one sentex → [storage.md](storage.md#content-digests);
  the text KB format that writes the same selection → [kbs.md](kbs.md#text-you-exported-yourself);
  the reasoning image's source identity → [storage.md](storage.md#the-source-identity).
- **Assumes:** sentex, handle, context, strength, rule wrapper → [glossary.md](glossary.md);
  the canonical form → [canonicalization.md](canonicalization.md); the equality partition
  and its representative election → [equality.md](equality.md).

The implementation is `vaelii.impl.io.theory`, `vaelii.impl.io.merkle`,
`vaelii.impl.io.canonical` and `vaelii.impl.io.semantic`. The public entry points are
`vaelii.core/theory-digests`, `vaelii.core/theory-root`, `vaelii.core/digest-handles`,
`vaelii.core/semantic-key`, `vaelii.core/semantic-key-digest`,
`vaelii.core/semantic-key-facts`, `vaelii.core/find-by-semantic-key` and
`vaelii.core/resolve-equality-requirement`.

## The theory

A KB's **theory** is the knowledge it asserts: every premise and every inert sentex. The
premise set is the record store's (`vaelii.impl.protocols/premise-ids`), read by
`vaelii.impl.io.theory/premise-records`. An inert sentex is a stored sentex that is no
premise and whose provenance carries the `:inert` mark `vaelii.core/assert-inert` writes;
`mark-inert!` adds the mark to an earlier build's records. `vaelii.impl.io.theory/inert-records`
selects them. `vaelii.core/export-text!` calls the same two functions, so a text export
and the theory root agree. The selection reads the record store and its provenance, not
the TMS or belief.

A premise that is a rule has kind `:rule`; any other premise has kind `:premise`; an inert
sentex has kind `:inert`. A record that is both a premise and inert-marked is a premise.
Derived sentexes, justifications, other provenance fields, TMS labels, index entries and
belief are not in the theory. The counts are a partition: `:premises` counts literal
premises and excludes rules, `:rules` counts rule premises, `:inert` counts inert sentexes,
and `:total` is their sum.

`vaelii.core/theory-digests` answers the theory's records as a lazy sequence in content
order, sorted by digest, as `[{:digest "sha256:…" :kind :premise|:rule|:inert :handle h}]`.
The sorted collection holds the digest strings in one array and the kind and handle in
compact parallel arrays; it does not materialize a vector of maps or tuples, and each map
is built as the sequence is read.

## The canonical writer

`vaelii.impl.io.canonical` encodes EDN values deterministically and injectively: one type
tag byte then a self-delimiting payload. It covers nil, booleans, integers, bignums,
doubles, ratios, BigDecimals, strings, keywords, symbols, chars, lists and vectors (tagged
distinctly, so a sentence list and a vector differ), maps and sets, and refuses any other
value with `:not-canonicalizable`.

- nil is `0x00`, false `0x01` and true `0x02`;
- an integer is `0x03` with an 8-byte big-endian long;
- a bignum (`BigInteger` or Clojure `BigInt`) is `0x04` with its length and minimal
  two's-complement bytes;
- a double is `0x05` with the big-endian long of `Double/doubleToLongBits`;
- a ratio is `0x06` with its bignum numerator and denominator;
- a BigDecimal is `0x07` with its bignum unscaled value and int32 scale;
- a string is `0x08` with its length and UTF-8 bytes;
- a keyword is `0x09` and a symbol `0x0A`, each with an optional namespace and a name;
- a vector is `0x0B` with its count and elements;
- a char is `0x0C` with its int32 codepoint;
- a list or other non-vector sequence is `0x0D` with its count and elements;
- a map is `0x0E` with its count and key/value pairs sorted by the canonical bytes of the
  keys;
- a set is `0x0F` with its count and elements sorted by their canonical bytes.

`vaelii.impl.io.canonical/canonical-bytes` answers the bytes.
`vaelii.impl.io.canonical/digest` answers `"sha256:"` plus the lowercase hex SHA-256 of
them. Ledger entry ids and other sync artifacts use this writer.

## References

A theory record may hold a `(sentexHandle n)` term. The per-record digest resolves an
existing target by its content: `vaelii.core/digest` encodes the target's identity digest,
never the handle. Two KBs holding the target at different handles therefore compute one
digest for the referencing record. A reference to a derived record is allowed and embeds
that record's content digest, which is a function of the theory and the engine; the theory
snapshot carries that derived record as a support record. A cycle back to a record already
being digested is allowed.

A reference to a handle no stored sentex holds is refused `:dangling-reference` with
`:sentence`, `:context`, `:reference` and `:handle`. A theory root hashes asserted content,
and a dangling reference has no content to resolve to.

## The record digest

A theory record's digest starts from `vaelii.core/digest`, the content digest of its
context, sign and canonical sentence. The theory digest folds in the meaning-bearing
fields that content digest leaves out:

- the record's kind (`:premise`, `:rule` or `:inert`), which carries the inert mark;
- its `:strength` (`:monotonic` or `:default`, nil for an inert sentex);
- for a rule, its `:engines`, `:defeasible` and `:effect`. The `set/*Rule` wrappers
  canonicalize into these fields: a direction wrapper and a modifier wrapper into
  `:engines`, `set/assumptionRule` into `:effect :choose`, and `set/hardConstraint` /
  `set/softConstraint` into `:effect :forbid` / `:penalize`.

The folded value is `[base-digest kind strength rule-fields]`. `rule-fields` is nil for a
literal and `[engines defeasible effect]` for a rule, with `engines` a sorted vector.
`vaelii.impl.io.canonical/digest` encodes the value and answers `"sha256:"` plus the hex
SHA-256.

`:varmap` and provenance are deliberately not hashed. `:varmap` holds only the author's
variable names for the canonical variables, so two rules that differ only in those names
state the same theory. Provenance fields such as `:creator` and `:created` are bookkeeping
rather than knowledge. The handle is not hashed either: two stores holding the same theory
at different handles compute one digest per record.

## The digest index

The IndexStore holds a belief-free `:content-digest` family mapping each theory record's
base content digest (`vaelii.core/digest`) to its handle set. `vaelii.core/digest-handles`
reads it through `vaelii.impl.reads/as-stored-digest-handles`, so a base content digest
resolves to its records without walking the store. The record digest (kind, strength and
rule fields folded in) is computed on lookup from the record. `vaelii.impl.io.theory`
maintains the family on a record's add, removal and respell. It also maintains it on a
referenced target's content change or removal, propagating through the records
transitively naming it. `reindex` rebuilds it from the theory records, a records-only
import rebuilds it after loading, and a fork merge keeps its base's family in step. A fork
following a grown base re-syncs only the changed handles and their transitive namers. A
fork remapping a base changed below its end re-syncs the changed handles and retires a
departed named handle's old digest. A premise or inert mark change, a strength change and
a rule-field change move the record
digest computed on lookup while the base content digest key stays; a record outside the
theory has no entry.

## The root

The record digests are sorted as strings and hashed into a binary SHA-256 Merkle tree:

- a leaf node is `SHA-256(0x00 || UTF-8(digest string))`;
- an internal node is `SHA-256(0x01 || left 32 bytes || right 32 bytes)`;
- an odd node at any level is carried up unchanged to the next level, pairing left to
  right. Equivalently, the tree splits at the largest power of two below the leaf count,
  as RFC 6962's Merkle Tree Hash does;
- an empty theory has the empty root, `"sha256:"` plus the hex of `SHA-256` of no bytes
  (`sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`).

The root is `"sha256:"` plus the lowercase hex of the top node. A tree of one leaf has
that leaf node as its root. The scheme lives in `vaelii.impl.io.merkle`, and chunk
manifests reuse it over ordered chunk digests. `theory-root` hashes the stream in one
pass.

`vaelii.core/theory-root` answers:

```clojure
{:root "sha256:…"
 :counts {:premises n :rules n :inert n :total n}
 :engine {:revision "…"
          :source-digest "…"
          :flags {:prune-subsumed-mints true}}}
```

`:engine` is recorded beside the root and not inside it. The root is a function of the
engine's canonical stored theory: a canonicalization change restates stored records and
moves the root, and the closure a theory derives differs by engine.

`:revision` is the engine build label, from `vaelii.impl.io.export/build-label`: the jar's
version and revision, else the working tree's short git HEAD, else `dev`.
`:source-digest` is `vaelii.impl.reasoning-image/source-digest`. `:flags` holds the policy
flags in force, and `:prune-subsumed-mints` is the boolean value of
`vaelii.impl.checks/*prune-subsumed-mints?*` (`VAELII_PRUNE_SUBSUMED_MINTS`).

`theory-root` caches its root and counts on the KB keyed by the store's change clock, and
any write moves that clock, so the next call recomputes. `{:cache? false}` skips the cache.

## Semantic keys

A **semantic key** names a sentence in a context by sense identity and structure rather
than by spelling. `vaelii.core/semantic-key` answers a canonical value; two KBs that say
the same thing under the combined equality partition give one key, and different meanings
give different keys.

### The combined equality partition

The key resolves every symbol through the KB's equality partition plus the caller's
`:with` facts. `opts` carries:

```clojure
{:with {:equality [{:kind :rewriteOf|:sameAs|:equals :from a :to b} ...]
        :symmetric [p ...]}}
```

An equality fact has its kind and direction; a `rewriteOf` head is the preferred term.
An equality fact's `:from` and `:to` are symbols; the equality partition holds symbols
([equality.md](equality.md)). The combined partition is
`vaelii.impl.taxonomy/equality-partition` over the KB's active equality edges and
preferences plus the `:with` facts. With no `:with` equality fact the live partition's
class and member maps answer directly. The representative is elected by the engine's rule
([equality.md](equality.md#choosing-the-representative)): a `rewriteOf` head wins, a
constant comes before a reified constant, then the lexicographically smallest member. The
key reads the KB's equality partition unscoped, and its symmetric and commuting marks as
`canonical-sentex` reads them ([canonicalization.md](canonicalization.md)), because the
key is a content identity used across KBs rather than a context-scoped read.

### What the key normalizes and keeps

- **Terms resolve first.** A symbol resolves to its sense identity and its equality-class
  representative. A lexeme (`lex/…`) resolves to the one sense its stored positive
  `(sense l s)` links name after the links resolve through the combined partition. Every
  symbol object a link names is kept, including a lexeme or the lexeme itself, and
  resolved through the partition. Several links resolving to distinct senses are an
  ambiguous component `{:ambiguous {:lexeme l :senses [...]}}`. No link is an unresolved
  component `{:unresolved {:term l :reason :no-sense-link}}`, unless the lexeme's class
  holds a non-lexeme (a sense or type merged with it): then the lexeme keeps itself. The
  candidate senses are resolved through the combined partition and sorted. An equality-class
  member resolves to the class representative; a lexeme that is itself a class member
  resolves to its representative first.
- **Positions the constructor holds as written stay as written.** A quoted form
  (`Quote`, `Quasiquote`), an application of `natFormula`, `rewriteOf` or a
  `reifiable_function`, and an argument at a mention position (`quotedArg`,
  `quotedArgAndRest`) are not resolved and their comparisons are not folded. A reifiable
  ground application resolves to its stored constant first, as `canonical-sentex` reads
  it, so the key of an asserted sentence equals the stored record's key.
- **The key then canonicalizes the resolved sentence.** The engine's constructor orders
  rule antecedents and NAF conjuncts, applies symmetric argument order, the KB's commuting
  groups and the term marks (`associative`, `idempotent`, `meetFunctionOf`,
  `distinctInArgAndRest`), and folds a comparison at a literal head. It numbers a rule's
  variables (`?var0`, `?var1`, … by first occurrence; each `_` fresh). The key folds a
  comparison below a literal head (`greaterThan` to `lessThan` with the arguments
  reversed). It numbers a fact's variables by first occurrence after the constructor. It
  resolves the context through the same term resolution outside the constructor; a
  variable context becomes `?var0`. Because the ordering and term marks read the resolved
  terms, two KBs whose raw spellings sort or fold differently give one key.
- **A compound term** resolves element by element. A quoted form is a constant and its
  symbols are not resolved. A `(Quote …)` constant keeps its variables as written; a
  `Quasiquote` template's free variables are canonical, and a rule's variables inside a
  `Quote` are numbered by the engine's rule canonicalization.
- **The context** resolves through the same term resolution; the key's `:context` is the
  resolved context.
- **A `(sentexHandle n)` reference** resolves through the record store to the target
  record's semantic key, as the component `{:reference <target key>}`. A handle on the
  current reference path becomes `{:reference {:backref distance}}`, with distance 0 for
  the record itself. A handle naming no stored record is
  `{:unresolved {:reference (sentexHandle n) :handle n :reason :dangling-reference}}`.
- **Rule fields are not in the key.** The key covers the sentence structure (`implies`,
  antecedents and consequent); a rule's `:engines`, `:defeasible`, `:effect` and
  `:strength` are record fields outside the key.

### The key value, its digest and its facts

`semantic-key` answers a canonical map:

```clojure
{:format         :vaelii/semantic-key
 :format-version 1
 :context        <resolved context component>
 :sentence       <resolved canonical sentence>
 :status         :ok | :ambiguous | :unresolved
 :unresolved     [{:term l :reason :no-sense-link} | {:reference … :handle n :reason :dangling-reference} …]
 :ambiguous      [{:lexeme l :senses [s …]} …]}
```

`:status` is `:unresolved` when any unresolved component exists, else `:ambiguous` when
any ambiguous component exists, else `:ok`. The descriptor vectors are sorted by print
key and deduplicated. An ambiguous or unresolved component is never picked.

`semantic-key-digest` answers `"sha256:"` plus the lowercase hex SHA-256 of the canonical
encoding of that value (`vaelii.impl.io.canonical/digest`). A caller can inspect the
value; the digest is its wire form.

`semantic-key-facts` answers `{:equality [{:kind :from :to} …] :symmetric [p …]}`, both
sorted and in the `:with` shape. `:equality` holds the equality facts of every combined
class the key normalized: the KB's believed active equality records and the `:with`
facts. `:symmetric` holds the resolved symmetric predicates whose argument order the key
normalized. The KB's commuting group declarations are applied to the resolved terms and
are not reported; the facts reported are equality and symmetric facts only.

### Lookup by key

`find-by-semantic-key` takes a key value from `semantic-key` (not a digest string) and
`opts` carrying the same `:with` facts, and answers one of:

```clojure
{:status :found      :matches [{:handle h :digest d} …]}
{:status :none}
{:status :ambiguous  :matches [{:handle h :digest d} …] :terms [...]} ; :terms when the key has an ambiguous component
{:status :unresolved :terms [...]}
```

`:digest` is the record digest of the matched record. A key with an unresolved component
answers `:unresolved` with its `:terms`; a key with both unresolved and ambiguous
components answers `:unresolved`, and the key value carries both lists. A key with an
ambiguous component answers `:ambiguous` with its `:terms` and any matches. A resolved key
with two or more matches answers `:ambiguous` with the matches. A key with no match
answers `:none`.

A value whose `:format` is not `:vaelii/semantic-key` or whose `:format-version` is not 1
is refused `:shape`. The lookup does not scan the store. Candidates come from the
existing index:

- a fact key reads the functor extent over the symbols that resolve to the key functor,
  in the context's combined class. Those symbols are the functor's equality class, every
  lexeme whose sense links resolve to one sense in that set, and those lexemes'
  equality-class members. The set is closed to a fixpoint, so a lexeme merged with a sense,
  or reached through another lexeme, is included;
- each ground atomic argument narrows that set through its expanded argument-root posting,
  the same expansion of the argument. A symmetric predicate skips argument narrowing, since
  a receiver may store either argument order;
- a rule key reads the rule extent in the context's combined class.

`find-by-semantic-key` reads the key's context as a symbol and its equality class. A key
whose context is a compound application such as `(CxTimeFn …)` therefore answers `:none`;
`semantic-key` still keys a sentence in such a context.

The candidate records are the KB's theory records (premises, rules and inert sentexes),
the same selection the content-digest index holds. Each candidate's key is computed under
the same `:with` facts and compared with the key. For an exact digest, the caller reads
the content-digest index through `digest-handles` and compares the record digest; the
semantic key is the fallback.

The key cache lives on the KB in `:semantic-key-cache`. Its generation is the taxonomy
atom, its rebuild epoch and the store's change clock, so a write, a sense link, an
equality fact or a relabel that moves the partition moves the generation and replaces the
entries. Entries are keyed by the normalized `:with` and the sentence and context, or by
the normalized `:with` and a record handle. One generation holds at most 4096 entries.

### Resolving an equality requirement

`resolve-equality-requirement` resolves an `:equality` requirement map (`:sentence`,
`:context`, optional `:digest`) in this order:

1. **By exact record digest.** The base content digest of the requirement's sentence and
   context reads the content-digest index through `digest-handles`; a handle whose record
   digest equals `:digest` resolves alone.
2. **By functor and term keys computed without that requirement.** Otherwise the key of
   the requirement's sentence is computed with the combined partition minus the
   requirement's own fact (the `:with` map is stripped of it), and
   `find-by-semantic-key` looks it up under those same facts.

The resolver does not change `opts`; a caller adds a resolved fact to `:with` for the keys
that follow. This order avoids matching an equality fact by a key that depends on the
requirement itself. An equality fact's `rewriteOf` payload is held as written, so its key
matches a stored fact with the same sentence and resolved context; a `sameAs` or `equals`
fact's arguments resolve through the combined partition.

## CLI

`lein cli theory-root <dir>` opens the store at `dir` and prints the report as EDN.
`--dir <path>` works in place of the operand; with neither, the in-memory KB is read.
