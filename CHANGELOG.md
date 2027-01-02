# Changelog

Notable changes to `vaelii`, newest first. Versions follow
[semantic versioning](https://semver.org/spec/v2.0.0.html); pre-1.0, a **Breaking**
entry raises the minor. What each class means, and why a **Refusal** is patch-eligible,
is [CONTRIBUTING.md §3](CONTRIBUTING.md).

**Releases before 0.38.0 are summarized rather than reproduced.** Each one
keeps its title and its class census, and each one from 0.14.0 on keeps every
`*Breaks:*` token, so an upgrade across those releases is still a grep for the name you
call; 0.8.0 through 0.13.0 keep a subset. The full entry prose for a
released version is in this file's git history, at the tag of the release that shipped
it — `git show v0.16.0:CHANGELOG.md`.

## 0.39.0 — 2027-01-01 — "`separatedByType` and the aggregate uniquifier tail, ground equality and E-unification, the theory root and semantic keys, a backward-derived argument type, and the `exceptWhen` query refusals"

| Area | Change |
|---|---|
| taxonomy | literal-time index orders nested `CxTimeFn` contexts with no stored `genlCx` edge; `meet-closure` in one pass; reopen plans only stale mints; a `genlCx` move finds displaced placements in one pass |
| inference | schematic `equals` refused `:not-ground`; AC laws and `:non-confluent` reporting removed; ground compound equality, computed equality and bounded E-unification; aggregate uniquifier tail, `:quantifier-not-local`, `:naf-not-closed` and malformed-tail refusals; nested `forall` desugared; backward-derived argument type; monotonic denial of a separation; priority-tagged `set/softConstraint`; `exceptWhen` variable-functor refusal `:not-indexable`; `defn*` open conclusion dropped; head-existential witness; `?ctx` binding; claim reach, retraction re-ask, question memo, cover nogoods per type, join-plan cache, membership candidate index |
| interface | `vaelii.host.client/assert!` and `assert-rule!` removed |
| sync | `theory-digests`, `theory-root`, `digest-handles`, `:content-digest` index family; `semantic-key`, `semantic-key-digest`, `semantic-key-facts`, `find-by-semantic-key`, `resolve-equality-requirement`; `:dangling-reference` and `:missing-old-record` refusals; content-digest index on every write path; `quotedArg` mention spelling; re-asserted premise home reading |
| shipped ontology | `separatedByType`, `partitionedByType`; `interface-rules.txt` `argAndRest`-to-`args` converse; CxMereology owns-of-parts; `core.txt` `implementationNote` |
| storage | fork open logs no hazard or reasoning-image line |
| integrity | `kb-integrity` declares a term through its equality class's stated membership or arity binding |
| browser | standalone-jar starter dump; source-checkout version and git HEAD in the header; cover frame lines |
| performance | arity binding refresh reads tuples only when its inert answer moves; `cover-problem`; deep-type membership; `genl` edge retraction; membership candidate index |
| tooling | `lein cli run` exits after its answers; `lein cli slow-sentexes`; Docker image `clasp` and systemd unit; CI verdicts and greenshift 0.14.0; uberjar licence inventory; release-gate slots and shards; focused `lein perf-ab --only` from a worktree; dependency bumps |

Three entries are **Breaking** and three are **Refusal**. Each carries its own
`*Migration:*` line, and the table indexes them by what a 0.38.0 caller changes.

| If your code… | Then |
|---|---|
| reads a `genlCx` edge between two contexts whose literal times nest with `handle-of`, `sentexes-matching` or `(stored (genlCx A B))` | no sentex is stored for the pair; ask `sees?` or `(genlCx A B)` for the order; an edge an earlier release stored stays and decides its pair |
| asserts a schematic `(equals L R)` with a variable, or reads a `:non-confluent` violation | the sentence is refused `:not-ground`; use `functionCorrespondingPredicate` declarations and rules; ground equalities stay as they are; a non-confluent rule set is no longer reported |
| calls `vaelii.host.client/assert!` or `assert-rule!` | call `assert` and `assert-rule` in their place |
| writes an `exceptWhen` query literal with a variable functor, an empty conjunction or a rule frame at a query position | refused `:not-indexable` or `:not-well-formed`; assert one `exceptWhen` per predicate, write a condition in an empty query and a query in place of a rule frame |
| names an aggregate's reduction, uniquifier or census-local variable in an `exceptWhen` query, or writes a malformed uniquifier tail | refused `:quantifier-not-local`, `:naf-not-closed` or `:not-well-formed`; name the aggregate's variable in the census body or drop it from the exception query, and write each uniquifier as one variable argument after the body |
| nests a `forall` binder named elsewhere in the rule or in an `exceptWhen` query, or writes a second argument other than `(implies Body Head)` | refused `:quantifier-not-local` or `:not-well-formed`; move the binder out of the rest of the rule or exception query, and write the body as `(implies Body Head)` |

### Breaking: inference

- **Two contexts whose literal times nest are ordered with no `genlCx` edge stored.**
  `(CxTimeFn CxMonad (MonthFn 2000 1))` lies in `(CxTimeFn CxMonad (YearFn 2000))` by the
  two terms alone, so the taxonomy answers the pair from an index of literal times, and
  storage grows with the number of slices in place of the pairs of them. `sees?`, `ask?`,
  `query` and `prove` answer as before. A conclusion drawn across the pair rests on the two
  `natFormula` maps and the `contextArgSubrelation` declaration. The edge is still stored
  when a second reason orders the pair, or when a sentence states it or names it in an
  `except`. An edge an earlier release stored stays and decides its pair.
  [taxonomy.md](docs/taxonomy.md#the-index-of-literal-times),
  [context-nat.md](docs/context-nat.md#the-structural-genlcx-producer)
  *Breaks:* `handle-of`, `sentexes-matching` and `(stored (genlCx A B))` find no sentex for
  such a pair.
  *Migration:* ask `sees?` or `(genlCx A B)` for the order.

- **Schematic equations are refused as open literals, and AC laws and critical-pair
  reporting are removed.** An `(equals L R)` with a variable is refused `:not-ground` and
  no schematic equation is stored. Function reasoning over variables uses
  `functionCorrespondingPredicate` declarations and rules. Commutativity and associativity
  equations are no longer admitted as laws, and a non-confluent rule set is no longer
  reported as a `:non-confluent` violation. Ground compound equality over structural NATs
  and evaluated functions remains a ground rewrite rule. [equational.md](docs/equational.md),
  [equality.md](docs/equality.md#what-is-not-built)
  *Migration:* replace a schematic equation with `functionCorrespondingPredicate`
  declarations and rules; ground equalities stay as they are.
  *Breaks:* schematic `equals` sentences, `:non-confluent` violations

### Breaking: interface

- **`vaelii.host.client/assert!` and `assert-rule!` are removed.** `assert` and
  `assert-rule` are the client wrappers, and `vaelii.core` spells the same two names
  without the suffix. [operations.md](docs/operations.md#client--vaeliiclient)
  *Migration:* call `assert` and `assert-rule` in place of `assert!` and `assert-rule!`.
  *Breaks:* `assert!`, `assert-rule!`

### Refusal: inference

- **An `exceptWhen` query literal with a variable functor is refused `:not-indexable`.**
  Accepting it stored an exception the re-check index could not key: a fact on the
  predicate the variable ranges over never re-evaluated the exception, so the rule fired
  and its conclusion stayed believed. The same condition asked with `ask?` held. The
  inline form, the `(sentexHandle H)` form, `check` and an import refuse it. The query
  is read with its conjunctions flattened and a `(set/monotonic …)` wrapper peeled. An
  exception query that contains an empty conjunction is refused `:not-well-formed`. A
  rule frame at a query position is refused `:not-well-formed`.
  [exceptions.md](docs/exceptions.md#a-variable-functor-literal-is-refused)
  ([#381](https://github.com/vaelii/vaelii/issues/381))
  *Migration:* assert one `exceptWhen` per predicate; write a condition in an empty query
  and a query in place of a rule frame.
  *Breaks:* an `exceptWhen` query literal with a variable functor; an empty `exceptWhen`
  query conjunction; a rule frame at an `exceptWhen` query position

- **A rule or its `exceptWhen` query that names an aggregate-local variable, or carries a
  malformed aggregate tail, is refused.** An exception query naming a rule aggregate's
  reduction or uniquifier variable is refused `:quantifier-not-local`. One naming a rule
  aggregate's census-local body variable is refused `:naf-not-closed`. Accepting either query let it
  run with the variable free and block a firing on an unrelated binding. A malformed
  uniquifier tail in a rule or its `exceptWhen` query is refused `:not-well-formed`: the
  wildcard `_`, the output variable `?n`, a constant, a list, a compound term, a dotted
  rest, or fewer than three arguments. Accepting such a form stored a dead deferred literal no prover
  claimed. A bare goal with such a tail answers empty.
  [aggregate.md](docs/aggregate.md#grouping-the-binding-discipline-is-group-by)
  *Migration:* name the aggregate's variable in the census body or drop it from the
  exception query, and write each uniquifier as one variable argument after the body.
  *Breaks:* an `exceptWhen` query naming an aggregate's reduction, uniquifier or
  census-local variable; a malformed aggregate uniquifier tail

- **A `forall` at any formula position desugars to its nested NAF, and its binder is
  local.** A `forall` nested in an aggregate census body, an `unknown` query or a nested
  rule stores as the `unknown`/`thereExists` form like a top-level antecedent, so the
  sugar and its nested spelling are one rule. Naming its binder elsewhere in the rule or
  in an `exceptWhen` query is refused `:quantifier-not-local`; a `forall` whose second
  argument is not an `(implies Body Head)` is refused `:not-well-formed`. Accepting a
  nested `forall` binder left it free in the rule and in an exception query.
  [naf.md](docs/naf.md#forall-is-sugar-for-a-nested-unknown)
  *Migration:* move a nested `forall` binder out of the rest of the rule or exception
  query, and write its body as `(implies Body Head)`.
  *Breaks:* a rule or `exceptWhen` query naming a `forall` binder outside its quantifier;
  a malformed nested `forall`

### Additive: inference

- **The five aggregates take zero or more uniquifier variables after the body.**
  `(agg/sum ?n ?v Body ?k1 ?k2)` reduces `?v` over the distinct tuples
  `(?v ?k1 ?k2)` instead of the distinct values of `?v`, so three cats with `earCount 2`
  sum to 6 with `?c` as the uniquifier and to 2 without it. The body stays the third
  argument, the three-argument form is the zero-key case, and each trailing argument is
  one uniquifier variable. `agg/count` counts distinct tuples. In the shipped ontology
  each operator moves from `ternary_predicate` to `unbounded_arity_predicate` with
  `arityMin 3` and `argAndRest 4 thing`.
  [aggregate.md](docs/aggregate.md#distinctness-is-by-the-equality-closure)
  *Migration:* none.

- **The equality closure answers structural NATs and evaluated function terms.** A ground
  `(equals A B)` or `(sameAs A B)` over structural terms is admitted as a ground rewrite
  rule. A ground equality goal is answered by the compute provers: measures by
  `sameQuantity`, ground arithmetic expressions by `evaluate`, structure terms by their
  canonical items in the asking context, and any other compound by its functor and
  arguments. `different` reads the same equality.
  [equality.md](docs/equality.md#answering-an-equation),
  [equational.md](docs/equational.md#ground-compound-equality-over-structural-nats-and-evaluated-functions)
  *Migration:* none.

- **A bounded E-unification prover answers equality goals with a compound side and a
  variable.** It normalizes, unifies and searches paramodulation over the visible ground
  rewrite rules in either direction, bounded at depth 4, 256 equation states and 16
  answers. It has cost tier `:search` and completeness 50, so a `{:max-cost :compute}`
  ceiling drops it. [equality.md](docs/equality.md#e-unification-and-paramodulation),
  [inference.md](docs/inference.md#the-pluggable-prover-engine-vaeliiimplprovers-ask)
  *Migration:* none.

### Additive: shipped ontology

- **`separatedByType` separates a classifier's members under a whole without claiming
  coverage.** `(separatedByType ?whole ?classifier)` places each member under the whole
  and separates every two members at any time; an instance of the whole in no member
  violates nothing. `partitionedByType` is a `genl` of it, so the two defining rules are
  stated once. `disjoint_metatype`'s definition, `typeGenl`'s meaning and
  `separatedByType`'s converse are inert rules, and six separations stated as `typeGenl`
  beside `disjoint_metatype` now state `separatedByType`.
  [taxonomy.md](docs/taxonomy.md#disjointness) *Migration:* none.

- **`interface-rules.txt` states the `argAndRest`-to-`args` converse as an inert rule.**
  [argtypes.md](docs/argtypes.md) *Migration:* none.

### Additive: sync

- **The theory root, its canonical writer and its digest index.** `theory-digests`
  streams every premise and inert sentex as `{:digest :kind :handle}` in content order;
  `theory-root` answers the SHA-256 Merkle root over those record digests, the counts by
  kind and the engine identity beside it, cached by the store's change clock. A
  `:content-digest` index family maps each theory record's base content digest to its
  handles through `digest-handles`; the record digest is computed on lookup from the
  record. A dangling reference refuses `:dangling-reference`. `vaelii.impl.io.canonical`
  is the canonical EDN writer for numbers, strings, keywords, symbols, chars, lists,
  vectors, maps and sets and refuses other values `:not-canonicalizable`. `lein cli
  theory-root <dir>` prints the report as EDN. The index layout moves 29 to 31: the new
  `:content-digest` family and the depth-0 `(sentexHandle n)` term keys. An index written
  earlier is rebuilt from its records at open. [sync.md](docs/sync.md)
  *Migration:* none.

- **Semantic keys name a sentence across KBs by sense identity and structure.**
  `semantic-key` answers a canonical value resolving each term to its sense identity and
  its representative under the KB's equality partition plus the caller's `:with` equality
  and symmetric facts. A lexeme's `sense` links that resolve to one sense make it that
  sense; several links resolving to distinct senses, or a dangling `(sentexHandle n)`, are
  carried as components, never picked. Terms resolve only where the canonical constructor
  does not hold the position as written. A mention position (`quotedArg`,
  `quotedArgAndRest`), a `natFormula` or `rewriteOf` payload and a reifiable function
  application stay as written; a reifiable application resolves to its stored constant.
  `semantic-key-digest` hashes the canonical encoding and `semantic-key-facts` reports the
  equality and symmetric facts the key used. `find-by-semantic-key` looks a key up through
  the functor, argument and rule indexes with a cache keyed by the change clock and
  equality generation. `resolve-equality-requirement` resolves an equality requirement by
  exact record digest first, then by functor and term keys computed without the
  requirement. [sync.md](docs/sync.md)
  *Migration:* none.

### Fix: inference

- **A rule firing on an open `defn*` definition drops a conclusion that keeps the member
  variable instead of overflowing the stack.** A stored `(defnNecessary Coll C)`,
  `(defnSufficient Coll C)` or `(defnIff Coll C)` fact carries `?x` in its condition, and
  a rule matching that fact can conclude a literal that still names `?x`. The forward
  chainer treats only a variable of the rule's own consequent that its antecedents leave
  unbound as a head existential, so a variable carried in from a matched non-ground fact
  is not skolemized into a `SkolemFn` whose frontier values name it. A derived fact
  conclusion with a free variable is dropped and reported as a `:not-ground` violation.
  [defns.md](docs/defns.md), [skolem.md](docs/skolem.md) *Migration:* none.

- **A backward-derived fact carries the argument type its declaration names.** A goal
  `(type_a X)` is provable through `(arg P n type_a)` when a backward rule visible in the
  asking context concludes a `P` tuple with `X` at position `n` and the rule's antecedent
  is provable. `prove` and `ask` answer it, and the rule's conclusion is checked for
  argument convictions and well-formedness. A query stores nothing. `contradictions`
  reports the clash between `(type_a X)` and a stored membership of a separated type as
  an inherited clash (`:kind :inherited`). The report names the rule as `:claim` and the
  stored supports the proof read as `:via`. The index layout moves 31 to 32: the
  `[:rule-extent [:backward]]` count files a rule whose `:engines` hold `:backward`. An
  index written earlier is rebuilt from its records at open.
  [argtypes.md](docs/argtypes.md#a-backward-derived-fact),
  [inherit.md](docs/inherit.md#a-contrary-claim-against-a-known-true-one-is-a-contradiction-and-is-reported)
  ([#372](https://github.com/vaelii/vaelii/issues/372))
  *Migration:* none.

- **A monotonic denial of a separation conflicts with a separation derived through
  `:monotonic` `genl` edges.** `(not (disjoint A B))` beside `(disjoint C B)` and
  `(genl A C)` at `:monotonic` now places a `(contradicts …)` over the denial and the
  supports, as it does beside a stated `(disjoint A B)`. The conflict arrives in either
  order and names the support handles. Retracting one support keeps the conflict while
  another route stands, and a `:default` `genl` edge or `disjoint` declaration forms no
  derived clash. [nmtms.md](docs/nmtms.md#the-nogood-families)
  ([#371](https://github.com/vaelii/vaelii/issues/371))
  *Migration:* none.

- **A priority-tagged `set/softConstraint` keeps its priority through wrappers and
  polycanonicalization, and checks its consequent's naming.** A priority surface under
  `exceptWhen` or a repeated constraint wrapper normalizes as the top-level form does;
  malformed priorities are refused `:not-well-formed` on assert and check. A disjunctive
  or conjunctive consequent expands into one rule per alternative or conjunct with the
  `softPriority` marker on each. A naming-invalid consequent is refused `:naming`, as the
  non-priority soft constraint refuses it. [solving.md](docs/solving.md),
  [canonicalization.md](docs/canonicalization.md), [naming.md](docs/naming.md)
  *Migration:* none.

- **A guard whose blocker rests on a reflexive pair places its guard defeat below the
  placement.** An `exceptWhen` or `unknown` query that holds below a firing's placement
  through `(reflexive P)` and the stored facts it names places the firing's guard defeat
  there. Stating `(P a a)` outright places the same defeat.
  [naf.md](docs/naf.md#evaluated-in-the-placement-context-not-the-join)
  ([#380](https://github.com/vaelii/vaelii/issues/380))
  *Migration:* none.

- **A head-existential rule's witness position carries no backward-derived argument
  type.** A rule whose consequent marks a head existential, `(implies (P ?x) (exists ?y
  (Q ?x ?y)))`, concludes `(Q X K)` for the witness `K` a forward firing mints, not `(Q X
  x)` for an arbitrary individual `x`. The backward argument-type reader bound the
  witness position's variable to an individual `X`, so `prove` answered the position's
  declared type for `X` and `contradictions` reported an inherited clash with a stored
  membership of a separated type. The reader now skips a position holding a consequent
  variable the antecedent does not bind; the witness's stored fact carries its type.
  [argtypes.md](docs/argtypes.md#a-backward-derived-fact) *Migration:* none.

- **A ground negative unary match under a variable context binds `?ctx`.** The
  `matches-visible` fast path for `(not (P X))` answers the context of each matching
  sentex under `?ctx` rather than leaving the variable unbound.
  [contexts.md](docs/contexts.md#context-aware-inference) *Migration:* none.

- **A ground node-engine query stops at its first solution, and the backward
  argument-type proof plans its antecedent.** A ground query has one binding map, `{}`,
  so the node engine builds no children once a node completes the query and clears the
  frontier. The backward argument-type derivation proof binds `plan/*enabled*` true
  around its antecedent proof, so an open type goal is not expanded before the literal
  that binds its term under `VAELII_PLAN=0`. [inference.md](docs/inference.md)
  *Migration:* none.

### Fix: shipped ontology

- **CxMereology's owns-of-parts rule is a default, excepted when a whole between the
  owned whole and the part is not owned by the party.** A part denied at default
  strength is an exception rather than a tie, and `society.txt` states that `owns` is
  not functional in its first argument.
  [contexts.md](docs/contexts.md#context-placement-of-justifications)
  *Migration:* none.

- **`core.txt` states the `reify` workaround as an `implementationNote` rather than a
  derived `comment`.** Every reified term no longer derives the temporary-implementation
  comment into CxUniverse.
  [glossary.md](docs/glossary.md) *Migration:* none.

### Fix: sync

- **The content-digest index follows every theory write path.** A records-only import
  rebuilds it. A respell propagates through the records transitively naming the handle. A
  target's removal updates the records naming it. A fork merge keeps its base's family in
  step. A fork following a grown base syncs only the changed handles and their transitive
  namers. A fork remap syncs the changed handles and retires a departed named handle's old
  digest. A remap over bookkeeping without the old record refuses `:missing-old-record`.
  [sync.md](docs/sync.md)
  *Migration:* none.

- **A `quotedArg` declaration stated again restores the written mention spelling.** When
  the declaration is retracted, the rows it re-spelled take the canonical order; stating
  the declaration again re-spells the rows to the written order.
  [canonicalization.md](docs/canonicalization.md)
  *Migration:* none.

- **A re-asserted premise is reified under its home reading.** `reassert-premise` binds
  `nat-read/*sorted-by*` to the home reading, so a reifiable application whose readers
  disagree on a permuting mark lands at its home spelling instead of the sorted constant.
  [nat.md](docs/nat.md#a-reifiable-mark-moving)
  *Migration:* none.

### Fix: storage

- **Opening a fork logs no unrecovered-store hazard line or reasoning-image install
  line.** `vaelii.core/fork` binds `kb/*fork-opening?*` while the fork opens and recovers,
  so the fork's own half, which has no belief yet, logs neither line.
  [overlay.md](docs/overlay.md) *Migration:* none.

### Fix: performance

- **A recover asks a membership only the backward-arg reach names for the backward-derived
  claims alone, and a reflexive antecedent binds no term its argument declarations do not
  admit.** The preservation questions and the claim proofs stay for the memberships the
  preserved predicates' claims reach. The starter's recover time is about 1.2x the 0.38.0
  time.
  [argtypes.md](docs/argtypes.md#a-backward-derived-fact)

- **A membership asserted below a deep type costs no more as the type's ancestor set
  grows, and retracting a `genl` edge beside standing claims costs no more as the claims
  grow.** The backward-argument claim reach intersects the type's `genl` closure with the
  stored rule antecedent keys by walking the smaller side, and reads the closure set the
  taxonomy cache holds rather than a copy. A retraction of a handle with no record and no
  `:left` sentence re-asks the standing inherited-clash entries and the region, not every
  stored sentex.
  [argtypes.md](docs/argtypes.md#a-backward-derived-fact),
  [nmtms.md](docs/nmtms.md#the-inherited-clash-memo)
  *Migration:* none.

- **An arity binding's refresh reads a stored shape's tuples only when its inert answer
  moves.** `decide/arity.clj` records each functor's inert lengths and queues an inert
  tuple on an unrecorded shape, so a binding arriving over conforming tuples reads none
  of them. A whole refresh rebuilds the set from the forced tuples.
  [nmtms.md](docs/nmtms.md#the-nogood-families) *Migration:* none.

- **A question memo reuses the x-closure and the backward conclusions it already holds,
  and the starter load computes the backward-arg claim reach once per moved claim rather
  than for every rule.** Prover applicability checks skip negative goals in the two
  positive unary provers and formula heads in the result-type prover. Declaration reads
  and spec and `genl` checks are memoized in the question memo, and `:backward-types` is
  maintained by counts as `arg` and `argAndRest` facts are stored or removed.
  [inference.md](docs/inference.md), [argtypes.md](docs/argtypes.md)

- **A term's cover nogoods no longer grow with the pairs of its memberships of one type.**
  A cover refuted through separations took a denier for each part on its own, so two
  memberships of one type joined one nogood beside the smaller nogoods holding either. Each
  choice now takes one denier per type and polarity. Belief is unchanged. `conflicts` and
  `contradictions` no longer list the larger member set. Two types a
  `siblingDisjointException` exempts keep every choice.
  [nmtms.md](docs/nmtms.md#the-nogood-families)
  *Migration:* none.

- **A chaining run caches its join plans, and subsumption and inherited-clash candidates
  are narrowed.** Join-order answers are held in a run-scoped cache keyed with the
  taxonomy state that decides withheld literals. A `genl` edge seeds only the facts below
  it that a forward or lazy rule reads above its upper end. Backward argument-separation
  reach is narrowed to the upper end or declaration parts, and moved claims are read
  instead of separated-type extents. [inference.md](docs/inference.md)

- **`cover-problem` skips covers the sentence cannot refute and memoizes its reads.** A
  positive membership tests only parts separated from its type, and a negation only
  parts that reach its type.
  [nmtms.md](docs/nmtms.md#the-nogood-families)

- **The contexts where a set of contexts meet are found in one pass over the `genlCx`
  edges.** `taxonomy/meet-closure` labels each context with the most specific member or meet
  it sees, in place of comparing every pair of the set to a fixpoint, so a chain of n
  contexts costs no n² comparisons. A set with few pairs for the size of the KB is still
  compared pair by pair, as is every set while the relation holds a cycle or an `except`
  reaches a `genlCx` edge. The answer is unchanged.
  [contexts.md](docs/contexts.md#how-the-closure-is-computed)
  ([#399](https://github.com/vaelii/vaelii/pull/399))
  *Migration:* none.

- **A KB with many stored `genlCx` edges reopens without planning each edge again.** On a
  restart every stored `genlCx` edge counts as newly believed, and the subsumed-mint sweep
  planned each one to look for placements it had left stale. The sweep now reads the
  support of each stored mint first, and plans the edges only when one of them is stale.
  The placements blocked and withdrawn are unchanged.
  ([#403](https://github.com/vaelii/vaelii/pull/403))
  *Migration:* none.

- **A `genlCx` move finds its displaced placements without comparing every pair.** For each
  reader, the sweep asks whether one of the contexts it meets sees all the others. It now
  finds that context in one pass and checks it once, and it skips the ancestors of a context
  already covered. The placements found are unchanged.
  [contexts.md](docs/contexts.md#one-context-move)
  ([#404](https://github.com/vaelii/vaelii/pull/404))
  *Migration:* none.

- **A membership asserted about a term holding many memberships costs the same whatever
  number it holds.** The membership candidate index keeps each term's memberships by type
  under `::types` and its denials by type under `::denials`. A membership assert reads the
  term's types and whether it holds a denial from those two, without scanning the term's
  `::mem` entries. `membership-beside-held-types` and
  `separated-membership-beside-held-types` fail without them in a full run.
  [caches.md](docs/caches.md#the-derived-state-register)

### Fix: browser

- **A start from the standalone jar writes the starter dump.** A jar start writes the
  dump, and a later start restores the starter from it rather than reloading it in full.
  [web.md](docs/web.md#the-starter-dump) *Migration:* none.

- **The browser header names a source checkout's version and git HEAD.** When
  `vaelii.browser.web` loads from a source file, the header reads the checkout's
  `project.clj` version and git HEAD instead of a `pom.properties` left by an earlier
  build; a jar reads the descriptor.
  [web.md](docs/web.md#chrome--typography) *Migration:* none.

- **A cover frame encloses every line its parts wrap onto.** A group whose parts wrap onto
  more than one line takes lines of its own, so its frame encloses no other part, and the
  frame spans every line the group's parts sit on. The label sits before the first part on
  the first line.
  [web.md](docs/web.md#a-terms-shape-drawn)
  *Migration:* none.

### Fix: core

- **`kb-integrity` declares a term whose equality class states a membership or an arity
  binding.** A `sameAs`, `equals` or `rewriteOf` merge restates a stated membership under
  the class representative, so `:undeclared-term` no longer reports the alias of a
  declared term. The membership is read where the audit context sees it, and an arity
  binding at its own context. A class that states no membership still reports each name,
  and a merge the audit context does not see declares only the spelling that carries the
  membership.
  [integrity.md](docs/integrity.md#what-an-undeclared-term-finding-means)
  *Migration:* none.

- **`lein cli run` exits when it has printed its answers.** A solve reads its solver's
  output on agent threads, and those kept the process alive for 60 s after the last line.
  *Migration:* none.

### Internal: performance

- **A settle shares ancestor walks across `genlCx` moves.** When several edges move at
  once, the sweeps can read the same reader's ancestors from one walk while the forward
  map holds still. Each move still walks without its own excluded edges.
  [contexts.md](docs/contexts.md#one-context-move)

- **A batch of `genlCx` moves shares the walks that leave its edges out.** Each drain,
  argument check and mint sweep walks a reader's ancestors without the batch's edges once,
  in place of once per move. Any `genlCx` sentence stored in both polarities keeps those
  walks local to each move. The gain of each move is unchanged.
  [contexts.md](docs/contexts.md#one-context-move)

- **A new context walks its ancestors at most twice per scope, however many `genlCx`
  edges it arrives with, while one batch holds the walks.** Each moved edge asked what its lower
  context sees without that edge by a walk of its own. From the second edge on, one walk
  labels each ancestor with the parents that lead to it, and every later edge out of the
  context derives its answer from the labels. What each move shows or hides is unchanged.
  [contexts.md](docs/contexts.md#one-context-move)

### Internal: tooling

- **The Docker image installs `clasp`, a CI job builds the image, and `operations.md`
  gives a systemd unit.** The image's runtime stage installs the Ubuntu `clasp` package,
  so the daemon finds the executable on `PATH` and AUTO mode routes every solve to it;
  the image carries no `libclingo` ([asp.md](docs/asp.md#getting-a-solver)). The `docker`
  job in `.github/workflows/test.yml` builds the image, asserts `clasp --version` in it,
  and polls `/health` on a started daemon
  ([operations.md](docs/operations.md#container--the-daemon-as-an-image)). The new
  systemd section gives the unit's entry point, flags and `StateDirectory`
  ([operations.md](docs/operations.md#a-systemd-unit--the-daemon-on-a-host)).

- **`lein cli slow-sentexes <dir>` reports the slowest retract and assert round-trips.**
  It measures one retract and one assert of each retractable premise sentex on an
  in-memory fork and ranks the slowest rows. It compares kb-wide belief answers and
  defeat-class sets with the base after each add-back, and reports how many add-backs
  changed the stored sentex count. `--top`, `--limit` and `--no-belief` bound the report,
  and a columnar index refuses the fork. [operations.md](docs/operations.md#cli--vaeliicli)

- **CI infers per-test verdicts from a job log that predates the verdict files and runs a
  draft pull request's rich set first.** `scripts/ci-log-verdicts.py` writes the
  `verdicts-<leg>-<shard>.tsv` files from a run log, and the draft-memory and draft-disk
  jobs restore greenshift history and run the leg's rich set on a draft pull request.
  Greenshift 0.14.0 stores the published history in packed chunks, and the draft job
  selects from the runs read back from job logs too. A `/rerunall` comment reruns every
  job of a pull request's failed or cancelled runs at its head commit.
  [CONTRIBUTING.md](CONTRIBUTING.md)

- **The uberjar carries the dependency licence inventory.** The `:uberjar` profile puts
  `licenses/` on the resource path, so the standalone jar carries `DEPENDENCIES.md` and
  `THIRD-PARTY.md` beside the upstream notices.
  [operations.md](docs/operations.md#container--the-daemon-as-an-image)

- **A release gate takes both gate slots and up to six shards when it can.** A
  `lein release-gate` run tries for the second gate slot without waiting
  (`gate_slot_more`), and while it holds both its test stage's shard floor and cap are
  `GATE_SECOND_SLOT_SHARDS` (6) in place of `SLOTS_MIN_PARALLEL` (3). A run that finds
  the second slot held keeps its one slot and its default shard count.
  [operations.md](docs/operations.md#configuration--every-switch-and-where-it-is-read)

- **A focused `lein perf-ab --only` runs from a linked worktree.** A `lein perf-ab` run
  whose probes are named by `--only`, or by `--owed` when it selects a subset, passes
  the worktree check as `lein perf --only` does. A run over every probe still exits 3
  in a linked worktree. `perf-ab` holds `perf-lock` in every case.
  [operations.md](docs/operations.md#configuration--every-switch-and-where-it-is-read)

- **The dependency set moves to Clojure 1.12.8, nippy 3.10.1, RoaringBitmap 2.0.0 and
  xz 1.13.** `vaelii.impl.io.thaw` verifies nippy 3.10.1's
  `taoensso.nippy.impl/thaw-serializable-allowed?` binding.

## 0.38.0 — 2026-12-23 — "`agent` and `party` in the upper ontology, hosted objects and media causal, `unbounded_arity` and the retirement of `arityMax`, one rule for asymmetric converses and membership nogoods, a fork following its base and `preview`'s `:read` function"

**83 entries** — 11 Breaking, 4 Refusal, 29 Additive, 27 Fix, 12 Internal. `agent` and `party` are upper-ontology kinds, with persons, organizations and animals below them, and `agent` is separated from `substance` and from five artifact kinds by default. Hosted objects and media are causal, with their content `information`. `unbounded_arity` replaces `variable_arity`, `arityMax` is retired, and `try-assert` refuses a `disjoint` over two types a `genl` path relates. One rule answers the asymmetric converse, one cover-denier rule answers the membership checks and the exemption, and a membership clash report names the declarations its placement's routes read. A fork follows its base's writes and merges back with `merge!`, `preview` takes a `:read` function, and CxTra states programs, runs, filesystems, mount namespaces and execution environments.

*Breaks:* `try-assert`, `contradictions`, `conflicts`, `:asymmetric`, `same-class?`, `:arg-type`, `:cover`, `:grounds`, `pull_request`, `open_pr`, `merged_pr`, `closed_pr`, `draft_pr`, `ready_pr`, `forge_repository`, `discord_message`, `communication_channel`, `discord_channel`, `hosted_object`, `hostedBy`, `hollow`, `media_resource`, `image`, `video`, `resourceUrl`, `software_tool`, `agentHasTool`, `toolEnablesAbility`, `computational_system`, `holdsReadyLatch`, `:missing-arg`, `:disjoint-related`, a forward rule concluding `equals`, `sameAs` or `rewriteOf` from a rule that negates a `reflexive` predicate, `variable_arity`, `variable_arity_predicate`, `variable_arity_function`, `arityMax`, `arityMin`

## 0.37.0 — 2026-12-13 — "every situation can be a cause, time points and temporal defeats, `diachronicallyDisjoint`, argument-type checks on context applications, the Provers page"

**43 entries** — 8 Breaking, 0 Refusal, 9 Additive, 20 Fix, 6 Internal. Every situation can be a cause, and `causal_event` and `acausal_event` are retired. A believed `time_point` membership makes a symbol a moment, a `:default` temporal or sign fact defeated by the strictly stronger facts alone leaves belief, a mixed-dimension `temporalDistance` pair is a placed region, and `(diachronicallyDisjoint A B)` separates two types over memberships whose contexts' times meet. A context application's arguments are checked against the function's declarations before it reifies, `Cx` and `Fn` are reserved markers, and a durable fork's mount reads the base's stored summary. The Provers page replaces the Network page, `:unmentioned` names a predicate the asking context has never seen, and the browser draws a zooming graph box.

*Breaks:* `causal_event`, `acausal_event`, `situation`, `event`, `tool_receipt`, `time_point`, `StartFn`, `EndFn`, `ask`, `ask?`, `believed?`, `contradictions`, `:default`, `recover`, `:metric-temporal-mixed-dimensions`, `:metric-temporal-inconsistency`, `:dimensions`, `try-assert`, `:diachronic`, `:violation`, `assert`, `assert-inert`, `check`, `query`, `prove`, `provable?`, `sentexes-matching`, `Cx`, `Fn`, `:naming :warn`, `(:records kb)`, `vaelii.impl.summary/SummaryRecords`, `RecordStore`, `ImageFingerprinting`, an index written under layout 26 or earlier

## 0.36.0 — 2026-12-01 — "Context time stated with `cxTimeOf` and an unstated time read as unknown, a time-varying fact refused at `Forever`, `(stored S)`, `(monotonic S)` and `(storedTupleLength P n)` query operators, sibling excepts read together, an `unbounded_arity` membership binding a relation's length, the handbook moving to its own repository"

**44 entries** — 4 Breaking, 1 Refusal, 12 Additive, 25 Fix, 2 Internal. Context time is stated with `cxTimeOf`, and a context that states no time covers an unknown time. A time-varying fact cannot hold at `Forever`, and a fact whose context time extends beyond the value's existence is defeated. Three query operators read the store directly — `(stored S)`, `(monotonic S)` and `(storedTupleLength P n)` — beside `(proxy_term T)` and `(calculus_predicate P)`. A context below two sibling contexts reads both siblings' excepts together, and an `unbounded_arity` membership binds a relation's length. An `except` whose argument is not a `(sentexHandle H)` is refused, and `CxRealWorld` states its time `Forever`.

*Breaks:* `monad_context`, `time_slice_context`, `cxTimeOf`, `logical`, `atemporal`, a positive fact of a `time_varying_relation` stated in a `Forever` context, `CxRealWorld`, `folk_species`, `folk_biological_class`, `origin_type`, `spatiality_type`, `temporality_type`, `type_type_by_order`, `arity_type`, `arity_independent`, `(except <integer>)`, `:quoted-arg-type` on an `except`

## 0.35.0 — 2026-11-23 — "Belief at a context read through the excepts it sees, taxonomy reads at each edge's own context, inherited firings kept beside a contrary, functional collisions by determinateness, genetic and unqualified kinship, `answer-sets` and run files"

**87 entries** — 22 Breaking, 1 Refusal, 20 Additive, 35 Fix, 9 Internal. Belief at a context reads the `except`s it sees and its `genlCx` ancestor set, and a taxonomy read naming no context reads each edge and declaration at its own context. An inherited firing beside a contrary is stored with a guard `defeat` and confers `:default`, and a functional collision reads three levels of determinateness. Kinship shares one generic hierarchy with genetic and chosen readings, and `injection`, `surjection` and `bijection` are `injective_predicate`, `surjective_predicate` and `bijective_predicate`. `answer-sets` solves a context's program as clingo reads it, `lein cli run <file.vae>` runs a run file, and the browser draws a proof, a network, a sign reading and a vantage.

*Breaks:* `in?`, `believed?`, `belief-status`, `commit-id`, `state-root`, `genl?`, `genls`
`specs`, `isa?`, `disjoint?`, `has-prop?`, `inverse-of`, `transitiveInArg`
`transitiveInArgInverse`, `ask?`, `preview`, `why`, `try-assert`, `equals`
`contradictions`, `representative`, `ask`, `:irreflexive`, `:arg-type`, `:arg-genl`
`:arg-variable`, `:arg-constraint-kind`, `:arg-position`, `:qualitative-inconsistency`
`:metric-temporal-inconsistency`, `:sign-inconsistency`, `:unsatisfiable-network`
`label-context`, `:withdrawn?`, `:visible?`, `:in?`, `lein cli in`, `BloodKinFn`
`blood_kinship_predicate`, `generic_kinship_predicate`, `bloodRelativeOf`
`bloodKinPredicateOf`, `chosenKinPredicateOf`, `parentOf`, `motherOf`, `fatherOf`
`MotherFn`, `FatherFn`, `birthDate`, `birthYearOf`, `olderThan`, `read_only_software_tool`
`agentHasTool`, `toolEnablesAbility`, `image_viewing`, `chosenSiblingOf`, `injection`
`surjection`, `bijection`, `:base-stores`, `:not-under-thing`, `describe`
`:definitional-block`, `set-cache-limit :preservation-crossing`, `genl`, `genlInverse`
`inverse`

## 0.34.0 — 2026-11-18 — "Kinship qualified by blood and choice, forward `(k ?x)` antecedents over declared result types, context NATs ordered both ways, term rename, merge, copy and remove, bounded removals"

**76 entries** — 20 Breaking, 2 Refusal, 18 Additive, 33 Fix, 3 Internal. Kinship shares
one generic hierarchy with blood and chosen readings, a time that is part of a time is a
subtime of it, and `hasCapability`, `capabilityType` and `toolEnablesCapability` are
`able`, `abilityType` and `toolEnablesAbility`. A forward rule's `(k ?x)` antecedent holds
for each application a `result` or `resultArg` declaration types at or below `k`, and an
`orthogonal` clash is read by strength. Two context NATs a declared order places each
below the other through `:monotonic` evidence are one class, and a minted constant's role
and result types rest on its length bindings and its map. `rename-terms!`, `merge-terms!`,
`copy-terms` and `remove-terms!` change a term in every premise as one `edit!`, and
`edit!`, `retract!` and a served removal bound the re-chain a removal releases.

*Breaks:* `relativeOf`, `parentOf`, `childOf`, `motherOf`, `fatherOf`, `siblingOf`,
`grandparentOf`, `ancestorOf`, `birthDate`, `birthYearOf`, `olderThan`, `MotherFn`,
`FatherFn`, `originatorOf`, `assert`, `partOf`, `subtimeOf`, `ask`, `query`,
`kb-integrity`, `hasCapability`, `capabilityType`, `toolEnablesCapability`, `(k ?x)`,
`cxTimeOf`, `:monotonic`, `rewriteOf`, `prove`, `orthogonal`, `:default`, `conflicts`,
`contradictions`, `subsumption-status`, `violations`, `siblingDisjointException`,
`handle-of`, `why-not`, `justification-verdicts`, `why`, `edit!`, `:max-ms`, `:stop?`,
`:edit`, `:retract`, `genlCx`, `contextsOrderedBothWays`, `sentexes-matching`, `explain`,
`term-role`, `nat/`, `genl`, `genlInverse`, `premise?`, `supporting-justifications`,
`retract!`, `result`, `genlResult`, `sentex`, `natFormula`, `instantBefore`,
`instantNotAfter`, `instantAfter`, `instantNotBefore`, `vocabulary-audit`, `cx/`

## 0.33.0 — 2026-11-10 — "A separation undercutting a `:default` edge's reading, shipped type edges at `:monotonic`, relations classified by rigidity, a three-argument `functionCorrespondingPredicate`, daemon reads held to their ceilings, a time slice seeing the context it slices"

**118 entries** — 19 Breaking, 9 Refusal, 43 Additive, 42 Fix, 5 Internal. A separation,
or denials of every part of a cover, undercuts a `:default` `genl` edge's reading of a
membership, and the shipped type `genl` edges are `:monotonic`, except three. `core.txt`
partitions `relation` into rigidity kinds, `functionCorrespondingPredicate` takes three
arguments, and a write naming an application stores the application's constant. The
daemon holds its clocked reads to `VAELII_MAX_QUERY_MS` and its proofs to
`VAELII_MAX_QUERY_DEPTH`. A time slice sees the context it slices, a fact of an eternal
predicate stated in a slice holds in the context the slice slices, and slices are ordered
through their times' points.

*Breaks:* `ask`, `query`, `argue`, `conflicts`, `contradictions`, `:default`, `:assert`,
`:forbidden-context`, `why`, `:monotonic`, `prove`, `natFormula`, `holdsAt`,
`timeIntersectionOf`, `(arity TimeIntersectionFn 2)`, `assert`, `genlMonad`,
`monad_context`, `cxMonadOf`, `cxTimeOf`, `argN`, `premise?`, `prStatus`,
`pull_request_status`, `PullRequestDraft`, `PullRequestReady`, `PullRequestMerged`,
`PullRequestClosed`, `largerThan`, `functionCorrespondingPredicate`,
`(variable_arity_predicate functionCorrespondingPredicate)`,
`(arityMax functionCorrespondingPredicate 3)`, `find-sentexes`, `find-sentexes-all`,
`not`, `and`, `implies`, `terms`, `term-count`, `:naming :warn`, `:off`,
`vaelii.serve/app`, `vaelii.web/handler`, `:token`, `defeat`, `:lookup`, `:query`,
`:query?`, `:argue`, `:prove`, `:provable?`, `:prove-within`, `:max-depth`, `:escalate`,
`:max-ms`, `assert-inert`, `load-text!`, `(set/inert …)`, `genl`, `except`, `do/`,
`TimeIntersectionFn`, `(sentexHandle N)`, `check`, `.`, `:dot-marker`, `open-kb`,
`reasoners.edn`

## 0.32.0 — 2026-11-03 — "Every context sees CxUniverse, a denial undercutting a `:default` edge's reading, a `genl` cycle refused where its context sees it, `CxTimeFn` slices at ranges and moments, time zones and calendar distances, `replace-facts!`, explanations in content form"

**76 entries** — 14 Breaking, 1 Refusal, 28 Additive, 31 Fix, 2 Internal. Every
context sees CxUniverse, and `(genlCx CxUniverse X)` is refused. A denial of a supertype
membership undercuts a `:default` `genl` edge's reading of it, a `genl` cycle is refused
only where the asserting context sees it, and `why`, `why-not` and `argue` answer in
content form. `CxTimeFn` slices are ordered at `DatetimeRangeFn` ranges, `InstantFn`
moments and named intervals with stated bounds, and the calendar prover reads UTC offsets,
named zones and `temporalDistance` over a calendar moment. A commuted reifiable application
has one constant, `replace-facts!` is new, `edit-records!` adds premises, and an `except`
naming a mint rule is refused `:mint-rule`. CxSocialExtension is merged into CxTra, and the
Allen and RCC-8 algebra facts are inert.

*Breaks:* `sees?`, `context-up`, `ask`, `query`, `assert`, `(genlCx CxUniverse X)`,
`argue`, `:default`, `CxTimeFn`, `DatetimeRangeFn`, `handle-of`, `meetFunctionOf`, `ask?`,
`includesInstant`, `startOf`, `endOf`, `temporalDistance`, `subintervalOf`,
`partOfRegion`, `reflexive`, `try-assert`, `genl`, `covering`, `genl?`, `genls`, `specs`,
`specified-violations`, `all-specified-violations`, `kb-integrity`, `sentexes-matching`,
`symmetric`, `reifiable_function`, `exceptWhen`, `quotedArg`, `quotedArgAndRest`,
`CxSocialExtension`, `(except (sentexHandle H))`, `:type`, `:not-indexable`,
`edit-records!`

## 0.31.0 — 2026-10-30 — "Separations that lose to a stronger denial, lazy-forward rules and a computed `nonempty`, forks that pull a newer base and merge peers' deltas, content digests across seats, `CxTimeFn` slices ordered across monads"

**69 entries** — 15 Breaking, 3 Refusal, 16 Additive, 33 Fix, 2 Internal. A separation
keeps the strength it was written at and loses to a stronger denial, and `argue` answers
`:false` for the loser of a placed nogood. `set/lazyForwardRule` stores a rule whose
conclusions a forward rule's join reads, and `(nonempty C)` is answered from a believed
member. A fork pulls a newer dump as its base with `import!`'s `:rebase?`, publishes its
own writes as a delta a peer merges, and names a sentex and a dispute by a content digest
equal across seats. `CxTimeFn` slices are ordered when they differ in both arguments and
along a `genlCx` path between monads, a store records its reasoner set, and a release
records its renames as data for `upgrade --sync`.

*Breaks:* belief, `conflicts` and `contradictions` under a denial of a separation, over a
`disjoint` between `genl`-related types, and through a `:default` `covering`'s part edges,
`argue`'s `:verdict` for the loser of a disjointness, functionality or other definitional
clash, `why` and `supporting-justifications` `:informant` of a minted type, sentex counts
of a KB that mints, `retract!` of one of the eleven rules, sentex counts of the starter
and of a KB whose forward rules read `arity`, `:engines` of the shipped arity converse,
`edit-records!` of a lazy-forward rule, `ask` and `query` of `(nonempty C)`, firings of a
rule reading `nonempty`, `sees?`, visibility and belief between `CxTimeFn` contexts that
differ in both arguments, and between slices of two monads a `genlCx` path orders,
`try-assert` of a calculus fact that contradicts the stored network, `ask`, `query`,
`conflicts`, `try-assert` of a unary predicate's membership over an argument outside the
removed declaration's type, `open-kb` over a store a KB called `add-reasoner` on, and
`import!` of such a KB's dump, without `:reasoners`, the files and the `:skipped` count
`export-text!` writes for a KB holding a sentence that names a handle, `assert` and
`assert-inert` of an `(except S)`, a koinii reply act holding a sentence at its target
position, or a function term holding an `(ist Cx S)` at its function's reference position,
which stored the sentence as written, `vaelii.koinii.dispute/dispute-id` at one argument,
`dispute-state`, `standing-rulings` and `who-ruled` over marks and rulings stored under
handle ids, `dispute-term`, `mark-notified`, `mark-stale`, `reopen!` and
`adjudication/rule` called with a handle seq, `adjudication/rule` upholding a sentence
that is neither a side nor a side's negation, which stored the ruling, `adjudication/rule`
by a party after another arbiter's ruling cleared the clash, a caller of
`vaelii.koinii.deref/->SentexRef`, `vaelii.koinii.deref/resolve-by-locator`,
`vaelii.koinii.deref/locator-index`, `watch` and the daemon's `watch` op on a calculus
predicate, either polarity, `add-reasoner` of a calculus answering a standing watch's
goal, `scripts/start-vaelii*.sh`, `scripts/upgrade-kb.sh` and `scripts/test-full-kb.sh`
under a `VAELII_HEAP` above physical memory, `assert` of a `target_following_predicate`
meta naming a sentence nothing stores, `:unresolved-reference`, `sentexes-matching` of the
`parentOf` conclusions `CxKinship`'s rules stored from `fatherOf` and `motherOf` facts

## 0.30.0 — 2026-10-27 — "Chaining writes rolled back at `:max-derivations` and a full heap, `why` as a justification graph, `functionCorrespondingPredicate` scoped to the reader, `kb-integrity`'s stranded declarations and rule clashes, `CxTimeFn` time slices"

**125 entries** — 19 Breaking, 1 Refusal, 31 Additive, 68 Fix, 6 Internal. Forward chaining
bounds term nesting with `:max-term-depth` and has no default derivation depth or derivation
cap, and a chaining write past `:max-derivations` or over a full heap is refused
`:interrupted` and rolled back. `functionCorrespondingPredicate` respells only where the
reader's ancestor set holds the declaration, and a `:default` corresponding fact resolves
nothing. `why` returns a justification graph as `{:root h :nodes {…}}`, and `kb-integrity`'s
default sweep adds `:stranded-declaration` and live rule clashes and reports `:work` and
`:elapsed-ms` on every answer. A wire write naming `:principal` is refused 403, and
`VAELII_MAX_QUERY_DEPTH` holds only the four clockless reads. `CxTimeFn` time slices,
`associative`, `idempotent`, `meetFunctionOf` and the `VAELII_TOKEN_TABLE` and
`VAELII_MAX_WRITE_MS` switches are new.

*Breaks:* `default-chain-opts`' keys, `assert`, `try-assert`, `assert-rule`, `assert-many`,
`edit!`, `edit-with-consequences!`, `forward-chain` and `preview` without `:max-depth` or
`:max-derivations`, `edit-with-consequences!` with `:max-derivations`, `forward-chain` and
the daemon's `:forward-chain` op with `:max-derivations` or a throwing `:on-progress`,
`:interrupted`, `edit-with-consequences!` that kept the conclusions placed before a full
heap stopped them, `forward-chain` that ran to its fixpoint over a full heap, `assert` of an
application beside a `:default` corresponding fact, `assert` of a `:default` corresponding
fact, `why` of a projection or a merge, `ask` of a corresponding predicate under two
declarations of one function, `assert` of a rule applying a function declared outside its
context's ancestor set, `prove`, `query` at `CxInference`, `CxEverything` or a variable
context, `assert` of a rule whose consequent names an application, `query`, `ask`,
`possible-relations`, `qualitative-network` `:unsatisfiable-sources`, forward firings over a
calculus antecedent in a context with a contradiction, `defeat-class` of a firing of a
minted rule, `intersection` membership class, `violations` `:arg-type` entries of a firing,
`args`, `check`, `why`, `why`'s `:max-depth`, `argue`'s `:for-why` and `:against-why`,
`vaelii.client/why`, the CLI's `why` output, `:principal`, `:add-provenance`,
`VAELII_MAX_QUERY_DEPTH` at `:prove`, `:provable?`, `:prove-within`, `:why-not`,
`:search-tree` and `:compare-tacticians`, `kb-integrity`, `kb-integrity`'s `:audited` and
`:gap` answers, `vaelii.client/kb-integrity`, `all-specified-violations`, `assert` of `arg`,
`genlArg`, `interArg`, `interArgEqual`, `argArg` and `arg1`…`arg5`, `ask?`, `handle-of` and
`sentexes-matching` over a ground compound below the literal whose functor is `symmetric` or
commuting, against a store written before; a goal or rule antecedent whose commuting
compound below the literal holds a variable and is written out of canonical order, the
corpus card's `:max-derivations` default of 100,000, `:not-well-formed`, `transitive`,
`inverse`, `genlInverse`, `closedExtentForArg`, `information_bearing_thing`

## 0.29.0 — 2026-10-23 — "Open applications read through `functionCorrespondingPredicate` and resolved under the reader's merges, `try-assert` refusing `:monotonic` complements and length clashes, query-only terms refused under `not`, closed-extent negatives re-checked in every arrival order"

**56 entries** — 6 Breaking, 9 Refusal, 6 Additive, 32 Fix, 3 Internal. A rule's or a
goal's open application of a `reifiable_function` is read through the function's
`functionCorrespondingPredicate`, and an application resolves under the merges the reading
or storing context sees. `try-assert` refuses a believed `:monotonic` complement, a fact or
declaration that breaks a length binding, and an `irreflexive` or `anti_symmetric` tuple.
`assert` refuses `not` over a query-only term, `(not (or …))`, `set/monotonic` and
`set/inert` inside a sentence, and a length binding against an engine term's shape or a
term's spelling. Closed-extent negatives are re-checked under `unknown`, `exceptWhen` and
an aggregate body, and `edit-records!`, `settle-record-edits!` and `lein cli upgrade
--sync` edit and sync a stored KB in place.

*Breaks:* `assert` of a rule naming an application, `prove`, `query`, `kb-integrity`,
`ask` and every read entry point over an application of a `reifiable_function`, `assert`
of one, `sameAs`, `equals`, `rewriteOf`, `assert` of a `modal_predicate` sentence naming
an application of a `reifiable_function`, `ask` of `believes` over one, `kb-quality`,
`dispute/dispute-term`, `(dispute …)`, `:not-well-formed`, `unknown`, `forall`,
`not well-formed: `, `:refused`, `set/inert`, `set/monotonic`, `:shape`,
`:length-against-shape`, `:length-against-spelling`, `arity`, `arityMin`, `bravely`,
`cautiously`, `:naming`, `import!`, `try-assert`, `:complement`, `:arity`, `:irreflexive`,
`:anti-symmetric`, a KB holding a rule that concludes `P` from a closed-extent
`(not (P …))` beside a `closed_extent_predicate` or `closedExtentForArg` grant on `P`

## 0.28.0 — 2026-10-21 — "Ill-typed facts and rules stored inert, term kinds and arity policies forced-monotonic, a `:default` `genl` that does not contrapose, parthood and the example predicates restated, `:recover? :trust` by default"

**77 entries** — 28 Breaking, 0 Refusal, 25 Additive, 17 Fix, 7 Internal. A fact that
fails its argument type and a rule no term can fill are stored inert in every arrival
order, read back through `why-not`'s `:conviction` and `violations`' `:inert-argument`
and `:inert-rule`, and `try-assert` refuses them as `:definitional-clash`. Term kinds,
arity policies, comparators, `arg` and `exceptWhen` are forced-monotonic, a denial of a
forced-monotonic literal is believed until the literal is stored, and a `:default` `genl`
edge does not contrapose. `open-kb` defaults to `:recover? :trust`, the image format and
the index layout are 16, and a load syncs only with `:sync?`. The shipped ontology
restates parthood with `tangiblePartOf`, proper parthood and `subSituationOf`, renames
`termOfUnit` to `natFormula` and `metal` to `metal_stuff`, merges `CxComputing` and
`CxPerception` into `CxTra`, and writes examples as `(Quote S)`.

*Breaks:* `assert`, `check`, `try-assert`, `:arg-type`, `:arg-genl`, `:inter-arg-type`,
`:quoted-arg-type`, `:definitional-clash`, `violations`, `:arg-variable`, `handle-of`,
`watch`, `query`, `:arg-constraint-kind`, `bulk-assert-facts!`, `open-kb`, `recover`,
`lein cli upgrade`, `preview`, `ask`, `kb-quality`, `genl?`, `kb-integrity`, `why-not`,
`conflicts`, `contradictions`, `argue`, `exceptWhen`, `chain-report`, `ask?`, `prove`,
forward chaining over a preserved antecedent, `ask-within`, `prove-within`, `resume`,
`compare-tacticians`, `quoting_function`, `:quoting`, `state.nippy`, `index-entries`,
`:disk-log`, `:disk-snapshot`, `vaelii.browser.catalog/load-dir`,
`vaelii.browser.catalog/load-source`, `caches`, `set-cache-limit`, `:pinned-values`,
`publish!`, `:koinii/compression-pinned`, `:stale-index-records`,
`vaelii.impl.protocols/ImageStamping`, `index-stamp`, `belief-stamp`,
`:forced-conclusion`, `:off-roster`, recover step `:rosters`, derived-state event
`:roster`, `:unrostered-reader`, `:exempt-and-rostered`, `:unrostered-arm`,
`:family-roster`, `profile`, `termOfUnit`, `partOf`, `subintervalOf`,
`properSubintervalOf`, `partitionedByType`, `positiveExample`, `negativeExample`,
`borderlineExample`, `invokesTool`, `CxComputing`, `CxPerception`, `friendOf`,
`marriedTo`, `worksFor`, `parentOf`, `livesIn`, `metal`

## 0.27.0 — 2026-10-15 — "Arity clashes held inert and `:monotonic` class memberships stored, `predExistsAll` scoped universal-first, `:pg-snapshot` and `:recover? :trust`, `genlInverse` and `closedExtentForArg`"

**30 entries** — 3 Breaking, 0 Refusal, 9 Additive, 14 Fix, 4 Internal. A tuple that
breaks its functor's length is held inert at every context, and an arity clash reads from
`why-not`'s `:inert` and the `:arity` conflicts instead of a placed `defeat`; a
`:monotonic` metatype route stores the exact-arity class membership it binds under an
`arityClass` justification. `predExistsAll` puts the universal outside the existential,
and `PredExistsAllFn` and `predExistsAllPlaceholder` take the subject. `:pg-snapshot`
keeps the index and reasoning images over Postgres records, and `open-kb`'s `:recover?
:trust` installs an image written under other engine source. `genlInverse` reads through
`tax/signed-closure`, `closedExtentForArg` closes an argument's extent, and
`min-context-parents` and `max-context-children` read a context's nearest neighbours.

*Breaks:* `why-not`, `conflicts`, `believed?`, `sentexes-with-functor`, `why`,
`predExistsAll`, `PredExistsAllFn`, `predExistsAllPlaceholder`

## 0.26.0 — 2026-10-13 — "Upper ontology loaded into CxUniverse with a sync to the shipped files, one relation length read at every context, the `forced_monotonic_predicate` roster scoped to its readers, `time` and `situation` restructured"

**25 entries** — 6 Breaking, 0 Refusal, 4 Additive, 11 Fix, 4 Internal. Every file under
`resources/kb/upper/` loads into CxUniverse, the nine upper contexts CxCore through
CxTime are gone, and `vaelii.host.sync/sync!` locks CxUniverse's premises to the shipped
files. A relation's length reads the same at every context, a metatype membership binds
only at `:monotonic`, and a `forced_monotonic_predicate` declaration forces at the
contexts that see and believe it. `time` gains `uninterrupted_time` under a broad
`time`, `situation` is partitioned into `fluent` and `happening`, and `hollow` and
`spatial_event` are new. `violations` reads `:forced-conclusion` off the stored void
firings, a text KB spells an inert sentex `(set/inert S)`, and the index is at layout
14.

*Breaks:* `CxCore`, `CxAbstract`, `CxLife`, `CxMeasure`, `CxOrganism`, `CxReflection`,
`CxSociety`, `CxSpace`, `CxTime`, `vaelii.host.spindle`, `sync-spindle!`,
`spindle/shipped`, `seed/root-contexts`, `:spindle`, `CxCore.txt`, `CxUniverse.txt`,
`time`, `situation`, `fluent`, `initiates`, `terminates`, `causes`, `describe`,
`admitsArgnum`, `relation?`, `arity`, `arityMin`, `variable_arity`, `kb-integrity`,
`sentexes-with-functor`, `forced_monotonic_predicate`,
`forced_monotonic_between_predicates`, `has-prop?`, `violations`, `clear-violations!`,
`preview`, `index-entries`, `:disk-log`, `:disk-snapshot`

## 0.25.0 — 2026-10-11 — "Context NATs reified by position under `(result F context)`, the expression lattice in CxReflection, more placed contradictions and separations, `IndexStore` family methods and index layout 13"

**55 entries** — 14 Breaking, 4 Refusal, 11 Additive, 22 Fix, 4 Internal. Every ground
application in a context slot reifies to a `cx/` constant, and `(result F context)` in
CxUniverse replaces `context_denoting_function`. A `:monotonic` metatype membership binds
its member's arity, a membership beside a denial of a supertype is a `:supertype` nogood,
a firing a `:default` `exceptWhen` or `unknown` blocker blocks is stored with a guard
`defeat`, and `query-status` reads `:incomplete` over an open transitive goal.
CxReflection holds the expression lattice (`predication`, `closed_predication`,
`non_atomic_expression`), and `argArg`, `resultArg`, `try-assert`, `min-genls`,
`max-specs` and `sentex/closed?` are new. `IndexStore` reads and writes through seven
family methods at index layout 13, the reasoning image is at `format-version` 15, and a
request-named path over the wire is refused `:path-not-served` unless
`VAELII_REQUEST_PATHS=1`.

*Breaks:* `context_denoting_function`, `:context-denoting`, `assert`, `conflicts`,
`instance_relation_predicate`, `transitive`, `ask`, `ask?`, `sentexes-matching`,
`contradictions`, `exceptWhen`, `unknown`, `rule-firing-report`,
`transitiveInArgInverse`, `atomic_formula`, `atomic_sentence`, `relation_application`,
`at_least_binary_relation`, `at_least_ternary_relation`, `relation_type`, `:not-ground`,
`query-status`, `temporalDistance`, `qualitative-network`, `:export`,
`:path-not-served`, `VAELII_REQUEST_PATHS`, `:kb-diff`, `/kbs/load`, `/kbs/export`,
`IndexStore`, `p/index-rule`, `p/unindex-rule!`, `p/index-exception`,
`p/unindex-exception!`, `p/sentexes-in-context`, `p/count-in-context`,
`p/sentexes-with-term`, `p/terms`, `p/term-count`, `p/rules-by-antecedent`,
`p/rules-by-consequent`, `p/rules-with-exception-on`, `p/exception-rules`,
`p/exception-rule?`, `reads/stored-terms`, `reads/stored-term-count`,
`reads/as-stored-rules-by-antecedent`, `reads/as-stored-rules-by-consequent`,
`p/sentexes-with-arg`, `p/count-with-arg`, `p/unary-sentexes-with-arg`,
`reads/as-stored-with-arg`, `reads/stored-count-with-arg`,
`reads/as-stored-unary-with-arg`, `p/count-children`, `index-entries`, `:disk-log`,
`:disk-snapshot`, `disjointness-audit`, `vaelii-sandbox`, `/assert`, `abduce`, `genl`,
`disjoint`, `covering`, `partition`, `separating`, `disjoint_metatype`,
`sibling_disjoint`, `orthogonal`, `siblingDisjointException`, `arg`, `genlArg`,
`quotedArg`, `interArg`, `args`, `argsGenl`, `argAndRest`, `argAndRestGenl`,
`interArgs`, `interArgAndRest`, `is a value;`, `totalDuration`, `overlapDuration`

## 0.24.0 — 2026-10-07 — "Reified `contradicts` and `defeat` sentexes synced to KB, upper ontology improvements and more disjointness, indexing improvements"

**59 entries** — 8 Breaking, 1 Refusal, 11 Additive, 33 Fix, 6 Internal. A nogood is
stored as a `contradicts` sentex over `sentexHandle`s, with the `defeat` of its loser,
at the most general contexts that see its members and grounds, and an asserted `defeat`
is refused `:derived-only`. `arg`, `genlArg`, `interArg` and the covering and
homogeneity constraints derive the type they name and refuse no sentence on a
membership; `transitiveInArg` and `transitiveInArgInverse` swap names, a roster literal
keeps its written strength, and `orthogonal` states an overlap while
`siblingDisjointException` is the only separation-mark exemption. The upper ontology
divides `thing` by space, time and mass, renames `living_thing` to `organism` and gives
events a doer, inputs and outputs. The index is at layout 10, keyed by context with five
families added, the reasoning image is at `format-version` 11, and `open-kb :oplog?`,
`kb-integrity`, `relation?`, `direct-genls`, `direct-specs` and `separating-covers` are
new.

*Breaks:* `sentexes-matching`, `preview`, `why-not`, `belief-status`, `describe`,
`contradictions`, `conflicts`, `assert`, `genl?`, `isa?`, `genls`, `specs`, `disjoint?`,
`has-prop?`, `inverse-of`, `:disk-snapshot`, `transitiveInArg`, `transitiveInArgInverse`,
`check`, `check-edit`, `abduce`, `:arg-type`, `:arg-genl`, `:inter-arg-type`,
`defeat-class`, `props`, `ask`, `believed?`, `orthogonal`, `subsumption-status`,
`subsumption-statuses`, `disjointness-audit`, `caches`, `clear-caches`, `lookup`,
`sentexes-with-args`, `rules-by-consequent`, `index-rule`, `unindex-rule!`,
`index-entries`, `:disk-log`, `physical_object`, `spatial`, `abstract`, `artifact`,
`attribute`, `(disjoint substance artifact)`, `living_thing`, `(disjoint organism artifact)`,
`capability`, `(unary_predicate not)`, `(binary_predicate implies)`,
`(genl function relation)`, `(genl predicate relation)`, `(disjoint function predicate)`

## 0.23.0 — 2026-10-02 — "no definitional clash is refused, each reader decides a clash from its own view, and the definitional vocabulary is held known-true"

**78 entries** — 11 Breaking, 2 Refusal, 2 Additive, 63 Fix. `assert` refuses no
definitional clash (`disjoint`, `functional`, cover, `asymmetric`, `anti_transitive`,
`irreflexive`, `anti_symmetric`, arity); each reader below a vantage decides it. Relation
marks, definitional declarations and arity bindings are on a forced-monotonic roster; a
firing guarded by `unknown` or `exceptWhen` confers `:default`. The justification network
records no defeat, and a read naming no context answers at the handle's own context.
Refused: a durable fork remounted over a grown base (`:fork-base-overlap`), an
`exceptWhen` whose quantifier rebinds a rule variable (`:quantifier-not-local`).

*Breaks:* `defeat-class`, `why-not`, `violations`, `describe`, `retract!`, `edit!`,
`has-prop?`, `props`, `forced_monotonic_predicate`, `forced_monotonic_between_predicates`,
`relationTypeByArity`, `open-kb`, `fork`, `assert`, `check`, `:constraints`,
`VAELII_ARBITRATE_CONSTRAINTS`, `:disjoint`, `:functional`, `:cover`, `:asymmetric`,
`:anti-transitive`, `contradictions`, `supporting-justifications`, `exceptWhen`,
`unknown`, `believed?`, `conflicts`, `preview`, `:irreflexive`, `:anti-symmetric`,
`:unarbitrable-reach-truncated`, `ask?`, `belief-status`, `argue`, `:arity`,
`:arity-truncated`, `:arity-report-truncated`, `binary_predicate`, `variable_arity`,
`arityMin`, `same-class?`, `functional`, `functionalInArg`, `anti_symmetric`,
`injection`, `surjection`, `bijection`, `in?`, `believed`, `types-of`, `isa?`, `genl?`,
`disjoint?`, `:disk-snapshot`, `siblingDisjointException`, `exposed-clashes`

## 0.22.0 — 2026-09-29 — "prove answers what ask answers, a rule record names the engines that run it, and a clash is decided where its grounds come into view"

**57 entries** — 13 Breaking, 8 Refusal, 8 Additive, 28 Fix. `prove`, `ask` and `query`
answer the entailed goal where they answered the stored one, and a rule record holds
`:engines` and `:effect` in place of `:direction`, `:assumption` and `:constraint`. A
clash is decided where its grounds come into view, `violations` no longer files the
clashes the settle decides, and an argument-type mint gives way to a more specific
membership. An ASP solve stops at a conflict limit under a fixed seed, the LLM stack and
the taxonomy's scoped closure budget are gone, and a failed background rebuild ends
read-only. Malformed rules, an `except` naming no handle, a damaged log frame and unusable
server or browser input are refused; `set/solveRule`, the six named points of a temporal
thing, `rebuild-progress` and browser extensions are new.

*Breaks:* `prove`, `provable?`, `prove-within`, `resume`, `ask`, `query`, `query?`,
`query-status`, `search-tree`, `compare-tacticians`, `(:direction`, `(:assumption`,
`(:constraint`, `RuleSentex`, `violations`, `contradictions`, `assert`,
`:exposure-truncated`, `:not-defeasible`, `handle-of`, `sentexes-matching`, `why`,
`VAELII_PRUNE_SUBSUMED_MINTS`, `:disjoint`, `check`, `watch`, `VAELII_LLM_PROVIDER`,
`vaelii.llm.provider`, `VAELII_LLM_LIVE`, `VAELII_OLLAMA_HOST`, `VAELII_OLLAMA_MODEL`,
`VAELII_OLLAMA_GENERATION_MODEL`, `VAELII_OLLAMA_NUM_CTX`, `VAELII_OLLAMA_KEEP_ALIVE`,
`OLLAMA_HOST`, `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `ANTHROPIC_BASE_URL`,
`/propose`, `:llm`, `vaelii.host.llm`, `with-model`, `:taxonomy-scoped-closures`,
`*scoped-memo-budget*`, `vaelii.memo.budget`, `open-kb`, `:recover? :background`,
`rebuild-progress`, `lein cli`, `resolve-by-majority`, `admin-principal`,
`register-agent`, `set-trust!`, `ask?`, `ask-within`, `VAELII_ASP_SOLVE_LIMIT`, `settle`,
`do/label`, `do/labeling`, `do/classify`, `import!`, `thereExists`, `forall`,
`set/assumptionRule`, `set/hardConstraint`, `set/softConstraint`, `edit!`, `close!`,
`ClosedChannelException`, `Stream Closed`, `:overlay`, `:space`, `:dir`, `:base-stores`,
`set-cache-limit`, `--dir`, `vaelii.serve/start`, `vaelii.web/start`, `/levels`,
`/inference`, `/network`, `/term`, `/find`, `/assert`, `/edit`, `/edit/preview`,
`/retract`, `/sentex/:id`, `/why/:id`, `/justification/:id`, `/demo`, `/reasoning`,
`/jobs/cancel`, `/kbs/load`, `/kbs/unload`, `/kbs/activate`, `/kbs/export`,
`/caches/scale`, `POST /op`, `unload!`

## 0.21.0 — 2026-09-23 — "a definitional clash is decided at the context that sees it whole, and a relation can state that its arguments commute"

**61 entries** — 5 Breaking, 3 Refusal, 12 Additive, 41 Fix. A definitional clash whose
halves sit in two contexts is weighed under `:refuse` at the context that sees both, as
`:arbitrate` already did, and leaves `violations`; under `:arbitrate` a refusal reads the
derivation behind a clash as well as the fact it opposes, and `refuses-assert?` takes the
asserting context. A firing over an inherited claim is placed by the route that places it
highest, a context that disbelieves a `genl` or `genlCx` edge stops reaching over it, and a
firing whose route was defeated is re-derived over any second route its reader reaches.
`IndexStore` gains `unary-sentexes-with-arg` behind index layout 3, `KvBackend` names no
index family, and `ArgColumns` is gone. `commutative`, `commutativeInArgs`,
`commutativeInArgAndRest`, `covering`, `separating`, `partition`, `interArgs` and
`interArgAndRest` join the vocabulary; `watch` refuses an `(and …)` conjunction, one CLI
argument is one form, and `lein cli export --format` takes `text` or nothing.

*Breaks:* `violations`, `contradictions`, `assert`, `:constraints :arbitrate`, `:disjoint`,
`:functional`, `genl`, `check`, `refuses-assert?`, `sentexes-matching`,
`sentexes-in-context`, `IndexStore`, `unary-sentexes-with-arg`, `ArgColumns`,
`arg-scoped-members`, `arg-scoped-intersect`, `arg-agnostic-members`,
`arg-agnostic-count`, `watch`, `lein cli`, `read-arg`, `--format`

## 0.20.0 — 2026-09-17 — "a defeated fact stays believed outside the context that decided the clash, and the belief record is renamed Reasoning"

**42 entries** — 6 Breaking, 1 Refusal, 15 Additive, 20 Fix. A clash's defeated member is
disbelieved only at the vantage that sees the clash and below it, a conclusion follows its
reader so an `except` subtracts what rests on what it hides, `contradictions` takes a
reader, and `do/labeling` commits inside its context so two labelings stand side by side.
The record holding a KB's network, taxonomy and derived atoms is renamed `Reasoning`, its
durable image moves to `<dir>/reasoning/`, and seven extension-point protocols move to
held namespaces the development reloader never re-evaluates. A rule is refused an
`(ist Ctx S)` consequent; `open-kb` takes `:recover? :background`, `belief-status` reports
`:withdrawn?` and `:scoped-vantages`, and `lein cli upgrade` brings a store's images up to
the running build. `store-backend` names the backend a directory was written by, the
daemon, the CLI and the browser open a store under it, and only
`scripts/start-vaelii-dev.sh` turns hot reload on.

*Breaks:* `in?`, `believed?`, `except`, `sentexHandle`, `do/labeling`, `contradictions`,
`belief-image`, `:belief-image`, `belief_image`, `types.belief`, `map->Belief`,
`derived-state`, `belief-fingerprint`, `register-belief-image!`, `:belief-fp`, `Prover`,
`SupportingProver`, `Solver`, `SnapshotSink`, `SnapshotSource`, `KvBackend`, `kv-get`,
`:reload?`, `assert`, `assert-rule`, `check`

## 0.19.1 — 2026-09-14 — "five readers repaired after rules lost their sentence field, and the source digest re-parses only files that changed"

**3 entries** — 3 Fix, each a regression 0.19.0 shipped. Five readers that still asked a
rule record for the `sentence` slot 0.19.0 dropped — the NAT teardown, the index
fingerprint, the retired-spelling filter, the vantage supporter check and the QCN
refuted-pair read — take the `implies` form from `sentence-of` instead, so an index dump's
fingerprint over rules is again the digest earlier releases wrote. The source identity
memoizes each engine namespace's parse and re-reads only a file whose stat and digest
moved, taking a call from 1.1 s to 9 ms. The shipped `CxBiology` stores no
`(hasCapability ?x travelling)` record: the capability hierarchy answers it at retrieval,
where a forward rule had stored a second record and justification per flyer.

## 0.19.0 — 2026-09-13 — "stores reopen from a saved belief image instead of recomputing it, and records drop the fields that repeated their own sentence"

**23 entries** — 5 Breaking, 4 Refusal, 4 Additive, 9 Fix, 1 neither label. A
`:disk-snapshot` KB installs a stored belief image at open in place of a full `recover`,
keyed on the records fingerprint, the source identity and the policies, and declines to an
ordinary recover when any of the three moved. The sentex records stop restating what the
store already holds: a rule map carries no `:sentence` and a literal no `:polarity`, a
justification names its rule once as `:informant` and carries no `:out`, and `sentence-of`
reconstructs each form. `bravely` and `cautiously` classify a labeling's dilemmas with no
ASP backend, a `genlCx` cycle is refused at assert as a `genl` cycle already was, and three
write paths that stored a record no belief-filtered read could find now refuse. Seven hot
paths drop work that changes no answer, an operation log and seal for a `:disk-snapshot`
KB's public writes are built with no entry point that attaches them, and a settle-phase
instrument splits a settle's wall clock
into four cost centres. The engine's `project.clj` names no `vaelii-foreign` coordinate,
so an engine release no longer forces a plugin release.

*Breaks:* `:refuse`, `violations`, `sentex`, `sentexes-matching`, `canonical-sentex`,
`:sentence`, `:polarity`, `bravely`, `cautiously`, `justification`,
`supporting-justifications`, `dependent-justifications`, `vaelii.belief.snapshot`,
`genlCx`, `assert-inert`, `cardAtMost`, `cardAtLeast`

## 0.18.1 — 2026-09-11 — "every entry point refuses an out-of-range value by name, and the upper ontology splits things into spatial and temporal"

**14 entries** — 2 Refusal, 4 Additive, 6 Fix. Every bounded entry point refuses a value
outside its domain by name, reading one shared domain table, and `assert-inert` refuses an
open sentence. The upper ontology divides `thing` by space and time, renames
`spatial_thing` and `temporal_thing` to `spatial` and `temporal`, and adds a `CxUniverse`
collector context. A process-wide cache profile scales every derived cache's bound, and a
memory-pressure guard the servers install shrinks the caches as the old generation fills
and grows them back as it drains. A reified NAT or context constant is named by the
SHA-256 of its expression, so the same expression reifies to the same constant across
processes, and the one-shot clingo solve injects its ground program through the backend
accessors rather than a temp file.

*Breaks:* `:counters?`, `:believed?`, `:max-cost`, `:max-depth`, `:max-term-growth`, `add-evaluatable`, `assert-inert`, `describe`, `why-not`, `spatial_thing`, `temporal_thing`

## 0.18.0 — 2026-09-09 — "argument-type declarations create the types they constrain, and rules forward-chain only when asked to"

**16 entries** — 3 Breaking, 1 Refusal, 9 Additive, 3 Fix. Assertive argument types become
the default reading: an `arg` / `genlArg` / `interArg` declaration mints the type it
constrains rather than only testing for it. A bare `implies` rule defaults to `:backward`
and materializes nothing, and `set/forwardRule` adds forward chaining to the backward use
rather than replacing it, so a rule forward-chains only where its author asks. The arity
vocabulary gains a runtime floor — a variable-arity application below its `arityMin` is
refused — and `admitsArgnum` answers a position query from the declared arity. New
declaration vocabulary types a whole variable-arity tail (`args`, `argsGenl`, `argAndRest`,
`argAndRestGenl`) and names an `intersection` kind that derives its taxonomy edges, and new
readers report the brave and cautious status of a labeling dilemma, a cardinality bound over
ASP choice heads, and the subsumption status of every type pair. A state-of-affairs and
causality cluster joins the upper ontology in CxAbstract.

*Breaks:* `VAELII_ASSERTIVE_ARG_TYPES`, `(implies` asserted bare, `set/forwardRule`,
`arityMin`, `(lessThan`, `(greaterThan`, `(termsRelated`, `(functionCorrespondingPredicate`,
`vaelii.impl.llm.protocol/Provider` (now `vaelii.host.llm.protocol/Provider`; the
entry was added after the release)

## 0.17.0 — 2026-09-06 — "arity becomes declared vocabulary on every relation, and declarations stop restating what they already imply"

**14 entries** — 1 Breaking, 4 Refusal, 4 Additive, 5 Fix. A declaration that restates
what the taxonomy already concludes turns that conclusion into a precondition, so the
arrival order of two assertions decides which facts a KB holds. Four entries retire such a
declaration — on `genl`, on fifteen unary marks, on six arity marks, and in the `predAll`
pair's third argument — and the arity vocabulary underneath is rebuilt so `relation` is
the common parent of `predicate` and `function` and every relation lands in exactly one
arity policy. `predAllSpecified` and `predSpecifiedAll` go binary and derive the filler
type from the predicate's own slot contract. Three composite function marks — `injection`,
`surjection` and `bijection` — arrive as one declaration each, a `genlCx` edge's merge
sweep stops growing with the KB, and a late `symmetric` declaration folds a mirrored pair
no earlier version could fold.

*Breaks:* `(predAllSpecified`, `(predSpecifiedAll`, `specified-violations`,
`all-specified-violations`, `(binary_predicate P)` beside `(variable_arity P)`,
`:arg-type`, `*assertive-arg-types?*`, `VAELII_ASSERTIVE_ARG_TYPES`,
`(genlArg genl 1 thing)`, `(arg symmetric 1 predicate)`, `(arg functional 1 predicate)`

## 0.16.0 — 2026-09-04 — "the predAll quantifier family, refusals that carry a type, and declarations that apply to facts already stored"

**18 entries** — 3 Breaking, 1 Refusal, 7 Additive, 7 Fix. The `predAll` quantifier
family lands in all eight cells. Three refusals stop answering with the wrong keyword:
an unpinned indeterminate term is not provably `different` from anything, a missing
adapter is not an unknown backend, and a wrong operand count is not an unknown option.
Declarations arriving after the facts now reach them — a `(symmetric P)` mark folds
records already stored, a computed `genlCx` edge runs the reconcilers a stated one runs,
and `quotedArg` is answered along the `genl` closure. Every refusal declares what its
`ex-data` carries, and a throw that drops a key fails the build.

*Breaks:* `(different`, `indeterminate_term`, `:unknown-backend`, `:sqlite`, `:pg`,
`:unknown-option`, `:not-stratified`

## 0.15.0 — 2026-09-01 — "definitions that compute their own answer, and two renames"

**7 entries** — 2 Breaking, 5 Additive. Definitional membership is answered at query
time rather than only by a forward rule. Two renames: the sentex polarity slot is
`:polarity`, and the `AtomicSentex` record is `LiteralSentex`. A unary predicate is
snake_case and `assert` enforces the spelling in both directions, which retired the
camelCase marks. CxCore names the expression kinds and gains a curation vocabulary.

*Breaks:* `unaryPredicate`, `reifiableFunction`, `abduciblePredicate`,
`closedExtentPredicate`, `disjointMetatype`, `siblingDisjoint`, `warmBlooded`, `:truth`

## 0.14.0 — 2026-08-29 — "the index image becomes a storage backend, and the heap it no longer needs"

**10 entries** — 1 Refusal, 1 Additive, 5 Fix. The mapped index image becomes a backend
of its own, `:disk-snapshot`, rather than a property of the disk store, and stops
carrying the argument roots into heap. The disk store's live-handle sets become
compressed bitmaps. The writer refreshes a drifted image mid-life and can be told not
to. A `functionalInArg` declaration arriving after the facts it convicts is reported
rather than silently late. Neither adapter shipped at this version; both stayed at
0.13.0.

*Breaks:* `vaelii.index.snapshot`, `:argument-family-ceiling`

## 0.13.0 — 2026-08-25 — "calendar time, joined queries, and entry points that refuse invalid input"

**95 entries** — 5 Breaking, 14 Refusal, 32 Additive, 22 Fix. The largest release:
calendar time, joined queries and a sweep through the entry points that refuse.
`CxChange` ships an event calculus, calendar constructors give a date its own endpoints
so it orders itself, and a metric constraint narrows an interval relation. `or` is
accepted in a rule antecedent, stored as one rule per alternative, and refused as a
goal. Every search entry point takes a bound and the daemon holds them to its ceiling.
Fourteen refusals close inputs whose acceptance stored junk, and the `:disk` and
`:pg-disk` pairings are renamed to say that both halves are out of core.

*Breaks:* `:disk`, `:pg-disk`, `VAELII_TEST_BACKEND=disk`, `edit!`,
`edit-with-consequences!`, `apply-proposal!`, `contexts`, `count-in-context`,
`contextDenotingFunction`, `lein cli load`, `prove`, `provable?`, `query`, `argue`,
`forward-chain`, `ask`, `ask?`, `query-plan`, `abduce`, `sentexes-matching`,
`handle-of`, `assert`, `load-text!`, `lein cli assert`, `unaryPredicate`,
`binaryPredicate`, `ternaryPredicate`, `/kbs`, `lein serve --listen <flag>`,
`vaelii.client/client`, `:timeout-ms`, `:token`, `dereference`, `resolve-by-locator`,
`set-trust!`, `trust-of`, `display-name-of`, `:reserved-family` (a dense index past its
`(predicate, position)` ceiling is `:argument-family-ceiling`), `do/label` over an
`assumptionRule` with a negated head (`:choice-head-not-positive`); these two entries
were added after the release

## 0.12.0 — 2026-08-23 — "query contexts, bulk loading, and types for literal values"

**99 entries** — 3 Breaking, 3 Refusal, 7 Additive, 5 Fix. Query contexts, bulk loading,
and a literal's type. `resultIsa` and `resultGenl` become `result` and `genlResult`; the
four function marks classify what they mark, and the reifiability criterion is written
down. A records read stays lazy, and a proof's witness is one of its bindings. Three
reads that could not answer the question stop answering empty. First release of the two
adapters, `com.vaelii/postgres` and `com.vaelii/sqlite`, each at this version.

*Breaks:* `resultIsa`, `resultGenl`, `reifiableFunction`, `unreifiableFunction`,
`quotingFunction`, `contextDenotingFunction`, `ist`, `:proof?`, `?ctx`,
`qualitative-network`, `possible-relations`, `:arg-type`, `:quoted-arg-type`, `result`,
`genlResult`, `:arg-genl`, `character_string`, `:pg-disk`, `:dir`,
`:stale-index-records`, `register-modal-predicate!`

## 0.11.0 — 2026-08-22 — "contradiction solving, arrival order, and the durable log"

**67 entries** — 2 Breaking, 4 Additive. Contradiction solving, arrival order, and the
durable log. `antiTransitive` convicts the chain it forbids rather than being declared
and deferred. Definitional collection relations tie membership to a defining condition,
and sibling disjointness lets a collection's specializations separate themselves, with
an escape hatch for a pair that must overlap. A computed predicate or function is
registered in one line.

## 0.10.0 — 2026-08-20 — "more than one agent over one knowledge base"

**9 entries** — 4 Additive. Koinii: several agents coordinate over one shared knowledge
base, with belief projection for what each agent holds true. A context can be a reified
function application whose `genlCx` edges compute themselves. Mention-opacity arrives —
a quoting function reads its argument by spelling — and `quotedArg` types an argument
against a syntactic type. The `argIsa`, `argGenl` and `interArgIsa` spellings become
`arg`, `genlArg` and `interArg`.

## 0.9.0 — 2026-08-17 — "the truth-maintenance network defaults to dense"

**15 entries** — 5 Breaking, 8 Additive. The dense truth-maintenance network becomes the
default and gives a concurrent reader a consistent view. Four relation properties are
enforced rather than documented. A subsumption rests on its strongest route rather than
its shortest. An algebraic property becomes one predicate instead of a mark and a twin,
which retired the `...Predicate` spellings.

*Breaks:* `defeat-class`

## 0.8.0 — 2026-08-14 — "predicates inherit down the hierarchy"

**50 entries** — 1 Breaking, 1 Additive. Predicates inherit down the hierarchy. A KB
whose declared hazards are unresolved refuses writes rather than accepting them
unchecked, and a derived record's teardown is refused where belief was never built.
`check` and `check-edit` answer for the entry point they mirror. Five refusals close
recovery paths that believed records the store did not hold.

*Breaks:* `:unrecovered-kb`, `write-hazards`, `note-hazards!`, `contradictions`,
`violations`, `:constraint-exposure`

## 0.7.0 — 2026-08-12 — "contexts get a single naming convention"

**2 entries.** Contexts get one spelling. A context name is `Cx`-prefixed rather than
`Context`-suffixed, and the context-transitivity predicate is `genlCx`.

## 0.6.0 — 2026-08-12 — "stored rules become first-class"

**22 entries** — 2 Breaking, 4 Refusal, 2 Additive. Stored rules become first-class: a
rule can conclude a rule, and a rule carries a handle, TMS support and retraction with
no rule-specific machinery. A capability claim about a kind is `capabilityType` and
about a member is `hasCapability`. A NAF guard written as a conjunction now guards, and
the strictest policy stops being the leakiest.

## 0.5.1 — 2026-08-11 — "faster writes, and more of the engine exposed to monitoring"

**15 entries.** Faster writes, more to watch. A settle pays for the region it moved
rather than for what the KB holds. The arbitrating half of a bounded pass says when its
budget stopped it. Four places where arrival order decided an answer are closed.

## 0.5.0 — 2026-08-07 — "operating the engine as a service"

**23 entries.** Operating the engine as a service. The daemon authenticates and refuses
to bind an address without a token. One space number names a KB's stores, `:space`,
replacing the separate record and index spellings. `context-size` becomes
`count-in-context`, `different` descends into compound arguments, and a name can carry a
sense and a lexeme.

*Breaks:* `:record-space`, `:index-space`, `docs/storage.md`

## 0.4.0 — 2026-08-05 — "correctness fixes against the invariants"

**33 entries.** Correctness fixes against the four invariants. A conjunctive query could
answer nothing while each of its conjuncts answered, and no longer does. `assert`
refuses a sentence that is not an s-expression, an `exceptWhen` query's literals are
held to the naming invariants, and an `edit!` batch key nothing reads is refused.

## 0.3.0 — 2026-08-04 — "a type on every refusal"

**29 entries.** A type on every refusal: every `ex-info` the engine throws carries a
`:type`, and the daemon's refusal keywords become plain. Both servers hold one
request-body ceiling, and the browser serializes its writes. An `ist` form must have
exactly three elements.

## 0.2.0 — 2026-08-03 — "the public API boundary is drawn"

**17 entries.** The public API boundary is drawn — six public namespaces, everything
else `vaelii.impl.*` and free to change. Every handle-taking function refuses a
non-handle. `close!` releases a durable KB's directory, an argument-constraint refusal
names its convicting declaration in content order, and the five sweeps start running in
CI.

## 0.1.0 — 2026-07-31 — "the first release"

The first public release.

## 2026-07-19 .. 2026-07-30 — the pre-release dailies

Twelve dated entries before versioning began, one per day of the initial build: the
whole stack on day one (2026-07-19), then order independence made an invariant, equality
and a sudoku solved, sound negation as failure, performance fixes and an operational
surface, denser storage measured first, OpenCyc in the engine's own format, reads scoped
to the asking context, aggregation over query results, the gate (lint, suite and
scaling), one entry point for backward chaining, and declarations that re-check what
they change (2026-07-30).
