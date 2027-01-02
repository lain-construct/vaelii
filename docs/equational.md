# Ground equational reasoning

- **Covers:** ground compound equalities over structural NATs and evaluated function terms,
  their orientation into terminating ground rewrite rules, computed equality over them,
  and bounded E-unification over ground rewrite rules.
- **Not here:** merging two ground symbol names into one partition →
  [equality.md](equality.md); reifying a function-application term to a constant before
  equality or rewriting ever sees it → [nat.md](nat.md); reasoning about functions over
  variables through their corresponding predicates and rules → [nat.md](nat.md#the-corresponding-predicate).
- **Assumes:** sentex, context, the equality closure, canonical form →
  [glossary.md](glossary.md).

An `equals` sentence with a variable is an open literal, and `assert` refuses it
`:not-ground`. Function reasoning over variables uses `functionCorrespondingPredicate`
declarations and rules instead ([nat.md](nat.md#the-corresponding-predicate)). The
equational forms below are closed literal sentexes: every side is ground.

## Ground compound equality over structural NATs and evaluated functions

`(equals (MotherOf Alice) (MotherOf Bob))` needs nothing new when `MotherOf` is a
`reifiable_function`: each side is a ground reifiable NAT, so `assert` reifies it to its
reified NAT constant before well-formedness runs ([nat.md](nat.md)). The sentence the
checks see is an ordinary `(equals K1 K2)` over two symbols, and the partition and
migration merge them.

A ground compound equality that does not reify is a ground rewrite rule
(`rewrite/ground-compound-equation?`). `(equals (QuantityFn 5 Kilogram) (QuantityFn 5000
Gram))` or the same with `sameAs` is oriented by `kbo>` into a terminating rewrite, and
migration restates stored facts naming the rewritten side. A compound `(rewriteOf T E)`
with `E` a ground application and `T` a symbol among its arguments is a ground rule `E → T`
beside its NAT reify-to-term reading ([nat.md](nat.md)) (`rewrite/equation-rule`).

## Computed equality

A ground `(equals A B)` or `(sameAs A B)` goal over structural NATs and evaluated
function terms is answered by the compute provers (`provers/computed-terms-equal?`).
Measures compare by `sameQuantity` ([quantity.md](quantity.md)), ground arithmetic
expressions by `evaluate`, structure terms by their canonical items compared in the asking
context, and any other compound by its functor and arguments. `different` reads the same equality.

## Orientation and termination

A ground equation is oriented into a rewrite `L → R` by a **reduction order**, so
rewriting strictly decreases the term at each step and therefore **terminates**. The order
is the **Knuth-Bendix order** with unit weights (`rewrite/kbo>`):

- Every function symbol and constant weighs 1, so a term's weight is its leaf count
  (`term-size`). The **heavier** side rewrites to the lighter.
- An **equal-weight** pair is decided by a fixed **symbol precedence** — the root
  symbols compared, then the arguments lexicographically. The precedence is a total order
  on symbols by their natural `compare`, content-derived and independent of arrival order.

## Matching and normalization

- **One-way match** (`rewrite/match`): a rule LHS is a pattern and the subject is a term.
  A ground rule's LHS has no variables; a variable in a subject is an opaque constant.
- **`normalize`** rewrites a term to a fixpoint: innermost subterms first, then the root,
  repeating until nothing applies. Termination is the reduction order; a large guard is a
  safety net that a bug would trip rather than hang.
- **Modulo AC.** When a functor carries a visible `commutative` or `associative` mark from
  the ontology, `rewrite/ac-normalize` flattens an associative application and sorts a
  commutative application's arguments by `sx/cmp-term`. `rewrite/match` matches modulo AC,
  and `rewrite/reduct` applies a rule to a subset or block of a flat associative
  application, keeping the rest around the rewritten subterm. A match explores at most
  `ac-match-limit` assignments, and a flat application considers at most `ac-match-limit`
  subterm candidates. The candidates come smallest subset first in a content-determined
  order after AC normalization, so the written argument order does not change the set
  considered. A wider application than either guard allows is not rewritten there.
- **`normalize-sentence`** rewrites a *predication* `(pred arg…)` by normalizing each
  argument and **leaving the functor and shape untouched**. An equation is about denoting
  terms, which live in argument position; a predication is an assertion, not a term.
- **An equality relation's arguments are mentions**, and `normalize-sentence` leaves them
  as written at any depth (`rewrite/equality-relations`, the set ground congruence reads
  for the same purpose). A literal beside an equality literal normalizes as usual, and
  `rule-applies?` reads the same positions `normalize-sentence` rewrites.
- **A `natFormula` payload keeps its root.** The payload is the application its constant
  was minted for, so a rule rewrites its arguments and never the payload itself
  (`rewrite/payload-predicates`): `(natFormula K (CxTimeFn CxStory (TimeIntersectionFn
  Noon Y2000)))` restates as `(natFormula K (CxTimeFn CxStory Noon))` under `(rewriteOf
  Noon (TimeIntersectionFn Noon Y2000))`, and `(natFormula K E)` stays under `(rewriteOf
  T E)`.

## The write path — cache, migrate, supersede

When a ground compound equation is asserted (`vaelii.impl.special`, the equality table's
integrate arm):

1. **Orient and cache.** `rewrite/orient` produces `[lhs rhs]`; `tax/add-rewrite-rule`
   stores it under the equation's handle in a support map and an active map, and
   `refresh-beliefs` keeps the active map equal to the believed equations, the same
   discipline as the equality partition. Retraction is the only write that takes a ground
   rewrite rule out of belief. A denial of a ground instance is held OUT, since `equals`
   is forced-monotonic: it is never believed, and the rule rewrites that instance as it
   rewrites every other ([nmtms.md](nmtms.md#the-forced-monotonic-set)).
2. **Migrate.** Every stored sentex the rule's LHS reaches (`kb/find-sentexes`, one
   term-index lookup — a superset the per-sentex check narrows) gets a **rewritten twin**
   under the normal form, placed in the original's context, **derived and justified** by
   `[the original, the equation]`. `migrate-sentex` counts each applicable rewrite rule
   and each symbol equality as an independent witness, so a twin gets one justification
   per contributor.
3. **Supersede.** The un-normalized original stays stored but is not believed and does not
   match — the same TMS `:superseded` state a merged spelling uses.

Because the twin is a justified derivation, dropping the equation invalidates it: the
dependency-directed sweep collects the twin and un-supersedes the original.

## The read path — one normal form everywhere

`kb/rewrite-term` is where symbol congruence and ground normalization compose: it
replaces every symbol with its class representative and then normalizes the argument terms
under the active rewrite rules. Each half runs only as far as the KB needs it: a KB with
no merges pays a representative lookup per symbol, and one with no ground rewrite rules
skips normalization (`tax/rewrite-rules` is empty).

Migration and every query path go through `rewrite-term`, so a stored term and a goal
meet at one normal form. **All four query paths normalize the top goal**: `sentexes-matching`
and `ask` (via `kb/rewrite-goal`), and `prove` and `query` (via
`quasiquote/prepare-goal-for-read`, which reifies NATs *and* rewrites the goal). `different`
is exempt from goal rewriting: its arguments must stay un-rewritten to read class
membership. An equality relation inside a goal keeps its arguments as written.

## An except of an equation

`(except (sentexHandle E))` of a ground rewrite equation `E` leaves `E` IN in the network,
and the contexts that read the except neither believe `E` nor rewrite under it
([contexts.md](contexts.md)). `kb/rewrite-term` filters the rules by the view context's
`visible?`, so a goal asked there is not normalized under `E`, and every twin `E` raised
rests on `E`, so `exc/hidden-fn` hides the twins there. What a view context there answers follows
from where the fact lives:

- **A fact whose own context reads the except is taken as spelled.** A supersession is
  decided at the datum's own context (`special/displacement`), and `E` does not displace a
  spelling in a context that cannot see it, so the original stops being superseded and a
  read of the stated spelling returns it. The normal form's spelling answers nothing there
  unless a premise states it. Which equalities a context sees is recorded by no relabel.
  An `except` that arrives, leaves or changes label adds to the settle's supersession
  region the superseded data it can change (`special/except-move-region`). Those data name
  a term an equality in the excepted handle's reach re-spells — `E`'s LHS head, a ground
  merge's class, or the class of a merge resting on an excepted mark — and are stored in
  a context that sees the except. The reconcile stays proportional to what the except
  reaches, not to every superseded datum.
- **A fact stored while the except stands** is stored as spelled, with no twin, since
  its context's normal form does not use `E`. When the except goes, the settle runs
  `E`'s arrival sweep again (`special/except-move-sweeps`: `migrate-matching` over the
  LHS index key), so the fact gains its twin and its original is superseded, as in the KB
  that never held the except. The same sweep runs for an except of a ground `sameAs` /
  `equals` / `rewriteOf` (`migrate-class` over its class) and of a `functional`,
  `functionalInArg` or `anti_symmetric` mark ([equality.md](equality.md), "A mark that
  revives runs its arrival sweep again").
- **An except strictly below the fact's context** makes that context a view context of its
  own. The fact's context still sees `E`, so the original stays superseded there, and
  the twin rests on `E`, which the view context below cannot see. Migration takes the contexts
  holding an except of an equality that bears on the fact as view contexts
  (`special/reader-contexts-at`, the meet with the fact's context). It stores a **copy**
  of the fact's spelling in such a view context, justified by `[original, E, except]` under the
  informant `except` (`special/migrate-into`), as it stores a twin in a view context that elects
  another form. Reads and forward chaining in that view context and below it see
  the copy. `E` is hidden wherever the copy is read, so the read walk reads the copy's
  `E` at its current label (`exc/belief-only-antecedent`); an except of the except
  withdraws the copy through its third antecedent. Retracting the except or `E` takes
  the copy OUT. The copy is stored while the original is superseded or not. The
  supersession reconcile retires it while an original it restates is not displaced (a
  second except in the fact's own context), examining a copy whenever it examines the
  original (`special/retired-copy`). So the stored copies and what a view context reads do not
  depend on the order the facts and the excepts arrive in. A ground `sameAs` / `equals`
  / `rewriteOf` excepted below the fact's context gives that view context a copy too, since the
  except splits the view context's class. An except of a handle an equality rests on counts as
  an except of the equality, for the view contexts migration takes and for the copy's
  witnesses. An except of `(equals JanA JanB)` therefore reaches the uses of the
  constants of `(FruitFn JanA)` and `(FruitFn JanB)` through the collision merge that
  rests on it. The sweep an except's move runs migrates every equality in its target's
  consequence closure (`special/except-move-sweeps`,
  `nat_test/a-context-that-excepts-a-merge-reads-each-use-under-the-name-it-was-written-with`).

An except of an equality is never carried onto the twins the equality raised
(`special/handle-twins`): migration never restates an equality, so the equality has no
twin of its own, and a premise stated in the normal form stays readable.

## Order-independence

Two properties keep the normal form a function of the *set* of equations, never their
assertion order:

- **Orientation** is content-derived (weight, then a total symbol precedence), so the
  same equation always orients the same way.
- **Rule application** tries rules in a **content-sorted** order (`tax/rewrite-rules` keys
  on LHS then RHS, compared structurally by `nm/compare-form` — never printed, since an
  ambient `*print-length*` would elide two long left-hand sides to one prefix and drop the
  choice back onto `:rewrite-active`'s handle-keyed iteration order), so two overlapping
  rules that could rewrite one term pick the same winner regardless of which was asserted
  first. The order is derived once per rule *set*, not per call: it is memoized in the
  taxonomy's `:rewrite-order` side atom, keyed by the identity of the `:rewrite-active`
  map, so every writer of that map retires it.

## Recover

Supersession is derived from the rules, not stored, so `recover` re-establishes it.
`rebuild-taxonomy` re-orients each stored ground equation into the rule cache, the twins'
justifications replay from the durable store on their own, and
`recovery/recovered-supersessions` nominates the rule-reached sentexes as supersession
candidates — `supersession-map` re-derives the actual displacement, since `rewrite-term`
normalizes.

## E-unification and paramodulation

`provers/EqualityUnificationProver` answers a `sameAs` or `equals` goal that has a variable
and a compound side. It normalizes both sides under the visible ground rewrite rules and
the equality partition, tries `res/unify`, and otherwise searches bounded paramodulation.
A paramodulation step applies a visible ground rewrite rule in either direction to a
non-variable subterm of either side, normalizes both sides, and repeats until the two
sides unify. The search takes at most 4 steps, visits at most 256 equation states, and
returns at most 16 answers. Every answer is sound for the equational theory and ground in
the goal's variables; the bounds make the search incomplete. The prover has cost tier
`:search` and completeness 50, so a `{:max-cost :compute}` ceiling drops it. A symbol
beside a variable is `EqualityProver`'s class enumeration. An answer carries no
justification, since the prover does not implement `SupportingProver`.

## What is not built

- **Schematic equations and open literal sentexes**: an `(equals L R)` with a variable is
  refused `:not-ground`. Function reasoning over variables uses
  `functionCorrespondingPredicate` declarations and rules.
- **Complete E-unification**: the paramodulation search is bounded and incomplete, and a
  goal open on both sides answers the stored equations only.
- **Critical pairs and completion**: there is no Knuth-Bendix completion and no critical
  pair reporting over ground rewrite rules.

## Where it lives

- `vaelii.impl.rewrite` — pure: `term-size`, `orient` / `kbo>`, `match` (modulo AC),
  `normalize` / `normalize-sentence`, `ground-compound-equation?`, `ac-normalize`,
  `equation-rule`, `rule-applies?`. Requires only `vaelii.impl.sentex`.
- `vaelii.impl.taxonomy` — the belief-following rewrite-rule cache
  (`add-rewrite-rule`, `del-rewrite-rule!`, `rewrite-rules`, refreshed by
  `refresh-beliefs`, cleared by `clear-relations!`).
- `vaelii.impl.resolution` — `rewrite-rules-in`, the rules a view context normalizes under.
- `vaelii.impl.kb` — `rewrite-term` threads normalization into congruence.
- `vaelii.impl.special` — the equality table's ground rewrite arm:
  `integrate-rewrite-rule`, `migrate-matching`, `rule-index-key`, and the ground rewrite
  contributor collection in `migrate-sentex`.
- `vaelii.impl.provers` — `EqualityUnificationProver`, the bounded paramodulation search
  for an equality goal with a variable and a compound side; `computed-terms-equal?`, the
  compute provers' equality over structural NATs and evaluated functions.
- `vaelii.impl.wff` — `equality-problems` admits a ground compound equality when `orient`
  orders it or both sides are equal.
- `vaelii.impl.checks` — `check-ground` refuses an open literal sentex.
- Tests: `rewrite_test` (the pure algebra and AC matching), `equational_test` (ground
  compound equality, computed equality, E-unification over ground rules, function
  reasoning through corresponding predicates and rules).
