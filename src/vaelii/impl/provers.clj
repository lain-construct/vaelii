;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.provers
  "Pluggable provers for the query engine.  A prover answers a goal and declares
  `applicable?`, `est-bindings`, `cost`, `completeness` and `solve`; `ask` runs the
  cheapest complete prover alone, else unions the applicable provers cheapest first by
  `cost` tier.  A `completeness` of 100 claims that the prover's answers subsume every
  prover reading the same sources; the engine asks `sole-prover` whether any source is
  unread.  The `:answers` facet a declaration carries is a fact about the declaration,
  not about who answers a goal.

  See docs/inference.md."
  (:require [clojure.string :as str]
            [vaelii.impl.budget :as budget]
            [vaelii.impl.caches :as caches]
            [vaelii.impl.capabilities :as cap]
            [vaelii.impl.datetime :as datetime]
            [vaelii.impl.decide.argument :as argument]
            [vaelii.impl.decide.arity :as arity]
            [vaelii.impl.except :as exc]
            [vaelii.impl.existence :as existence]
            [vaelii.impl.graph :as graph]
            [vaelii.impl.inherit :as inherit]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.modal :as modal]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.opts :as opts]
            [vaelii.impl.plan :as plan]
            [vaelii.impl.point-order :as point-order]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.qcn-kb :as qkb]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.rewrite :as rewrite]
            [vaelii.impl.rewrite-query :as rewrite-query]
            [vaelii.impl.rules :as rules]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.strength :as strength]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.prover :as prover-types
             :refer [Prover SupportingProver BackingProver BackingContexts ConjunctiveProver
                     applicable? backs? backed-contexts claim-conjunction solve-claimed
                     completeness cost est-bindings solve solve-with-support support-functors
                     support-sources]]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.violations :as violations]))

(def cost-tiers
  "First-answer cost tiers, cheapest first: is the answer something you look up, compute,
  or search for?  `:lookup` is a bounded single-step retrieval, `:compute` a fixpoint over
  stored facts before the first answer, `:search` recursive backward chaining or a bounded
  search over the rewrite rules.  The union path orders by `cost-rank`, and `budget`'s
  `:max-cost` uses it as a ceiling.  `EqualityUnificationProver` is the one `:search`
  member."
  [:lookup :compute :search])

(def cost-rank (into {} (map-indexed (fn [i t] [t i])) cost-tiers))

;; Several records reach the engine assembled below them (`unknown`, `thereExists`, an
;; aggregate, `parse-rule`, `solve-inverted`), and `ArgTypeProver` runs the registry as the
;; leaf of its backward proof, so one forward declaration closes the cycle.
(declare parse-rule solve-inverted solve-mirrored solve-mirrored-with-support solve-inverted-with-support
         registry solve-goal-with solve-goal
         solve-goal-with-support est-goal registry-est-override candidate-rules
         applicable-provers computed-terms-equal? goal-cost-rank lookup-goal
         lookup-goal-with-support dispatch-provers answers-with-support
         believed-visible-supporters)

(defn- pvar? [x] (sx/variable? x))
(def ^:private ground? sx/ground-term?)
(defn- binary? [goal] (and (sequential? goal) (= 2 (count (rest goal)))))
(defn- binary-pred? [goal p] (and (binary? goal) (= p (first goal))))

;; ---- what can shadow a computed answer ----------------------------------

(defn- concludes-goal?
  "Does a stored rule, in any context, conclude something `goal` unifies with?  The
  candidates are `res/concluding-rule-handles`, behind `res/concludes?`'s index-only
  answer, and the match is `res/subsuming-unifiers`.  A goal whose predicate some rule
  concludes, but at arguments the goal's cannot unify with, is concluded by no rule."
  [kb goal context]
  (let [pred (nm/functor goal)]
    (and (res/concludes? kb pred context)
         (let [taken (set (sx/form-variables goal))]
           (boolean
            (some (fn [h]
                    (when-let [c (:consequent (p/get-sentex (:records kb) h))]
                      (seq (res/subsuming-unifiers
                            kb goal (:consequent (res/freshen-rule {:consequent c :antecedents []} taken))
                            res/no-bindings context))))
                  (res/concluding-rule-handles kb pred context nil (res/goal-heads goal))))))))

(defn- unread-inverse?
  "Is some predicate `tax/inverses-under` declares inverse to `pred` a source the
  calculus owning `pred` does not read?  A partner `q` is read when
  `qkb/converse-entailed?` holds of it, and with no registered calculus owning `pred`,
  every partner is unread."
  [kb pred context]
  (when-let [qs (seq (tax/inverses-under (reasoning/taxonomy kb) pred context))]
    (let [calc (qkb/calculus-for kb pred)]
      (not (and calc (every? #(qkb/converse-entailed? calc pred %) qs))))))

(defn- forever-goal?
  "Is `goal` `(subintervalOf x y)` or `(includesInstant y x)` with `y` `Forever` or a
  variable?"
  [goal]
  (let [y (case (when (and (sequential? goal) (= 3 (count goal))) (first goal))
            subintervalOf   (nth goal 2)
            includesInstant (second goal)
            nil)]
    (boolean (or (= 'Forever y) (and (some? y) (sx/variable? y))))))

(defn backed-predicate?
  "Does a registered `BackingProver` back `pred` at `context`?  A local read of each
  backing prover's configuration, never a network call."
  [kb pred context]
  (boolean
   (and (symbol? pred)
        (some (fn [pr] (and (cap/has? BackingProver pr) (backs? pr kb pred context)))
              (registry kb)))))

(defn- backed-in-formula
  "The predicate `form` names that a registered `BackingProver` backs at `context`, or
  nil.  The walk reads connectives and quantifiers; a quoted form is syntax and is not
  read."
  [kb form context]
  (cond
    (not (sequential? form)) nil
    :else
    (let [f (first form)]
      (cond
        (contains? '#{Quote Quasiquote} f) nil
        (contains? '#{and or implies} f) (some #(backed-in-formula kb % context) (rest form))
        (contains? '#{not unknown} f) (backed-in-formula kb (second form) context)
        (contains? '#{thereExists forall exists} f) (backed-in-formula kb (nth form 2) context)
        (symbol? f) (when (backed-predicate? kb f context) f)
        :else nil))))

(defn- backed-closed-world
  "The `ex-info` refusal for closed-world negation over the backed predicate `pred`."
  [pred sentence context]
  (ex-info (str "closed-world negation is refused over " pred ": a registered prover"
                " backs it from a source the KB does not store")
           {:type :backed-closed-world :sentence sentence :context context :predicate pred}))

(defn shadowing-channels
  "The ways this KB could reach `goal` that a **computed** prover does not read: the set a
  conditionally-complete prover checks before claiming its answers are a superset of
  everyone else's.  Each channel is found by differencing the complete prover against
  every other applicable prover.

  - `:preserving`: an `(transitiveInArg P n R)` declaration licenses a claim about a tuple in
    no stored fact, rule conclusion or constraint network.
  - `:rules`: a rule whose consequent unifies with the goal (`concludes-goal?`).
  - `:inverse`: a declared `(inverse P Q)` for a goal about `P`, unless the calculus owning
    `P` owns `Q` and its converse table implies the pair (`unread-inverse?`).
  - `:negates`: a `(not (Q …))` goal with `Q` at or below a side of a `negates` declaration.
  - `:calendar`: an argument of the goal or of the literal it negates that is a calendar term.
  - `:forever`: a goal `ForeverProver` answers (`forever-goal?`).
  - `:backed`: a `BackingProver` backs the goal's predicate at `context` (`backed-predicate?`).

  Absorbed, so not a channel: a stored fact, a merged term, `symmetric` / `transitive` /
  `reflexive` over a calculus's own predicate, and `arg` type inference and the metadata
  provers.  See docs/inference.md."
  [kb goal context]
  (when (sequential? goal)
    (let [pred  (nm/functor goal)
          gpred (if (sx/negation? goal)
                  (when (sequential? (second goal)) (nm/functor (second goal)))
                  pred)]
      (cond-> #{}
        (seq (inherit/positions kb pred context))            (conj :preserving)
        (concludes-goal? kb goal context)                   (conj :rules)
        (unread-inverse? kb pred context)                    (conj :inverse)
        (and (= sx/not-functor pred) (sequential? (second goal))
             (seq (tax/negates-over (reasoning/taxonomy kb) (first (second goal)) context)))
        (conj :negates)
        (some datetime/time-term? (nm/args (cond-> goal (sx/negation? goal) second))) (conj :calendar)
        (forever-goal? goal)                                 (conj :forever)
        (backed-predicate? kb gpred context)                 (conj :backed)))))

(defn sole-prover
  "The prover that may answer `goal` **alone**, or nil for the union path.

  A prover claims `completeness` 100 for its goal shape, subsuming every prover whose sources
  it reads.  The engine then asks whether a source none of them reads exists
  (`shadowing-channels`); if so, nobody runs alone.  The guard lives here and not in each
  prover, so a new channel is one edit and `add-prover` registrants are guarded.  Each
  claimant's estimate is taken once and carried.  See docs/inference.md."
  [kb applicable goal context]
  (let [claimants (filterv #(>= (budget/checked-call
                                 (fn [] (completeness % kb goal context)))
                                100)
                           applicable)]
    (when (and (seq claimants)
               (empty? (budget/checked-call
                        (fn [] (shadowing-channels kb goal context)))))
      (->> claimants
           (map (juxt identity #(budget/checked-call
                                 (fn [] (est-bindings % kb goal context)))))
           (sort-by second)
           ffirst))))

;; ---- facts (the index) --------------------------------------------------

(defn- est-by-functor
  "Estimated bindings for a goal: how many stored facts share its functor, from the
  predicate extent, which counts either polarity and any arity."
  [kb goal]
  (if (sequential? goal) (reads/stored-count-with-functor (:index kb) (first goal)) 1))

(defrecord FactProver []
  Prover
  (applicable?  [_ _ _ _] true)
  (est-bindings [_ kb goal _] (est-by-functor kb goal))
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 50)                     ; rules may derive more
  ;; `map`, not `mapv`: matches-visible is lazy all the way down to the store, so a
  ;; caller taking one solution pays for one record fetch.  Every solve below is
  ;; lazy for the same reason.
  (solve           [_ kb goal context] (map second (rewrite-query/fact-matches kb goal context))))

;; ---- transitivity (genl / genlCx via the cached closures) ---------------

(def transitive-predicates
  "The relations the cached-closure `TransitivityProver` answers — genl / genlCx, held
  out of the generic per-predicate transitive machinery.  `tax/closure-relations`, the
  entries whose `:storage` is `[:edge …]`."
  tax/closure-relations)

(defn- trans-fns [kb pred context]
  (let [tx (reasoning/taxonomy kb)]
    (if (= pred 'genl)
      ;; genl answers from the asking context's vantage; the genlCx closures
      ;; are deliberately global — visibility scoped by visibility is circular
      {:up #(tax/genls tx % context) :down #(tax/specs tx % context) :all (tax/types tx)}
      {:up #(tax/context-up tx %) :down #(tax/context-down tx %) :all (tax/contexts tx)})))

(defn- transitivity-support-sets
  "The handle sets of the `genl`/`genlCx` edge routes that answer `sub -> super` for the
  goal predicate `pred` from `asker`.  `#{}` for a reflexive answer or a route with no
  stored supporter."
  [tax pred sub super asker]
  (if (= sub super)
    [#{}]
    (let [rel    (if (= pred 'genl) :genl :genlCx)
          routes (tax/general-reach-supports tax rel sub super
                                             (if (= pred 'genl) asker sub))]
      (if (seq routes)
        (map (fn [route] (into #{} (map first) route)) routes)
        [#{}]))))

(defrecord TransitivityProver []
  Prover
  (applicable? [_ _ goal _]
    (and (binary? goal) (contains? transitive-predicates (first goal))))
  ;; est-bindings reads the same scoped closures solve answers from, or the planner
  ;; would size a fan the solver never yields
  (est-bindings [_ kb goal context]
    (let [[pred a b] goal {:keys [up down all]} (trans-fns kb pred context)]
      (cond (and (ground? a) (ground? b)) 1
            (ground? a) (count (up a))
            (ground? b) (count (down b))
            :else (count all))))
  (cost         [_ _ _ _] :lookup)
  ;; The closure is authoritative over the sources it reads: it is *built* from the
  ;; stored edges, and a derived one reaches it through the derivation path.  A source
  ;; it does not read is `sole-prover`'s question, not this one's.
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (let [[pred a b] goal {:keys [up down all]} (trans-fns kb pred context)]
      (cond
        (and (ground? a) (ground? b)) (if (contains? (up a) b) [{}] [])
        (ground? a) (map (fn [s] {b s}) (up a))      ; a's supertypes/ancestors
        (ground? b) (map (fn [s] {a s}) (down b))    ; b's subtypes/descendants
        ;; One variable in **both** places — `(genl ?x ?x)` — binds one variable rather
        ;; than two; `{a x b y}` with two equal keys throws a duplicate-key error out of
        ;; a prover.  The closures are reflexive, so the answer is every node held.
        (= a b) (for [x all :when (contains? (up x) x)] {a x})
        :else (for [x all, y (up x)] {a x b y}))))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (let [[pred a b] goal
          tax (reasoning/taxonomy kb)]
      (mapcat (fn [bmap]
                (let [sub   (if (ground? a) a (get bmap a))
                      super (if (ground? b) b (get bmap b))]
                  (if (and (symbol? sub) (symbol? super))
                    [[bmap (into #{} (mapcat identity)
                                 (transitivity-support-sets tax pred sub super context))]]
                    [[bmap #{}]])))
              (solve this kb goal context)))))

(defn slice-parts
  "`[context time natFormula-handle]` of the slice `c`: the arguments of a `(CxTimeFn
  context time)` application written in place, with no handle, or named by a believed
  `(natFormula c (CxTimeFn …))` in CxUniverse; nil when `c` is not a slice.  `cached?`
  false fills no literal-cache entry."
  ([kb c] (slice-parts kb c true))
  ([kb c cached?]
   (let [parts #(when (and (sequential? %) (= 'CxTimeFn (first %)) (= 3 (count %))) (vec (rest %)))]
     (or (parts c)
         (when (symbol? c)
           (if nat-read/*stated-maps?*
             (some (fn [h] (some-> (parts (nat-read/stated-map-expression kb c h)) (conj h)))
                   (sort (reads/as-stored-with-args (:index kb) 'natFormula {1 c})))
             (some (fn [[h b]] (some-> (parts (get b '?e)) (conj h)))
                   (res/matches-visible kb (list 'natFormula c '?e) sx/root-context cached?))))))))

(defn monad-of
  "The monad of the context `c`: the context at the root of the `CxTimeFn` chain its
  `natFormula` map names, else `c`.  Reads only the map, so a context that states a time
  without a `CxTimeFn` spelling is its own monad."
  [kb c]
  (loop [c c seen #{}]
    (let [[m] (slice-parts kb c)]
      (if (and (some? m) (not (contains? seen m)))
        (recur m (conj seen c))
        c))))

(defn- stated-cx-times
  "The times a believed `(cxTimeOf c ?t)` visible from `context` names, in content order."
  [kb c context cached?]
  (->> (res/matches-visible kb (list 'cxTimeOf c '?t) context cached?)
       (keep (fn [[_ b]] (get b '?t)))
       (filter sx/ground-term?)
       distinct
       (nm/sort-by-content-key identity)))

(defn- slice-time
  "The time the slice `c` covers from its `natFormula` map and the times the context it
  slices states, or nil when `c` is not a slice.  Where that context states a time, the
  slice's time is the meet of the two: `Forever` is the identity and the narrower calendar
  time wins.  Reading a stated time here is what refuses a slice at a time the context
  does not cover (`checks/empty-meet-problem`)."
  [kb c context cached?]
  (letfn [(meet [a b]
            (cond
              (nil? a) b
              (nil? b) a
              (= 'Forever a) b
              (= 'Forever b) a
              (= a b) a
              (datetime/subinterval? b a) b
              (datetime/subinterval? a b) a
              :else (list 'TimeIntersectionFn a b)))
          (stated [c]
            (reduce meet nil (remove #{'Forever} (stated-cx-times kb c context cached?))))
          (walk [c seen]
            (when-let [[inner t] (when-not (contains? seen c) (slice-parts kb c cached?))]
              (meet (or (walk inner (conj seen c)) (stated inner)) t)))]
    (walk c #{})))

(defn context-time-parts
  "The time the context `c` covers, as the view context `context` sees it, split by source:
  `{:stated [time …] :map time-or-nil}`.  A context with an empty `:stated` and a nil
  `:map` states no time.  `cached?` false fills no literal-cache entry, for a caller
  reading inside a write.  See docs/time.md."
  ([kb c context] (context-time-parts kb c context true))
  ([kb c context cached?]
   {:stated (stated-cx-times kb c context cached?)
    :map    (slice-time kb c context cached?)}))

(defn cx-time-of
  "The times the context `c` covers, as the view context `context` sees them: the believed
  `(cxTimeOf c ?t)` facts and the slice time from its `natFormula` map, or no time when
  neither names one.  A stated time that differs from a slice's map time is answered
  beside it, so the two are a contradiction."
  [kb c context]
  (let [{:keys [stated] :as parts} (context-time-parts kb c context)]
    (->> (cons (:map parts) stated)
         (remove nil?)
         distinct
         (nm/sort-by-content-key identity))))

(defn- monad-slice-handles
  "The `natFormula` handles of the `CxTimeFn` chain `monad-of` walks from `c`."
  [kb c]
  (loop [c c seen #{} acc #{}]
    (let [[m _ h] (slice-parts kb c)]
      (if (and (some? m) (not (contains? seen m)))
        (recur m (conj seen c) (cond-> acc h (conj h)))
        acc))))

(defn- genl-monad-support-handles
  "The `genlCx` route and `natFormula` handles answering `(genlMonad a b)`."
  [kb a b]
  (let [tx (reasoning/taxonomy kb)
        ma (monad-of kb a)
        mb (monad-of kb b)
        routes (if (= ma mb)
                 [[]]
                 (tax/general-reach-supports tx :genlCx ma mb ma))
        edges (into #{} (mapcat #(map first %)) routes)]
    (into (into edges (monad-slice-handles kb a))
          (monad-slice-handles kb b))))

(defrecord GenlMonadProver []
  Prover
  (applicable? [_ _ goal _]
    (and (binary-pred? goal 'genlMonad) (or (ground? (second goal)) (ground? (nth goal 2)))))
  (est-bindings [_ kb goal _]
    (let [[_ a b] goal tx (reasoning/taxonomy kb)]
      (cond (and (ground? a) (ground? b)) 1
            (ground? a) (count (tax/context-up tx (monad-of kb a)))
            :else       (count (tax/context-down tx (monad-of kb b))))))
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal _]
    (let [[_ a b] goal
          tx      (reasoning/taxonomy kb)
          monad?  #(= % (monad-of kb %))
          sorted  #(nm/sort-by-content-key identity %)]
      (cond
        (and (ground? a) (ground? b))
        (if (contains? (set (tax/context-up tx (monad-of kb a))) (monad-of kb b)) [{}] [])
        (ground? a) (map (fn [m] {b m}) (sorted (filter monad? (tax/context-up tx (monad-of kb a)))))
        :else       (map (fn [m] {a m}) (sorted (filter monad? (tax/context-down tx (monad-of kb b))))))))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (let [[_ a b] goal]
      (map (fn [bmap]
             (let [ga (if (ground? a) a (get bmap a))
                   gb (if (ground? b) b (get bmap b))]
               [bmap (if (and (symbol? ga) (symbol? gb))
                       (genl-monad-support-handles kb ga gb)
                       #{})]))
           (solve this kb goal context)))))

;; ---- disjointness -------------------------------------------------------

;; An open disjointness goal is answered from the declarations, not the vocabulary: a
;; `(disjoint x y)` declaration convicts `specs(x) × specs(y)`, so the answer is bounded
;; by the declaration set rather than the type count (docs/taxonomy.md).

(defn- disjoint-with
  "The types disjoint from `a` in `context`: every subtype of a type a visible
  declaration separates `a` from.  Lazy past the partner set, which is bounded by the
  declarations that name a supertype of `a`."
  [tx a context]
  (distinct (mapcat #(tax/specs tx % context) (tax/separating-partners tx a context))))

(defn- disjoint-cross
  "`[x y]` for every pair of types a visible declaration separates — the two-variable
  goal, as the union of `specs × specs` over the separating pairs."
  [tx context]
  (distinct (mapcat (fn [[x y]]
                      (for [u (tax/specs tx x context), v (tax/specs tx y context)] [u v]))
                    (tax/separating-pairs tx context))))

(defn- self-disjoint
  "The types disjoint from **themselves** — a type below both sides of one separation,
  so it can have no instances.  The `(disjoint ?x ?x)` answer."
  [tx context]
  (distinct (mapcat (fn [[x y]]
                      (let [below (tax/specs tx y context)]
                        (filter below (tax/specs tx x context))))
                    (tax/separating-pairs tx context))))

(defn- separation-route-support
  "The handles of the declaration keys and one `genl` path per link of `route` visible
  at `context`."
  [kb route context]
  (let [tx    (reasoning/taxonomy kb)
        decls (mapcat #(believed-visible-supporters kb % context) (:keys route))
        edges (mapcat (fn [[sub super]]
                        (map first (tax/reach-support tx :genl sub super context)))
                      (:links route))]
    (into #{} (concat decls edges))))

(defrecord DisjointnessProver []
  Prover
  (applicable? [_ _ goal _] (binary-pred? goal 'disjoint))
  ;; Sized off the declarations, like the enumeration it estimates: the sum of the
  ;; convicted subtrees, an upper bound on the answer that costs one closure read per
  ;; partner.
  (est-bindings [_ kb goal context]
    (let [[_ a b] goal, tx (reasoning/taxonomy kb)
          spec-count (fn [t] (count (tax/specs tx t context)))
          sum        (fn [f xs] (transduce (map f) + 0 xs))]
      (cond
        (and (ground? a) (ground? b)) 1
        (ground? a) (sum spec-count (tax/separating-partners tx a context))
        (ground? b) (sum spec-count (tax/separating-partners tx b context))
        ;; both open: the cross product per separation, or — for one variable in both
        ;; places — the intersection, which the smaller side bounds
        (= a b) (sum (fn [[x y]] (min (spec-count x) (spec-count y)))
                     (tax/separating-pairs tx context))
        :else (sum (fn [[x y]] (* (spec-count x) (spec-count y)))
                   (tax/separating-pairs tx context)))))
  (cost         [_ _ _ _] :lookup)
  ;; The cache is built from the stored declarations and refreshed from belief, so it
  ;; contains what a fact or a forward rule could say.
  (completeness [_ _ _ _] 100)
  ;; scoped: a disjointness holds where its declaration and the genl edges it closes
  ;; under are visible; a `?ctx` context is the unscoped read.
  (solve [_ kb goal context]
    (let [[_ a b] goal tx (reasoning/taxonomy kb)]
      (cond
        (and (ground? a) (ground? b)) (if (tax/disjoint? tx a b context) [{}] [])
        (ground? a) (map (fn [t] {b t}) (disjoint-with tx a context))
        (ground? b) (map (fn [t] {a t}) (disjoint-with tx b context))
        ;; `(disjoint ?x ?x)` — one variable in both places, so one binding; the same
        ;; `Duplicate key` the transitivity prover above states its way past
        (= a b) (map (fn [x] {a x}) (self-disjoint tx context))
        :else (map (fn [[x y]] {a x b y}) (disjoint-cross tx context)))))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (let [tx (reasoning/taxonomy kb)
          [_ a b] goal
          sup-for (fn [x y]
                    (let [routes (tax/separation-routes-held tx x y)
                          sups   (for [r routes
                                       :when (not (tax/route-exempted? tx r context))
                                       :let  [s (separation-route-support kb r context)]
                                       :when (seq s)]
                                   s)]
                      (if (seq sups) sups [#{}])))]
      (mapcat (fn [bmap]
                (let [x (if (ground? a) a (get bmap a))
                      y (if (ground? b) b (get bmap b))]
                  (map (fn [s] [bmap s]) (sup-for x y))))
              (solve this kb goal context)))))

;; ---- the minimal common genls and maximal common specs -------------------
;;
;; `(minCommonGenl ?x t1 t2 …)` binds `?x` to each member of `tax/min-common-genls` of the
;; input types, `(maxCommonSpec …)` to each member of `tax/max-common-specs`.  With
;; argument 1 ground the goal is a membership test, and its negation holds when `x` is no
;; member.  Both predicates are query-only, so no stored fact or rule answers either.

(def common-genl-predicates
  "The predicates `CommonGenlProver` answers, each to the taxonomy read that computes it."
  {'minCommonGenl tax/min-common-genls
   'maxCommonSpec tax/max-common-specs})

(defn- common-genl-goal
  "`[read result types]` when `goal` is `(P result t1 t2 …)` for a `common-genl-predicates`
  functor `P`, every input type ground and `result` a variable or a ground term, else nil."
  [goal]
  (when (and (sequential? goal) (<= 3 (count goal)))
    (when-let [read (get common-genl-predicates (first goal))]
      (let [[_ result & types] goal]
        (when (and (every? ground? types) (or (pvar? result) (ground? result)))
          [read result types])))))

(defn- common-genl-negation
  "The `common-genl-goal` reading of a negated goal `(not (P result t1 …))` whose
  `result` is ground, else nil."
  [goal]
  (when (rules/negative-literal? goal)
    (when-let [reading (common-genl-goal (second goal))]
      (when (empty? (sx/free-vars goal)) reading))))

(defrecord CommonGenlProver []
  Prover
  (applicable? [_ _ goal _]
    (boolean (or (common-genl-goal goal) (common-genl-negation goal))))
  (est-bindings [_ kb goal context]
    (if-let [[read result types] (common-genl-goal goal)]
      (if (pvar? result) (count (read (reasoning/taxonomy kb) types context)) 1)
      1))
  (cost         [_ _ _ _] :lookup)
  ;; Authoritative: the predicates are refused as stored facts, so nothing else reads a
  ;; source this prover misses, and the set it tests against is complete over the closure.
  (completeness [_ _ _ _] 100)
  ;; scoped: the closures are read through the edges the asking context sees, and a
  ;; `?ctx` context is the unscoped read, as for `genl`
  (solve [_ kb goal context]
    (let [tx (reasoning/taxonomy kb)]
      (if-let [[read result types] (common-genl-goal goal)]
        (let [found (read tx types context)]
          (if (pvar? result)
            (map (fn [t] {result t}) (nm/sort-by-content-key identity found))
            (if (contains? found result) [{}] [])))
        (let [[read result types] (common-genl-negation goal)]
          (if (contains? (read tx types context) result) [] [{}]))))))

;; ---- generic relation reasoners (predicate metadata) --------------------

(defn- hop-patterns
  "The one-hop lookup patterns for `node` under `pred`, each binding `?rv` to the neighbour.
  `dir` is `:succ` (node in argument 1) or `:pred` (node in argument 2).

  One probe per visible `(inverse P' Q)` with `P'` at or below `pred`, plus the direct one,
  since `(P x y)` and `(Q y x)` are one edge recorded two ways.  The partner is probed
  with `matches-visible`, not by delegating to the registry, so the step relation is a
  function of the KB alone and a mutual inverse pair cannot cycle here."
  [kb dir pred node context]
  (let [qs (sort (tax/inverses-under (reasoning/taxonomy kb) pred context))]
    (if (= dir :succ)
      (into [(list pred node '?rv)] (map #(list % '?rv node)) qs)
      (into [(list pred '?rv node)] (map #(list % node '?rv)) qs))))

(defn- closure-key
  "The key a walk's reach and its neighbour sets are held under, one function because three
  sites must agree: the open ask that fills the cache and the closed pair that reads it from
  either end.  The belief mode joins the step relation's `[dir pred node context]` because a
  `CxEverything` read moves no clock."
  [dir pred node context]
  [dir pred node context (res/belief-blind?) exc/*unscoped-own* tax/*search* tax/*network-belief*])

(defn- memo-neighbours
  "The neighbours of `node` under `pred` as `{neighbour #{handle}}`: the terms one hop away,
  each with the handles of the stored sentexes that record the hop, cached in
  `observe/*reach-memo*` when one is bound.  `dir` is `:succ` (node in argument 1) or
  `:pred` (node in argument 2).  An edge recorded in both spellings is one member whose
  handle set gathers every spelling; the handles are what a closure answer supports a
  forward firing with (`SupportingProver`)."
  [kb dir pred node context]
  (let [compute #(reduce (fn [m [h b]]
                           (if-let [rv (get b '?rv)]
                             (update m rv (fnil conj #{}) h)
                             m))
                         {}
                         (mapcat (fn [pat] (res/matches-visible kb pat context false))
                                 (hop-patterns kb dir pred node context)))]
    (if-let [m observe/*reach-memo*]
      (let [k [dir pred node context]]
        (if (contains? @m k)
          (do (observe/note-neighbours! true) (get @m k))
          (let [v (compute)]
            (observe/note-neighbours! false)
            (swap! m assoc k v)
            v)))
      (do (observe/note-neighbours! false) (compute)))))

(defn- succs
  "y such that (pred x y) is believed at context (memoized per query) — the
  neighbour terms alone, the handles beside them being the support walk's business."
  [kb pred x context]
  (keys (memo-neighbours kb :succ pred x context)))

(defn- preds-of
  "x such that (pred x y) is believed at context (memoized per query)."
  [kb pred y context]
  (keys (memo-neighbours kb :pred pred y context)))

(defn- walk-sources
  "Every term the closure can start from: argument 1 of a believed `pred` fact, and
  argument 2 of a believed partner fact for each visible `(inverse P Q)`.  A node with no
  outgoing edge contributes no pair, so this is the closure's seed set and not an
  enumeration of the vocabulary."
  [kb pred context]
  (let [qs   (sort (tax/inverses-under (reasoning/taxonomy kb) pred context))
        ends (fn [pat k] (keep #(get (second %) k) (res/matches-visible kb pat context)))]
    (distinct (apply concat
                     (ends (list pred '?lv '?rv) '?lv)
                     (map #(ends (list % '?lv '?rv) '?rv) qs)))))

(defn- on-a-cycle
  "The nodes reachable from themselves under `step`, starting from `sources` — the answer
  to `(P ?x ?x)` for a declared-transitive `P`.

  One pass over the graph, not one closure per source: a node lies on a cycle exactly when
  its strongly connected component has more than one member, or when it has a self-edge, so
  Tarjan answers every source at once in O(V+E).  Iterative (`graph/scc`), so a 100k-node
  chain does not overflow the stack."
  [sources step]
  (let [cyclic (volatile! (transient #{}))]
    ;; the self-edge is derived from the successors already in hand: a singleton component
    ;; is cyclic only through one, and asking `step` again would double the retrievals
    (graph/scc sources
               (fn [v]
                 (let [succ (vec (step v))]
                   (when (some #(= v %) succ) (vswap! cyclic conj! v))
                   succ))
               (fn [members]
                 (when (> (count members) 1)
                   (vswap! cyclic #(reduce conj! % members)))))
    (persistent! @cyclic)))

;; ---- the closure answer cache ------------------------------------------
;; `reach` is a fixpoint, and this is the only layer that can answer a repeat: a walk asks
;; each node's neighbour literal once, so the per-literal solution cache is neither
;; consulted nor filled by one.  A reach set is neither tier-dependent nor scope-dependent,
;; so the entry is this prover's answer, not the registry's.  A repeat costs 52 µs against
;; 127 µs for the walk over a 40-member class (`lein bench-walk`).

(def ^:dynamic *closure-answer-limit*
  "The most reach **members** one KB's closure cache holds before it is dropped
  wholesale.  Members, not entries: an entry is a whole reach set, so a bound counting
  entries would bound nothing.  A single reach larger than this is never stored, and a
  total that reaches it drops the map rather than evicting entry by entry.

  Dynamic so a test can drive the bound rather than build a corpus large enough to reach
  it."
  100000)

(defn- closure-hit
  "The cached reach at `k`, or nil — only under `clock`, since one clock move retires
  every entry at once.  A KB with no cache atom answers nil, a miss that costs a walk."
  [kb k ^long clock]
  (when-let [a (reasoning/closures kb)]
    (let [c @a]
      (when (== clock (long (:clock c -1)))
        (get (:entries c) k)))))

(defn- hold-closure
  "Hold `v` at `k`, under `clock`.  No `!`: it destroys nothing and every entry is
  derived, so the next ask recomputes whatever the drop below took."
  [kb k v ^long clock]
  (let [lim (long (caches/limit-of :closure-answers *closure-answer-limit*))]
    (when (and (reasoning/closures kb) (<= (count v) lim))
      (swap! (reasoning/closures kb)
             (fn [c]
               (let [c (if (== clock (long (:clock c -1)))
                         c
                         {:clock clock :members 0 :entries {}})
                     m (+ (long (:members c 0)) (count v))]
                 (cond
                   (contains? (:entries c) k) c
                   (> m lim) {:clock clock :members 0 :entries {}}
                   :else (assoc c :members m :entries (assoc (:entries c) k v)))))))))

(defn- cached-reach
  "The reach of `node` under `pred` in `dir`, from the KB's cache when it holds one, else
  walked and held.

  The clock is read **before** the walk and the answer kept only if it has not moved by the
  time the walk finishes: a caller that writes while it reads fills this with nothing rather
  than with something stale, and a relabel retires the closure that crossed a defeated edge.
  Belief mode is not covered by the clock; see `closure-key`."
  [kb dir pred node context step]
  (let [k     (closure-key dir pred node context)
        clock (observe/change-clock (:clock kb))
        t     (some-> (reasoning/closures kb) (caches/tally-of :R2))]
    (if-let [v (closure-hit kb k clock)]
      (do (caches/hit t) v)
      (caches/held-if-settled
       #(caches/recomputed t (graph/reach-all (step node) step))
       (fn [v]
         (when (caches/tallying?)
           (when-let [old (get (:entries @(reasoning/closures kb)) k)]
             (caches/compared t (= old v))))
         (when (== (observe/change-clock (:clock kb)) clock) (hold-closure kb k v clock))
         v)))))

(defn- reaches?
  "Is `tgt` in the transitive reach of `seed` under `step`?  Stops at the first sighting,
  so a near answer is cheap; building the closure to answer a membership charges a two-hop
  pair for the whole extent (measured flat at 7ms from 2 hops to 800 on an 800-long chain).
  Guards with `seen`, so a cycle terminates: a cyclic transitive relation does entail
  reflexivity around the loop."
  [seed step tgt]
  (loop [seen #{}, frontier (vec seed)]
    (if-let [x (peek frontier)]
      (cond
        (= x tgt) true
        (seen x)  (recur seen (pop frontier))
        :else     (recur (conj seen x) (into (pop frontier) (step x))))
      false)))

(defn- support-parents
  "One breadth-first walk out from `root`, recording for every node reached the node it was
  first reached from and the handles of that hop: `{node [parent #{handle}]}`.  The first
  visit is along a shortest chain; neighbour sets come from `memo-neighbours`."
  [kb dir pred root context]
  (let [edges #(memo-neighbours kb dir pred % context)]
    (:tree (graph/bfs-tree (map (fn [[n hs]] [n [nil hs]]) (edges root))
                           (fn [n _] (map (fn [[m hs2]] [m [n hs2]]) (edges n)))
                           (constantly false)))))

(defn- support-chain
  "The handles of the chain `support-parents` recorded from its root to `node`, or nil
  when nothing reached `node`.  Every hop contributes every handle that records it, the
  `SupportingProver` protocol's sanctioned over-approximation.  Guarded with `seen`,
  because a cycle can make a node its own ancestor in the parent map."
  [parents node]
  (loop [n node seen #{} out #{}]
    (if-let [[p hs] (and n (not (seen n)) (get parents n))]
      (recur p (conj seen n) (into out hs))
      (when (seq out) out))))

(def ^:dynamic *unenumerated*
  "nil, or a collector (`unenumerated-collector`) that `TransitivePredicateProver` adds a
  predicate to when it does not enumerate the closure for a goal asked with both arguments
  open. A read that reports the set binds it around each eager stretch of its search
  (docs/anytime.md, \"Where the collector lives\")."
  nil)

(def ^:private ^:dynamic *in-guard*
  "True inside an `unknown` or `exceptWhen` evaluation (`as-guard`), where a missed closure
  pair can admit an answer rather than lose one."
  false)

(defn unenumerated-collector
  "A fresh collector for `*unenumerated*`: `:all` holds every predicate the arm recorded,
  `:guarded` the subset recorded inside an `unknown` or `exceptWhen` evaluation."
  []
  (atom {:all #{} :guarded #{}}))

(defn unenumerated-report
  "Collector `a` as `{:unenumerated [P …] :unenumerated-in-guards [P …]}`, each vector in
  content order."
  [a]
  (let [order #(into [] (nm/sort-by-content-key nm/print-key compare %))
        {:keys [all guarded]} @a]
    {:unenumerated (order all) :unenumerated-in-guards (order guarded)}))

(defn with-unenumerated
  "`(f)` with a fresh collector bound, as `[result report]`, `report` being
  `unenumerated-report`'s. `f` must be eager, since the collector is a binding."
  [f]
  (let [a (unenumerated-collector)
        r (binding [*unenumerated* a] (f))]
    [r (unenumerated-report a)]))

(defn collecting-seq
  "The seq `(f)` returns, with `*unenumerated*` bound to collector `a` around the call and
  around each pull, for a lazy read: a binding around the call alone has ended before a
  pull runs the arm."
  [a f]
  (letfn [(pulls [xs]
            (lazy-seq
             (binding [*unenumerated* a]
               (when-let [s (seq xs)]
                 (cons (first s) (pulls (rest s)))))))]
    (pulls (binding [*unenumerated* a] (f)))))

(defn- as-guard
  "`(f)` with the arm recording into the collector's `:guarded` set as well."
  [f]
  (if *unenumerated* (binding [*in-guard* true] (f)) (f)))

(defn- unblocked
  "`sols`, each a binding map or a `[bindings support]` pair, less those naming a node of an
  unsatisfiable component of the network of the calculus claiming the goal's predicate at
  `context` (`qcn-kb/blocked-nodes`).  A declared property of a calculus predicate answers
  no goal there that the calculus does not (docs/qcn.md, \"Unsatisfiability is per
  component\")."
  [kb [pred a b] context sols]
  (let [blocked (when-let [c (qkb/calculus-for kb pred)]
                  (not-empty (qkb/blocked-nodes c kb context)))]
    (if blocked
      (remove (fn [s] (let [bnd (if (map? s) s (first s))]
                        (or (contains? blocked (get bnd a a)) (contains? blocked (get bnd b b)))))
              sols)
      sols)))

(defrecord TransitivePredicateProver []          ; declared-transitive predicates (not genl/genlCx)
  Prover
  (applicable? [_ kb goal context]
    (and (binary? goal)
         (tax/has-prop? (reasoning/taxonomy kb) :transitive (first goal) context)
         (not (contains? transitive-predicates (first goal)))))
  (est-bindings [_ kb goal _] (est-by-functor kb goal))
  (cost         [_ _ _ _] :compute)              ; computes the reach fixpoint before the first answer
  ;; not the *sole* complete method — the same predicate may also be symmetric /
  ;; inverse, so union with those provers rather than running alone.
  (completeness [_ _ _ _] 70)
  (solve [_ kb goal context]
    (unblocked
     kb goal context
     (let [[pred a b] goal
           fwd  #(succs kb pred % context)
           back #(preds-of kb pred % context)]
       (cond
         ;; A closed goal asks about *one* pair, so it stops at the answer — and it
         ;; **consults** the closure cache without filling it: an entry answers the pair by
         ;; membership, while computing one would charge a two-hop question for the extent.
         (and (ground? a) (ground? b))
         (let [clock (observe/change-clock (:clock kb))
               from  (closure-hit kb (closure-key :succ pred a context) clock)
               into' (closure-hit kb (closure-key :pred pred b context) clock)]
           (cond
             from  (if (contains? from b) [{}] [])
             into' (if (contains? into' a) [{}] [])
             :else (if (reaches? (fwd a) fwd b) [{}] [])))
         ;; an open argument enumerates; `reach` is a fixpoint, so only the wrapping is
         ;; lazy here.
         (ground? a) (map (fn [y] {b y}) (cached-reach kb :succ pred a context fwd))
         (ground? b) (map (fn [x] {a x}) (cached-reach kb :pred pred b context back))
         ;; `(P ?x ?x)` asks which nodes lie on a cycle and binds one variable, written
         ;; out for the duplicate-key reason above.  One condensation answers it; the sort
         ;; key is a printed form because a binding can be a list.
         (= a b) (map (fn [x] {a x})
                      ;; the key keeps a list-valued binding sortable; built once per term
                      (nm/sort-by-content-key nm/print-key compare
                                              (on-a-cycle (walk-sources kb pred context) fwd)))
         ;; Both open: nothing from here, so the extent answers through the ordinary match
         ;; path.  `completeness` 70 makes the registry union rather than run this alone.
         ;; A report learns of the skip through `*unenumerated*`.
         :else (do (when-let [a *unenumerated*]
                     (let [g? *in-guard*]
                       (swap! a #(cond-> (update % :all conj pred) g? (update :guarded conj pred)))))
                   [])))))

  SupportingProver
  ;; Both sets are empty: the functors this answers are those a KB declared `(transitive P)`
  ;; of, a taxonomy read that a protocol with no `kb` argument cannot return.
  (support-functors [_] #{})
  (support-sources  [_] #{})
  ;; The same solutions `solve` gives, in the same order, each carrying the handles of one
  ;; chain of stored edges.  A cycle answer is walked per node.  Both arguments open answers
  ;; nothing, as in `solve`.  A chain of more than one handle also rests on the declaration,
  ;; so it is answered once per believed `(transitive P)` that `context` sees.
  (solve-with-support [_ kb goal context]
    (unblocked
     kb goal context
     (let [[pred a b] goal
           fwd   #(succs kb pred % context)
           back  #(preds-of kb pred % context)
           decls (delay (res/declared-by kb :transitive pred context))
           with  (fn [sup] (when sup (if (next sup) (res/declaration-supports kb @decls sup) [sup])))
           chain (fn [dir root node]
                   (with (support-chain (support-parents kb dir pred root context) node)))]
       (cond
         (and (ground? a) (ground? b))
         (if (reaches? (fwd a) fwd b)
           (mapv #(vector {} %) (chain :succ a b))
           [])

         (ground? a)
         (let [parents (support-parents kb :succ pred a context)]
           (mapcat (fn [y] (map #(vector {b y} %) (with (support-chain parents y))))
                   (cached-reach kb :succ pred a context fwd)))

         (ground? b)
         (let [parents (support-parents kb :pred pred b context)]
           (mapcat (fn [x] (map #(vector {a x} %) (with (support-chain parents x))))
                   (cached-reach kb :pred pred b context back)))

         (= a b)
         (mapcat (fn [x] (map #(vector {a x} %) (chain :succ x x)))
                 (nm/sort-by-content-key nm/print-key compare
                                         (on-a-cycle (walk-sources kb pred context) fwd)))

         :else [])))))

(defrecord TransitiveInArgProver []       ; (transitiveInArg P n R) / (transitiveInArgInverse P n R)
  Prover
  (applicable? [_ kb goal context]
    (boolean (if-let [[_ lit] (inherit/goal-verdict goal)]
               (seq (inherit/positions kb (nm/functor lit) context))
               (inherit/open-goal? kb goal context))))
  ;; 1 is a ground goal's answer count, not the cost (docs/inherit.md, "What one question costs")
  (est-bindings [_ kb goal _] (if (seq (sx/free-vars goal)) (est-by-functor kb goal) 1))
  (cost         [_ _ _ _] :compute)
  (completeness [_ _ _ _] 60)
  (solve [_ kb goal context]
    (inherit/with-memo
      ;; `:ambiguous` yields nothing; the claim walk stops at the `ask`'s deadline
      (binding [inherit/*deadline* budget/*deadline*]
        (cond (seq (sx/free-vars goal))         (inherit/open-answers kb goal context)
              (inherit/answers? kb goal context) [{}]
              :else                             []))))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal context]
    (inherit/with-memo
      (binding [inherit/*deadline* budget/*deadline*]
        (let [read (fn [b g] (or (seq (map (fn [hs] [b (set hs)]) (inherit/answer-readings kb g context)))
                                 [[b #{}]]))]
          (cond (seq (sx/free-vars goal))
                (into [] (mapcat #(read % (res/substitute goal %))) (inherit/open-answers kb goal context))
                (inherit/answers? kb goal context) (vec (read {} goal))
                :else                              []))))))

(defrecord SymmetricProver []
  Prover
  (applicable? [_ kb goal context]
    (and (binary? goal) (tax/has-prop? (reasoning/taxonomy kb) :symmetric (first goal) context)))
  (est-bindings [_ kb goal _] (est-by-functor kb goal))
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 50)                 ; augments the fact prover
  ;; Delegates the mirrored goal rather than reading raw matches, for `InverseProver`'s
  ;; reason: a symmetric predicate's mirror composes with the *other* provers, so the
  ;; mirror of a claim that is preserved or computed — not stored — is still an answer.
  ;; See `solve-mirrored` for the re-entry bound.
  (solve [_ kb goal context]
    (let [[pred a b] goal]
      (solve-mirrored kb pred a b context)))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal context]
    (let [[pred a b] goal
          decls (res/declared-by kb :symmetric pred context)]
      (map (fn [[b sup]] [b (into sup decls)])
           (solve-mirrored-with-support kb pred a b context)))))

(defn- inverted-partners
  "The partner predicates `solve-inverted` asks for the binary `goal` or the `(not …)` over
  one: `tax/inverses-under` its functor for a positive goal, `tax/inverses-over` it under
  `res/holding-class` for a negated one.  Empty for any other shape."
  [kb goal context]
  (let [tx (reasoning/taxonomy kb)]
    (cond
      (binary? goal) (tax/inverses-under tx (first goal) context)
      (and (sx/negation? goal) (binary? (second goal)) (symbol? (first (second goal))))
      (tax/inverses-over tx (first (second goal)) context (res/holding-class kb))
      :else #{})))

(defn- believed-visible-supporters
  "The handles of the flat-cache entry `k`'s supporters `context` sees and believes."
  [kb k context]
  (let [tms     (reasoning/tms kb)
        hidden? (when (and (symbol? context) (not (sx/variable? context)))
                  (exc/belief-hidden-fn kb context))]
    (into #{}
          (filter (fn [h] (and (jtms/in? tms h) (not (and hidden? (hidden? h))))))
          (tax/visible-supporters (reasoning/taxonomy kb) k context))))

(defn- inverse-declaration-handles
  "The believed visible handles of the `inverse` declarations that answer `goal` at `context`."
  [kb goal context]
  (let [tx (reasoning/taxonomy kb)
        p  (if (sx/negation? goal) (first (second goal)) (first goal))
        qs (inverted-partners kb goal context)]
    (if (and (symbol? p) (seq qs))
      (into #{}
            (mapcat identity)
            (for [s (tax/specs tx p context)
                  q qs]
              (believed-visible-supporters kb [:inverse (hash-set s q)] context)))
      #{})))

(defrecord InverseProver []
  Prover
  (applicable? [_ kb goal context]
    (boolean (seq (inverted-partners kb goal context))))
  (est-bindings [_ kb goal _] (est-by-functor kb goal))
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 50)
  ;; Delegates the swapped goal to the engine rather than to raw fact matching, so
  ;; an inverse *composes* with its partner's other properties — `(afterEvent C A)`
  ;; over a declared-transitive `beforeEvent` chain reaches the closure prover, not
  ;; just stored direct links.  (That was a general gap for any `(inverse P Q)` with
  ;; transitive Q, documented as an afterEvent special case.)  See `solve-inverted`
  ;; for why the delegate list excludes this prover.
  (solve [_ kb goal context]
    (solve-inverted kb goal context))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal context]
    (let [decls (inverse-declaration-handles kb goal context)]
      (map (fn [[b sup]] [b (into sup decls)])
           (solve-inverted-with-support kb goal context)))))

(defrecord ReflexiveProver []
  Prover
  (applicable? [_ kb goal context]
    (and (binary? goal) (tax/has-prop? (reasoning/taxonomy kb) :reflexive (first goal) context)))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 50)
  ;; the diagonal holds of a term the declared argument types admit at both positions
  ;; (`nat-read/arg-admits-fn`), the admission a calculus asks of the same goal, and
  ;; outside an unsatisfiable component of the calculus's network (`unblocked`)
  (solve [_ kb goal context]
    (let [[p a b] goal
          admits? #(let [f (nat-read/arg-admits-fn kb p context)] (and (f % 0) (f % 1)))]
      (unblocked kb goal context
                 (cond (and (ground? a) (ground? b)) (if (and (= a b) (admits? a)) [{}] [])
                       (ground? a) (if (admits? a) [{b a}] [])
                       (ground? b) (if (admits? b) [{a b}] [])
                       :else []))))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (let [[p] goal
          decls (res/declared-by kb :reflexive p context)]
      (map (fn [b] [b decls]) (solve this kb goal context)))))

;; ---- evaluable predicates (computed, not stored) ------------------------

(def literal-value-kinds
  "The value kind of a literal value, most specific first: each kind with the EDN test a
  value of it passes.  A value denotes itself, so its kind is decidable from the value
  alone.  `checks/value-kind` classifies a value by the first test it passes, and
  `EvaluableProver` answers a value-kind membership by the kind's own test, so `integer`
  falls under `number` there by `number?`.  A symbol is not a literal: a constant can
  denote a value of any kind."
  [['string    string?]
   ['boolean   boolean?]
   ['integer   integer?]
   ['number    number?]
   ['keyword   keyword?]
   ['character char?]])

(defn literal-value-kind
  "The most specific value kind of `x`, or nil when `x` is no literal value."
  [x]
  (some (fn [[k test]] (when (test x) k)) literal-value-kinds))

(def ^:private value-kind-tests
  (into {} literal-value-kinds))

(def value-kind-predicates
  "The value kinds `EvaluableProver` answers for a literal argument, beside `integer`,
  which it answers for any ground argument."
  '#{string number boolean keyword character})

(def evaluable-predicates
  "Predicates a prover computes from its ground arguments rather than looks up.

  - `lessThan` / `greaterThan`: unbounded-arity arithmetic comparisons, `(lessThan 1 2 3)`
    states 1 < 2 < 3.  `greaterThan` is folded to `lessThan` when stored (`vaelii.impl.sentex`)
    and answered directly when asked.
  - `integer`: the unary EDN-kind check, which lets the sign-refined integer collections in
    core.txt resolve by evaluation (docs/defns.md).
  - `string`, `number`, `boolean`, `keyword`, `character`: value kinds, answered only for a
    literal argument (`literal-value-kind`).  A symbol or compound is left to the other
    provers.
  - `matchesPattern`: `(matchesPattern ?string ?pattern)` holds when the whole of the string
    matches the regular expression, both ground; false for a non-string subject.  It runs
    through `bounded-matches?`, so a backtracking pattern is a `:pattern-too-costly` refusal.

  The set is what `EvaluableProver` reads its arguments as, not a claim about what answers a
  predicate; the `:answers` facet of each is checked against it by `predicates_test`."
  (into '#{lessThan greaterThan integer matchesPattern} value-kind-predicates))

(def ^:private ^:const match-step-budget
  "Characters one `matchesPattern` match may read before it is refused as too costly.  A
  linear match reads O(string length); a catastrophically-backtracking pattern reads
  super-linearly and blows this, so the two separate cleanly.  Per match, because a goal
  matches one string rather than scanning a vocabulary — the scan-wide budget `find-terms`
  carries has no counterpart here."
  1000000)

(defn- bounded-matches?
  "Does the whole of `s` match the regular expression `pattern`, read through a step-limited
  `CharSequence` that throws `:pattern-too-costly` once the match reads past
  `match-step-budget` characters?  A `Matcher` reads a character per backtracking step, so a
  pathological pattern is refused on the step that exceeds the budget rather than running
  unbounded — which keeps `EvaluableProver`'s completeness-100 claim true for a
  ground goal.  An uncompilable pattern yields nil here; the assert entry point refuses one
  loudly (`checks/matches-pattern-problem`), so a compile failure reaching query time is a
  goal that never passed a check, answered as no match rather than as an error."
  [^String pattern ^String s]
  (when-let [^java.util.regex.Pattern re (try (java.util.regex.Pattern/compile pattern)
                                              (catch java.util.regex.PatternSyntaxException _ nil))]
    (let [seen (java.util.concurrent.atomic.AtomicLong.)
          bounded (reify CharSequence
                    (length [_] (.length s))
                    (charAt [_ i]
                      (when (> (.incrementAndGet seen) (long match-step-budget))
                        (throw (ex-info (str "regex is too costly to evaluate against "
                                             (pr-str s) " — the match read past "
                                             match-step-budget " characters of it")
                                        {:type :pattern-too-costly :scope :candidate})))
                      (.charAt s i))
                    (subSequence [_ a b] (.subSequence s ^int a ^int b))
                    (toString [_] s))]
      (.matches (.matcher re ^CharSequence bounded)))))

(defn- literal-value-kind-goal?
  "Is `goal` a value-kind membership `(k x)`, `k` one of `value-kind-predicates` and `x` a
  literal value?"
  [goal]
  (and (sequential? goal) (contains? value-kind-predicates (first goal))
       (= 1 (count (rest goal))) (some? (literal-value-kind (second goal)))))

(defn term-value-kind-goal?
  "Is `goal` a value-kind membership `(k x)`, `k` one of `value-kind-predicates`, over a
  ground `x` that is no literal value?  `EvaluableProver` leaves it to the other provers,
  since a constant or a function application can denote a value of any kind."
  [goal]
  (and (sequential? goal) (contains? value-kind-predicates (first goal))
       (= 1 (count (rest goal))) (ground? goal) (nil? (literal-value-kind (second goal)))))

(defn- negated-value-kind-goal?
  "Is `goal` `(not (k x))` over a literal-value-kind goal?"
  [goal]
  (and (sequential? goal) (= 'not (first goal)) (= 2 (count goal))
       (literal-value-kind-goal? (second goal))))

(defn- literal-of-kind?
  "Does the literal `x` pass value kind `k`'s test?"
  [k x]
  ((value-kind-tests k) x))

;; ---- expression kinds: what a quoted form is ----------------------------------
;; `(Quote X)` denotes the expression X.  Some of X's kinds follow from how X is written
;; (`shape-kinds`); whether `(R a)` is a predication, a non_atomic_term or ill-formed is
;; what the KB states of R (`stated-kinds`).  docs/argtypes.md, "What a quoted form is".

(def formula-heads
  "The heads whose application is a formula whatever its operands: the connectives, the
  rule and exception frames, the quantifiers, and the `stored` and `monotonic` reads."
  '#{not and or implies exceptWhen ist unknown thereExists forall exists stored monotonic})

(defn shape-kinds
  "The most specific expression kinds of the form `x` that its spelling decides, as a
  set: `variable`, `symbol`, a value kind (`literal-value-kind`), or for a compound one
  of `open_formula` / `sentence` under a `formula-heads` head, `sentex_handle_term` for
  `(sentexHandle N)` with N a positive integer, `non_atomic_expression` beside
  `open_expression` / `closed_expression` under any other symbol or variable head, and
  `ill_formed_expression` beside the same under any other head.  A variable inside a
  nested `(Quote …)` or bound by a quantifier in `x` is not free (`sx/unquoted-free-vars`).
  `#{}` for nil."
  [x]
  (let [openness #(if (seq (sx/unquoted-free-vars x)) 'open_expression 'closed_expression)]
    (cond
      (sx/variable? x)       #{'variable}
      (symbol? x)            #{'symbol}
      (literal-value-kind x) #{(literal-value-kind x)}
      (sequential? x)
      (let [h (first x)]
        (cond
          (contains? formula-heads h)
          #{(if (= 'open_expression (openness)) 'open_formula 'sentence)}
          (and (sx/sentex-handle? x) (pos? (long (second x)))) #{'sentex_handle_term}
          (symbol? h) #{'non_atomic_expression (openness)}
          :else       #{'ill_formed_expression (openness)}))
      :else #{})))

(def expression-kind-predicates
  "The kinds `ExpressionKindProver` answers of a quoted form, as a set: the expression
  lattice `reflection.txt` declares and the value kinds below it.  Forward chaining
  discharges an antecedent through the prover only when its functor is here
  (`support-answered-preds`),
  so a kind a KB adds below `expression` is answered by a query and not by a firing."
  '#{expression atomic_expression non_atomic_expression atomic_term variable symbol
     unrepresented_term string number integer keyword boolean character
     denotational_term non_atomic_term sentex_handle_term formula sentence open_formula
     predication closed_predication open_predication literal closed_literal open_literal
     wff_expression ill_formed_expression ill_formed ill_formed_sentence
     open_expression closed_expression})

(def ^:private stated-kind-floor
  "The kinds `stated-kinds` can give a form.  A relation's stored kind or length moves the
  answers at or above one of them (`relation-moved-answers`)."
  '[closed_predication open_predication non_atomic_term ill_formed_sentence ill_formed
    open_formula ill_formed_expression])

(defn- quoted-form
  "`[F x handles]` when the term `q` is a quoted form: `(F x)` with `F` a quoting function
  (`sx/quoting-functors`), handles empty, or a reified constant whose `natFormula`,
  visible from `context`, is one, handles that statement.  Else nil.  A reified constant
  is a symbol in a reified namespace (`nat-read/reified-nat-symbol?`)."
  [kb q context]
  (cond
    (and (sequential? q) (= 2 (count q)) (sx/quoting-functor? (first q)))
    [(first q) (second q) []]

    (and (symbol? q) (= "nat" (namespace q)))
    (some->> (res/matches-visible kb (list 'natFormula q '?e) context)
             (keep (fn [[h b]]
                     (let [e (get b '?e)]
                       (when (and (sequential? e) (= 2 (count e)) (sx/quoting-functor? (first e)))
                         [(first e) (second e) [h]]))))
             seq
             (nm/min-by-content-key #(nth % 1)))))

(defn- expression-kind-goal?
  "Is `goal` `(k q)`, `k` a ground type below `expression` from `context` and `q` a
  quoted form (`quoted-form`)?"
  [kb goal context]
  (let [tax (reasoning/taxonomy kb)
        q   (when (and (sequential? goal) (= 2 (count goal))) (second goal))]
    ;; the spelling tests run first: every membership goal reaches this
    (and (some? q) (symbol? (first goal)) (not (sx/variable? (first goal)))
         (or (and (sequential? q) (= 2 (count q)) (sx/quoting-functor? (first q)))
             (and (symbol? q) (= "nat" (namespace q))))
         (tax/genl? tax (first goal) 'expression context)
         (some? (quoted-form kb q context)))))

(defn- relation-kinds
  "`{kind handles}` for each of `predicate` and `function` the symbol `r` is a member of
  from `context`: the content-least believed membership `(T r)` whose `T` reaches the
  kind (`res/type-memberships`), its handle followed by the edges of one `genl` path from
  `T` to the kind (`tax/reach-support`)."
  [kb r context]
  (let [tax (reasoning/taxonomy kb)
        ms  (sort-by (juxt #(nm/name-key (nm/functor (:sentence %))) #(nm/name-key (:context %)))
                     (res/type-memberships kb r context))]
    (into {}
          (keep (fn [k]
                  (some (fn [m]
                          (let [t (nm/functor (:sentence m))]
                            (when (tax/genl? tax t k context)
                              [k (into [(:id m)] (map first) (tax/reach-support tax :genl t k context))])))
                        ms)))
          '[predicate function])))

(defn stated-kinds
  "The expression kinds of the compound `x` under a symbol head `r` that what the KB states
  of `r` decides, as `{kind handles}`, each kind with the statements it rests on.  When
  `r` is a predicate and not a function (`relation-kinds`), `x` is a `closed_predication`,
  or an `open_predication` when a variable is free in it.  When `r` is a function and not
  a predicate, a closed `x` is a `non_atomic_term`.  When the argument count breaks `r`'s
  length (`arity/broken-binding`, read the same at every context), `x` is an
  `ill_formed_sentence` for a predicate `r` and a closed `x`, an `ill_formed` and an
  `open_formula` for a predicate `r` and an open `x`, and an `ill_formed_expression`
  otherwise; the binding's grounds and route are among the handles.  The map is empty for
  any other `x`, and for an `r` the KB places under both kinds or neither."
  [kb x context]
  (let [r (when (sequential? x) (first x))]
    (if (or (not (symbol? r)) (sx/variable? r) (contains? formula-heads r))
      {}
      (let [open? (boolean (seq (sx/unquoted-free-vars x)))
            rel   (relation-kinds kb r context)
            p     (when-not (get rel 'function) (get rel 'predicate))
            f     (when-not (get rel 'predicate) (get rel 'function))
            bad   (arity/broken-binding kb r (dec (count x)))]
        (cond
          bad      (let [hs (into (:grounds bad) (:route bad))]
                     (cond
                       (nil? p) {'ill_formed_expression hs}
                       open?    (let [hs (into hs p)] {'ill_formed hs 'open_formula hs})
                       :else    {'ill_formed_sentence (into hs p)}))
          p        {(if open? 'open_predication 'closed_predication) p}
          (and f (not open?)) {'non_atomic_term f}
          :else    {})))))

(defn stated-kind-handles
  "The handles of the believed memberships `(T r)`, at every context, of the symbol `r`
  heading the compound the goal `g` quotes, when `g` is on an expression kind
  (`expression-kind-predicates`); else nil.  `stated-kinds` reads these beside the
  prover's source functors, so a forward join asks `g` at their contexts too
  (`source-contexts`'s `also`)."
  [kb g]
  (when (and (sequential? g) (= 2 (count g)) (contains? expression-kind-predicates (first g)))
    (when-let [[_ x _] (quoted-form kb (second g) '?ctx)]
      (let [r (when (sequential? x) (first x))]
        (when (and (symbol? r) (not (sx/variable? r)) (not (contains? formula-heads r)))
          (not-empty (mapv :id (res/type-memberships kb r '?ctx))))))))

(defn- expression-kind-support
  "The handles `(k q)` rests on, as a vector, or nil when no kind of the form `q` quotes
  reaches `k` from `context`: the `natFormula` statement when `q` is a reified constant,
  then one `genl` path from the first kind of the form that reaches `k`, the kinds its
  spelling decides (`shape-kinds`) in name order and then the kinds the KB decides
  (`stated-kinds`) in name order, each of these with the handles it rests on.  The
  quoting function itself is fixed by the engine and rests on no statement."
  [kb [k q] context]
  (let [tax (reasoning/taxonomy kb)]
    (when-let [[_ x hs] (quoted-form kb q context)]
      (let [reach (fn [[s sup]]
                    (when-let [path (tax/reach-support tax :genl s k context)]
                      (-> hs (into sup) (into (map first) path))))]
        (or (some reach (map vector (sort-by nm/name-key (shape-kinds x)) (repeat [])))
            (some reach (sort-by (comp nm/name-key key) (stated-kinds kb x context))))))))

(defrecord EvaluableProver []                    ; arithmetic comparison, EDN-kind + string-shape check
  Prover
  (applicable? [_ kb goal context]
    (or
     ;; a literal's value kind is fixed, so its negation is computed too: (not (string 7))
     (negated-value-kind-goal? goal)
     (and (sequential? goal) (contains? evaluable-predicates (first goal))
          (case (first goal)
            integer
            ;; the unary kind check: one ground argument, of any EDN kind (a non-integer
            ;; simply yields no solution — which is what makes a failing `(integer ?x)`
            ;; necessary a sound negative witness for a string / symbol member).  A
            ;; quoted form is `ExpressionKindProver`'s: `(Quote 5)` denotes an integer.
            (and (= 1 (count (rest goal))) (ground? goal)
                 (nil? (quoted-form kb (second goal) context)))
            (string number boolean keyword character)
            ;; the other value kinds: one argument, and a literal value, since a symbol
            ;; or a compound could denote a value of the kind
            (literal-value-kind-goal? goal)
            matchesPattern
            ;; the binary string-shape check: two ground arguments.  A non-string subject
            ;; yields no solution, so a failing `(matchesPattern ?x p)` is a sound negative
            ;; witness the way `integer` is for a non-integer.
            (and (= 2 (count (rest goal))) (ground? goal))
            ;; lessThan / greaterThan: the unbounded-arity arithmetic comparisons
            (and (>= (count (rest goal)) 2)
                 (every? number? (rest goal)))))))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :lookup)
  ;; Authoritative for a ground goal: the arithmetic cannot be wrong about two numbers, nor
  ;; `integer?` about one term's EDN kind, nor a value-kind test about a literal, nor
  ;; `matchesPattern` about a string and a pattern.
  (completeness [_ _ _ _] 100)
  (solve [_ _ goal _]
    (let [args (rest goal)
          ok   (case (first goal)
                 not            (let [[k x] (second goal)] (not (literal-of-kind? k x)))
                 lessThan       (apply < args)
                 greaterThan    (apply > args)
                 integer        (integer? (first args))
                 (string number boolean keyword character)
                 (literal-of-kind? (first goal) (first args))
                 matchesPattern (let [[s p] args]
                                  (and (string? s) (string? p) (bounded-matches? p s)))
                 false)]
      (if ok [{}] []))))

(defn admits-position?
  "Does positive position `n` exist in a well-formed application of a relation with this arity
  shape?  `true` when it does, `false` when it does not, `nil` when the KB has not said.

  `admitsArgnum`, `checks/arg-position-problem` and `quality`'s position census read it, so
  they cannot answer one position two ways."
  [variable? declared n]
  (cond
    (not (and (integer? n) (pos? n))) false
    variable?                         true
    (integer? declared)               (<= n declared)
    :else                             nil))

(defn- arity-support-handles
  "The IN arity binding handles, including any `unbounded_arity` release, that answer
  `admitsArgnum` for `p`; every context, because a relation's length is read the same at
  every context."
  [kb p]
  (let [tms    (reasoning/tms kb)
        var-hs (into #{}
                     (keep (fn [[h kind _ _]]
                             (when (and (= :var kind) (jtms/in? tms h)) h)))
                     (reads/as-stored-arity-bindings-global (:index kb) p))
        grounds (or (:grounds (arity/relation-length kb p true)) #{})]
    (into grounds var-hs)))

(defrecord AdmitsArgnumProver []                 ; the position query over a relation's arity
  Prover
  (applicable? [_ _ goal _]
    (and (sequential? goal) (= 'admitsArgnum (first goal))
         (= 2 (count (rest goal))) (ground? goal)   ; a ground relation and position
         (let [[p n] (rest goal)] (and (symbol? p) (integer? n)))))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :lookup)
  ;; Authoritative for a ground goal: the answer is computed from the relation's length,
  ;; inherited through `genl` included (`arity/relation-length`), and its `unbounded_arity`
  ;; release (`arity/released?`), each read the same at every context.
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal _]
    (let [[p n] (rest goal)
          var   (arity/released? kb p)]
      (if (true? (admits-position? var (when-not var (:exact (arity/relation-length kb p))) n))
        [{}]
        [])))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal _]
    (map (fn [b] [b (arity-support-handles kb (second goal))])
         (solve this kb goal _))))

;; ---- different: the unique-name assumption over the equality closure ----

(defn- scoped-equiv-class
  "`term`'s equivalence class as `visible?` sees the merges: the scoped election
  (`tax/scoped-class`) when something merged `term`, else the global class."
  [kb visible? term]
  (let [tx (reasoning/taxonomy kb)]
    (if (and visible? (tax/merged? tx term))
      (first (tax/scoped-class tx term visible?))
      (tax/equiv-class tx term))))

;; An indeterminate term suspends the UNA for every name of its class (docs/predall.md).
(defn- skolem-indeterminate? [kb term context]
  (and (nat-read/reified-nat-symbol? term)
       (boolean
        ;; 'SkolemFn is skolem/skolem-function's value, copied for the same cycle reason
        (some (fn [[_ b]] (let [e (get b '?e)]
                            (and (sequential? e) (= 'SkolemFn (first e)))))
              (res/matches-visible kb (list 'natFormula term '?e) context)))))

(defn- category-indeterminate? [kb term context]
  ;; a believed member of `indeterminate_term` or of any collection that genl-reaches it,
  ;; in one indexed point-read: `matches-visible` fans the functor over its genl-spec
  ;; closure, so a membership scan beside it would decide nothing new.
  (boolean (seq (res/matches-visible kb (list 'indeterminate_term term) context))))

(defn- class-indeterminate?
  "`indeterminate-term?` with the merges read through `visible?`."
  [kb visible? term context]
  (let [cls (scoped-equiv-class kb visible? term)]
    (if (next cls)
      (boolean (some #(category-indeterminate? kb % context) cls))
      (or (skolem-indeterminate? kb term context)
          (category-indeterminate? kb term context)))))

(defn indeterminate-term?
  "Is `term` an **indeterminate term** in `context` (docs/predall.md)?  A believed member
  of the `indeterminate_term` category, subkinds included, makes every name of its class
  one, as `context` sees the merges.  A skolem constant is one only while nothing merges
  it.  Public for `vaelii.impl.predall`'s `predAllSpecified` audit."
  [kb term context]
  (class-indeterminate? kb (res/visible-supporter-fn kb context) term context))

(defn- proxy-term?
  "Is `term` a believed member of `proxy_term` at `context`, a member of either part or
  of a subkind?  A reified constant is one without a stored membership.  One indexed
  point-read, as `category-indeterminate?` reads."
  [kb term context]
  (or (nat-read/reified-nat-symbol? term)
      (boolean (seq (res/matches-visible kb (list 'proxy_term term) context)))))

(defn determinateness
  "The determinateness level of `term` as mentioned at `context`, derived from the term and
  not its equality class (core.txt, \"three levels of determinateness\").  A term that is
  no `proxy_term` is `:determinate`; a `proxy_term` is `:indeterminate` when it is a
  skolem constant or a member of `indeterminate_term`, and `:placeholder` otherwise.
  `checks/functional-merges?` merges a filler that is not `:determinate`."
  [kb term context]
  (cond
    (not (symbol? term)) :determinate
    (not (proxy-term? kb term context)) :determinate
    (or (skolem-indeterminate? kb term context)
        (category-indeterminate? kb term context)) :indeterminate
    :else :placeholder))

(defn indeterminacy-supports
  "The handles of the stored sentexes, in any context, that make `term` an indeterminate
  term where they are visible: its `SkolemFn` minting expression and its memberships of
  `indeterminate_term` or a subkind, sorted."
  [kb term]
  (into (sorted-set)
        (map first)
        (concat (filter (fn [[_ b]] (let [e (get b '?e)] (and (sequential? e) (= 'SkolemFn (first e)))))
                        (when (nat-read/reified-nat-symbol? term)
                          (res/matches-visible kb (list 'natFormula term '?e) '?ctx)))
                (res/matches-visible kb (list 'indeterminate_term term) '?ctx))))

(defn- pairwise-distinct?
  "Do no two of `args` share an equivalence class as `context` sees the merges, with no
  argument an `indeterminate-term?`?  `(different A A)` fails on the `=` arm without
  reading the closure; compound arguments normalize recursively.  The exemption is read
  after the pairwise check, so a goal that fails on a repeat reads no `indeterminate_term`."
  [kb context args]
  (let [vis (res/visible-supporter-fn kb context)
        rep #(res/representative-term kb vis %)
        v   (vec args)]
    (and (every? (fn [[a b]] (not (or (= a b) (= (rep a) (rep b))
                                      (computed-terms-equal? kb context a b))))
                 (for [i (range (count v)), j (range (inc i) (count v))]
                   [(nth v i) (nth v j)]))
         (not-any? #(class-indeterminate? kb vis % context) v))))

(defn- different-support-handles
  "The equality edges and rewrite rules `pairwise-distinct?` read for `args` at `context`."
  [kb context args]
  (let [tx  (reasoning/taxonomy kb)
        vis (res/visible-supporter-fn kb context)
        terms (mapcat #(scoped-equiv-class kb vis %) args)
        edges (mapcat #(tax/equality-supporters tx %) terms)
        rules (map :handle (res/rewrite-rules-in kb vis))]
    (into (into #{} edges) rules)))

(defrecord DifferentProver []
  Prover
  ;; Ground only: inapplicable to an open goal, so `plan` shows no prover for one rather
  ;; than an empty answer (docs/equality.md, "The unique-name assumption survives").
  (applicable? [_ _ goal _]
    (and (sequential? goal) (= 'different (first goal))
         (>= (count (rest goal)) 2)
         (every? ground? (rest goal))))
  (est-bindings [_ _ _ _] 1)                    ; ground test: it holds or it does not
  (cost         [_ _ _ _] :lookup)
  ;; Authoritative: `different` is never stored (`wff` refuses it).
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (if (pairwise-distinct? kb context (rest goal)) [{}] []))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (map (fn [b] [b (different-support-handles kb context (rest goal))])
         (solve this kb goal context))))

;; ---- sameAs / equals: the equality closure, taken as a relation ----------

(def ^:private closure-equations
  "The equations the closure answers as a relation: reflexive, symmetric and transitive
  over the partition.  `rewriteOf` is not here.  It is directional, and the goal
  `(rewriteOf P D)` is answered by the stored edge as spelled (`res/goal-held-as-spelled?`)."
  '#{sameAs equals})

(defn- equality-term-normal-form
  "`term` under the visible equality closure's representatives and ground rewrite rules:
  the normal form `terms-equal-in?` compares and `aggregate-values` keys tuples by.
  `rules` and `ac` are `rewrite-rules-in` and `ac-operators-in` for `visible?`."
  [kb visible? rules ac term]
  (rewrite/normalize rules (res/representative-term kb visible? term) nil ac))

(defn- terms-equal-in?
  "Do ground terms `a` and `b` reach one normal form as `visible?` sees the merges and the
  ground rewrite rules, or denote one value under the compute provers?  Each side is a
  **term**, so it takes the congruence walk and then `rewrite/normalize` at its own root;
  `res/normal-form` reads its argument as a sentence and would leave the root of a term
  such as `(FatherOfFn (FatherOfFn Tom))` unrewritten.  `computed-terms-equal?` adds
  equality over structural NATs and evaluated function terms (docs/equality.md)."
  [kb visible? context a b]
  (or (= a b)
      (let [rules (res/rewrite-rules-in kb visible?)
            ac    (res/ac-operators-in kb visible?)
            na    (equality-term-normal-form kb visible? rules ac a)
            nb    (equality-term-normal-form kb visible? rules ac b)]
        (or (= na nb)
            (computed-terms-equal? kb context na nb)))))

(defn- public-class-spellings
  "The scoped identity class, without exposing a spelling retired by a visible rename.
  Nonretired sameAs/equals aliases remain distinct answers."
  [kb visible? term]
  (let [tx (reasoning/taxonomy kb)]
    (distinct (map #(tax/spelling-representative tx % visible?)
                   (sort (scoped-equiv-class kb visible? term))))))

(defrecord ProxyTermProver []
  Prover
  (applicable? [_ _ goal _]
    (and (sequential? goal) (= 'proxy_term (first goal)) (= 2 (count goal))
         (ground? (second goal))))
  (est-bindings [_ _ _ _] 1)                    ; ground test: it holds or it does not
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (if (proxy-term? kb (second goal) context) [{}] []))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (let [t (second goal)
          hs (into #{} (map first) (res/matches-visible kb (list 'proxy_term t) context))]
      (map (fn [b] [b hs]) (solve this kb goal context)))))

(defn- equality-support-handles
  "The equality edges and rewrite-rule handles `EqualityProver` reads for `a` and `b` at
  `context`."
  [kb context a b]
  (let [tx    (reasoning/taxonomy kb)
        vis   (res/visible-supporter-fn kb context)
        terms (distinct (concat (scoped-equiv-class kb vis a)
                                (scoped-equiv-class kb vis b)
                                [a b]))
        edges (mapcat #(tax/equality-supporters tx %) terms)
        rules (map :handle (res/rewrite-rules-in kb vis))]
    (into (into #{} edges) rules)))

(defrecord EqualityProver []
  Prover
  ;; A ground goal, or a symbol beside a variable; the other shapes are left to the
  ;; stored equations (docs/equality.md, "Answering an equation").
  (applicable? [_ _ goal _]
    (and (binary? goal) (contains? closure-equations (first goal))
         (let [[_ a b] goal]
           (or (and (ground? a) (ground? b))
               (and (symbol? a) (not (pvar? a)) (pvar? b))
               (and (pvar? a) (symbol? b) (not (pvar? b)))))))
  (est-bindings [_ kb goal context]
    (let [[_ a b] goal]
      (if (and (ground? a) (ground? b))
        1
        (count (scoped-equiv-class kb (res/visible-supporter-fn kb context)
                                   (if (ground? a) a b))))))
  (cost         [_ _ _ _] :lookup)
  ;; Authoritative over the believed equations, asserted or derived, scoped as
  ;; `FactProver` is.  A backward rule concluding an equation is `sole-prover`'s question.
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (let [[_ a b] goal
          vis (res/visible-supporter-fn kb context)]
      (cond
        (and (ground? a) (ground? b))
        (if (terms-equal-in? kb vis context a b) [{}] [])
        (ground? a) (map (fn [t] {b t}) (public-class-spellings kb vis a))
        :else       (map (fn [t] {a t}) (public-class-spellings kb vis b)))))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (let [[_ a b] goal]
      (map (fn [bmap]
             (let [ga (if (ground? a) a (get bmap a))
                   gb (if (ground? b) b (get bmap b))]
               [bmap (equality-support-handles kb context ga gb)]))
           (solve this kb goal context)))))

(def ^:private paramodulation-max-depth
  "The most paramodulation steps one E-unification search takes."
  4)

(def ^:private paramodulation-max-nodes
  "The most equation states one E-unification search visits."
  256)

(def ^:private paramodulation-max-solutions
  "The most answers one E-unification search returns."
  16)

(defn- term-subterms
  "Every `[path subterm]` of `term` at which a paramodulation may apply: the term itself
  and each argument subterm, at any depth, never a variable or a functor position."
  [term]
  (letfn [(go [t path]
            (when-not (pvar? t)
              (cons [path t]
                    (when (sequential? t)
                      (mapcat (fn [i c] (go c (conj path i)))
                              (range) (rest t))))))]
    (go term [])))

(defn- replace-subterm
  "`term` with the subterm at `path` replaced by `new`."
  [term path new]
  (if (empty? path)
    new
    (let [i (first path)]
      (apply list (first term)
             (map-indexed (fn [j c] (if (= j i) (replace-subterm c (rest path) new) c))
                          (rest term))))))

(defn- alpha-search-term
  "`term` with every variable outside `gvars` renamed to `?eu0`, `?eu1`, … by first
  occurrence, so two alpha-equivalent search states share one visited key."
  [term gvars]
  (let [m (volatile! {})
        n (volatile! -1)]
    (letfn [(rn [t]
              (cond
                (pvar? t)
                (if (contains? gvars t)
                  t
                  (or (get @m t)
                      (let [v (symbol (str "?eu" (vswap! n inc)))]
                        (vswap! m assoc t v)
                        v)))
                (sequential? t) (apply list (map rn t))
                :else t))]
      (rn term))))

(defn- freshen-rule
  "Rule `rule`'s two sides with every variable renamed to one fresh symbol from `counter`,
  so the two sides share their variables and the rule shares none with the search."
  [rule counter]
  (let [vars (distinct (concat (sx/form-variables (:lhs rule))
                               (sx/form-variables (:rhs rule))))
        m    (into {} (map (fn [v] [v (symbol (str "?ef" (vswap! counter inc)))])) vars)]
    [(res/substitute (:lhs rule) m) (res/substitute (:rhs rule) m)]))

(defn- paramodulation-answer
  "The ground goal-variable bindings of `sigma`, or nil when a goal variable is unbound or
  a value still holds a variable."
  [sigma gvars]
  (let [b (res/resolve-vars sigma gvars)]
    (when (and (= (set (keys b)) gvars)
               (every? #(sx/ground-term? (get b %)) gvars))
      b)))

(defn- solve-e-unification
  "Answer `goal` `(equals A B)` or `(sameAs A B)` with variables by bounded
  paramodulation: normalize both sides, unify them, and search applications of the
  visible rewrite rules in either direction to a subterm until the two sides unify.  Every
  answer is sound for the equational theory and ground in the goal's variables; the depth,
  node and solution bounds make the search incomplete (docs/equality.md)."
  [kb goal context]
  (let [[_ a b] goal
        gvars  (sx/form-variables goal)
        vis    (res/visible-supporter-fn kb context)
        rules  (res/rewrite-rules-in kb vis)
        ac     (res/ac-operators-in kb vis)
        nf     (fn [t] (rewrite/normalize rules (res/representative-term kb vis t) nil ac))
        fresh  (volatile! 0)
        [lhs0 rhs0] (mapv nf [a b])
        start  (res/unify lhs0 rhs0 {})]
    (if-let [sol (and start (paramodulation-answer start gvars))]
      [sol]
      (let [visited (volatile! #{})
            sols    (volatile! #{})
            step-key (fn [lhs rhs sigma]
                       [(alpha-search-term lhs gvars)
                        (alpha-search-term rhs gvars)
                        (res/resolve-vars sigma gvars)])]
        (loop [q (conj clojure.lang.PersistentQueue/EMPTY [lhs0 rhs0 {} 0])]
          (if (or (empty? q)
                  (>= (count @sols) paramodulation-max-solutions)
                  (>= (count @visited) paramodulation-max-nodes))
            (nm/sort-by-content-key identity @sols)
            (let [[lhs rhs sigma depth] (peek q)
                  q (pop q)
                  k (step-key lhs rhs sigma)]
              (if (contains? @visited k)
                (recur q)
                (do
                  (vswap! visited conj k)
                  (when-let [u (res/unify lhs rhs sigma)]
                    (when-let [sol (paramodulation-answer u gvars)]
                      (vswap! sols conj sol)))
                  (if (>= depth paramodulation-max-depth)
                    (recur q)
                    (let [children
                          (for [rule rules
                                :let [[fl fr] (freshen-rule rule fresh)]
                                [which side other] [[0 lhs rhs] [1 rhs lhs]]
                                [path sub] (term-subterms side)
                                [from to] [[fl fr] [fr fl]]
                                :let [sigma' (res/unify from sub sigma)]
                                :when sigma']
                            (let [side'  (res/substitute side sigma')
                                  other' (res/substitute other sigma')
                                  to'    (res/substitute to sigma')
                                  side'' (nf (replace-subterm side' path to'))
                                  other'' (nf other')]
                              (if (zero? which)
                                [side'' other'' sigma' (inc depth)]
                                [other'' side'' sigma' (inc depth)])))]
                      (recur (into q (take 64 children))))))))))))))

(defrecord EqualityUnificationProver []
  Prover
  (applicable? [_ kb goal context]
    (and (binary? goal) (contains? closure-equations (first goal))
         (let [[_ a b] goal]
           (and (seq (sx/form-variables goal))
                (or (sequential? a) (sequential? b))
                (not (or (and (symbol? a) (pvar? b))
                         (and (pvar? a) (symbol? b))))
                (some? (nat-read/resolve-for-read kb goal context))))))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :search)
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context] (solve-e-unification kb goal context)))

(defn- structure-kind
  "The kind `sx/structure-constructors` names for `t`, a ground application of a structure
  constructor, else nil (docs/nat.md)."
  [t]
  (when (and (seq? t) (seq t) (ground? t))
    (get sx/structure-constructors (first t))))

(defn- entry-parts
  "The key and value of `(EntryFn k v)`, else nil."
  [e]
  (when (and (seq? e) (= 'EntryFn (first e)) (= 3 (count e))) (rest e)))

(defn- structure-items
  "The arguments of a structure of `kind` as the store spells it, a set's or map's repeats
  dropped by identity."
  [kb kind s]
  (let [items (rest (sx/canonical-subterm s (res/store-marks kb)))]
    (if (#{:set :map} kind) (distinct items) items)))

(defn- same-term-fn
  "`terms-equal-in?` over one read of the rewrite rules, each side's normal form computed
  once, with the compute provers' equality over structural NATs and evaluated functions."
  [kb context]
  (let [vis   (res/visible-supporter-fn kb context)
        rules (delay (res/rewrite-rules-in kb vis))
        ac    (res/ac-operators-in kb vis)
        nf    (memoize #(rewrite/normalize @rules (res/representative-term kb vis %) nil ac))]
    (fn [a b]
      (or (= a b)
          (let [na (nf a) nb (nf b)]
            (or (= na nb) (computed-terms-equal? kb context na nb)))))))

(defn- same-classes
  "`xs` grouped into classes of `same?` items, each a vector in the order `xs` holds them."
  [same? xs]
  (reduce (fn [cs t] (if-let [i (first (keep-indexed #(when (same? t (first %2)) %1) cs))]
                       (update cs i conj t)
                       (conj cs [t])))
          [] xs))

(defn- match-item
  "Bindings extending `b` under which goal argument `x` is item `t`: by `same?` when `x` is
  ground, by unification otherwise."
  [same? x t b]
  (if (ground? x) (when (same? x t) b) (res/unify x t b)))

(defn- count-binding
  "Bindings extending `b` under which goal argument `n` is the count `c`."
  [n c b]
  (cond (pvar? n)                 (assoc b n c)
        (and (number? n) (== n c)) b))

(defn- solve-structure-relation
  "The answers to a structure relation over a ground structure, every element, entry or key
  read in `context`'s normal form: an open element binds one of each class, a set's and a
  map's count is its classes, and a map whose keys merge there answers each value."
  [kb [f :as goal] context]
  (let [s     (last goal)
        kind  (structure-kind s)
        items (structure-items kb kind s)
        same? (same-term-fn kb context)
        reps  (delay (map first (same-classes same? items)))
        times (fn [e] (if (#{:list :multiset} kind)
                        (count (filter #(same? e %) items))
                        (if (some #(same? e %) items) 1 0)))]
    (case f
      elementOf
      (let [[_ x] goal]
        (if (ground? x)
          (if (some #(same? x %) items) [{}] [])
          (keep #(res/unify x % {}) @reps)))
      cardinalityOf
      (let [c (if (#{:list :multiset} kind) (count items) (count @reps))]
        (if-let [b (count-binding (second goal) c {})] [b] []))
      multiplicityOf
      (let [[_ n x] goal]
        (if (ground? x)
          (if-let [b (count-binding n (times x) {})] [b] [])
          (keep (fn [e] (when-let [b (res/unify x e {})]
                          (count-binding (res/substitute n b) (times e) b)))
                @reps)))
      valueAt
      (let [[_ v k] goal
            pairs   (case kind
                      :map  (keep entry-parts @reps)
                      :list (map-indexed (fn [i t] [(inc i) t]) items)
                      nil)]
        (for [[pk pv] pairs
              :let  [b (match-item same? k pk {})]
              :when b
              :let  [b (match-item same? (res/substitute v b) pv b)]
              :when b]
          b)))))

(defn- split-rest
  "`[explicit rest-var]` of a corresponding predicate's element arguments: the arguments
  before a dot and the variable after it, or all of them and nil."
  [args]
  (if (sx/dotted? args) [(sx/positional args) (last args)] [args nil]))

(defn- positional-matches
  "Bindings under which patterns `xs`, then rest variable `r` if any, are a list's or an
  entry's `items` in order, a ground pattern compared by `same?`."
  [same? items xs r]
  (let [n (count xs)]
    (or (when (if r (<= n (count items)) (= n (count items)))
          (when-let [b (reduce (fn [b [x t]] (or (match-item same? (res/substitute x b) t b) (reduced nil)))
                               {} (map vector xs items))]
            (if r (some-> (res/unify r (apply list (drop n items)) b) vector) [b])))
        [])))

(defn- commuting-matches
  "Bindings under which patterns `xs` name items of a multiset, set or map, compared by
  `same?`: a multiset's patterns take one occurrence each, and a set's or map's may name one
  element twice.  Without rest variable `r` they name every item; with it, `r` binds the
  items none names, in the store's order.  `v` open patterns answer up to `m^v` ways."
  [same? kind items xs r]
  (let [set?    (#{:set :map} kind)
        classes (if set? (same-classes same? items) (mapv vector items))
        go      (fn go [ps used b]
                  (if (empty? ps)
                    [[used b]]
                    (let [p (res/substitute (first ps) b)]
                      (mapcat (fn [i]
                                (when (or set? (not (used i)))
                                  (let [c (nth classes i)]
                                    (if (ground? p)
                                      (when (same? p (first c)) (go (rest ps) (conj used i) b))
                                      (mapcat #(some->> (res/unify p % b) (go (rest ps) (conj used i)))
                                              (distinct c))))))
                              (range (count classes))))))]
    (distinct
     (for [[used b] (go (sort-by (complement ground?) xs) #{} {})
           :let  [left (remove used (range (count classes)))]
           :when (or r (empty? left))
           :let  [b (if r (res/unify r (apply list (map #(first (nth classes %)) left)) b) b)]
           :when b]
       b))))

(defn- solve-structure-predicate
  "The answers to a corresponding predicate: the canonical structure its ground elements
  build, or each way its element patterns, a rest after them, name the elements."
  [kb [f s & args] context]
  (let [ctor   (get sx/structure-predicates f)
        marks  (res/store-marks kb)
        [xs r] (split-rest args)
        xs     (map #(if (ground? %) (sx/canonical-subterm % marks) %) xs)]
    (cond
      (pvar? s)
      [{s (sx/canonical-subterm (apply list ctor args) marks)}]

      (not (and (seq? s) (= ctor (first s))))
      []

      :else
      (let [same? (same-term-fn kb context)
            kind  (structure-kind s)]
        (if (or (= 'EntryFn ctor) (= :list kind))
          (positional-matches same? (rest (sx/canonical-subterm s marks)) xs r)
          (commuting-matches same? kind (structure-items kb kind s) xs r))))))

(defn- structure-goal?
  "Is `goal` one `StructureProver` answers: a structure relation of its arity over a ground
  structure, or a corresponding predicate whose structure is ground, or whose elements are
  ground and undotted?"
  [goal]
  (and (seq? goal) (symbol? (first goal))
       (let [[f & args] goal]
         (cond
           (contains? sx/structure-relations f)
           (and (= ({'elementOf 2 'cardinalityOf 2} f 3) (count args))
                (some? (structure-kind (last args))))

           (contains? sx/structure-predicates f)
           (let [[s & es] args
                 [_ r]    (split-rest es)]
             (and (some? s)
                  (or (not= 'entryOf f) (= 3 (count args)))
                  (if (pvar? s)
                    (and (nil? r) (every? ground? es))
                    (and (ground? s) (or (nil? r) (pvar? r))))))
           :else false))))

(defn- structure-terms
  "`x` and every subterm of it."
  [x]
  (if (sequential? x)
    (cons x (mapcat structure-terms (rest x)))
    [x]))

(def ^:private structure-mark-kinds
  [:symmetric :commutative :associative :idempotent :opaque :meet-order :distinct-from])

(defn- structure-support-handles
  "The equality edges, rewrite rules and canonicalization marks `StructureProver` reads
  for `goal` at `context`."
  [kb goal context]
  (let [tx    (reasoning/taxonomy kb)
        vis   (res/visible-supporter-fn kb context)
        terms (structure-terms goal)
        syms  (into #{} (filter symbol?) terms)
        edges (mapcat #(tax/equality-supporters tx %) terms)
        rules (map :handle (res/rewrite-rules-in kb vis))
        marks (for [kind structure-mark-kinds
                    sym  syms
                    h    (res/declared-by kb kind sym context)]
                h)]
    (into (into (into #{} edges) rules) marks)))

(defrecord StructureProver []
  Prover
  (applicable? [_ _ goal _] (structure-goal? goal))
  (est-bindings [_ _ goal _]
    (if (contains? sx/structure-relations (first goal)) (max 1 (dec (count (last goal)))) 1))
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (if (contains? sx/structure-relations (first goal))
      (solve-structure-relation kb goal context)
      (solve-structure-predicate kb goal context)))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (let [sup (structure-support-handles kb goal context)]
      (map (fn [b] [b sup]) (solve this kb goal context)))))

;; ---- evaluate: symbolic computation -------------------------------------
;; (evaluate ?result <expr>) binds ?result to the value of a symbolic expression,
;; e.g. (evaluate ?sum (+ 1 2)) => ?sum=3.  A safe whitelist evaluator, not `eval`.

(defn- expt [b e]                                  ; integer-exact for a non-negative integer exponent
  (if (and (integer? e) (not (neg? e))) (reduce * 1 (repeat e b)) (Math/pow b e)))

(def ^:private eval-ops
  {'+ + '- - '* * '/ / 'mod mod 'quot quot 'rem rem 'inc inc 'dec dec
   'min min 'max max 'abs abs 'expt expt})

(def ^:private eval-fail ::fail)

(defn- eval-expr [expr]
  (cond
    (number? expr) expr
    (and (sequential? expr) (contains? eval-ops (first expr)))
    (let [args (map eval-expr (rest expr))]
      (if (some #(= eval-fail %) args)
        eval-fail
        (try (apply (eval-ops (first expr)) args)
             (catch Exception _ eval-fail))))       ; div-by-zero, arity, etc. → no solution
    :else eval-fail))                               ; unbound var or unknown operator

(defrecord EvaluateProver []
  Prover
  (applicable? [_ _ goal _]
    (binary-pred? goal 'evaluate))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :lookup)
  ;; The only way to compute an expression.  That `evaluate` is an ordinary functor a
  ;; KB may also declare about is `sole-prover`'s question.
  (completeness [_ _ _ _] 100)
  (solve [_ _ goal _]
    (let [[_ result expr] goal, v (eval-expr expr)]
      (cond
        (= eval-fail v) []
        (pvar? result)  [{result v}]
        :else           (if (= result v) [{}] [])))))

;; ---- user-registered evaluatable predicates / functions -----------------
;; `EvaluableProver` and `EvaluateProver` are the two shapes of a *computed* answer — a
;; check over ground arguments, and a value bound into an output slot.  `EvaluatableFn`
;; makes them generic: it wraps a plain Clojure fn value, never `clojure.core/eval` of KB
;; data.  See docs/inference.md.

(defn- fn-arities
  "The fixed `invoke` arities `f` declares, as a set of ints — empty for a purely variadic
  fn, whose arity reflection cannot read.  An evaluatable dispatches on its predicate's
  name and this arity, so a wrapped fn answers only the goal shape it can take."
  [f]
  (into #{}
        (comp (filter #(= "invoke" (.getName ^java.lang.reflect.Method %)))
              (map #(.getParameterCount ^java.lang.reflect.Method %)))
        (.getDeclaredMethods (class f))))

(defn- out-index
  "The 0-based position of the output slot among a goal's `n` arguments, from a `:result`
  spec: `:first` → 0, `:last` → n-1, an integer → itself.  The result-binding shape reads
  the slot here and passes the rest to the wrapped fn."
  [result n]
  (case result
    :first 0
    :last  (dec n)
    (long result)))

(def deferred-est
  "The `est-bindings` an evaluatable reports while its inputs are unbound, and any prover
  whose answer to an open argument is not complete.  It is `plan/unbounded`, so the join
  planner runs a generator that binds the inputs first and the computation lands with
  everything ground.  See docs/inference.md."
  plan/unbounded)

(defrecord ExpressionKindProver []          ; what kind of expression a quoted form is
  Prover
  (applicable?  [_ kb goal context]
    (or (expression-kind-goal? kb goal context)
        ;; open, so the join planner reads `deferred-est` and binds it first; only a
        ;; support functor, the one a re-join plans
        (and (sequential? goal) (= 2 (count goal))
             (contains? expression-kind-predicates (first goal)) (sx/variable? (second goal))
             (tax/genl? (reasoning/taxonomy kb) (first goal) 'expression context))))
  (est-bindings [_ _ goal _] (if (sx/variable? (second goal)) deferred-est 1))
  (cost         [_ _ _ _] :lookup)
  ;; 50, not 100: a stored membership of a quoted form answers beside this, and a kind
  ;; this does not decide (a predication whose head the KB states nothing of) is a
  ;; contribution of none rather than a "no"
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    (if (expression-kind-support kb goal context) [{}] []))
  SupportingProver
  (support-functors [_] expression-kind-predicates)
  ;; the lattice reaches a kind through `genl` edges and the declarations that install them
  (support-sources  [_] tax/edge-installing-functors)
  (solve-with-support [_ kb goal context]
    (if-let [sup (expression-kind-support kb goal context)] [[{} sup]] [])))

(defn- nonempty-type
  "The type `(nonempty C)` asks about, `C` a constant symbol, or nil for any other goal."
  [goal]
  (when (and (sequential? goal) (= 2 (count goal)) (= 'nonempty (first goal)))
    (let [c (second goal)]
      (when (and (symbol? c) (not (sx/variable? c))) c))))

(defn membership-route
  "The handles the believed membership at `h`, `(S x)`, rests on as a member of the type
  `c`: `[h]` when `S` is `c`, else `h` followed by one supporter of each `genl` edge on a
  path from `S` up to `c` that a view context at `context` can use.  nil when `context` sees no
  path up to `c`.  The 5-arity takes `S` for an `h` that types a term without being a
  membership."
  ([kb h c context]
   (membership-route kb h (nm/functor (sx/sentence-of (p/get-sentex (:records kb) h))) c context))
  ([kb h s c context]
   (let [tms  (reasoning/tms kb)
         recs (:records kb)
         tx   (reasoning/taxonomy kb)
         ckey (fn [h] (let [r (p/get-sentex recs h)] [(sx/sentence-of r) (:context r)]))]
     (if (= s c)
       [h]
       (or (when-let [es (tax/genl-path-edges tx s c)]
             (let [ws (mapv (fn [[a b]]
                              (nm/min-by-content-key
                               ckey (filter #(jtms/in? tms %) (tax/genl-edge-supporters tx a b context))))
                            es)]
               (when (every? some? ws) (into [h] ws))))
           (when context
             (some->> (tax/reach-support tx :genl s c context) (into [h] (map first)))))))))

(defn nonempty-witness
  "The handles a believed member of the type `c` seen from `context` rests on, as a set,
  or nil when `c` has none: the `membership-route` of the first in content order of the
  memberships `res/matches-visible` answers for `(c ?x)`."
  [kb c context]
  (let [tms   (reasoning/tms kb)
        recs  (:records kb)
        tx    (reasoning/taxonomy kb)
        ckey  (fn [h] (let [r (p/get-sentex recs h)] [(sx/sentence-of r) (:context r)]))
        route #(some-> (membership-route kb % c context) set)
        hs    (when (some #(pos? (reads/stored-count-with-functor (:index kb) %)) (tax/specs tx c context))
                (into [] (comp (map first) (distinct) (filter #(jtms/in? tms %)))
                      (res/matches-visible kb (list c '?x) context false)))]
    (when (seq hs)
      (or (route (nm/min-by-content-key ckey hs))
          (some route (nm/sort-by-content-key ckey hs))))))

(defrecord NonemptyProver []
  Prover
  (applicable?  [_ _ goal _]
    (and (sequential? goal) (= 2 (count goal)) (= 'nonempty (first goal))))
  (est-bindings [_ _ goal _] (if (nonempty-type goal) 1 deferred-est))
  (cost         [_ _ _ _] :compute)
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    (if (some-> (nonempty-type goal) (as-> c (nonempty-witness kb c context))) [{}] []))
  SupportingProver
  (support-functors [_] #{'nonempty})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal context]
    (if-let [hs (some-> (nonempty-type goal) (as-> c (nonempty-witness kb c context)))]
      [[{} hs]]
      [])))

(defn- stored-length-answers
  "The bindings answering `(storedTupleLength P n)` from the lengths the index stores a
  positive fact of `P` at (`reads/as-stored-shape-lengths`), in length order; none when
  `P` is not a constant symbol."
  [kb goal]
  (let [[_ p n] goal]
    (if (and (symbol? p) (not (sx/variable? p)))
      (let [ls (reads/as-stored-shape-lengths (:index kb) p)]
        (if (sx/variable? n)
          (map #(hash-map n %) (sort ls))
          (if (contains? ls n) [{}] [])))
      [])))

(defrecord StoredLengthProver []
  Prover
  (applicable?  [_ _ goal _]
    (and (sequential? goal) (= 3 (count goal)) (= 'storedTupleLength (first goal))))
  (est-bindings [_ kb goal _]
    (let [[_ p n] goal]
      (cond (sx/variable? p) deferred-est
            (sx/variable? n) (count (reads/as-stored-shape-lengths (:index kb) p))
            :else            1)))
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal _] (stored-length-answers kb goal))
  SupportingProver
  (support-functors [_] #{'storedTupleLength})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal _] (map #(vector % #{}) (stored-length-answers kb goal))))

;; ---- result types: what a function application is ------------------------------

(defn- result-type-exists-at?
  "Does the value `x` exist at `context` when `k` is an existence-bounded predicate there:
  does `context`'s time overlap `x`'s existence factors visible from `context`?  A `k` not
  existence-bounded at `context`, a KB storing no existence mark, and an application with
  no visible bound are unrestricted.  The view context's times come from `res/read-times`, so a
  slice nobody wrote into answers by its hint.  See docs/time.md, \"Reading a membership
  through the value's existence\"."
  [kb k x context]
  (or (not (existence/existence-marks-stored? kb))
      (empty? (existence/existence-bounded-positions kb k context))
      (existence/existence-visible? kb x context (res/read-times kb context context))))

(defn- result-type-goal?
  "Is `goal` `(k x)`, `k` a symbol and `x` a ground application of a named function, on
  a KB that declares a result type?"
  [kb goal]
  (and (sequential? goal) (= 2 (count goal))
       (let [[k x] goal]
         (and (symbol? k) (not (sx/variable? k))
              (not (contains? formula-heads k))
              (seq? x) (symbol? (first x)) (not (sx/variable? (first x)))
              (not (contains? formula-heads (first x)))
              (ground? x)
              (nat-read/any-result-declarations? kb)))))

(defn- result-type-support-handles
  "The `result` and `resultArg` declarations and `genl` routes answering `(k x)` at
  `context`."
  [kb k x context]
  (let [tx (reasoning/taxonomy kb)
        f  (if (sequential? x) (first x) x)
        rh (map first (res/matches-visible kb (list 'result f '?t) context))
        ar (when (sequential? x)
             (map first (res/matches-visible kb (list 'resultArg f '?n) context)))
        ts (nat-read/visible-result-types kb x context)
        gh (mapcat (fn [ty] (map first (tax/reach-support tx :genl ty k context))) ts)]
    (into (into #{} rh) (concat ar gh))))

(defrecord ResultTypeProver []              ; (k (F a…)) derived from F's declared result types
  Prover
  (applicable?  [_ kb goal _] (result-type-goal? kb goal))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :lookup)
  ;; 50, not 100: a function that declares no result is open-world, so an empty answer
  ;; is a contribution of none rather than a "no"
  (completeness [_ _ _ _] 50)
  (solve [_ kb [k x] context]
    (let [tax (reasoning/taxonomy kb)
          ts  (nat-read/visible-result-types kb x context)]
      (if (and (some #(tax/genl? tax % k context) ts)
               (result-type-exists-at? kb k x context))
        [{}] [])))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [this kb goal context]
    (let [[k x] goal]
      (map (fn [b] [b (result-type-support-handles kb k x context)])
           (solve this kb goal context)))))

;; ---- argN: a position inside a written formula --------------------------------

(defn- arg-position-goal?
  "Is `goal` `(argN term n formula)`?"
  [goal]
  (and (sequential? goal) (= 'argN (first goal)) (= 4 (count goal))))

(defn- arg-positions
  "The solutions of the goal `(argN term n formula)` derived from how the formula is written,
  as `[bindings handles]` pairs: one per position `i` of the compound, 0 its operator,
  whose element `e` matches `term` (a variable binds to `e`, any other term equals it) and
  whose `i` matches `n` the same way.  The compound is `formula` as written, or the form a
  quoted `formula` names (`quoted-form`): `(Quote x)` names `x`, and a reified constant
  names the form its `natFormula` statement quotes, whose handle every pair carries.  A
  variable at a position is a hole and answers nothing, so a variable operator answers no
  position 0, and an open formula answers the positions of the pattern as written rather
  than of its instances.  `[]` when the compound is not a non-empty one."
  [kb [_ term n formula] context]
  (let [[x hs] (if-let [[_ x hs] (quoted-form kb formula context)] [x hs] [formula []])]
    (if (and (sequential? x) (seq x))
      (into []
            (keep-indexed
             (fn [i e]
               (when (and (not (sx/variable? e))
                          (or (sx/variable? n) (= n i))
                          (or (sx/variable? term) (= term e)))
                 [(cond-> {}
                    (sx/variable? term) (assoc term e)
                    (sx/variable? n)    (assoc n i))
                  hs])))
            x)
      [])))

(defrecord ArgPositionProver []             ; (argN term n formula), derived from the formula
  Prover
  ;; Open in `formula` too, so the join planner reads `deferred-est` and binds the
  ;; formula first; `solve` answers nothing until it is bound.
  (applicable?  [_ _ goal _] (arg-position-goal? goal))
  (est-bindings [_ _ goal _]
    (let [f (nth goal 3)]
      (if (sequential? f) (count f) deferred-est)))
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context] (mapv first (arg-positions kb goal context)))
  SupportingProver
  ;; A formula written out, or quoted by a quoting function, rests on no statement: the
  ;; firing rests on the antecedent that bound it (`chain/solve-computed`).  A reified
  ;; constant rests on its `natFormula` statement.
  (support-functors [_] #{'argN})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal context] (arg-positions kb goal context)))

(defrecord EvaluatableFn [pred f arities result cost-tier complete]
  Prover
  ;; Two shapes, one record, split on whether `result` names an output slot: a *check*
  ;; predicate (no `result`, like `EvaluableProver`) and a *result-binding* function (an
  ;; output slot the value binds, like `EvaluateProver`).  `applicable?` matches the
  ;; functor and arity but **not** groundness — a join reaches an evaluatable with its
  ;; inputs still unbound, and refusing it there would drop the literal from the plan
  ;; rather than defer it; `est-bindings` is what carries the defer-me signal, and `solve`
  ;; is what holds the answer back until the inputs are ground.
  (applicable? [_ _ goal _]
    (and (sequential? goal) (= pred (first goal))
         (let [n (count (rest goal))]
           (if result
             (let [i (out-index result n)]
               (and (<= 0 i) (< i n) (or (empty? arities) (contains? arities (dec n)))))
             (or (empty? arities) (contains? arities n))))))
  (est-bindings [_ _ goal _]
    (let [args   (vec (rest goal))
          inputs (if result
                   (keep-indexed (fn [j a] (when (not= j (out-index result (count args))) a)) args)
                   args)]
      (if (every? ground? inputs) 1 deferred-est)))  ; a computed answer is one, or none
  (cost         [_ _ _ _] cost-tier)
  (completeness [_ _ _ _] complete)
  (solve [_ _ goal _]
    (let [args (vec (rest goal))]
      (if result
        (let [i      (out-index result (count args))
              out    (nth args i)
              inputs (keep-indexed (fn [j a] (when (not= j i) a)) args)]
          (if-not (every? ground? inputs)
            []                                    ; inputs not yet bound — nothing to compute
            ;; A thrown fn — arity, type, div-by-zero — means no solution, never as a
            ;; crash of the query, matching `EvaluateProver`'s `eval-fail` arm.
            (let [v (try (apply f inputs) (catch Exception _ ::fail))]
              (cond
                (= ::fail v) []
                (pvar? out)  [{out v}]
                :else        (if (= out v) [{}] [])))))
        (if (and (every? ground? args)
                 (try (boolean (apply f args)) (catch Exception _ false)))
          [{}] [])))))

(defn evaluatable
  "A `Prover` wrapping the plain Clojure fn `f` as the evaluatable predicate/function
  `pred`, the value `vaelii.core/add-evaluatable` registers.  It answers by computing, in
  one of two shapes:

  - **check** (no `:result`): `(pred a …)` holds when `f` applied to the ground arguments
    returns truthy.  Every argument must be ground.
  - **result-binding** (`:result` names an output slot): `(pred … ?out …)` binds `?out` to
    `(f <the other, ground arguments>)`; a ground output slot is checked.

  `opts`: `:result` (`:first`, `:last`, or a 0-based index, its presence selecting
  result-binding), `:arity` (the fn's input count, derived by reflection when omitted; a
  variadic fn needs it), `:cost` (`:lookup` by default) and `:completeness` (100 by
  default, still guarded by `sole-prover`; use 50 for a predicate a KB also stores facts
  under).  See docs/inference.md."
  ([pred f] (evaluatable pred f nil))
  ([pred f {:keys [result arity] cost-tier :cost complete :completeness
            :or {cost-tier :lookup complete 100}}]
   (->EvaluatableFn pred f
                    (cond (integer? arity) #{(long arity)}
                          (coll? arity)    (set (map long arity))
                          :else            (fn-arities f))
                    result cost-tier complete)))

(defn evaluatable-preds
  "The predicate functors a KB has registered as evaluatables through
  `vaelii.core/add-evaluatable` — the `EvaluatableFn` provers in its registry.  Forward
  chaining treats them as `sentex/deferred-predicates`: computed through the registry,
  never looked up as a stored fact.  Empty for a KB with none."
  [kb]
  (into #{} (comp (filter #(instance? EvaluatableFn %)) (map :pred)) (registry kb)))

(def ^:private temporal-distance-prover-class
  "The class name of `vaelii.impl.stp/TemporalDistanceProver`, which `provers` cannot
  require because `stp` requires `provers`.  `input-vars` scopes its two-instant reading
  to this built-in prover, not to a user prover registered on the functor."
  "vaelii.impl.stp.TemporalDistanceProver")

(defn- input-vars
  "The variables of `goal` prover `p` reads to compute an answer: every argument but an
  `EvaluatableFn`'s `:result` slot, `argN`'s formula, `temporalDistance`'s two instants
  on `TemporalDistanceProver`, `tightestStartBoundOf`'s first argument on
  `TightestStartBoundProver`, and every argument for any other prover.  The rest are the
  variables the answer binds."
  [p goal]
  (let [args (vec (rest goal))]
    (or (point-order/tightest-start-bound-input-vars p goal)
        (sx/form-variables
         (cond
           (and (instance? EvaluatableFn p) (:result p))
           (let [i (out-index (:result p) (count args))]
             (keep-indexed (fn [j a] (when (not= j i) a)) args))
           (and (instance? ArgPositionProver p) (arg-position-goal? goal)) [(nth goal 3)]
           (and (sequential? goal) (= 'temporalDistance (first goal))
                (= 4 (count goal))
                (= temporal-distance-prover-class (.getName (class p))))
           [(nth goal 1) (nth goal 2)]
           :else args)))))

(defn- deferred-reads
  "The variables of `goal` read (`input-vars`) by the provers among `ps` that report
  `deferred-est` for it, or nil when none of them does."
  [ps kb goal context]
  (when (sequential? goal)
    (when-let [ds (seq (filter #(= deferred-est (est-bindings % kb goal context)) ps))]
      (into #{} (mapcat #(input-vars % goal)) ds))))

(defn- est-under
  "The estimate `e` the applicable provers `ps` gave for `goal`, read with the variables in
  `bound` bound: `deferred-est` becomes 1 once `bound` holds every variable the provers
  reporting `deferred-est` read (`deferred-reads`), and is `e` otherwise.  So `plan/order`
  runs a computed literal once its inputs are bound."
  [e ps kb goal context bound]
  (let [reads (when (= deferred-est e) (deferred-reads ps kb goal context))]
    (if (and reads (every? (if (set? bound) bound (set bound)) reads)) 1 e)))

(defn evaluatable-est-override
  "An `:est-override` for `vaelii.impl.plan/order` that costs only `preds`, a KB's registered
  evaluatable functors, and returns nil for every other goal.  A goal costs what its
  `EvaluatableFn`'s `est-bindings` gives under the plan's bindings (`est-under`), so the
  binders run first.  Forward chaining plans with this.  Nil when `preds` is empty."
  [kb preds]
  (when (seq preds)
    (let [ps (filterv #(and (instance? EvaluatableFn %) (contains? preds (:pred %))) (registry kb))]
      (fn [goal bound]
        (when (and (sequential? goal) (seq goal) (contains? preds (first goal)))
          (let [app (filterv #(applicable? % kb goal '?ctx) ps)
                e   (cond (seq app)     (reduce max (map #(est-bindings % kb goal '?ctx) app))
                          (ground? goal) 1
                          :else          deferred-est)]
            (est-under e app kb goal '?ctx bound)))))))

;; ---- a prover built from plain fns (`vaelii.core/prover`) -----------------

(def ^:private fn-prover-readings
  "What each per-goal reading of a `fn-prover` must be, as `{key [what ok?]}`.  A constant
  is checked once, at construction; a fn's return is checked at each call."
  {:est-bindings ["a non-negative number" #(and (number? %) (not (neg? (double %))))]
   :cost         [(str "one of " (str/join ", " cost-tiers)) (set cost-tiers)]
   :completeness ["an integer from 0 to 100" #(and (integer? %) (<= 0 % 100))]})

(defn- fn-prover-refusal [k what v]
  (ex-info (str "prover " k " must be " what ", got " (pr-str v))
           {:type :unknown-option :mismatch :bad-value :option k :value v}))

(defn- a-fn? [x] (or (fn? x) (var? x)))

(defn- checked-reading [k v]
  (let [[what ok?] (fn-prover-readings k)]
    (if (ok? v) v (throw (fn-prover-refusal k what v)))))

(defn- fn-reading
  "The reading `r` gives for `goal`: `r` itself when it is a constant (a number or a cost
  keyword, checked at construction), else its return, checked."
  [k r kb goal context]
  (if (or (number? r) (keyword? r)) r (checked-reading k (r kb goal context))))

(defn- default-est
  "`est-bindings` for a spec that names none: one answer for a ground goal, `deferred-est`
  for an open one, so the join planner binds the arguments first."
  [_kb goal _context]
  (if (ground? goal) 1 deferred-est))

(defn- checked-bindings [b]
  (if (map? b) b (throw (fn-prover-refusal :solve "a seq of binding maps" b))))

(defn- checked-support-answer [a]
  (if (and (sequential? a) (= 2 (count a)) (map? (first a))
           (coll? (second a)) (every? integer? (second a)))
    a
    (throw (fn-prover-refusal :solve-with-support
                              (str "a seq of [bindings support] pairs, bindings a map and support"
                                   " a collection of sentex handles")
                              a))))

(defrecord FnProver [applicable-fn solve-fn est cost-of complete]
  Prover
  (applicable?  [_ kb goal context] (boolean (applicable-fn kb goal context)))
  (est-bindings [_ kb goal context] (fn-reading :est-bindings est kb goal context))
  (cost         [_ kb goal context] (fn-reading :cost cost-of kb goal context))
  (completeness [_ kb goal context] (fn-reading :completeness complete kb goal context))
  (solve [_ kb goal context] (map checked-bindings (solve-fn kb goal context))))

(defrecord SupportingFnProver [applicable-fn support-fn est cost-of complete functors sources]
  Prover
  (applicable?  [_ kb goal context] (boolean (applicable-fn kb goal context)))
  (est-bindings [_ kb goal context] (fn-reading :est-bindings est kb goal context))
  (cost         [_ kb goal context] (fn-reading :cost cost-of kb goal context))
  (completeness [_ kb goal context] (fn-reading :completeness complete kb goal context))
  ;; the bindings of `solve-with-support`, so the protocol's first obligation holds by
  ;; construction rather than by a second fn agreeing with the first
  (solve [this kb goal context] (map first (solve-with-support this kb goal context)))
  SupportingProver
  (support-functors [_] functors)
  (support-sources  [_] sources)
  (solve-with-support [_ kb goal context]
    (map checked-support-answer (support-fn kb goal context))))

(def ^:private fn-prover-keys
  "The keys `fn-prover` reads."
  #{:applicable? :solve :solve-with-support :support-functors :support-sources
    :est-bindings :cost :completeness})

(defn- check-symbol-set! [k v]
  (when-not (and (set? v) (every? symbol? v))
    (throw (fn-prover-refusal k "a set of predicate symbols" v))))

(defn fn-prover
  "The `Prover` `vaelii.core/prover` builds from `spec`, a map of plain fns and constants;
  the refusals and defaults are that fn's contract.  `:solve-with-support` builds a
  `SupportingFnProver`, `:solve` a `FnProver`.  Each answer is checked as it is realized."
  [spec]
  (opts/check! spec fn-prover-keys "prover"
               "A key nothing reads takes the default in silence.")
  (let [{app :applicable? sv :solve sws :solve-with-support fs :support-functors
         srcs :support-sources est :est-bindings c :cost done :completeness
         :or {est default-est c :compute done 50}} spec]
    (cond
      (nil? app)
      (throw (ex-info "prover needs :applicable?, a fn of [kb goal context]"
                      {:type :unknown-option :mismatch :missing-value :option :applicable?}))
      (not (a-fn? app))
      (throw (fn-prover-refusal :applicable? "a fn of [kb goal context]" app))
      (and sv sws)
      (throw (ex-info (str "prover takes :solve or :solve-with-support, not both: the solutions"
                           " of a supporting prover are the bindings of :solve-with-support")
                      {:type :unknown-option :mismatch :conflict
                       :unknown [:solve :solve-with-support]}))
      (not (or sv sws))
      (throw (ex-info "prover needs :solve or :solve-with-support, a fn of [kb goal context]"
                      {:type :unknown-option :mismatch :missing-value :option :solve}))
      (not (a-fn? (or sv sws)))
      (throw (fn-prover-refusal (if sv :solve :solve-with-support)
                                "a fn of [kb goal context]" (or sv sws))))
    (doseq [[k r] [[:est-bindings est] [:cost c] [:completeness done]]]
      (when-not (a-fn? r) (checked-reading k r)))
    (if sws
      (let [missing (filterv #(not (contains? spec %)) [:support-functors :support-sources])]
        (when (seq missing)
          (throw (ex-info (str "prover with :solve-with-support needs " (str/join " and " missing)
                               ": what it answers with support, and what it reads to answer")
                          {:type :unknown-option :mismatch :missing-companion :missing missing})))
        (check-symbol-set! :support-functors fs)
        (check-symbol-set! :support-sources srcs)
        (when (empty? fs)
          (throw (fn-prover-refusal :support-functors "a non-empty set of predicate symbols" fs)))
        (->SupportingFnProver app sws est c done fs srcs))
      (let [given (filterv #(contains? spec %) [:support-functors :support-sources])]
        (when (seq given)
          (throw (ex-info (str "prover reads " (str/join " and " given)
                               " only beside :solve-with-support")
                          {:type :unknown-option :mismatch :missing-companion
                           :missing [:solve-with-support]})))
        (->FnProver app sv est c done)))))

;; ---- quantity / measure comparison (measure-evaluating) --------------------
;; A measure is a structural NAT — `(QuantityFn N Unit)` or `(QuantityIntervalFn Lo Hi
;; Unit)` — whose magnitude and unit stay readable.  This prover normalizes two ground
;; measures against the `dimensionOf` / `conversionFactor` table and compares them.  It is
;; not the equality closure: `sameQuantity` is a computed result.  See docs/quantity.md.

(def measure-comparisons
  "The measure-comparison predicates `QuantityProver` answers — check-only over two
  ground measures, never stored (declared in `measure.txt`, computed here)."
  '#{sameQuantity quantityLessThan quantityGreaterThan
     quantityLessThanOrEqual quantityGreaterThanOrEqual measuresAgree})

(def ^:dynamic *quantity-tolerance*
  "Absolute tolerance for measure equality.  Cross-unit normalization multiplies by a
  stored (usually floating-point) factor, so exact `=` would make `5 Kilogram` and `5000
  Gram` unequal on a last-bit difference.  Two base magnitudes count as equal when they
  differ by at most this much, and strict `<` / `>` demand a gap wider than it.  Rebind
  for a coarser or finer policy; the rounding grid follows (`tolerance-scale`)."
  1e-9)

(defn measure?
  "Is `x` a ground measure term — `(QuantityFn N Unit)` or `(QuantityIntervalFn Lo Hi
  Unit)`, numeric magnitude(s) and a symbol unit?  A comparison is claimed only when both
  arguments are ground measures, so `(sameQuantity ?x M)` is refused, never enumerated.
  Public because every prover that reads a measure must agree on the question.

  A magnitude is a finite number: `##Inf` and `##NaN` taken as not-a-measure."
  [x]
  (let [num? (fn [n] (and (number? n) (Double/isFinite (double n))))]
    (and (sequential? x) (seq x)
         (case (first x)
           QuantityFn         (and (= 3 (count x)) (num? (nth x 1)) (symbol? (nth x 2)))
           QuantityIntervalFn (and (= 4 (count x)) (num? (nth x 1)) (num? (nth x 2))
                                   (symbol? (nth x 3)))
           false))))

(defn- table-read
  "One reading of the unit table: `[values handles]`, where `values` is the bindings of `ks`
  that every believed match of `pat` visible from `context` agrees on, nil when there is no
  match or two disagree, and `handles` names the declarations read.  Agreement and not the
  first match, since the first is handle order.  `ks` is a vector because a
  `conversionFactor` names a base and a factor that are one reading."
  [kb pat context ks]
  (let [ms (res/matches-visible kb pat context)
        vs (into #{} (map (fn [m] (mapv #(get (second m) %) ks))) ms)]
    (when (= 1 (count vs))
      [(first vs) (into #{} (map first) ms)])))

(def unit-table-predicates
  "The two predicates a measure is normalized through: what `normalize-quantity` reads, and
  what a measure comparison's conclusion rests on.  A prover's own source list, so a prover
  added through `add-prover` contributes its sources."
  '#{dimensionOf conversionFactor})

(defn normalize-quantity-with-support
  "Resolve a ground measure to `[[dimension lo-base hi-base] handles]`: its dimension and
  its magnitude bounds converted direct-to-base (one multiply, no chaining), with the
  declarations the conversion was read from.  A point has `lo-base = hi-base`.

  - Dimension is `(dimensionOf U ?d)`, or `U` itself when the unit declares none.
  - Base magnitude is `N × (conversionFactor U ?base ?factor)`, the factor defaulting to `1`.

  Both reads go through `table-read`, so a unit declared twice and differently falls back
  to being its own dimension and base."
  [kb measure context]
  (let [[lo hi unit] (case (first measure)
                       QuantityFn         (let [[_ n u] measure]   [n n u])
                       QuantityIntervalFn (let [[_ l h u] measure] [l h u]))
        [dv dh] (table-read kb (list 'dimensionOf unit '?dim) context '[?dim])
        [cv ch] (table-read kb (list 'conversionFactor unit '?base '?factor) context
                            '[?base ?factor])
        dim     (or (first dv) unit)
        factor  (let [f (second cv)] (if (number? f) f 1))]
    [[dim (* lo factor) (* hi factor)]
     (into (or dh #{}) (or ch #{}))]))

(defn normalize-quantity
  "`normalize-quantity-with-support`'s `[dimension lo-base hi-base]` alone, for a caller
  with no use for the declarations behind it."
  [kb measure context]
  (first (normalize-quantity-with-support kb measure context)))

;; ---- and the way back out ------------------------------------------------
;; `normalize-quantity` reads a measure in; these three write one back, in the base unit
;; read out of the same `conversionFactor` table, so nothing separate can disagree about
;; the unit the arithmetic happened in.

(defn base-unit-with-support
  "The base unit `unit` converts to, and the declaration that says so: `[base handles]`.
  The second argument of its `conversionFactor`, or `unit` itself when it declares none —
  the latter with empty support.  Exactly the unit `normalize-quantity`'s magnitudes come
  back in, because the two read one declaration through the same `table-read`."
  [kb unit context]
  (let [[v hs] (table-read kb (list 'conversionFactor unit '?base '?factor)
                           context '[?base ?factor])]
    (if-let [base (first v)] [base (or hs #{})] [unit #{}])))

(defn base-unit-of
  "`base-unit-with-support`'s unit alone, for a caller with no use for the declaration
  behind it."
  [kb unit context]
  (first (base-unit-with-support kb unit context)))

(defn measure-with-support
  "A ground measure as `[[[dimension base-unit] lo-base hi-base] handles]`:
  `normalize-quantity-with-support` with its dimension paired with the unit its magnitudes
  are in (`base-unit-with-support`), and the declarations of both reads.  Two measures
  compare only under one `[dimension base-unit]` key."
  [kb measure context]
  (let [[[dim lo hi] nsup] (normalize-quantity-with-support kb measure context)
        [base bsup]        (base-unit-with-support kb (last measure) context)]
    [[[dim base] lo hi] (into nsup bsup)]))

(defn- tolerance-scale
  "The decimal scale the tolerance grid sits on — the places `*quantity-tolerance*`
  distinguishes, `-⌊log₁₀ tol⌋`: 9 at the shipped `1e-9`, 3 under a `1e-3` rebinding.
  Derived rather than fixed, so the grid and the comparisons stay one policy.  Clamped to
  `[0, 18]`."
  ^long []
  (let [t (double *quantity-tolerance*)]
    (if (pos? t)
      (min 18 (max 0 (- (long (Math/floor (Math/log10 t))))))
      18)))

(defn round-magnitude
  "Snap a computed magnitude to the tolerance grid, and hand back a long when what is left
  is a whole number.  A sum of converted magnitudes carries float noise that would render
  as `2.5000000000000004`, and a rendered `(QuantityFn 9000.0 Second)` is not `=` to the
  `(QuantityFn 9000 Second)` a caller would write.  The grid is `tolerance-scale`'s."
  [x]
  (let [b (-> (BigDecimal/valueOf (double x))
              (.setScale (int (tolerance-scale)) java.math.RoundingMode/HALF_UP)
              (.stripTrailingZeros))]
    (if (and (<= (.scale b) 0) (< (.precision b) 19))
      (.longValue b)
      (.doubleValue b))))

(defn render-quantity
  "The measure the bounds `[lo hi]` in `unit` denote: a **point** when they coincide, an
  **interval** when they do not, so a computed answer never claims a precision it lacks."
  [lo hi unit]
  (let [lo* (round-magnitude lo)
        hi* (round-magnitude hi)]
    (if (<= (abs (- lo* hi*)) *quantity-tolerance*)
      (list 'QuantityFn lo* unit)
      (list 'QuantityIntervalFn lo* hi* unit))))

(defn q=
  "Are two base magnitudes equal within `*quantity-tolerance*`?  Exact `=` would make one
  sum unequal to itself written in another unit.  `duration`'s bound checks call it."
  [a b]
  (<= (abs (- a b)) *quantity-tolerance*))
(defn- q<  [a b] (< a (- b *quantity-tolerance*)))
(defn- q>  [a b] (> a (+ b *quantity-tolerance*)))
(defn- q<= [a b] (<= a (+ b *quantity-tolerance*)))
(defn- q>= [a b] (>= a (- b *quantity-tolerance*)))

(defn- measures-hold?
  "Does comparison `pred` hold between two measures `[key lo hi]`?  The interval reading is
  **necessary**: the comparison holds only when it holds of every point of each interval.
  `measuresAgree` is the one possible reading: the two intervals meet.  A key mismatch
  yields nil (the goal fails); it never throws."
  [pred [d1 lo1 hi1] [d2 lo2 hi2]]
  (when (= d1 d2)
    (case pred
      sameQuantity               (and (q= lo1 lo2) (q= hi1 hi2))
      measuresAgree              (and (q<= lo1 hi2) (q<= lo2 hi1))
      quantityLessThan           (q< hi1 lo2)
      quantityGreaterThan        (q> lo1 hi2)
      quantityLessThanOrEqual    (q<= hi1 lo2)
      quantityGreaterThanOrEqual (q>= lo1 hi2)
      nil)))

(defn measures-agree?
  "Can the ground measures `a` and `b` denote one magnitude, read at `context`: both
  measures, normalized under one `[dimension base-unit]` key, with bounds that meet within
  `*quantity-tolerance*`.  False for anything that is not a measure.  The functional check
  and the tuple placement read it (docs/quantity.md)."
  [kb a b context]
  (boolean
   (when (and (measure? a) (measure? b))
     (measures-hold? 'measuresAgree
                     (first (measure-with-support kb a context))
                     (first (measure-with-support kb b context))))))

(defrecord QuantityProver []                     ; measure comparison over the unit table
  Prover
  (applicable? [_ _ goal _]
    (and (binary? goal) (contains? measure-comparisons (first goal))
         (measure? (nth goal 1)) (measure? (nth goal 2))))
  (est-bindings [_ _ _ _] 1)                     ; a ground test: it holds or it does not
  (cost         [_ _ _ _] :lookup)               ; a couple of table reads + arithmetic
  ;; Authoritative: a measure comparison is never a stored fact, so the unit table
  ;; contains every answer there is.
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (let [[pred a b] goal]
      (if (measures-hold? pred
                          (first (measure-with-support kb a context))
                          (first (measure-with-support kb b context)))
        [{}] [])))

  SupportingProver
  (support-functors [_] measure-comparisons)
  ;; The unit table, and nothing else: the measure terms are already in the firing's
  ;; antecedents, and only the conversion behind them is read from somewhere no antecedent
  ;; names.
  (support-sources [_] unit-table-predicates)
  (solve-with-support [_ kb goal context]
    ;; Both normalizations are read whichever way the comparison goes, so the support is
    ;; the union: a comparison across two units rests on both rows, and retracting either
    ;; is what un-holds it.
    (let [[pred a b] goal
          [na sa] (measure-with-support kb a context)
          [nb sb] (measure-with-support kb b context)]
      (if (measures-hold? pred na nb) [[{} (into sa sb)]] []))))

(defn- eval-term?
  "Is `t` a ground expression the `evaluate` prover reduces — a compound whose head is one
  of `eval-ops`?"
  [t]
  (and (sequential? t) (seq t) (contains? eval-ops (first t)) (ground? t)))

(defn- multiset-eq?
  "Are `xs` and `ys` equal as multisets under `eq`, matching each element to one equal
  element on the other side?  Used for a multiset's items; structures are small, and the
  backtracking is over equal candidates only."
  [eq xs ys]
  (let [xs (vec xs) ys (vec ys)]
    (if (not= (count xs) (count ys))
      false
      (letfn [(go [i ys]
                (if (= i (count xs))
                  true
                  (some (fn [j]
                          (when (eq (nth xs i) (nth ys j))
                            (go (inc i) (into (subvec ys 0 j) (subvec ys (inc j))))))
                        (range (count ys)))))]
        (go 0 ys)))))

(defn- set-eq?
  "Do `xs` and `ys` name the same set under `eq`: every element of either side equals one
  element of the other, ignoring repeats?  A map's entries are `EntryFn` compounds compared
  by `eq`."
  [eq xs ys]
  (and (every? (fn [x] (some #(eq x %) ys)) xs)
       (every? (fn [y] (some #(eq % y) xs)) ys)))

(defn- structure-values-equal?
  "Do structure terms `x` and `y` of the same `kind` hold equal items under `eq`?  A list
  compares positionally; a multiset compares as a multiset under `eq`; a set and a map
  compare as sets under `eq`, a map's entries being `EntryFn` compounds compared by the
  recursive equality."
  [kb kind x y eq]
  (let [xs (structure-items kb kind x)
        ys (structure-items kb kind y)]
    (case kind
      :list     (and (= (count xs) (count ys)) (every? true? (map eq xs ys)))
      :multiset (multiset-eq? eq xs ys)
      (:set :map) (set-eq? eq xs ys))))

(defn- computed-terms-equal?
  "Do ground terms `a` and `b` denote the same value under the compute provers in
  `context`?  Measures compare by `sameQuantity`'s normalized bounds, ground arithmetic
  expressions by `evaluate`, structure terms by their canonical items compared in
  `context`'s equality, and any other compound by its functor and arguments recursively.
  Each side first takes the view context's normal form (congruence, then the visible ground
  rewrite rules), so the compute comparison applies to the terms the rules leave.
  `docs/equality.md`, \"Equality over structural NAT and evaluated functions\"."
  [kb context a b]
  (let [vis   (res/visible-supporter-fn kb context)
        rules (res/rewrite-rules-in kb vis)
        ac    (res/ac-operators-in kb vis)
        nf    (fn [t] (rewrite/normalize rules (res/representative-term kb vis t) nil ac))
        memo  (volatile! {})]
    (letfn [(eq [x y]
              (if (and (not (sequential? x)) (not (sequential? y)))
                (= x y)
                (let [[x y] (if (and (sequential? x) (sequential? y) (pos? (sx/cmp-term x y)))
                              [y x] [x y])
                      k [x y]]
                  (if-let [v (get @memo k)]
                    v
                    (let [x (nf x)
                          y (nf y)
                          r (cond
                              (= x y) true
                              (and (measure? x) (measure? y))
                              (boolean
                               (measures-hold? 'sameQuantity
                                               (first (measure-with-support kb x context))
                                               (first (measure-with-support kb y context))))
                              (or (eval-term? x) (eval-term? y))
                              (let [vx (eval-expr x) vy (eval-expr y)]
                                (and (not= vx eval-fail) (not= vy eval-fail) (= vx vy)))
                              (and (structure-kind x) (structure-kind y))
                              (let [kx (structure-kind x)]
                                (and (= kx (structure-kind y))
                                     (structure-values-equal? kb kx x y eq)))
                              (and (sequential? x) (sequential? y))
                              (and (= (first x) (first y)) (= (count x) (count y))
                                   (every? true? (map eq (rest x) (rest y))))
                              :else false)]
                      (vswap! memo assoc k r)
                      r)))))]
      (eq a b))))

;; ---- negation as failure: unknown / thereExists / forall / closed extents ----
;; Each runs its argument through the registry and is ground/closed only.  See
;; docs/naf.md.

(defn- conjunct-computed?
  "Is conjunct `c` computed (a nested `(unknown …)`, an evaluable, an aggregate) rather
  than matched?"
  [c]
  (or (sx/unknown? c) (sx/deferred-literal? c)))

(defn- planned-conjuncts
  "`conjuncts` in an order every computed conjunct can run in, given the variables
  `bound` at entry: each computed one, and each literal the predicate `tests` holds of,
  placed once the variables it reads are bound, matched conjuncts keeping their canonical
  order.  A conjunct nothing can make ready is placed anyway, not dropped;
  `sentex/check-naf-closed` refuses such a rule (docs/naf.md)."
  [conjuncts bound tests reads]
  (loop [pending (vec conjuncts) bound (set bound) out []]
    (if (empty? pending)
      out
      (let [i (or (some (fn [i] (let [c (nth pending i)]   ; `some`, not a chunked seq
                                  (when (or (every? bound (sx/deferred-input-vars c bound))
                                            (not (or (conjunct-computed? c) (tests c)))
                                            (and (tests c) (some->> (reads c) (every? bound))))
                                    i)))
                        (range (count pending)))
                  0)
            c (nth pending i)]
        (recur (into (subvec pending 0 i) (subvec pending (inc i)))
               (into bound (concat (sx/free-vars c) (sx/deferred-output-vars c bound)))
               (conj out c))))))

(defn conjunction-solutions
  "Lazy solutions of the conjunctive level-6 body `conjuncts`, extending `bindings`, in
  `context`: the one joined evaluator `unknown`, `thereExists`, `exceptWhen` and an
  aggregate's census read.  Each conjunct, in `planned-conjuncts` order, is substituted
  with what the conjuncts before it bound, put in `norm`'s normal form when `norm` is
  non-nil, and run through the registry.  Lazy throughout, so a caller taking one solution
  enumerates no extent (docs/naf.md)."
  ([kb conjuncts bindings context] (conjunction-solutions kb conjuncts bindings context nil))
  ([kb conjuncts bindings context norm]
   (let [pv      (registry kb)
         open?   (fn [c] (some #(not (contains? bindings %)) (sx/free-vars c)))
         waiting (some-fn (set (rules/closed-extent-antecedents (reasoning/taxonomy kb) conjuncts))
                          (memoize #(and (not (conjunct-computed? %)) (open? %)
                                         (= deferred-est (est-goal kb (res/substitute % bindings) context)))))
         reads   (memoize #(let [g (res/substitute % bindings)]
                             (deferred-reads (applicable-provers kb pv g context) kb g context)))]
     (reduce (fn [sols c]
               (res/lazy-mapcat
                (fn [b]
                  (let [g0 (sx/canon (res/substitute c b))
                        g  (if norm (sx/canon (norm g0)) g0)]
                    (map #(merge b %) (solve-goal-with kb pv g context))))
                sols))
             [bindings]
             (planned-conjuncts conjuncts (keys bindings) waiting reads)))))

(defn conjunction-derivable?
  "Does the conjunctive level-6 body `conjuncts` have a solution under `bindings` in
  `context`?  An empty conjunction has none."
  ([kb conjuncts bindings context] (conjunction-derivable? kb conjuncts bindings context nil))
  ([kb conjuncts bindings context norm]
   (boolean (and (seq conjuncts)
                 (seq (take 1 (conjunction-solutions kb conjuncts bindings context norm)))))))

(defrecord UnknownProver []
  Prover
  (applicable?  [_ _ goal _] (and (sx/unknown? goal) (empty? (sx/free-vars goal))))
  (est-bindings [_ _ _ _] 1)                    ; a ground test: it holds or it does not
  ;; a bounded level-6 subquery (no backchaining), so at worst a closure, never a search
  (cost         [_ _ _ _] :compute)
  ;; authoritative: `unknown` is not assertible, so no other prover holds a claim on it
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (if-let [p (backed-in-formula kb (second goal) context)]
      (throw (backed-closed-world p goal context))
      (if (as-guard #(conjunction-derivable? kb (sx/naf-query-conjuncts goal) {} context))
        []                                          ; S is derivable → (unknown S) fails
        [{}]))))                                    ; S is not derivable → (unknown S) holds

(defrecord ThereExistsProver []
  Prover
  (applicable?  [_ _ goal _] (and (sx/there-exists? goal) (empty? (sx/free-vars goal))))
  (est-bindings [_ _ _ _] 1)                    ; an existence check: one answer or none
  (cost         [_ _ _ _] :compute)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    ;; any solution of the joined body suffices; the binder is projected out
    (if (conjunction-derivable? kb (sx/conjuncts (nth goal 2)) {} context)
      [{}]
      [])))

(defn- stored-sentence-answers
  "`[bindings handle]` for every stored sentence `(stored S)` matches at `context`."
  [kb goal context]
  (if-not (sequential? (second goal))
    []
    (let [own (rules/stored-read-key (second goal))]
      (for [[h b] (res/matches-visible kb (second goal) context)
            :when (or (nil? own)
                      (= own (rules/antecedent-key (:sentence (p/get-sentex (:records kb) h)))))]
        [b h]))))

(defrecord StoredSentenceProver []
  Prover
  (applicable?  [_ _ goal _] (sx/stored-sentence? goal))
  (est-bindings [_ kb goal _] (est-by-functor kb (second goal)))
  (cost         [_ _ _ _] :lookup)
  (completeness [_ _ _ _] 100) ; `stored` is not assertible, and the store is all it reads
  (solve [_ kb goal context]
    (map first (stored-sentence-answers kb goal context)))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal context]
    (map (fn [[b h]] [b #{h}]) (stored-sentence-answers kb goal context))))

(defrecord MonotonicReadProver []
  Prover
  (applicable?  [_ _ goal _] (sx/monotonic-read? goal))
  (est-bindings [_ kb goal _] (est-by-functor kb (second goal)))
  (cost         [_ _ _ _] :compute)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (if-not (sequential? (second goal))
      []
      (let [[_ a b] (second goal)
            tx      (reasoning/taxonomy kb)
            cls     (res/holding-class kb)
            up      #(first (tax/contrapositive-closure tx % context cls))
            ground  sx/ground-term?]
        (cond
          (and (ground a) (ground b))       (if (contains? (up a) b) [{}] [])
          (and (ground a) (sx/variable? b)) (for [y (sort nm/compare-form (up a))] {b y})
          (and (sx/variable? a) (ground b)) (for [x (sort nm/compare-form (tax/specs tx b context))
                                                  :when (contains? (up x) b)]
                                              {a x})
          :else                             [])))))

(defn closed-extent?
  "Is `pred`'s believed extent declared **complete** as read from `context` — is
  `(closed_extent_predicate pred)` visible up its `genlCx` ancestor set?  See
  docs/naf.md, \"A closed extent\"."
  [kb pred context]
  (and (symbol? pred) (tax/has-prop? (reasoning/taxonomy kb) :closed-extent pred context)))

(defn- arg-grant-covers?
  "Does a `closedExtentForArg` grant taken as the bindings `b` of `?n` and `?v` cover
  `sentence`: is argument `?n` of it ground and equal to `?v`?"
  [sentence b]
  (let [n (get b '?n)]
    (and (integer? n) (pos? n) (< n (count sentence))
         (let [arg (nth sentence n)]
           (and (empty? (sx/free-vars arg)) (= arg (get b '?v)))))))

(defn closed-extent-for-arg?
  "Is the believed extent of `sentence`'s predicate declared **complete for this
  sentence** as read from `context` — is a `(closedExtentForArg P n v)` visible whose
  position `n` in `sentence` is ground and equal to `v`?  The taxonomy prop
  `:closed-extent-arg` is the presence check."
  [kb sentence context]
  (let [pred (nm/functor sentence)]
    (boolean
     (and (symbol? pred)
          (tax/has-prop? (reasoning/taxonomy kb) :closed-extent-arg pred context)
          (some (fn [[_ b]] (arg-grant-covers? sentence b))
                (res/matches-visible kb (list 'closedExtentForArg pred '?n '?v) context))))))

(defn closed-extent-for?
  "Is `sentence`'s believed extent declared complete from `context` — by a
  `closed_extent_predicate` grant on its predicate, or by a `closedExtentForArg` grant
  whose position and value the sentence matches?"
  [kb sentence context]
  (or (closed-extent? kb (nm/functor sentence) context)
      (closed-extent-for-arg? kb sentence context)))

(def ^:private closed-extent-grant-functors
  '#{closed_extent_predicate closedExtentForArg
     closedExtentForArg1 closedExtentForArg2 closedExtentForArg3
     closedExtentForArg4 closedExtentForArg5})

(defn backed-closed-extent-problem
  "The refusal map for a closed-extent grant `sentence` on a predicate a registered
  `BackingProver` backs at `context`, or nil.  Closed-world negation is refused over a
  backed predicate."
  [kb sentence context]
  (when (and (sequential? sentence)
             (contains? closed-extent-grant-functors (nm/functor sentence)))
    (let [pred (second sentence)]
      (when (backed-predicate? kb pred context)
        {:type :backed-closed-world :sentence sentence :context context :predicate pred
         :message (str "closed-world negation is refused over " pred ": a registered"
                       " prover backs it from a source the KB does not store")}))))

(defn check-backed-grant!
  "Throw `:backed-closed-world` when `sentence` is a closed-extent grant on a predicate a
  registered `BackingProver` backs at `context`."
  [kb sentence context]
  (when-let [{:keys [predicate]} (backed-closed-extent-problem kb sentence context)]
    (throw (backed-closed-world predicate sentence context))))

(defrecord ClosedExtentProver []
  Prover
  ;; `(not (P a …))` where P's extent is declared complete from here, whole or for the
  ;; value one argument holds.  Ground only, for `unknown`'s reason: an open
  ;; `(not (P ?x))` is a search over the domain's complement.
  (applicable?  [_ kb goal context]
    (and (rules/negative-literal? goal)
         (empty? (sx/free-vars goal))
         (not (backed-predicate? kb (nm/functor (second goal)) context))
         (closed-extent-for? kb (second goal) context)))
  (est-bindings [_ _ _ _] 1)                    ; a ground test: it holds or it does not
  ;; a bounded level-6 subquery on the positive goal, so at worst a closure
  (cost         [_ _ _ _] :compute)
  ;; partial: FactProver answers a stored `(not (P a))`, and the union dedups
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    ;; the extent is complete, so no positive answer *is* the negative answer
    (if (seq (take 1 (solve-goal-with kb (registry kb) (second goal) context)))
      []
      [{}])))

(defrecord ForallProver []
  Prover
  (applicable?  [_ _ goal _] (and (sx/forall? goal) (empty? (sx/free-vars goal))))
  (est-bindings [_ _ _ _] 1)                    ; a closed test: it holds or it does not
  (cost         [_ _ _ _] :compute)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    ;; the desugared nested NAF, handed back to the registry (docs/naf.md)
    (solve-goal-with kb (registry kb) (sx/desugar-forall-literal goal) context)))

(defrecord ContextPartsProver []
  Prover
  (applicable? [_ _ goal _]
    (and (sequential? goal) (ground? (second goal))
         (case (first goal)
           (cxMonadOf cxTimeOf) (= 3 (count goal))
           false)))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :compute)
  (completeness [_ _ _ _] 100)
  (solve [_ kb goal context]
    (let [[p c v] goal]
      (keep #(res/unify v % {})
            (if (= 'cxMonadOf p) [(monad-of kb c)] (cx-time-of kb c context))))))

(def ^:private slice-orders
  "The time orders `SliceOrderProver` answers, each with the type both its times take:
  `subtimeOf` relates two times, `subintervalOf` two `time_interval`s."
  '{subtimeOf time, subintervalOf time_interval})

(defn- slices-at
  "Each `[k m]`, a slice `k` whose `natFormula` expression is `(CxTimeFn m t)` with `m` a
  monad, in content order."
  [kb t]
  (->> (res/matches-visible kb (list 'natFormula '?k (list 'CxTimeFn '?m t)) sx/root-context)
       (keep (fn [[_ b]] (let [m (get b '?m)] (when (= m (monad-of kb m)) [(get b '?k) m]))))
       distinct
       (nm/sort-by-content-key identity)))

(defn- slice-order-answers
  "The times `t` ordered against `x` because a slice at `x` sees (`up?`), or is seen by, a
  slice of the same monad at `t`, each of `R`'s type `typed?` accepts."
  [kb x up? typed?]
  (let [tx (reasoning/taxonomy kb)]
    (->> (for [[k m] (slices-at kb x)
               c     ((if up? tax/context-up tax/context-down) tx k)
               :let  [[m' t] (when (not= c k) (slice-parts kb c))]
               :when (and (= m m') (some? t))]
           t)
         distinct (filter typed?) (nm/sort-by-content-key identity))))

(defrecord SliceOrderProver []
  Prover
  (applicable? [_ kb goal _]
    (and (sequential? goal) (= 3 (count goal)) (contains? slice-orders (first goal))
         (or (ground? (second goal)) (ground? (nth goal 2)))
         (pos? (reads/stored-count-with-functor (:index kb) 'natFormula))))
  (est-bindings [_ kb [_ a b] _]
    (if (and (ground? a) (ground? b)) 1 (count (slices-at kb (if (ground? a) a b)))))
  (cost         [_ _ _ _] :compute)
  (completeness [_ _ _ _] 50)
  (solve [_ kb [r a b] context]
    (let [typed? #(conjunction-derivable? kb [(list (slice-orders r) %)] {} context)]
      (cond
        (not (typed? (if (ground? a) a b))) []
        (ground? b) (if (ground? a)
                      (if (some #{b} (slice-order-answers kb a true typed?)) [{}] [])
                      (map (fn [t] {a t}) (slice-order-answers kb b false typed?)))
        :else       (map (fn [t] {b t}) (slice-order-answers kb a true typed?))))))

(defrecord ForeverProver []
  Prover
  (applicable? [_ _ goal _] (forever-goal? goal))
  (est-bindings [_ kb goal _]
    (let [[p a b] goal]
      (if (ground? (if (= 'subintervalOf p) a b))
        1
        (reads/stored-count-with-functor (:index kb) (if (= 'subintervalOf p) 'time_interval 'time_point)))))
  (cost         [_ _ _ _] :compute)
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    (let [[p a b] goal
          [member forever] (if (= 'subintervalOf p) [(list 'time_interval a) b] [(list 'time_point b) a])]
      (when-let [b0 (res/unify forever 'Forever {})]
        (conjunction-solutions kb [(res/substitute member b0)] b0 context)))))

;; ---- evaluative defnSufficient: prove membership by evaluating the condition ----
;; A `(defnSufficient Coll C)` whose condition is built from computed predicates alone
;; derives no member forward, since its companion rule (`sentex/defn-companion-rules`)
;; fires only when a stored conjunct binds the member.  On `(Coll a)` this prover
;; substitutes `a` for the member and asks whether the condition holds through the
;; registry (`conjunction-derivable?`, level 6, no backchaining).  It augments the fact
;; prover and the forward rule (completeness 50).  Positive membership descends to a
;; spec's sufficient over `tax/specs`; a failing necessary of a strict genl fast-fails the
;; query (`genl-necessary-fails?`).

(def ^:private ^:dynamic *defn-stack*
  "The collections a defn prover solve is already inside — the re-entry guard shared by the
  positive and negative walks, so a self-referential condition cannot recur without end.
  Level-6 has no depth guard of its own, so the re-entry is bounded here."
  #{})

(defn- defn-conditions
  "The conditions of every visible `(pred coll C)` for the definitional relation `pred`
  (`defnSufficient` / `defnNecessary`), from `context` — the member still named by
  `sx/defn-member-var`.  Lazy, so a `take 1` probe stops at the first."
  [kb pred coll context]
  (keep #(get (second %) '?cond)
        (res/matches-visible kb (list pred coll '?cond) context)))

(defn- condition-holds?
  "Does the defn condition `cond` hold for `member`, evaluated through the registry
  (level-6, no backchaining)?  **Two-valued**: a condition that is not derivable is false.
  `held`, a volatile map one walk shares across its conditions, answers each ground
  conjunct once."
  ([kb cond member context] (condition-holds? kb cond member context nil))
  ([kb cond member context held]
   (let [cs (sx/conjuncts (res/substitute cond {sx/defn-member-var member}))]
     (if (and held (seq cs) (every? #(empty? (sx/free-vars %)) cs))
       (every? (fn [c]
                 (let [g (sx/canon c)]
                   (if-some [r (get @held g)]
                     r
                     (let [r (boolean (seq (take 1 (solve-goal-with kb (registry kb) g context))))]
                       (vswap! held assoc g r)
                       r))))
               cs)
       (conjunction-derivable? kb cs {} context)))))

;; ---- applicability checks: is a defn even in reach, without the per-node walk? ---
;; Both defn provers ship in the default registry, so their `applicable?` runs on every
;; ground unary goal.  Two cheaper questions decide it than a `tax/specs`/`tax/genls` walk:
;; first "is there any such defn fact at all" (one functor count), then "is any of the few
;; declaring collections in the subsumption relation to `coll`" (a `tax/genl?` per
;; declarer).  Each is equivalent to the walk's emptiness test but bounded by the
;; declarations, not the taxonomy.

(defn- has-defn-fact?
  "O(1): does the store hold any `pred` (`defnSufficient` / `defnNecessary`) fact?  The
  pre-filter the applicability checks and the negative fast-fail share, so a defn-free KB
  answers before any taxonomy read."
  [kb pred]
  (pos? (reads/stored-count-with-functor (:index kb) pred)))

(defn- defn-declaring-colls
  "The collections carrying a visible `(pred coll _)` declaration, from `context` — the
  arg0 of each such fact.  One per declaration, so a small set even under a full
  ontology.  Memoized for one question on `[pred context]`."
  [kb pred context]
  (inherit/memoized [:vaelii.impl.provers/defn-declaring-colls pred context]
                    #(into #{} (keep (fn [[_ b _]] (get b '?coll)))
                           (res/matches-visible kb (list pred '?coll '?cond) context))))

(defn- spec-carries-sufficient?
  "Does `coll`'s reflexive spec ancestor set carry a visible defnSufficient — the
  `DefnSufficientProver` applicability test, without the per-spec walk?  A declaring
  collection is a spec of `coll` exactly when it is `coll` or a subtype of it, so a
  `tax/genl?` per declaring collection decides it."
  [kb coll context]
  (inherit/memoized [:vaelii.impl.provers/spec-carries-sufficient coll context]
                    (fn []
                      (and (has-defn-fact? kb 'defnSufficient)
                           (let [tx (reasoning/taxonomy kb)]
                             (boolean (some (fn [d] (or (= d coll) (tax/genl? tx d coll context)))
                                            (defn-declaring-colls kb 'defnSufficient context))))))))

(defn- genl-carries-necessary?
  "Does `coll`'s reflexive genl ancestor set carry a visible defnNecessary — the
  `DefnNecessaryNegationProver` applicability test?  A declaring collection is a genl of
  `coll` exactly when it is `coll` or a supertype of it."
  [kb coll context]
  (inherit/memoized [:vaelii.impl.provers/genl-carries-necessary coll context]
                    (fn []
                      (and (has-defn-fact? kb 'defnNecessary)
                           (let [tx (reasoning/taxonomy kb)]
                             (boolean (some (fn [d] (or (= d coll) (tax/genl? tx coll d context)))
                                            (defn-declaring-colls kb 'defnNecessary context))))))))

(defn- spec-sufficient-conditions
  "Every defnSufficient condition in `coll`'s spec ancestor set (reflexive `tax/specs`),
  lazily — `coll`'s own and every spec's."
  [kb coll context]
  (mapcat #(defn-conditions kb 'defnSufficient % context)
          (tax/specs (reasoning/taxonomy kb) coll context)))

(defn- most-general-first
  "`colls` ordered most-general-first — a linear extension of the genl partial order, so an
  ancestor is checked before any descendant.  The key is the ancestor count, with a
  printed-term tie-break."
  [tx context colls]
  (sort-by (fn [c] [(count (tax/genls tx c context)) (nm/print-key c)]) colls))

(defn- genl-necessary-fails?
  "Does some necessary of a **strict** genl of `coll` fail for `member` — the positive
  query's fast-fail?  Walks the strict genls that declare a necessary, most-general-first,
  and stops at the first failing one.  Strict, because a collection's own necessary does
  not veto its own sufficient; the ancestor set is a set, so a defn reachable by two genl
  paths is checked once."
  [kb coll member context held]
  (and (has-defn-fact? kb 'defnNecessary)
       (let [tx        (reasoning/taxonomy kb)
             ancestors (filter #(and (not= % coll) (tax/genl? tx coll % context))
                               (defn-declaring-colls kb 'defnNecessary context))]
         (boolean
          (some (fn [g]
                  (some (fn [c] (not (condition-holds? kb c member context held)))
                        (defn-conditions kb 'defnNecessary g context)))
                (most-general-first tx context ancestors))))))

(defrecord DefnSufficientProver []
  Prover
  ;; A ground unary membership goal `(Coll a)` for a `Coll` whose spec ancestor set carries a
  ;; visible defnSufficient.  Ground because the condition is evaluated against the member:
  ;; an open `(Coll ?x)` would ask a computed condition to enumerate its members.
  (applicable? [_ kb goal context]
    (and (sequential? goal)
         (symbol? (first goal))
         (not (contains? formula-heads (first goal)))
         (= 1 (count (rest goal)))
         (ground? goal)
         (not (contains? *defn-stack* (first goal)))
         (spec-carries-sufficient? kb (first goal) context)))
  (est-bindings [_ _ _ _] 1)                    ; a ground membership test: it holds or not
  (cost         [_ _ _ _] :compute)             ; a bounded level-6 subquery, at worst a closure
  ;; Augments `FactProver` and the forward defn rule rather than replacing them; the union
  ;; dedups, so it carries the stored path and adds the computed one.
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    (let [coll   (first goal)
          member (second goal)
          held   (volatile! {})]
      (binding [*defn-stack* (conj *defn-stack* coll)]
        ;; Fast-fail FIRST (short-circuit `or`), so a failing genl-necessary rejects
        ;; without the sufficient ever being evaluated — a pure speedup on a consistent KB.
        (if (or (genl-necessary-fails? kb coll member context held)
                (not (some (fn [c] (condition-holds? kb c member context held))
                           (spec-sufficient-conditions kb coll context))))
          []
          [{}])))))

;; ---- negated defn checks: (not (coll x)) via a FAILING necessary (the converse) --------
;; The converse of the positive walk: `(not (Coll x))` is provable iff a defnNecessary
;; fails for `x` — `Coll`'s own or any genl's.  This is not closed-world negation as
;; failure: it never fires because `(Coll x)` cannot be proved, only on a necessary that
;; positively fails.  A `Coll` with no necessary in its ancestor set makes this prover
;; inapplicable.

(defn- ancestor-necessary-conditions
  "Every defnNecessary condition in `coll`'s **reflexive** genl ancestor set (`tax/genls`),
  lazily — `coll`'s own and every genl's.  Reflexive because a collection's own failing
  necessary is a sound negative witness."
  [kb coll context]
  (mapcat #(defn-conditions kb 'defnNecessary % context)
          (tax/genls (reasoning/taxonomy kb) coll context)))

;; ---- what a :monotonic definition decides about a literal value ---------------
;; A `:monotonic` defn over evaluable conditions states the kind a type's members are, so
;; it decides a literal value first: docs/defns.md, "A definition decides a literal value
;; at the argument check".

(defn- value-defn-matches
  "The visible `(f coll ?cond)` matches of `pred` (`defnSufficient` / `defnNecessary`) and
  of `defnIff`, which states both, from `context`, lazily."
  [kb pred coll context]
  (mapcat #(res/matches-visible kb (list % coll '?cond) context) [pred 'defnIff]))

(defn- value-defn-stored?
  "O(1): does the store hold any `defnSufficient`, `defnNecessary` or `defnIff` fact?"
  [kb]
  (boolean (some #(pos? (reads/stored-count-with-functor (:index kb) %))
                 '[defnSufficient defnNecessary defnIff])))

(defn- value-defn-colls
  "The collections a visible `pred` or `defnIff` definition names, from `context`."
  [kb pred context]
  (into #{} (keep #(get (second %) '?coll)) (value-defn-matches kb pred '?coll context)))

(defn- monotonic-conditions
  "The conditions of the visible `:monotonic` definitions stating a `pred` condition on
  `coll`, from `context`; a `:default` or OUT definition contributes none."
  [kb pred coll context]
  (let [class-of (res/holding-class kb)]
    (keep (fn [[h b]] (when (= :monotonic (class-of h)) (get b '?cond)))
          (value-defn-matches kb pred coll context))))

(defn- condition-on-value
  "`true` or `false` when every conjunct of `cond` is an evaluable literal or its negation
  and the evaluation answers for the literal value `v`, else nil.  A conjunct naming a
  stored predicate leaves a value open, and a pattern too costly to match decides nothing."
  [kb cond v context]
  (let [evs (into evaluable-predicates (evaluatable-preds kb))
        lit (fn [l] (if (rules/negative-literal? l) (second l) l))]
    (when (every? #(let [l (lit %)] (and (sequential? l) (contains? evs (first l))))
                  (sx/conjuncts cond))
      (try (condition-holds? kb cond v context)
           (catch clojure.lang.ExceptionInfo e
             (when-not (= :pattern-too-costly (:type (ex-data e))) (throw e)))))))

(defn value-definition-frame
  "The half of `value-definition` no value enters, for the type `t` from `context`:
  `{:above :below :own}`, the `:monotonic` necessary conditions of the strict supertypes
  of `t`, the sufficient conditions of `t` and its subtypes, and `t`'s own necessary
  conditions.  Nil when `t` is no symbol or the store holds no definition."
  [kb t context]
  (when (and (symbol? t) (value-defn-stored? kb))
    (let [tx    (reasoning/taxonomy kb)
          conds (fn [pred cs] (into [] (mapcat #(monotonic-conditions kb pred % context)) cs))
          nec   (value-defn-colls kb 'defnNecessary context)]
      {:above (conds 'defnNecessary
                     (filter #(and (not= % t) (tax/genl? tx t % context)) (sort-by nm/print-key nec)))
       :below (conds 'defnSufficient
                     (filter #(or (= % t) (tax/genl? tx % t context))
                             (sort-by nm/print-key (value-defn-colls kb 'defnSufficient context))))
       :own   (when (contains? nec t) (conds 'defnNecessary [t]))})))

(defn value-definition
  "What the `:monotonic` definitions decide about the literal value `v` under the type `t`,
  from `context`: `:outside` when a necessary condition of a strict supertype of `t` is
  false on `v`, else `:member` when a sufficient condition of `t` or of a subtype is true
  on `v`, else `:outside` when a necessary condition of `t` itself is false, else nil.
  Only a condition `condition-on-value` evaluates decides.  The argument checks read this
  (`checks/value-outside?`) and pass `frame-of` to share `value-definition-frame`."
  ([kb v t context] (value-definition kb v t context #(value-definition-frame kb t context)))
  ([kb v t context frame-of]
   (when (literal-value-kind v)
     (when-let [{:keys [above below own]} (frame-of)]
       (binding [*defn-stack* (conj *defn-stack* t)]
         (let [any? (fn [answer cs] (some #(= answer (condition-on-value kb % v context)) cs))]
           (cond
             (any? false above) :outside
             (any? true below)  :member
             (any? false own)   :outside)))))))

(defn value-definition-reaches?
  "Can a `:monotonic` definition decide a literal value under the type `t`, from `context`
  (`value-definition`): does one state a sufficient condition of `t` or a subtype, or a
  necessary condition of `t` or a supertype?"
  [kb t context]
  (boolean
   (and (symbol? t)
        (value-defn-stored? kb)
        (let [tx (reasoning/taxonomy kb)]
          (or (some #(and (or (= % t) (tax/genl? tx % t context))
                          (seq (monotonic-conditions kb 'defnSufficient % context)))
                    (value-defn-colls kb 'defnSufficient context))
              (some #(and (or (= % t) (tax/genl? tx t % context))
                          (seq (monotonic-conditions kb 'defnNecessary % context)))
                    (value-defn-colls kb 'defnNecessary context)))))))

(defn- definition-entries
  "The visible `(pred coll condition)` declarations as witness maps.  The declaring
  collection stays beside the condition: a sufficient inherited from a spec is evidence
  about a different declaration than the queried collection's own necessary."
  [kb pred coll context]
  (for [declaring-coll coll
        [_ bindings _] (res/matches-visible
                        kb (list pred declaring-coll '?condition) context)]
    (do
      (budget/spend!)
      {:defined-collection declaring-coll
       :condition          (get bindings '?condition)})))

(defn- definition-inconsistency
  "The definitional clash witness for one ground `(coll member)`, or nil."
  [kb coll member context]
  (binding [*defn-stack* (conj *defn-stack* coll)]
    (let [tx (reasoning/taxonomy kb)
          strict-failing?
          (some (fn [ancestor]
                  (some #(not (condition-holds? kb (:condition %) member context))
                        (definition-entries kb 'defnNecessary [ancestor] context)))
                (most-general-first tx context
                                    (disj (tax/genls tx coll context) coll)))]
      ;; Match the positive prover's short-circuit: once a strict ancestor excludes the
      ;; member, its sufficient conditions are not evaluated at all.
      (when-not strict-failing?
        (let [passing
              (->> (definition-entries kb 'defnSufficient
                     (tax/specs tx coll context) context)
                   (filter #(condition-holds? kb (:condition %) member context))
                   (sort-by (juxt (comp nm/print-key :defined-collection)
                                  (comp nm/print-key :condition)))
                   vec)
              own-failing
              (->> (definition-entries kb 'defnNecessary [coll] context)
                   (remove #(condition-holds? kb (:condition %) member context))
                   (sort-by (comp nm/print-key :condition))
                   vec)]
          (when (and (seq passing) (seq own-failing))
            {:collection coll
             :term member
             :passing-sufficient passing
             :failing-necessary own-failing}))))))

(defn- sufficient-definition-collections
  "The finite visible collection population the positive definition prover can reach: the
  collections a `defnSufficient` declaration names and their `genl` ancestors.  Callers
  bound ground candidate terms but do not restate collection names."
  [kb context]
  (let [tx (reasoning/taxonomy kb)
        declared
        (into #{}
              (map (fn [match]
                     (budget/spend!)
                     (get (second match) '?collection)))
              (res/matches-visible
               kb '(defnSufficient ?collection ?condition) context))]
    (into #{} (mapcat #(tax/genls tx % context)) declared)))

(defn definition-inconsistencies
  "Query-only definitional inconsistencies over the finite ground `candidate-terms`.

  Returns one witness per `[collection term]` for which the definition provers can answer
  both `(collection term)` and `(not (collection term))`: a sufficient condition passes,
  the collection's own necessary fails, and no strict-genl necessary fast-fails the
  positive query.  `vaelii.impl.integrity/kb-integrity` supplies `candidate-terms`.  Reads
  only."
  [kb candidate-terms context max-results]
  (let [query-colls (sufficient-definition-collections kb context)]
    (loop [pairs (seq (for [coll   (sort-by nm/print-key query-colls)
                            member (sort-by nm/print-key candidate-terms)]
                        [coll member]))
           findings []]
      (if-let [[coll member] (first pairs)]
        (do
          (budget/spend!)
          (if-let [finding (definition-inconsistency kb coll member context)]
            (if (and max-results (>= (count findings) max-results))
              {:status :truncated :reason :max-results :findings findings}
              (let [findings' (conj findings finding)]
                (budget/record! :definition-inconsistencies finding)
                (recur (next pairs) findings')))
            (recur (next pairs) findings)))
        {:status :complete :findings findings}))))

(defrecord DefnNecessaryNegationProver []
  Prover
  ;; A ground `(not (Coll x))` for a `Coll` whose reflexive genl ancestor set carries a visible
  ;; defnNecessary.  Ground, for the positive walk's reason: an open `(not (Coll ?x))` is a
  ;; search over the domain's complement.
  (applicable? [_ kb goal context]
    (and (rules/negative-literal? goal)
         (empty? (sx/free-vars goal))
         (let [lit (second goal)]
           (and (= 1 (count (rest lit)))
                (ground? lit)
                (not (contains? *defn-stack* (first lit)))
                (genl-carries-necessary? kb (first lit) context)))))
  (est-bindings [_ _ _ _] 1)                    ; a ground test: ¬member holds or it does not
  (cost         [_ _ _ _] :compute)             ; a bounded level-6 subquery, at worst a closure
  ;; Augments a stored `(not (Coll x))` (FactProver) and `ClosedExtentProver` rather than
  ;; replacing them; the union dedups, so the three agree wherever more than one answers.
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    (let [lit    (second goal)
          coll   (first lit)
          member (second lit)]
      (binding [*defn-stack* (conj *defn-stack* coll)]
        ;; ¬member is proved by the first necessary that fails anywhere in the ancestor set.
        (if (some (fn [c] (not (condition-holds? kb c member context)))
                  (ancestor-necessary-conditions kb coll context))
          [{}]
          [])))))

;; ---- disjointness: (not (T x)) from a believed membership in a separated type ----
;; `(not (T x))` holds when `x` is believed a member of a type `S` a visible separation
;; keeps apart from `T`, and every `genl` edge the separation climbs holds at `:monotonic`.
;; A `:default` edge does not contrapose.  Open-world: it fires on a positive membership,
;; never on an unprovable one.  `res/separation-denials` is the read.

(defrecord DisjointnessNegationProver []
  Prover
  ;; A ground `(not (T x))` for a unary `T` a separation reaches (`tax/separable?`).
  ;; Ground, for `unknown`'s reason: an open `(not (T ?x))` is a search over the
  ;; complement of an extent.
  (applicable? [_ kb goal _context]
    (and (rules/negative-literal? goal)
         (empty? (sx/free-vars goal))
         (let [lit (second goal)]
           (and (= 1 (count (rest lit)))
                (symbol? (first lit))
                (tax/separable? (reasoning/taxonomy kb) (first lit))))))
  (est-bindings [_ _ _ _] 1)                    ; a ground test: ¬member holds or it does not
  (cost         [_ _ _ _] :lookup)              ; a cached closure read per held type
  ;; Augments a stored `(not (T x))` (FactProver) and the other negation provers; the
  ;; union dedups, so they agree wherever more than one answers.
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    (let [[t x] (second goal)]
      (if (res/separation-denied? kb t x context)
        [{}]
        [])))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal context]
    (let [[t x] (second goal)
          ws    (res/separation-denials kb t x context)]
      (if (seq ws)
        (map (fn [w]
               (let [r (:route w)]
                 [{} (into #{} (concat [(:membership w)]
                                       (:supports r)
                                       (map first (:edges r))))]))
             ws)
        []))))

;; ---- covering: the part a cover leaves when every other is ruled out -----
;;
;; `(covering W A B C)` says an instance of `W` is an instance of at least one named part.
;; With `(W x)` believed and every part but one believed **not** to hold of `x`, the
;; remaining part holds.  It fires on explicit negation alone: a part that merely cannot
;; be proved rules out nothing (`docs/naf.md`).  The shape is `DefnSufficientProver`'s — a
;; ground unary membership goal decided by bounded level-6 subqueries.  A `partition` is
;; recorded as a cover too; the separation it adds is `disjointness-test`'s.

(defn- believed-literal?
  "Does the ground literal `lit` hold in `context`, through a bounded level-6 subquery?
  A stored fact, a closure and an evaluable all count; a backward rule does not."
  [kb lit context]
  (conjunction-derivable? kb [lit] {} context))

(defn- cover-leaves-only
  "Does the declaration `[whole parts]` leave `part` as the only membership `member` can
  hold — `(whole member)` believed, and `(not (p member))` believed for every other part?
  The negations are asked of the *other* parts alone: asking it of `part` too would turn a
  cover whose every part is ruled out into a proof of each, a contradiction `settle`
  reports rather than one derived from here."
  [kb whole parts part member context]
  (and (believed-literal? kb (list whole member) context)
       (every? (fn [p] (believed-literal? kb (list 'not (list p member)) context))
               (remove #(= % part) parts))))

(def ^:private ^:dynamic *covering-goals*
  "The `[goal context]` pairs a `CoveringProver` solve is already inside.  A denial the
  cover asks for can ask the cover's own goal again, so the prover declines a pair already
  in the set, as `*defn-stack*` bounds the defn provers' walks."
  #{})

(defrecord CoveringProver []
  Prover
  ;; A ground unary membership goal `(Part a)` for a `Part` some visible cover names.
  ;; Ground for `DefnSufficientProver`'s reason: an open `(Part ?x)` is a search over the
  ;; complement of an extent.
  (applicable? [_ kb goal context]
    (and (sequential? goal)
         (symbol? (first goal))
         (not (contains? formula-heads (first goal)))
         (= 1 (count (rest goal)))
         (ground? goal)
         (not (contains? *covering-goals* [goal context]))
         (seq (tax/covers-naming-visible (reasoning/taxonomy kb) (first goal) context))))
  (est-bindings [_ _ _ _] 1)                    ; a ground membership test: it holds or not
  (cost         [_ _ _ _] :compute)             ; one bounded level-6 subquery per part
  ;; Augments `FactProver` and the closures rather than replacing them; the union dedups,
  ;; so it carries the stored path and adds the computed one.
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    (let [part   (first goal)
          member (second goal)]
      (binding [*covering-goals* (conj *covering-goals* [goal context])]
        (if (some (fn [[whole parts _]]
                    (cover-leaves-only kb whole parts part member context))
                  (tax/covers-naming-visible (reasoning/taxonomy kb) part context))
          [{}]
          [])))))

;; ---- negates: a denial derived from the other side -----------------------------
;;
;; `(negates P R)` says no tuple of `P` and of `R` holds of one argument list, so a
;; believed `(R a …)` answers `(not (P a …))` and `(not (Q a …))` for every `Q` below
;; `P`.  The declaration and the believed tuple are read at the query
;; (docs/taxonomy.md, "Predicate metadata").

(defn- negated-form
  "The tuple `(Q a …)` a `(not (Q a …))` goal denies, its functor a symbol, else nil."
  [goal]
  (when (rules/negative-literal? goal)
    (let [lit (second goal)]
      (when (and (sequential? lit) (symbol? (first lit)) (seq (rest lit)))
        lit))))

(defn- negated-tuple
  "The ground tuple `(Q a …)` a ground `(not (Q a …))` goal denies, its functor a
  symbol, else nil."
  [goal]
  (when-let [lit (negated-form goal)]
    (when (empty? (sx/free-vars goal)) lit)))

(defrecord NegatesProver []
  Prover
  ;; A ground `(not (Q a …))` for a `Q` at or below a side of a `negates` declaration the
  ;; view context sees.  Ground for `DisjointnessNegationProver`'s reason.
  (applicable? [_ kb goal context]
    (boolean (when-let [lit (negated-form goal)]
               (and (seq (tax/negates-over (reasoning/taxonomy kb) (first lit) context))
                    (empty? (sx/free-vars goal))))))
  (est-bindings [_ _ _ _] 1)                    ; a ground test
  (cost         [_ _ _ _] :lookup)              ; one bounded subquery per partner
  ;; Augments a stored `(not (Q a …))` (FactProver) and the other negation provers.
  (completeness [_ _ _ _] 50)
  (solve [_ kb goal context]
    (let [[q & args] (negated-tuple goal)
          tax (reasoning/taxonomy kb)
          up  (tax/genls tax q context)
          rs  (into (sorted-set) (map second) (tax/negates-over tax q context))]
      ;; `q` at or below both sides of one declaration holds of nothing
      (if (or (some up rs)
              (some #(believed-literal? kb (cons % args) context) rs))
        [{}]
        [])))
  SupportingProver
  (support-functors [_] #{})
  (support-sources  [_] #{})
  (solve-with-support [_ kb goal context]
    (let [[q & args] (negated-tuple goal)
          tax (reasoning/taxonomy kb)
          up  (tax/genls tax q context)
          over (tax/negates-over tax q context)
          rs  (into (sorted-set) (map second) over)
          route (fn [sub super]
                  (into #{} (mapcat #(map first %))
                        (tax/general-reach-supports tax :genl sub super context)))
          decl (fn [p r]
                 (believed-visible-supporters kb [:negates (hash-set p r)] context))
          both (for [[p r] over
                     :when (and (contains? up p) (contains? up r))]
                 (into (into #{} (decl p r)) (into (route q p) (route q r))))
          via  (for [[p r] over
                     :when (believed-literal? kb (cons r args) context)
                     :let  [ms (res/matches-visible kb (cons r args) context)
                            lit-hs (if (seq ms)
                                     (into #{} (map first) ms)
                                     (into #{} (mapcat second)
                                           (solve-goal-with-support kb (cons r args) context)))]]
                 (into (into #{} (decl p r))
                       (into (into (route q p) lit-hs) #{})))]
      (if (or (some up rs)
              (some #(believed-literal? kb (cons % args) context) rs))
        (let [sups (distinct (concat both via))]
          (if (seq sups)
            (map (fn [s] [{} s]) sups)
            [[{} #{}]]))
        []))))

;; ---- aggregation: a reduction over a query's solutions ------------------
;; `(agg/count ?n ?v <body> ?k1 …)` and its four siblings, answered over the registry.
;; See docs/aggregate.md.

(defn- aggregate-violation!
  "File a numeric error in the violations ledger, once per distinct error
  (`violations/report-once`; docs/aggregate.md, \"Numbers, measures\")."
  [kb goal context message detail]
  (violations/report-once kb (merge {:violation :aggregate :sentence goal :context context
                                     :message message}
                                    detail)))

(defn- aggregate-values
  "The value components of the distinct tuples `tuple-vars` (the reduced `?v` first, then
  the uniquifier variables, zero or more) over the body's joined solutions
  (`conjunction-solutions`), in solution order.  Distinctness reads the equality closure's
  representatives and visible ground rewrite rules as `context` reads them.  A solution
  that leaves any tuple variable unbound contributes nothing.  A KB that has merged
  nothing and holds no rewrite rule skips the lookup; a merged component takes its class
  representative, an unmerged compound the recursive `representative-term`, and a rule's
  normal form."
  [kb goal tuple-vars context]
  (let [merged (tax/merged-term-pred (reasoning/taxonomy kb))
        vis    (res/visible-supporter-fn kb context)
        rules  (res/rewrite-rules-in kb vis)
        ac     (res/ac-operators-in kb vis)
        normalized? (or merged (seq rules))
        rep    (fn [x]
                 (if normalized?
                   (equality-term-normal-form kb vis rules ac x)
                   x))]
    (->> (conjunction-solutions kb (sx/conjuncts (sx/aggregate-body goal)) {} context)
         (keep (fn [sol]
                 (when (every? #(contains? sol %) tuple-vars)
                   (mapv #(get sol %) tuple-vars))))
         (reduce (fn [{:keys [seen out] :as acc} components]
                   (let [k (if normalized? (mapv rep components) components)]
                     (if (contains? seen k)
                       acc
                       {:seen (conj seen k) :out (conj out (first k))})))
                 {:seen #{} :out []})
         :out)))

(defn- measure-bounds
  "The values as `[base-unit [lo hi]...]`, or nil when they are not all measures under one
  `[dimension base-unit]` key (`measure-with-support`), the key a comparison requires."
  [kb values context]
  (when (every? measure? values)
    (let [ms   (mapv #(first (measure-with-support kb % context)) values)
          keys (into #{} (map first) ms)]
      (when (= 1 (count keys))
        [(second (first keys)) (mapv (fn [[_ lo hi]] [lo hi]) ms)]))))

(defn- reduce-numbers
  "The reduction of a non-empty numeric value list, over the values sorted so a float
  sum does not depend on solution order (docs/aggregate.md, \"Numbers, measures\")."
  [op xs]
  (let [xs (sort xs)]
    (case op
      :sum (reduce + xs)
      :min (reduce min xs)
      :max (reduce max xs)
      :avg (/ (double (reduce + xs)) (count xs)))))

(defn- reduce-measures
  "The reduction of a non-empty measure list, as a rendered measure, each bound summed in
  sorted order.  `:sum` and `:avg` carry an interval through; `:min` and `:max` answer nil
  unless every value is a point."
  [op unit bounds]
  (let [los (sort (map first bounds)), his (sort (map second bounds))
        n   (count bounds)]
    (case op
      :sum (render-quantity (reduce + los) (reduce + his) unit)
      :avg (render-quantity (/ (double (reduce + los)) n) (/ (double (reduce + his)) n) unit)
      (:min :max)
      (when (every? (fn [[lo hi]] (== lo hi)) bounds)
        (let [f (if (= op :min) min max), m (reduce f los)]
          (render-quantity m m unit))))))

(defn aggregate-value
  "The value an aggregate reduces to over `values`, or nil when there is none: over an
  empty extent `:count` and `:sum` give 0 and the others nil; a value list neither all
  numbers nor measures of one dimension files an `:aggregate` violation and gives nil."
  [kb goal op values context]
  (cond
    (= op :count) (count values)
    (empty? values) (when (= op :sum) 0)
    (every? number? values) (reduce-numbers op values)
    :else
    (if-let [[unit bounds] (measure-bounds kb values context)]
      (or (reduce-measures op unit bounds)
          (aggregate-violation! kb goal context
                                (str (first goal) " over interval measures has no "
                                     (name op) " — the bounds are only partially ordered")
                                {:values (vec values)}))
      (aggregate-violation! kb goal context
                            (str (first goal) " needs numbers or measures of one"
                                 " dimension; it cannot reduce " (pr-str (vec values)))
                            {:values (vec values)}))))

(defrecord AggregateProver []
  Prover
  ;; one of the five, a variable in the reduction slot, trailing uniquifier variables
  ;; (`sx/aggregate-key-vars`) the census binds, and every free variable it reaches
  (applicable? [_ _ goal _]
    (and (sx/aggregate? goal)
         (some? (sx/aggregate-value-var goal))
         (let [ks    (sx/aggregate-key-vars goal)
               bound (sx/census-bound-vars (sx/aggregate-body goal))]
           (and (some? ks)
                (every? bound ks)
                (every? bound (sx/free-vars goal))))))
  (est-bindings [_ _ _ _] 1)                    ; one answer or none, never a stream
  (cost         [_ _ _ _] :compute)             ; the body is exhausted before any answer
  (completeness [_ _ _ _] 100)                  ; not assertible, so nothing else answers
  (solve [_ kb goal context]
    (let [op         (sx/aggregate-functors (first goal))
          v          (sx/aggregate-value-var goal)
          tuple-vars (into [v] (sx/aggregate-key-vars goal))
          values     (aggregate-values kb goal tuple-vars context)
          result     (aggregate-value kb goal op values context)
          n          (second goal)]
      (cond
        (nil? result)      []
        (sx/variable? n)   [{n result}]
        ;; check mode: `==` where both are numbers, so a long and a double agree
        (and (number? n) (number? result)) (if (== n result) [{}] [])
        :else                              (if (= n result) [{}] [])))))

;; ---- modal belief projection --------------------------------------------
;; `(believes Agent P)` is answered by proving `P` inside `Agent`'s own context
;; (`CxAgent<Agent>`) rather than in the asker's.  An agent context is an ordinary
;; context, and the projection is the ordinary registry run with the context swapped; two
;; agents believing opposite things raise no contradiction because their contexts share no
;; `genlCx` ancestor.  A projector, not a modal logic.  See docs/belief.md.

(defn- projected-goal
  "The proposition `p` of a projected attitude prepared as a goal read in the agent's
  context `actx`: its ground NATs reified to the terms `actx` resolves them to, never
  minting (`nat-read/maybe-reify-for-read`), then normalized under `actx`'s merges."
  [kb p actx]
  (res/goal-normal-form kb (nat-read/maybe-reify-for-read kb p actx) actx))

(defrecord BeliefProjectionProver []
  Prover
  ;; Claimed only for a **registered modal predicate** of arity 2, whose **agent argument
  ;; is ground** and yields a legal context name, over a sentence-shaped proposition.  An
  ;; unbound agent is excluded: it would mean "search every agent's context".
  (applicable? [_ kb goal context]
    (and (binary? goal)
         (tax/has-prop? (reasoning/taxonomy kb) :modal (nm/functor goal) context)
         (modal/projectable-agent? (second goal))
         (sequential? (nth goal 2))))
  ;; Delegate to the inner goal's own estimate in the agent context, under the spelling
  ;; `solve` will ask, so the planner costs what the inner query actually runs.
  (est-bindings [_ kb goal _]
    (let [actx  (modal/context-of-agent (second goal))
          inner (projected-goal kb (nth goal 2) actx)]
      (or (est-goal kb inner actx) (est-by-functor kb inner))))
  ;; A projection is a sub-query, not a lookup: it runs the inner goal through the whole
  ;; registry, which is the `:compute` tier.
  (cost         [_ _ _ _] :compute)
  ;; Augments, never replaces: `believes` stays assertible, so 50 keeps `FactProver` in
  ;; the union and `distinct` folds the two witnesses.
  (completeness [_ _ _ _] 50)
  ;; Answer `P` in the agent's context, never the asker's.  The inner bindings are over
  ;; `P`'s variables, which are the outer goal's arg-2 variables, so they project straight
  ;; back out.  `P` arrives in the caller's spelling and is reified and normalized in the
  ;; **agent's** context (`projected-goal`): the view context is what elects (docs/equality.md),
  ;; and only an identity the agent holds licenses the substitution inside their belief.
  (solve [_ kb goal _context]
    (let [actx  (modal/context-of-agent (second goal))
          inner (projected-goal kb (nth goal 2) actx)]
      (solve-goal-with kb (registry kb) (sx/canon inner) actx))))

;; ---- type inference from arg-constrained usage -----------------------

(defn- believed-sentexes-with
  "The sentexes naming `term` that `context` can see and does believe: the term index fetch,
  filtered as a retrieval is.  A scoped read drops a spelling `context` has retired
  (`res/retired-for?`).  Lazy, so `inferred-types` stops at the first witness."
  [kb term context]
  (let [visible? (res/visible-supporter-fn kb context)
        live?    (or visible? #(jtms/in? (reasoning/tms kb) %))
        merged?  (when visible? (tax/merged-term-pred (reasoning/taxonomy kb)))
        visible  (delay visible?)]
    (cond->> (->> (reads/as-stored-with-term (:index kb) term)
                  (keep #(p/get-sentex (:records kb) %))
                  (filter #(live? (:id %))))
      merged? (remove #(res/retired-for? kb visible merged? (sx/sentence-of %))))))

(defn subsumption-routes
  "Every route of `[handle ctx]` supporters that lets a fact spelled `stored-functor`
  answer a literal on `goal-functor`, read globally: each `genl` route no other route
  covers (`tax/reach-supports`), or the one signed route across `genlInverse` edges.  A
  route resting on an edge a defeat or an except can hide covers only the routes resting
  on that supporter too.  `[[]]` when the functors are equal or no closure relates them."
  [kb goal-functor stored-functor]
  (let [tax (reasoning/taxonomy kb)]
    (or (when (and (symbol? goal-functor) (symbol? stored-functor)
                   (not= goal-functor stored-functor))
          (not-empty
           (if (contains? (tax/genls-global tax stored-functor) goal-functor)
             (tax/reach-supports tax :genl stored-functor goal-functor nil nil
                                 #(or (exc/defeated-anywhere? kb %)
                                      (exc/closure-excepted-anywhere? kb %)))
             (let [[st sw] (tax/signed-closure tax :up stored-functor nil)]
               (when-let [r (cond (contains? st goal-functor)
                                  (tax/signed-reach-support tax stored-functor goal-functor false nil nil)
                                  (contains? sw goal-functor)
                                  (tax/signed-reach-support tax stored-functor goal-functor true nil nil))]
                 [r])))))
        [[]])))

(defn- type-derivations
  "Every derivation of a type an individual `x` must have because it fills an arg-constrained
  argument of a believed relation, as `[type usage c P' T']`: the type, the believed sentex
  `(P .. x@n ..)`, and the `:instance` entry `c` of `res/arg-constraints-at` covering position
  `n`, where `P'` is `P` or a super-predicate and `type` is `T'` or a supertype.  This is
  `arg` taken as an inference: Muffet eats Bone1 and eat's 2nd argument is food, so Bone1 is
  food.  The declarations are the view context `assert` uses, so `ask` types what `assert` refuses
  for being ill-typed.  Lazy, so a ground membership test stops at the first derivation."
  [kb x context]
  (for [s (believed-sentexes-with kb x context)
        :let [sen (:sentence s) pred (nm/functor sen) as (vec (nm/args sen))]
        :when (and (symbol? pred) (seq as))
        n (range 1 (inc (count as)))
        :when (= x (nth as (dec n)))
        {:keys [type kind via] :as c} (res/arg-constraints-at kb pred context n)
        :when (= :instance kind)
        super (tax/genls (reasoning/taxonomy kb) type context)]
    [super s c via type]))

(defn- inferred-types
  "The types `type-derivations` gives `x`, lazy and deduped, so a ground `(Type x)` test
  realizes the scan only as far as the first witness it seeks.  The open `(?t x)` case
  consumes the whole seq."
  [kb x context]
  (distinct (map first (type-derivations kb x context))))

(defn- constraint-declarations
  "The declarations `context` sees that state the `res/arg-constraints` entry `c`, as
  `[spelling handle]` pairs: `(arg P n T)` for one position and `(argAndRest P n T)` for a
  tail."
  [kb {:keys [from to type via]} context]
  (let [k (if (= from to) 'arg 'argAndRest)]
    (map (fn [[h]] [k h]) (res/matches-visible kb (list k via from type) context))))

(defn- derivation-supports
  "The handle sets a `type-derivations` entry rests on, one per declaration stating its
  constraint and combination of routes: the usage and the declaration, with a
  `subsumption-routes` route for the predicate, the type, and the declaration's spelling.
  A backward usage names its rule handle under `:support` and has no sentex of its own."
  [kb [super s c declared t'] context]
  (let [routes #(subsumption-routes kb %1 %2)
        base   (if-let [sup (:support s)] sup #{(:id s)})]
    (for [[k h] (constraint-declarations kb c context)
          r1 (routes declared (nm/functor (:sentence s)))
          r2 (routes super t')
          r3 (routes k (nm/functor (:sentence (p/get-sentex (:records kb) h))))]
      (into (conj base h) (map first) (concat r1 r2 r3)))))

(def ^:private ^:dynamic *backward-arg-deriving*
  "The `[context x]` goals whose backward argument-type proof is on this stack, so a rule
  antecedent that asks a type goal does not recur into the same derivation."
  #{})

(def ^:private ^:dynamic *backward-arg-claim-rules*
  "The rule handles the claim's `x-closure` reached, or nil outside a claim proof."
  nil)

(def ^:private ^:dynamic *backward-arg-claim-contexts*
  "The contexts whose backward argument-type claim is on this stack.  A claim proof
  answers a type leaf from stored derivations alone, not a backward derivation."
  #{})

(defn- backward-rule?
  "Does any stored rule, in any context, backward-chain?  Reads the rule extent's
  `[:backward]` count in every context, since a rule stated in any context can answer a
  view context.  The count is read once and held as `:backward?` in the `:engine-rules` atom
  until a rule with the `:backward` engine moves (`kb/note-engine-rule-moved!`) or
  `kb/forget-engine-rules!` drops it.  A fill installs only over the generation it read."
  [kb]
  (let [read #(pos? (long (reads/stored-rule-count-global (:index kb) :backward)))]
    (if-let [a (reasoning/engine-rules kb)]
      (loop []
        (let [held @a]
          (if (contains? held :backward?)
            (:backward? held)
            (let [r? (read)]
              (if (compare-and-set! a held (assoc held :backward? r?)) r? (recur))))))
      (read))))

(defn- argument-declared?
  "Does any predicate carry an `arg` or `argAndRest` declaration?  Taken from the taxonomy's
  global `:props` sets (`tax/arg-declaration-props`), so the check reads no index."
  [kb]
  (let [ps (:props @(reasoning/taxonomy kb))]
    (boolean (or (seq (get ps (tax/arg-declaration-props 'arg)))
                 (seq (get ps (tax/arg-declaration-props 'argAndRest)))))))

(defn- backward-declared-rules
  "The backward-capable rules visible and believed in `context` whose consequent a rule
  concludes at a declared argument type that can answer `t`, each `{:handle h :consequent
  c :antecedents a :parsed rule :context ctx :positions [n …]}`.  Only the predicates an
  instance declaration names at `t` or a spec of `t` are read, and only rules concluding
  one of them or a spec; `t` nil or a variable keeps every declaration visible in
  `context`.  Empty when no rule backward-chains (`backward-rule?`) or no predicate
  carries an `arg` or `argAndRest` declaration (`argument-declared?`).  Held in the
  taxonomy's closure memo for one change clock (`tax/clock-held`)."
  [kb context t]
  (when (and (backward-rule? kb) (argument-declared? kb))
    (let [tk (when (and (symbol? t) (not (sx/variable? t))) t)]
      (tax/clock-held (reasoning/taxonomy kb) ::backward-arg-rules [context tk]
                      (fn []
                        (let [tax       (reasoning/taxonomy kb)
                              recs      (:records kb)
                              concrete  (and (symbol? context) (not (sx/variable? context)))
                              visible   (when concrete (tax/context-up tax context))
                              decl-memo (volatile! {})
                              declares? (fn [q]
                                          (or (seq (tax/props-over-among tax :declares-arg-isa q decl-memo))
                                              (seq (tax/props-over-among tax :declares-arg-and-rest-isa q decl-memo))))
                              entry     (fn [rsx]
                                          (let [c (:consequent rsx)]
                                            (when (and (seq? c) (not (sx/negation? c)) (not (sx/dotted? c))
                                                       (or (sx/plain-symbol? (first c)) (sx/variable? (first c))))
                                              (let [q   (first c)
                                                    pos (if (sx/variable? q)
                                                          (vec (range 1 (count c)))
                                                          (when (declares? q)
                                                            (into []
                                                                  (for [n (range 1 (count c))
                                                                        :when (seq (filter #(= :instance (:kind %))
                                                                                           (res/arg-constraints-at kb q context n)))]
                                                                    n))))]
                                                (when (seq pos)
                                                  {:handle (:id rsx) :consequent c
                                                   :antecedents (:antecedent rsx)
                                                   :parsed (delay (parse-rule kb rsx context))
                                                   :context (:context rsx) :positions pos})))))
                              hs        (let [decls (if tk
                                                      (for [s (tax/specs tax tk context)
                                                            d [(res/matches-visible kb (list 'arg '?p '?n s) context)
                                                               (res/matches-visible kb (list 'argAndRest '?p '?n s) context)]]
                                                        d)
                                                      [(res/matches-visible kb (list 'arg '?p '?n '?t) context)
                                                       (res/matches-visible kb (list 'argAndRest '?p '?n '?t) context)])
                                              preds (distinct (keep (fn [[_ b _]] (let [p (get b '?p)]
                                                                                    (when (symbol? p) p)))
                                                                    (apply concat decls)))]
                                          (into #{} (mapcat #(res/concluding-rule-handles kb % context visible)) preds))
                              hidden?   (exc/hidden-fn kb context)]
                          (nm/sort-by-content-key
                           (juxt :consequent :context) nm/compare-form
                           (into []
                                 (comp
                                  (keep #(p/get-sentex recs %))
                                  (filter rules/backward-sentex?)
                                  (filter #(res/rule-believed? kb (:id %)))
                                  (filter #(res/rule-visible-from? kb context (:context %)))
                                  (remove #(and hidden? (hidden? (:id %))))
                                  (keep entry))
                                 hs))))))))

(defn- lookup-goal
  "`solve-goal` over the provers whose cost for `goal` is `:lookup`.  The claim
  discovery runs in a settle, and a `:compute` prover builds a network or a fixpoint
  before its first answer, which a settle reads not."
  [kb goal context]
  (solve-goal-with kb (filterv #(<= (goal-cost-rank % kb goal context) (cost-rank :lookup))
                               (registry kb))
                   goal context))

(defn- lookup-goal-with-support
  "`solve-goal-with-support` over the `:lookup` provers (`lookup-goal`)."
  [kb goal context]
  (dispatch-provers kb
                    (filterv #(<= (goal-cost-rank % kb goal context) (cost-rank :lookup))
                             (registry kb))
                    goal context
                    #(answers-with-support % kb goal context)))

(defn- claim-rule-reach
  "The handles of the rules a claim proof for the antecedent literals `antes` may expand.
  They are the rules `closure` holds that a chain of closure rules reaches from `antes`,
  and every rule matching `antes` or an antecedent of one, two rule layers deep."
  [kb context antes closure]
  (let [rules-of (fn [g] (candidate-rules kb g context))
        dedup (fn [rs] (vals (reduce (fn [m r] (if (contains? m (:handle r)) m (assoc m (:handle r) r)))
                                     {} rs)))
        literals (distinct (mapcat sx/conjuncts antes))
        closure-reach
        (loop [todo (vec literals) seen #{} handles #{}]
          (if-let [g (peek todo)]
            (let [new (remove #(contains? seen (:handle %))
                              (filter #(contains? closure (:handle %)) (rules-of g)))]
              (recur (into (pop todo) (mapcat #(mapcat sx/conjuncts (:antecedents %)) new))
                     (into seen (map :handle) new)
                     (into handles (map :handle) new)))
            handles))
        layer1 (dedup (mapcat rules-of literals))
        layer2 (dedup (mapcat rules-of
                              (distinct (mapcat #(mapcat sx/conjuncts (:antecedents %)) layer1))))]
    (into closure-reach (map :handle) (concat layer1 layer2))))

(defn- backward-conclusions
  "The admissible ground conclusions a backward rule `rule` (`backward-declared-rules`)
  proves with `x` at one of its consequent `positions`, as `{:handle h :position n
  :conclusion c :bindings b :x' x' :supports hs}`.  The antecedent is proved in `context`
  with the position's variable bound to `x`; `x'` is the individual bound there.  A
  consequent variable the antecedent does not bind is a head existential's witness
  (docs/skolem.md) and yields nothing.  A non-ground, guard-failing, ill-formed
  (`res/*wff-check*`), convicted (`res/*conclusion-check*`) or defeated conclusion is
  dropped; with `supports?` the proof expands the claim's rule reach, `:supports` the handles it read."
  [kb x context {:keys [handle positions] :as rule} supports?]
  (inherit/memoized [:vaelii.impl.provers/backward-conclusions context x handle supports?
                     (vec positions) argument/*assertive-arg-types?* tax/*search*
                     tax/*network-belief* *backward-arg-deriving* *backward-arg-claim-rules*]
                    (fn []
                      (let [xvar?    (sx/variable? x)
                            parsed   @(:parsed rule)
                            {:keys [antecedents consequent guard]}
                            (res/freshen-rule (assoc (select-keys parsed [:antecedents :consequent :guard])
                                                     :handle (:handle rule))
                                              (set (sx/form-variables [x])))
                            bound    (sx/form-variables antecedents)
                            wff      res/*wff-check*
                            cc       res/*conclusion-check*
                            defeated (delay (res/defeated-index kb))
                            bounds   {:leaf-solver (if supports? lookup-goal solve-goal)
                                      :est-override (registry-est-override kb context)
                                      :conclusion-check cc
                                      :wff-check wff}
                            leaf-sup (fn [kb g ctx]
                                       (let [cc  res/*conclusion-check*
                                             cc' (if (:admit? cc)
                                                   (assoc cc :admit? (constantly true))
                                                   cc)]
                                         (binding [res/*conclusion-check* cc']
                                           (into (into #{} (map first) (res/matches-visible kb g ctx))
                                                 (mapcat second)
                                                 ((if supports? lookup-goal-with-support
                                                      solve-goal-with-support)
                                                  kb g ctx)))))]
                        (vec
                         (for [n positions
                               :let [term (nth consequent n)]
                               :when (and (or (sx/variable? term) (= term x) xvar?)
                                          (or (not (sx/variable? term))
                                              (contains? bound term)))
                               :let [b0     (if (sx/variable? term) {term x} {})
                                     antes  (mapv #(res/substitute % b0) antecedents)
                                     rules  (if supports?
                                              (let [allowed (if *backward-arg-claim-rules*
                                                              (claim-rule-reach kb context antes
                                                                                *backward-arg-claim-rules*)
                                                              nil)]
                                                #(let [rs (candidate-rules kb % context)]
                                                   (if (nil? allowed)
                                                     rs
                                                     (filterv (fn [r] (contains? allowed (:handle r))) rs))))
                                              #(candidate-rules kb % context))
                                     const? (and xvar? (not (sx/variable? term)))
                                     bounds (assoc bounds :leaf-support leaf-sup)
                                     sup    (volatile! [])
                                     sols   (binding [res/*proof-supports* sup
                                                      plan/*enabled* true] ; canonical antecedents expand a type goal first
                                              (let [ss (res/prove kb rules antes context
                                                                  (if (or supports? (not xvar?))
                                                                    (assoc bounds :max-results 1)
                                                                    bounds))]
                                                (mapv (fn [sol s] [sol s]) ss @sup)))]
                               [sol sup-set] sols
                               :let [bindings (merge b0 sol)
                                     concl    (res/substitute consequent bindings)
                                     x'       (cond (not xvar?) x
                                                    const?     term
                                                    :else      (res/substitute x sol))]
                               :when (and (symbol? x') (nm/individual? x')
                                          (not (sx/some-symbol? sx/variable? concl))
                                          (or (nil? guard) (guard bindings))
                                          (empty? (wff concl context))
                                          (not ((:convicted? cc) concl))
                                          (not (res/defeated-answer? kb @defeated concl context)))]
                           {:handle handle :position n :conclusion concl :bindings bindings :x' x'
                            :supports (into #{} sup-set)}))))))

(defn- backward-arg-derivations
  "Derivations `[super usage c via type x']` of a type for `x` through the argument
  declarations of a predicate a backward rule visible in `context` concludes with `x` at
  the declared position.  The rule's antecedent is proved with the consequent's variable
  at that position bound to `x`; the ground conclusion is held to `res/*conclusion-check*`
  and `res/*wff-check*` and a defeated answer is dropped.  `x` is an individual or the open
  goal's variable (`x'` the individual a solution binds it to); `t`, when a symbol, keeps
  only entries whose declared type reaches `t`.  Empty with either check unbound."
  [kb x context t]
  (let [k [context (if (sx/variable? x) ::open x)]]
    (if (or (contains? *backward-arg-deriving* k)
            (contains? *backward-arg-claim-contexts* context)
            (nil? res/*wff-check*) (nil? res/*conclusion-check*))
      []
      (binding [*backward-arg-deriving* (conj *backward-arg-deriving* k)]
        (observe/cached
         (:clock kb) (reasoning/qcn kb)
         [::backward-arg-derivations context x t argument/*assertive-arg-types?*
          tax/*search* tax/*network-belief*
          (some? res/*wff-check*) (some? res/*conclusion-check*)
          (some? (:admit? res/*conclusion-check*))]
         (fn [_]
           (let [tax      (reasoning/taxonomy kb)
                 tvar?    (or (nil? t) (sx/variable? t))
                 reaches? (fn [ty] (and (symbol? ty) (tax/genl? tax ty t context)))]
             (vec
              (for [{:keys [handle position conclusion x' supports]}
                    (mapcat #(backward-conclusions kb x context % false)
                            (backward-declared-rules kb context t))
                    e (filter #(= :instance (:kind %))
                              (res/arg-constraints-at kb (first conclusion) context position))
                    :when (or tvar? (reaches? (:type e)))
                    super (tax/genls tax (:type e) context)]
                [super {:sentence conclusion :context context
                        :support (into #{handle} supports)}
                 e (:via e) (:type e) x'])))))))))

(defn- separated-type-set
  "The types the unscoped taxonomy, exempting no pair, separates from any of `types`."
  [kb types]
  (into #{} (mapcat #(inherit/separated-types kb %)) types))

(defn- stored-unary-handles
  "The handles of the stored unary fact sentexes whose type is in `types`, in every
  context, belief unread."
  [kb types]
  (let [idx (:index kb)]
    (into #{} (mapcat #(reads/as-stored-with-functor idx %)) types)))

(defn- membership-handles-at
  "The handles of the stored positive unary memberships `(S x)` of the terms in `syms`
  whose type `S` is in `types`, in every context.  Reads every context as a superset over
  every view context: each asker re-reads its own."
  [kb syms types]
  (let [idx (:index kb) recs (:records kb)]
    (into #{}
          (comp (mapcat #(reads/as-stored-unary-with-arg-global idx %))
                (keep (fn [h]
                        (let [sx (p/get-sentex recs h)
                              s  (:sentence sx)]
                          (when (and sx (nil? (:antecedent sx)) (seq? s) (= 2 (count s))
                                     (symbol? (first s)) (not= 'not (first s))
                                     (contains? types (first s)))
                            h)))))
          syms)))

(defn- sentence-symbols
  "The non-variable symbols in `form`."
  [form]
  (into #{} (comp (filter symbol?) (remove sx/variable?)) (tree-seq coll? seq form)))

(defn- term-symbols
  "The non-variable symbols `form` holds at an argument position: `form` itself when it is a
  symbol, else for a compound the symbols of its arguments, not its head."
  [form]
  (cond
    (symbol? form) (when-not (sx/variable? form) [form])
    (seq? form) (mapcat term-symbols (rest form))
    :else nil))

(defn- term-individuals
  "The individual symbols `form` holds at an argument position."
  [form]
  (filter nm/individual? (term-symbols form)))

(defn- literal-parts
  "`[head args]` of the literal `lit` (`not` unwrapped) when its body is a sequential form
  with a head and an argument vector, else nil."
  [lit]
  (let [body (if (sx/negation? lit) (second lit) lit)]
    (when (and (seq? body) (seq body))
      [(first body) (vec (rest body))])))

(defn- memo-by
  "A one-argument memoizing wrapper keyed on the argument itself.  `clojure.core/memoize`
  keys on a fresh argument seq, which hashes every call."
  [f]
  (let [m (volatile! {})]
    (fn [k]
      (if-let [e (find @m k)]
        (val e)
        (let [v (f k)] (vswap! m assoc k v) v)))))

(defn- supers-fn
  "A memoized `f` -> `f`'s `genl` supertypes, read unscoped: the closure cache's set
  itself, which includes `f`, not a copy."
  [tax]
  (memo-by (fn [f] (tax/genls-global tax f))))

(defn- predicate-declared-types
  "The instance types `arg` or `argAndRest` declarations name of `pred` at `context`, as a
  set of symbols, derived from `res/arg-constraints`."
  [kb pred context]
  (into #{}
        (keep #(when (= :instance (:kind %))
                 (let [t (:type %)] (when (symbol? t) t))))
        (res/arg-constraints kb pred context)))

(defn- stored-arg-type-counts
  "The count of stored `arg` and `argAndRest` declarations naming each type symbol, over
  every context and belief unread.  `:backward-type-counts` keeps these counts in step
  with each declaration's store and removal (`kb/note-engine-rule-moved!`)."
  [kb]
  (let [idx (:index kb) recs (:records kb)]
    (reduce (fn [m h]
              (let [s (some-> (p/get-sentex recs h) :sentence)
                    t (when (and (seq? s) (= 4 (count s))
                                 (contains? '#{arg argAndRest} (first s)))
                        (let [t (nth s 3)]
                          (when (and (symbol? t) (not (sx/variable? t))) t)))]
                (if t (update m t (fnil inc 0)) m)))
            {}
            (concat (reads/as-stored-with-functor idx 'arg)
                    (reads/as-stored-with-functor idx 'argAndRest)))))

(defn backward-arg-types
  "A superset of the argument types a backward rule can claim of an argument: every
  instance type a stored `arg` or `argAndRest` fact names, in every context, belief
  unread, empty when no stored rule backward-chains (`backward-rule?`).  Held as
  `:backward-types` and `:backward-type-counts` in the `:engine-rules` atom, kept in step
  with each declaration stored or removed (`kb/note-engine-rule-moved!`) and dropped by
  `kb/forget-engine-rules!`; a fill installs only over the value it read."
  [kb]
  (if-not (backward-rule? kb)
    #{}
    (if-let [a (reasoning/engine-rules kb)]
      (loop []
        (let [held @a]
          (if (contains? held :backward-types)
            (:backward-types held)
            (let [counts (stored-arg-type-counts kb)
                  ts     (set (keys counts))]
              (if (compare-and-set! a held (assoc held :backward-types ts
                                                  :backward-type-counts counts))
                ts
                (recur))))))
      (set (keys (stored-arg-type-counts kb))))))

(defn backward-arg-enabled?
  "Can a backward rule carry a declared argument type here?  True when a stored rule
  backward-chains (`backward-rule?`) and a predicate carries an `arg` or `argAndRest`
  declaration (`argument-declared?`); the check in front of the claim discovery."
  [kb]
  (and (backward-rule? kb) (argument-declared? kb)))

(defn- self-answering-preds
  "The predicates a lookup prover can answer with a ground symbol argument and no stored
  fact mentioning it: the reflexive marks, `equals` and `sameAs`, and each
  `EvaluatableFn`'s predicate.  Reads the reflexive marks KB-wide: a mark in any context
  can answer a literal a view context sees."
  [kb]
  (let [tax (reasoning/taxonomy kb)]
    (into (into (set (tax/props tax :reflexive)) '#{equals sameAs})
          (keep (fn [pr] (when (instance? EvaluatableFn pr) (:pred pr))))
          (registry kb))))

(defn- unsafe-literal?
  "Is the literal head `g` a variable or a self-answering predicate, whose literal can bind
  a variable to a term no stored fact mentions?"
  [unsafe g]
  (or (sx/variable? g) (contains? unsafe g)))

(defn- var-positions
  "The `[position arg]` pairs of `args` (1-based) where the argument is `v` or a compound
  holding `v`."
  [args v]
  (keep-indexed (fn [i a]
                  (when (or (= a v)
                            (and (seq? a) (contains? (sx/form-variables [a]) v)))
                    [(inc i) a]))
                args))

(defn- term-slots
  "The slots `[functor position direct?]` of the stored positive facts mentioning `x`: a
  fact `(f a1 … ak)` holding `x` at argument `position` directly, or inside that argument's
  compound term (`direct?` false).  A stored negative fact gives no slot: a positive
  literal is not answered by one."
  [kb x]
  (let [idx (:index kb) recs (:records kb)]
    (into #{}
          (mapcat (fn [h]
                    (let [s (p/get-sentex recs h)
                          sen (when (and s (nil? (:antecedent s))) (:sentence s))]
                      (when (and (seq? sen) (symbol? (first sen)) (not (sx/negation? sen)))
                        (let [f (first sen)]
                          (for [i (range 1 (count sen))
                                :let [a (nth sen i)]
                                :when (or (= a x)
                                          (and (seq? a) (contains? (sentence-symbols a) x)))]
                            [f i (= a x)]))))))
          (reads/as-stored-with-term idx x))))

(defn- slot-match?
  "Does the fact slot `[f i direct?]` (an individual at argument `i` of a fact `(f …)`)
  answer the literal `(g args)` at the occurrence `j` of the variable `v` (`a` the literal
  argument there), with the slot functor's supertypes `up`?  `f` is `g` or a spec of it
  at `j = i`.  Or `g` is symmetric (`sym?`) and the binary positions mirror.  Or a
  predicate inverse to `g` (`invs`) is `f` or a supertype of `f` and the binary positions
  swap.  A direct slot answers a bare `v`; a nested slot a compound holding `v`."
  [up slot g args j a sym? invs]
  (let [[_ i direct?] slot
        n (count args)]
    (and (if (sx/variable? a) direct? (not direct?))
         (or (and (= j i) (contains? up g))
             (and (= 2 n) (= (+ i j) 3)
                  (or (and (contains? up g) sym?)
                      (some #(contains? up %) invs)))))))

(defn- literal-known
  "The value of literal argument `a` under `bvs` (variables bound to `x`): `x` for a bound
  variable or `x` itself, a non-variable atom as itself, nil when unknown (an unbound
  variable or a compound)."
  [a bvs x]
  (cond
    (and (symbol? a) (sx/variable? a)) (when (contains? bvs a) x)
    (seq? a) nil
    :else a))

(defn- context-scoped?
  "Is `context` a concrete context to scope by — a symbol that is not a `?var`?"
  [context]
  (and (symbol? context) (not (.startsWith (name context) "?"))))

(defn- reflexive-refuted?
  "Would `ReflexiveProver` answer `(g t t)` in every view context a claim reading at `context`
  covers?  At a concrete `context`, `(reflexive g)` must be visible there, `t` admitted
  there and unblocked in a calculus network there.  At an unscoped `context`, the mark
  must be visible from the rule's own `rule-context`, `t` admitted in every context and
  `g` no calculus predicate, since a calculus network can block `t` in some context."
  [kb context rule-context g t]
  (let [tax (reasoning/taxonomy kb)
        mark-ctx (if (context-scoped? context) context rule-context)]
    (and (context-scoped? mark-ctx)
         (tax/has-prop? tax :reflexive g mark-ctx)
         (let [admits? (nat-read/arg-admits-fn kb g context)]
           (and (admits? t 0) (admits? t 1)))
         (if (context-scoped? context)
           (boolean (seq (unblocked kb (list g t t) context [{}])))
           (nil? (qkb/calculus-for kb g))))))

(defn- rule-bindings
  "The antecedent variables of `ants` bound to `x` from the fact slots `slot-ups` (each
  `[supers slot]`), starting from `bound` (the consequent variable a claim substitutes
  with `x`).  A positive symbol-head literal with no bound variable is left to the stored
  facts; one with a bound variable and no slot answering it makes the rule impossible.
  A variable-headed or self-answering literal binds its variables from a bound or ground
  side.  A negated literal binds nothing and is left to the proof; equality over equal
  terms, a ground positive counterpart, or a reflexive predicate over equal terms the
  context answers reflexively makes it impossible.  `[bvs :ok]` or `[bvs :impossible]`."
  [kb context rule-context tax inv x ants slot-ups unsafe bound]
  (let [lits (into []
                   (keep (fn [lit]
                           (when-let [[g args] (literal-parts lit)]
                             {:g g :args args :vars (sx/form-variables args)
                              :neg? (sx/negation? lit)
                              :unsafe? (unsafe-literal? unsafe g)
                              :sym? (tax/has-prop? tax :symmetric g nil)
                              :invs (when (= 2 (count args)) (inv g))})))
                   (mapcat sx/conjuncts ants))
        vars-of (fn [args kv]
                  (filter (fn [[a _]] (sx/variable? a)) (map vector args kv)))
        admit (fn [g]
                (inherit/memoized [::reflexive-admit g x context
                                   tax/*search* tax/*network-belief*]
                                  (fn []
                                    (let [f (inherit/memoized [::arg-admits g context
                                                               tax/*search* tax/*network-belief*]
                                                              (fn []
                                                                (nat-read/arg-admits-fn kb g context)))]
                                      (and (f x 0) (f x 1))))))]
    (loop [bvs bound fixed bound]
      (let [[bvs' fixed' bad?]
            (reduce
             (fn [[bvs fixed bad?] {:keys [g args vars neg? unsafe? sym? invs]}]
               (if bad?
                 [bvs fixed true]
                 (if neg?
                   (let [kv (mapv #(literal-known % fixed x) args)
                         eq? (contains? '#{equals sameAs} g)
                         refl? (and (symbol? g) (tax/has-prop? tax :reflexive g nil))
                         all-known? (every? some? kv)
                         equal? (and (seq kv) (apply = kv))
                         contradicted? (and all-known?
                                            (some (fn [{g2 :g args2 :args neg2 :neg?}]
                                                    (and (not neg2) (= g2 g)
                                                         (let [kv2 (mapv #(literal-known % fixed x) args2)]
                                                           (and (every? some? kv2) (= kv2 kv)))))
                                                  lits))
                         refuted? (or contradicted?
                                      (and eq? (or (and (seq args) (apply = args))
                                                   (and all-known? equal?)))
                                      (and refl? all-known? equal?
                                           (reflexive-refuted? kb context rule-context
                                                               g (first kv))))]
                     [bvs fixed (boolean refuted?)])
                   (let [match? (fn [v]
                                  (some (fn [[j a]]
                                          (some (fn [[up slot]]
                                                  (slot-match? up slot g args j a sym? invs))
                                                slot-ups))
                                        (var-positions args v)))
                         matched (filter match? vars)
                         slot-bvs (into bvs matched)
                         kv (mapv #(literal-known % slot-bvs x) args)
                         known (filter some? kv)
                         eq? (contains? '#{equals sameAs} g)
                         refl? (and (symbol? g) (tax/has-prop? tax :reflexive g nil))
                         all-known? (every? some? kv)
                         equal? (and (seq kv) (apply = kv))
                         fixed-x? (some (fn [[a v]]
                                          (and (= v x)
                                               (or (not (sx/variable? a)) (contains? fixed a))))
                                        (map vector args kv))]
                     (cond
                       unsafe?
                       (cond
                         eq?
                         (cond
                           (and all-known? equal?) [slot-bvs fixed false]
                           :else
                           (if (some #(= x %) kv)
                             (let [vs (vars-of args kv)]
                               [(into slot-bvs vs) (if fixed-x? (into fixed vs) fixed) false])
                             [slot-bvs fixed false]))
                         refl?
                         (if (admit g)
                           (cond
                             (and (seq args) (apply = args)) [slot-bvs fixed false]
                             (and all-known? equal?) [slot-bvs fixed false]
                             (and (seq known) (= 1 (count (distinct known))))
                             (if (some #(= x %) known)
                               [(into slot-bvs (vars-of args kv)) fixed false]
                               [slot-bvs fixed false])
                             :else [slot-bvs fixed false])
                           (let [bound-vars (filter #(contains? slot-bvs %) vars)
                                 matched-set (set matched)]
                             (cond
                               (and (seq matched) (every? matched-set bound-vars))
                               [slot-bvs fixed false]
                               (seq bound-vars) [slot-bvs fixed true]
                               :else [slot-bvs fixed false])))
                         :else
                         (if (some bvs vars) [(into slot-bvs vars) fixed false] [slot-bvs fixed false]))
                       :else
                       (let [bound-vars (filter #(contains? slot-bvs %) vars)
                             matched-set (set matched)]
                         (cond
                           (and (seq matched) (every? matched-set bound-vars))
                           [slot-bvs fixed false]
                           (seq bound-vars) [slot-bvs fixed true]
                           :else [slot-bvs fixed false])))))))
             [bvs fixed false] lits)]
        (if bad?
          [bvs' :impossible]
          (if (and (= bvs' bvs) (= fixed' fixed))
            [bvs :ok]
            (recur bvs' fixed')))))))

(defn- rule-by-antecedent
  "The chaining rules (forward or backward) stored under antecedent key `k`.  Held in the
  question memo for one pass."
  [kb k]
  (inherit/memoized [::rule-by-antecedent k]
                    (fn []
                      (let [idx (:index kb) recs (:records kb)]
                        (into []
                              (comp (keep #(p/get-sentex recs %))
                                    (filter #(or (rules/forward-sentex? %)
                                                 (rules/backward-sentex? %))))
                              (reads/as-stored-rules-by-antecedent-global idx k))))))

(defn- candidate-heads
  "The stored rule antecedent keys (`rule-keys`) a stored fact of functor `f` can answer:
  the keys among `f`'s supertypes, and the supertypes of every predicate inverse to one of
  them (an inverse partner answers its inverse's goals).  The stored keys and the closure
  are intersected by walking the smaller; a KB with no inverse declaration reads the
  closure as it is."
  [tax supers rule-keys f]
  (let [up (supers f)]
    (if (empty? (get @tax :inverse))
      (if (<= (count rule-keys) (count up))
        (into #{} (filter #(contains? up %)) rule-keys)
        (into #{} (filter #(contains? rule-keys %)) up))
      (let [cand (into up (comp (mapcat #(tax/inverses-of tax % nil)) (mapcat supers)) up)]
        (if (<= (count rule-keys) (count cand))
          (into #{} (filter #(contains? cand %)) rule-keys)
          (into #{} (filter #(contains? rule-keys %)) cand))))))

(defn- consequent-slots
  "The slots `[functor position direct?]` the consequent `c` produces for the variables
  `bvs` bound to `x`, or `:unbounded` when its predicate is a variable."
  [c bvs]
  (when (and (seq? c) (seq c))
    (let [q (first c)]
      (cond
        (sx/variable? q) :unbounded
        (not (symbol? q)) nil
        :else (into #{}
                    (keep-indexed (fn [i term]
                                    (let [j (inc i)]
                                      (cond
                                        (and (sx/variable? term) (contains? bvs term)) [q j true]
                                        (and (seq? term)
                                             (some bvs (sx/form-variables [term]))) [q j false]
                                        :else nil)))
                                  (rest c)))))))

(defn- rule-cache-read
  "`{:constants {x #{[functor position direct?]}} :constant-rules {x #{handle}}
  :rule-keys #{key} :unsafe-keys #{key} :unsafe-set unsafe}` read from the store: the
  individual constants chaining rules' consequents hold at a position and the rules holding
  each, the antecedent keys some stored rule takes, and those that name a variable or a
  self-answering predicate."
  [kb unsafe]
  (let [idx (:index kb) recs (:records kb)
        rules (->> (reads/as-stored-rules-in-global idx :rule)
                   (keep #(p/get-sentex recs %))
                   (filter #(or (rules/forward-sentex? %) (rules/backward-sentex? %))))
        [constants constant-rules]
        (reduce
         (fn [[m cr] rsx]
           (let [c (:consequent rsx)]
             (if (and (seq? c) (seq c)
                      (or (sx/plain-symbol? (first c)) (sx/variable? (first c))))
               (reduce (fn [[m cr] [j a]]
                         (if (and (symbol? a) (not (sx/variable? a)) (nm/individual? a))
                           [(update m a (fnil conj #{}) [(first c) j true])
                            (update cr a (fnil conj #{}) (:id rsx))]
                           [m cr]))
                       [m cr] (map-indexed (fn [i a] [(inc i) a]) (rest c)))
               [m cr])))
         [{} {}] rules)
        ks (reads/as-stored-rule-keys idx)]
    {:constants constants
     :constant-rules constant-rules
     :rule-keys ks
     :unsafe-keys (into #{}
                        (filter (fn [k] (let [g (if (and (vector? k) (= 2 (count k))
                                                         (= :not (first k)))
                                                  (second k) k)]
                                          (and (symbol? g) (unsafe-literal? unsafe g)))))
                        ks)
     :unsafe-set unsafe}))

(defn- rule-cache
  "The rule-move cache of `kb`: `rule-cache-read` held as `:rule-cache` in the
  `:engine-rules` atom until a rule moves (`kb/note-engine-rule-moved!`) or
  `kb/forget-engine-rules!` drops it, re-read when the self-answering predicate set
  `unsafe` changed since the held fill.  A fill installs only over the generation it read."
  [kb unsafe]
  (if-let [a (reasoning/engine-rules kb)]
    (loop []
      (let [held @a
            c    (:rule-cache held)]
        (if (and c (= (:unsafe-set c) unsafe))
          c
          (let [c' (rule-cache-read kb unsafe)]
            (if (compare-and-set! a held (assoc held :rule-cache c')) c' (recur))))))
    (rule-cache-read kb unsafe)))

(defn- stored-rule-keys
  "The antecedent keys some stored rule takes: the rule cache's set when it holds one,
  else the index's key set, which costs one read and no rule record."
  [kb]
  (if-some [c (when-let [a (reasoning/engine-rules kb)] (:rule-cache @a))]
    (:rule-keys c)
    (reads/as-stored-rule-keys (:index kb))))

(defn forward-rule-key-test
  "A membership test for the antecedent keys some stored forward or lazy rule takes, or
  nil when `stored?` is nil.  `stored?` is the index membership test
  `reads/stored-rule-key-test`; a key the stored rules take reads the rules filed under
  it, once per key, to decide their engines.  The rules are read in every context, since
  a rule stated in any context can fire on the facts an edge reaches and each firing
  checks its own placement."
  [kb stored?]
  (when stored?
    (let [idx  (:index kb)
          recs (:records kb)
          memo (volatile! {})]
      (fn [k]
        (caches/get-or!
         memo k
         #(and (stored? k)
               (boolean (some (fn [h]
                                (when-let [rsx (p/get-sentex recs h)]
                                  (or (rules/forward-sentex? rsx) (rules/lazy-sentex? rsx))))
                              (reads/as-stored-rules-by-antecedent-global idx k)))))))))

(defn- failed-bindings-entry
  "What a failed `rule-bindings` attempt read: the slot set `slots`, the antecedent
  literal predicates, and whether a variable-headed or self-answering literal lets any
  new slot match."
  [lits slots unsafe]
  (let [gs   (keep (fn [lit] (when-let [[g _] (literal-parts lit)]
                               (when (and (symbol? g) (not (sx/variable? g))) g)))
                   lits)
        any? (boolean (some (fn [lit] (when-let [[g _] (literal-parts lit)]
                                        (or (sx/variable? g) (contains? unsafe g))))
                            lits))]
    {:slots slots :preds (into #{} gs) :any? any?}))

(defn- failed-bindings-retry?
  "Could the slots added since `entry`'s attempt (`failed-bindings-entry`) let the rule
  bind?  `slot-ups` is the current `[supers slot]` list; a new slot answers a literal
  predicate `g` when `g` is in its supertypes, and a self-answering literal is retried
  on any new slot."
  [{:keys [slots preds any?]} slot-ups]
  (let [new (remove (fn [[_ slot]] (contains? slots slot)) slot-ups)]
    (and (seq new)
         (or any?
             (some (fn [[up _]] (some #(contains? up %) preds)) new)))))

(defn- x-closure
  "The slots `[functor position direct?]` of facts that can hold the individual `x` at an
  argument, stored or derived, and the chaining rules reached for `x` (`:rules`, a map from
  rule handle to `{:sentex rsx :vars #{v …}}`).  `extra` are slots the caller seeds (a
  moved sentence's own); `extra-rules` are rule sentexes the caller reached directly.  A
  rule whose consequent holds the constant `x` is reached from the rule cache even when no
  consequent variable binds `x`.  `context` is the claim view context's context: a concrete one
  lets a negated reflexive antecedent over the claim term refute a rule, and `'?ctx` only
  when every view context does.  Reads every context as a superset by the slots' and unsafe keys."
  ([kb x] (x-closure kb x #{} nil '?ctx))
  ([kb x extra] (x-closure kb x extra nil '?ctx))
  ([kb x extra extra-rules] (x-closure kb x extra extra-rules '?ctx))
  ([kb x extra extra-rules context]
   (inherit/memoized [:vaelii.impl.provers/x-closure x extra (mapv :id extra-rules) context
                      tax/*search* tax/*network-belief*]
                     (fn []
                       (let [tax (reasoning/taxonomy kb)
                             unsafe (self-answering-preds kb)
                             supers (supers-fn tax)
                             inv (memo-by #(tax/inverses-under tax % nil))
                             cache (rule-cache kb unsafe)
                             recs (:records kb)
                             const-rules (->> (concat (keep #(p/get-sentex recs %) (get-in cache [:constant-rules x]))
                                                      extra-rules)
                                              (remove nil?)
                                              (filter (fn [rsx]
                                                        (let [c (:consequent rsx)]
                                                          (and (seq? c) (seq c) (some #(= x %) (rest c))))))
                                              (into {} (map (juxt :id identity))))
                             seeds (into (into (term-slots kb x) (get-in cache [:constants x] #{})) extra)
                             by-key (memo-by #(rule-by-antecedent kb %))
                             heads (memo-by #(candidate-heads tax supers (:rule-keys cache) %))
                             extra-ids (into (set (keys const-rules)) (map :id) extra-rules)]
                         (loop [slots seeds
                                slot-ups (mapv (fn [slot] [(supers (first slot)) slot]) seeds)
                                seen #{}
                                rules {}
                                failed-at {}]
                           (let [ks (into (into (into #{} (mapcat (fn [[f _ _]] (heads f))) slots)
                                                (:unsafe-keys cache))
                                          extra-ids)
                                 fresh (->> (concat (mapcat by-key (disj ks extra-ids))
                                                    (vals const-rules) extra-rules)
                                            (remove nil?)
                                            (remove #(contains? seen (:id %)))
                                            (remove #(let [f (get failed-at (:id %))]
                                                       (and f (not (failed-bindings-retry?
                                                                    f slot-ups)))))
                                            distinct)]
                             (if (empty? fresh)
                               {:slots slots :rules rules}
                               (let [fresh-by-id (into {} (map (juxt :id identity)) fresh)
                                     [slots' slot-ups' rules' failed]
                                     (reduce
                                      (fn [[slots slot-ups rules failed] rsx]
                                        (let [ants (:antecedent rsx) c (:consequent rsx)
                                              rctx (:context rsx)
                                              cvs (when (seq? c) (distinct (filter sx/variable? c)))
                                              const? (and (seq? c) (some #(= x %) (rest c)))
                                              add-rule (fn [rules bvs]
                                                         (update rules (:id rsx)
                                                                 (fn [e] {:sentex rsx
                                                                          :vars (into (or (:vars e) #{}) bvs)})))
                                              add-slots (fn [slots slot-ups cs]
                                                          (let [new (remove #(contains? slots %) cs)]
                                                            [(into slots cs)
                                                             (into slot-ups
                                                                   (map (fn [slot]
                                                                          [(supers (first slot)) slot]))
                                                                   new)]))
                                              [slots slot-ups rules failed?]
                                              (reduce
                                               (fn [[slots slot-ups rules failed?] v]
                                                 (let [[bvs st] (rule-bindings kb context rctx tax inv x ants slot-ups
                                                                               unsafe #{v})]
                                                   (if (= :impossible st)
                                                     [slots slot-ups rules true]
                                                     (let [cs (consequent-slots c bvs)]
                                                       (if (= :unbounded cs)
                                                         [slots slot-ups (add-rule rules bvs) failed?]
                                                         (let [[slots slot-ups] (add-slots slots slot-ups cs)]
                                                           [slots slot-ups (add-rule rules bvs) failed?]))))))
                                               [slots slot-ups rules false] cvs)
                                              [slots slot-ups rules failed?]
                                              (if (and const? (not (contains? rules (:id rsx))))
                                                (let [[bvs st] (rule-bindings kb context rctx tax inv x ants slot-ups
                                                                              unsafe #{})]
                                                  (if (= :impossible st)
                                                    [slots slot-ups rules true]
                                                    [slots slot-ups (add-rule rules bvs) failed?]))
                                                [slots slot-ups rules failed?])]
                                          [slots slot-ups rules (cond-> failed failed? (conj (:id rsx)))]))
                                      [slots slot-ups rules #{}] fresh)
                                     vars-of (fn [m] (into {} (map (fn [[h e]] [h (:vars e)])) m))]
                                 (if (and (seq failed) (= slots slots') (= (vars-of rules) (vars-of rules')))
                                   {:slots slots' :rules rules'}
                                   (recur slots' slot-ups'
                                          (into seen (remove failed (map :id fresh)))
                                          rules'
                                          (reduce (fn [m id]
                                                    (if (contains? m id)
                                                      m
                                                      (let [lits (mapcat sx/conjuncts
                                                                         (:antecedent (get fresh-by-id id)))]
                                                        (assoc m id (failed-bindings-entry lits slots unsafe)))))
                                                  failed-at failed))))))))))))

(defn- stored-terms-at
  "The symbols `keep?` accepts at argument `pos` of the stored facts whose functor is `f`
  or a spec of it, read unscoped; `nested?` takes the symbols inside the argument's
  compound term instead of the argument itself."
  [kb f pos nested? keep?]
  (let [tax (reasoning/taxonomy kb) idx (:index kb) recs (:records kb)]
    (into #{}
          (comp (mapcat #(reads/as-stored-with-functor idx %))
                (keep (fn [h]
                        (let [s (p/get-sentex recs h)
                              sen (when (and s (nil? (:antecedent s))) (:sentence s))]
                          (when (and (seq? sen) (symbol? (first sen)) (< pos (count sen)))
                            (let [a (nth sen pos)]
                              (if nested?
                                (not-empty (filter keep? (term-symbols a)))
                                (when (and (symbol? a) (not (sx/variable? a)) (keep? a))
                                  a))))))))
          (tax/specs-global tax f))))

;; `literal-bound-terms` -> `derivable-terms` -> `rule-var-terms` -> `literal-bound-terms`: one cycle.
(declare rule-var-terms derivable-terms)

(defn- literal-bound-terms
  "The terms `keep?` accepts that the positive literal `(g args)` can bind `v` to.  The
  answer is `:any` when a variable-headed or self-answering literal binds `v` to any term.
  Otherwise it is the terms derivable at the answering positions of `g` and its specs: the
  literal's position, the mirrored position for a symmetric `g`, and the swapped position
  for an inverse partner of `g`.  A self-answering literal also yields the constants
  beside `v` that `keep?` accepts.  Read over every context as a superset."
  [kb tax inv unsafe memo g args v keep?]
  (let [n (count args)
        occ (var-positions args v)
        self? (or (contains? '#{equals sameAs} g)
                  (and (symbol? g) (tax/has-prop? tax :reflexive g nil)))]
    (cond
      (and (sx/variable? g) (seq occ)) :any
      (and self? (seq occ))
      (let [consts (for [[j _] occ
                         [k b] (map-indexed (fn [i x] [(inc i) x]) args)
                         :when (not= k j)
                         :when (and (symbol? b) (not (sx/variable? b)) (keep? b))]
                     b)]
        (if (seq consts) (set consts) :any))
      (seq occ)
      (let [results (mapcat (fn [[j a]]
                              (let [direct? (= a v)
                                    terms (fn [p i] (derivable-terms kb tax inv unsafe memo p i (not direct?) keep?))]
                                (concat [(terms g j)]
                                        (when (and (= 2 n) (tax/has-prop? tax :symmetric g nil))
                                          [(terms g (- 3 j))])
                                        (when (= 2 n)
                                          (map #(terms % (- 3 j)) (inv g))))))
                            occ)]
        (if (some #(= :any %) results)
          :any
          (into #{} (mapcat identity) (remove nil? results))))
      :else #{})))

(defn- rule-var-terms
  "The terms `keep?` accepts that the rule `rsx`'s antecedent can bind its consequent
  variable `v` to: `:any` when a positive antecedent literal binds `v` to any term, else
  the union of `literal-bound-terms` over the positive conjuncts."
  [kb tax inv unsafe rsx v memo keep?]
  (let [ts (map (fn [lit]
                  (when-not (sx/negation? lit)
                    (when-let [[g args] (literal-parts lit)]
                      (literal-bound-terms kb tax inv unsafe memo g args v keep?))))
                (mapcat sx/conjuncts (:antecedent rsx)))]
    (if (some #(= :any %) ts) :any (into #{} (mapcat identity) (remove nil? ts)))))

(defn- derivable-terms
  "The terms `keep?` accepts that can appear at argument `pos` of a fact with predicate
  `pred`, stored or derived, read over every context.  They are the terms the stored facts
  of `pred` and its specs hold there.  They also include the constants rules concluding
  `pred` or a spec put there, and the terms those rules put at a variable position through
  their antecedents.  `:any` when a rule concluding `pred` or a spec has a variable
  consequent predicate or binds a variable to any term.  Memoized in `memo` for one call;
  a `[pred pos]` already being read contributes nothing new."
  [kb tax inv unsafe memo pred pos nested? keep?]
  (let [k [pred pos nested? keep?]]
    (if-let [e (get @memo k)]
      (if (= :done (:state e)) (:terms e) #{})
      (do
        (swap! memo assoc k {:state :in-progress :terms #{}})
        (let [stored (stored-terms-at kb pred pos nested? keep?)
              terms (reduce
                     (fn [acc rsx]
                       (let [c (:consequent rsx)]
                         (if (and (seq? c) (seq c))
                           (let [q (first c)]
                             (cond
                               (sx/variable? q)
                               (if (or (rules/forward-sentex? rsx) (rules/backward-sentex? rsx))
                                 (reduced :any)
                                 acc)
                               (and (symbol? q) (< pos (count c)))
                               (let [term (nth c pos)]
                                 (cond
                                   (and (symbol? term) (not (sx/variable? term))
                                        (keep? term))
                                   (if nested? acc (conj acc term))
                                   (sx/variable? term)
                                   (let [ts (rule-var-terms kb tax inv unsafe rsx term memo keep?)]
                                     (if (= :any ts) (reduced :any) (into acc ts)))
                                   (and nested? (seq? term) (seq (sx/form-variables [term])))
                                   (let [ts (mapcat #(let [t (rule-var-terms kb tax inv unsafe rsx % memo keep?)]
                                                       [t])
                                                    (sx/form-variables [term]))]
                                     (if (some #(= :any %) ts)
                                       (reduced :any)
                                       (into acc (mapcat identity ts))))
                                   :else acc))
                               :else acc))
                           acc)))
                     stored
                     (->> (res/concluding-rule-handles kb pred '?ctx nil)
                          (keep #(p/get-sentex (:records kb) %))
                          (filter #(or (rules/forward-sentex? %) (rules/backward-sentex? %)))))
              terms (if (= :any terms) :any (into #{} terms))]
          (swap! memo assoc k {:state :done :terms terms})
          terms)))))

(defn- variable-predicate-symbols
  "The predicate symbols the variable `q` can bind to through the antecedent literals of
  `rule`.  They are the symbols the antecedent names and the predicate terms derivable at
  the positions `q` occurs at in each positive antecedent literal.  Those positions are
  its own, the mirrored position of a symmetric binary predicate, and the swapped
  position of an inverse partner.  Read over every context as a superset over every
  view context, since each asker re-reads its own.  `:any` when an antecedent binds `q` to any
  term or a chaining rule's consequent predicate is a variable."
  [kb rule q]
  (let [tax (reasoning/taxonomy kb)
        inv (memo-by #(tax/inverses-under tax % nil))
        unsafe (self-answering-preds kb)
        memo (atom {})
        keep? #(or (nm/predicate? %) (nm/type-symbol? %))
        bound (mapcat
               (fn [lit]
                 (when-not (sx/negation? lit)
                   (when-let [[g args] (literal-parts lit)]
                     (let [n (count args)]
                       (for [[j a] (var-positions args q)
                             :let [nested? (not= a q)]
                             r (concat [(derivable-terms kb tax inv unsafe memo g j nested? keep?)]
                                       (when (and (= 2 n) (tax/has-prop? tax :symmetric g nil))
                                         [(derivable-terms kb tax inv unsafe memo g (- 3 j) nested? keep?)])
                                       (when (= 2 n)
                                         (map #(derivable-terms kb tax inv unsafe memo % (- 3 j) nested? keep?)
                                              (inv g))))]
                         r)))))
               (mapcat sx/conjuncts (:antecedents rule)))]
    (if (some #(= :any %) bound)
      :any
      (into (sentence-symbols (:antecedents rule)) (mapcat identity) (remove nil? bound)))))

(defn- rule-declared-types
  "The instance types the rule `rule` (`{:consequent :antecedents}`) can claim at `position`
  in `context`.  They are those `res/arg-constraints-at` names on its consequent's
  predicate there.  For a variable consequent predicate they are the instance types
  declared on any predicate the antecedent names or can bind the predicate variable to
  (`variable-predicate-symbols`).  Every stored declared type when that answers `:any`."
  [kb context rule position]
  (let [c (:consequent rule) q (first c)]
    (if (sx/variable? q)
      (let [ps (variable-predicate-symbols kb rule q)]
        (if (= :any ps)
          (backward-arg-types kb)
          (into #{} (mapcat #(predicate-declared-types kb % context)) ps)))
      (into #{}
            (keep #(when (= :instance (:kind %))
                     (let [t (:type %)] (when (symbol? t) t))))
            (res/arg-constraints-at kb q context position)))))

(defn- rule-seed-slots
  "The slots `[functor position direct? x]` the rule `rsx`'s consequent can hold `x` at.
  Each consequent constant individual gives a slot.  For each consequent variable `v`, the
  positions whose term is `v` (or a compound holding `v`) give slots at the terms the
  antecedent binds `v` to (`rule-var-terms`).  `:all` when an antecedent binds a
  consequent variable to any term."
  [kb rsx]
  (let [tax (reasoning/taxonomy kb)
        inv (memo-by #(tax/inverses-under tax % nil))
        unsafe (self-answering-preds kb)
        memo (atom {})
        c (:consequent rsx) q (first c)]
    (when (and (seq? c) (seq c) (symbol? q))
      (let [res (reduce
                 (fn [acc j]
                   (let [term (nth c j)]
                     (cond
                       (and (symbol? term) (not (sx/variable? term)) (nm/individual? term))
                       (update acc :slots conj [q j true term])
                       (sx/variable? term)
                       (let [ts (rule-var-terms kb tax inv unsafe rsx term memo nm/individual?)]
                         (if (= :any ts)
                           (reduced :all)
                           (update acc :slots into (map (fn [x] [q j true x]) ts))))
                       (and (seq? term) (seq (sx/form-variables [term])))
                       (let [vs (map #(rule-var-terms kb tax inv unsafe rsx % memo nm/individual?)
                                     (sx/form-variables [term]))]
                         (if (some #(= :any %) vs)
                           (reduced :all)
                           (update acc :slots into (map (fn [x] [q j false x])
                                                        (into #{} (mapcat identity) vs)))))
                       :else acc)))
                 {:slots #{}} (range 1 (count c)))]
        (if (= :all res) :all (:slots res))))))

(defn- claim-reach-for
  "The stored memberships `(S x)` a claim `(T x)` the closure `closure` reaches can deny.
  For each reached rule, a consequent position holding `x` (the term is a variable bound to
  `x` or a constant `x`) declares a type `T` there.  A consequent position holding another
  individual constant `c` declares a type `T` there too.  For a variable consequent
  predicate, `T` is a type declared on the predicates the antecedent names or can bind the
  predicate variable to.  A consequent variable not bound to `x` holds the terms the
  antecedent binds it to (`rule-var-terms`).  The answer is the stored unary facts `(S x)`
  or `(S c)` of the types separated from `T`, read unscoped."
  [kb x closure]
  (let [tax (reasoning/taxonomy kb)
        inv (memo-by #(tax/inverses-under tax % nil))
        unsafe (self-answering-preds kb)
        memo (atom {})]
    (into #{}
          (mapcat (fn [[_ {:keys [sentex vars]}]]
                    (let [c (:consequent sentex) q (first c)
                          ants (:antecedent sentex)
                          var-q? (sx/variable? q)
                          rule {:consequent c :antecedents ants}]
                      (when (and (seq? c) (seq c) (symbol? q))
                        (for [n (range 1 (count c))
                              :let [term (nth c n)
                                    xs (cond
                                         (and (sx/variable? term) (contains? vars term)) [x]
                                         (and (symbol? term) (not (sx/variable? term))
                                              (nm/individual? term)) [term]
                                         (and var-q? (sx/variable? term))
                                         (let [ts (rule-var-terms kb tax inv unsafe
                                                                  {:antecedent ants} term memo
                                                                  nm/individual?)]
                                           (if (= :any ts) :any (seq ts)))
                                         (and var-q? (seq? term) (seq (sx/form-variables [term])))
                                         (let [vs (map #(rule-var-terms kb tax inv unsafe
                                                                        {:antecedent ants} % memo
                                                                        nm/individual?)
                                                       (sx/form-variables [term]))]
                                           (if (some #(= :any %) vs)
                                             :any
                                             (seq (into #{} (mapcat identity) vs))))
                                         :else nil)]
                              :when (some? xs)
                              T (rule-declared-types kb '?ctx rule n)
                              :let [ts (separated-type-set kb #{T})]
                              :when (seq ts)
                              h (if (= :any xs)
                                  (stored-unary-handles kb ts)
                                  (reduce (fn [acc x']
                                            (into acc (membership-handles-at kb [x'] ts)))
                                          #{} xs))]
                          h)))))
          (:rules closure))))

(defn- claim-candidates
  "The `backward-declared-rules`-shaped entries for `x` in `context`, derived from the reached
  rules of `closure` alone.  For each reached rule visible, believed and not hidden in
  `context`, the positions its consequent holds `x` at (a variable in `vars` or the
  constant `x`) are kept.  A kept position also declares a type `sep?` separates from `S`
  (`rule-declared-types`, which reads the predicates a variable consequent predicate's
  antecedent names or can bind the predicate variable to)."
  [kb context x sep? closure]
  (let [hidden? (exc/hidden-fn kb context)]
    (keep (fn [[_ {:keys [sentex vars]}]]
            (when (and (rules/backward-sentex? sentex)
                       (res/rule-believed? kb (:id sentex))
                       (res/rule-visible-from? kb context (:context sentex))
                       (not (and hidden? (hidden? (:id sentex)))))
              (let [c (:consequent sentex) q (first c)
                    rule {:consequent c :antecedents (:antecedent sentex)}]
                (when (and (seq? c) (not (sx/negation? c)) (not (sx/dotted? c))
                           (or (sx/plain-symbol? q) (sx/variable? q)))
                  (let [ps (filter (fn [n]
                                     (let [term (nth c n)]
                                       (and (or (and (sx/variable? term) (contains? vars term))
                                                (= term x))
                                            (some sep? (rule-declared-types kb context rule n)))))
                                   (range 1 (count c)))]
                    (when (seq ps)
                      {:handle (:id sentex) :consequent c :antecedents (:antecedent sentex)
                       :parsed (delay (parse-rule kb sentex context))
                       :context (:context sentex) :positions (vec ps)}))))))
          (:rules closure))))

(defn backward-arg-claims
  "The backward-derived argument-type memberships a stored membership `sentence` `(S x)`
  denies in `context`, as `inherit/separated-claims` reads a preservation claim: one
  `{:sentence (T x) :context context :claim rule-handle :handles [handle …] :class class}`
  per backward rule visible in `context`.  The rule concludes a fact with `x` at a position
  an instance declaration types with a `T` the taxonomy separates from `S` at `context`.
  `:claim` is the rule handle and `:handles` the other stored supports the proof read: the
  declaration, the rules, and every stored fact matching a leaf goal (all matching facts at
  one goal).  Reads `x-closure` and the rule cache, expanding `claim-rule-reach`; empty unless both checks are bound."
  [kb sentence context]
  (let [[s x] sentence]
    (when (and (backward-arg-enabled? kb)
               res/*wff-check* res/*conclusion-check*
               (seq? sentence) (= 2 (count sentence))
               (symbol? s) (symbol? x) (nm/individual? x))
      (let [tax  (reasoning/taxonomy kb)
            sep? (tax/separation-test tax s context)]
        (when sep?
          (let [recs    (:records kb)
                tms     (reasoning/tms kb)
                closure (x-closure kb x #{} nil context)
                rules   (claim-candidates kb context x sep? closure)]
            (binding [*backward-arg-deriving* (conj *backward-arg-deriving* [context x])
                      *backward-arg-claim-rules* (set (keys (:rules closure)))
                      *backward-arg-claim-contexts* (conj *backward-arg-claim-contexts* context)]
              (into []
                    (for [{:keys [handle position conclusion x' supports]}
                          (mapcat #(backward-conclusions kb x context % true) rules)
                          :when (and (= x x') (seq? conclusion) (symbol? (first conclusion)))
                          e (filter #(and (= :instance (:kind %)) (symbol? (:type %)) (sep? (:type %)))
                                    (res/arg-constraints-at kb (first conclusion) context position))
                          :let [t     (:type e)
                                usage {:sentence conclusion :context context :support #{handle}}
                                sups  (into (or supports #{}) cat
                                            (derivation-supports kb [t usage e (:via e) t] context))
                                hs    (disj sups handle)]
                          :when (seq sups)]
                      {:sentence (list t x)
                       :context context
                       :claim handle
                       :handles (vec (nm/sort-by-content-key
                                      (juxt #(sx/sentence-of (p/get-sentex recs %))
                                            #(:context (p/get-sentex recs %)))
                                      nm/compare-form hs))
                       :class (reduce strength/min (map #(jtms/defeat-class tms %) sups))})))))))))

(defn backward-arg-readings
  "The readings of the backward-derived argument-type claims a stored membership
  `sentence` denies, read unscoped at `'?ctx` as `inherit/denial-readings` reads a
  preservation reading: one `{:handles [h …] :contexts [c …]}` per claim, the supports
  the derivation rests on and the contexts they are stated in.  Empty unless
  `res/*wff-check*` and `res/*conclusion-check*` are bound."
  [kb sentence]
  (when (backward-arg-enabled? kb)
    (let [recs (:records kb)]
      (into []
            (for [{:keys [claim handles]} (backward-arg-claims kb sentence '?ctx)
                  :let [hs (into #{claim} handles)]]
              {:handles hs
               :contexts (into #{} (keep #(some-> (p/get-sentex recs %) :context)) hs)})))))

(defn- declaration-arg-type
  "The declared type `T` of an instance declaration sentence `(arg P n T)` or
  `(argAndRest P n T)`, else nil."
  [sen]
  (when (and (seq? sen) (= 4 (count sen))
             (contains? '#{arg argAndRest} (first sen))
             (symbol? (nth sen 3)))
    (nth sen 3)))

(defn- declaration-claim-reach
  "The stored memberships `(S x)` a moved instance declaration `(arg P n T)` or
  `(argAndRest P n T)` can give a backward-derived claim against, read unscoped.  For each
  rule concluding `P` or a spec of `P` (or with a variable consequent predicate) at a
  position the declaration covers, the term there is a variable `v` or an individual
  constant.  The answer is the stored memberships `(S x)` of the types separated from `T`
  at the terms the rule's antecedent binds `v` to (`rule-var-terms`).  Every stored
  membership of those types is returned when a term is bound to any term.  Reads the
  unscoped closures and the stored facts as a superset over every view context."
  [kb sen]
  (when-let [t (declaration-arg-type sen)]
    (let [[k p n] sen
          rest? (= 'argAndRest k)
          tax (reasoning/taxonomy kb)
          inv (memo-by #(tax/inverses-under tax % nil))
          unsafe (self-answering-preds kb)
          memo (atom {})
          sep (separated-type-set kb #{t})
          broad (delay (stored-unary-handles kb sep))
          rules (->> (res/concluding-rule-handles kb p '?ctx nil)
                     (keep #(p/get-sentex (:records kb) %))
                     (filter #(or (rules/forward-sentex? %) (rules/backward-sentex? %))))]
      (when (seq sep)
        (into #{}
              (mapcat (fn [rsx]
                        (let [c (:consequent rsx) q (first c)]
                          (if (and (seq? c) (seq c) (or (sx/plain-symbol? q) (sx/variable? q)))
                            (for [n' (range 1 (count c))
                                  :when (if rest? (>= n' n) (= n' n))
                                  :let [term (nth c n')
                                        ts (cond
                                             (and (symbol? term) (not (sx/variable? term))
                                                  (nm/individual? term))
                                             #{term}
                                             (sx/variable? term)
                                             (let [v (rule-var-terms kb tax inv unsafe rsx term memo nm/individual?)]
                                               (if (= :any v) :any v))
                                             :else #{})]
                                  :when (not= :all ts)
                                  :let [hs (if (= :any ts)
                                             @broad
                                             (membership-handles-at kb ts sep))]
                                  h hs]
                              h)
                            nil)))
                      rules))))))

(defn- fact-claim-reach
  "The stored memberships `(S x)` a moved fact sentence `sen` `(F a1 … ak)` can give a
  backward-derived claim against, read unscoped as a superset over every view context.  The
  closure from each individual symbol the sentence holds at an argument reaches the
  memberships of its claims (`claim-reach-for`).  A rule with a variable consequent
  predicate that an argument position binds that predicate variable in contributes its
  consequent terms' memberships (`claim-reach-for` over the rule)."
  [kb sen]
  (let [body (if (sx/negation? sen) (second sen) sen)]
    (when (and (seq? body) (symbol? (first body)))
      (let [f (first body) args (vec (rest body))
            seed (into #{}
                       (mapcat (fn [i]
                                 (let [a (nth args i) j (inc i)]
                                   (map (fn [x] [f j (symbol? a) x]) (term-individuals a))))
                               (range (count args))))
            by-x (group-by #(nth % 3) seed)
            tax (reasoning/taxonomy kb)
            supers (supers-fn tax)
            inv (memo-by #(tax/inverses-under tax % nil))
            rule-keys (stored-rule-keys kb)
            slots (into #{}
                        (mapcat (fn [i]
                                  (let [a (nth args i) j (inc i)]
                                    (cond
                                      (and (symbol? a) (not (sx/variable? a))) [[f j true]]
                                      (seq? a) [[f j false]]
                                      :else nil))))
                        (range (count args)))
            slot-ups (mapv (fn [slot] [(supers (first slot)) slot]) slots)
            varq (into {}
                       (keep (fn [rsx]
                               (let [c (:consequent rsx) q (first c)]
                                 (when (and (seq? c) (sx/variable? q)
                                            (some (fn [lit]
                                                    (when-not (sx/negation? lit)
                                                      (when-let [[g largs] (literal-parts lit)]
                                                        (let [sym? (tax/has-prop? tax :symmetric g nil)
                                                              invs (when (= 2 (count largs)) (inv g))]
                                                          (some (fn [[j a]]
                                                                  (some (fn [[up slot]]
                                                                          (slot-match? up slot g largs j a sym? invs))
                                                                        slot-ups))
                                                                (var-positions largs q))))))
                                                  (mapcat sx/conjuncts (:antecedent rsx))))
                                   [(:id rsx) {:sentex rsx :vars #{}}]))))
                       (mapcat #(rule-by-antecedent kb %) (candidate-heads tax supers rule-keys f)))]
        (into #{}
              (concat
               (mapcat (fn [[x sls]]
                         (let [extra (into #{} (map (fn [[f' j d _]] [f' j d])) sls)
                               closure (x-closure kb x extra)]
                           (claim-reach-for kb x closure)))
                       by-x)
               (when (seq varq)
                 (claim-reach-for kb nil {:rules varq}))))))))

(defn- rule-claim-reach
  "The stored memberships `(S x)` a moved rule sentence `(implies A C)` can give a
  backward-derived claim against, read unscoped.  The closure starts from the slots the
  rule's consequent holds terms at: its consequent constants, and the terms its antecedent
  binds its consequent variables to by `rule-var-terms`.  `claim-reach-for` runs on each.
  Every stored membership of a type separated from a type the rule declares is returned
  when an antecedent binds a consequent variable to any term."
  [kb sen]
  (let [c (nth sen 2) q (first c)
        ants (sx/rule-antecedents sen)
        rsx {:antecedent ants :antecedents ants :consequent c}]
    (if-not (symbol? q)
      #{}
      (let [seeds (rule-seed-slots kb rsx)]
        (if (= :all seeds)
          (let [types (into #{}
                            (mapcat #(rule-declared-types kb '?ctx rsx %))
                            (range 1 (count c)))]
            (if (seq types)
              (stored-unary-handles kb (separated-type-set kb types))
              #{}))
          (let [by-x (group-by #(nth % 3) seeds)]
            (into #{}
                  (mapcat (fn [[x sls]]
                            (let [extra (into #{} (map (fn [[f j d _]] [f j d])) sls)
                                  closure (x-closure kb x extra [rsx])]
                              (claim-reach-for kb x closure))))
                  by-x)))))))

(defn backward-arg-claim-reach
  "The stored memberships `(S x)` a backward-derived argument-type claim could deny when
  the sentence `sen` arrives or leaves, read unscoped and belief unread as a superset over
  terms and contexts.  A rule `(implies A C)` returns the memberships the terms its
  antecedent binds at a declared position on `C` can hold (`rule-claim-reach`).  An
  instance declaration `(arg P n T)` or `(argAndRest P n T)` returns the memberships the
  rules it constrains can claim at a covered position (`declaration-claim-reach`).  Any
  other sentence is taken as an antecedent fact (`fact-claim-reach`)."
  [kb sen]
  (when (backward-arg-enabled? kb)
    (cond
      (and (seq? sen) (= 'implies (first sen)) (= 3 (count sen))
           (seq? (nth sen 2)))
      (rule-claim-reach kb sen)
      (declaration-arg-type sen) (declaration-claim-reach kb sen)
      :else (fact-claim-reach kb sen))))

(defn backward-arg-separated-reach
  "The stored memberships `(S x)` whose backward-derived argument-type claim a move of the
  separation ends `ends` can create or remove, read unscoped.  They are the stored unary
  facts of the types separated from an instance type a declaration names at or below one
  of `ends`.  `upper`, when given, is the edge's upper end: only its separations move for
  the types below `ends`, so the types are those separated from `upper`, not all the
  lower types' partners.  Reads the unscoped declarations as a superset over every view context:
  each asker re-reads its own."
  ([kb ends] (backward-arg-separated-reach kb ends nil nil))
  ([kb ends upper] (backward-arg-separated-reach kb ends upper nil))
  ([kb ends upper sep-types]
   (when (and (seq ends) (backward-arg-enabled? kb))
     (let [tax (reasoning/taxonomy kb)
           ts  (into #{}
                     (keep (fn [[_ b _]]
                             (let [t (get b '?t)]
                               (when (and (symbol? t) (not (sx/variable? t))) t))))
                     (concat (res/matches-visible kb (list 'arg '?p '?n '?t) '?ctx)
                             (res/matches-visible kb (list 'argAndRest '?p '?n '?t) '?ctx)))
           below (into #{} (filter (fn [t] (some #(tax/genl? tax t % '?ctx) ends))) ts)]
       (when (seq below)
         (stored-unary-handles
          kb (if (some? sep-types)
               sep-types
               (separated-type-set
                kb (if (and (symbol? upper) (not (sx/variable? upper)))
                     #{upper}
                     below)))))))))

(defn backward-arg-reach
  "The stored memberships `(S x)` a backward-derived argument-type claim could deny, read
  from every context and belief unread.  For each backward rule with a declared instance
  type `T` at a position, the answer holds the stored unary memberships `(S x)` of the
  types separated from `T`.  The terms are those the rule's antecedent binds the consequent
  variable there to (or the constant there).  Every stored membership of those types is
  held when an antecedent binds the variable to any term.  For a variable consequent
  predicate, the types are those declared on the predicates the antecedent names or can
  bind the predicate variable to.  This is the whole-store question a recover asks."
  [kb]
  (when (backward-arg-enabled? kb)
    (inherit/with-memo
      (let [tax (reasoning/taxonomy kb)
            inv (memo-by #(tax/inverses-under tax % nil))
            unsafe (self-answering-preds kb)
            memo (atom {})
            unary (memo-by #(stored-unary-handles kb %))
            rules (backward-declared-rules kb '?ctx nil)]
        (into #{}
              (mapcat (fn [r]
                        (let [c (:consequent r) ants (:antecedents r)]
                          (when (seq? c)
                            (mapcat (fn [n]
                                      (let [sep (separated-type-set
                                                 kb (rule-declared-types kb '?ctx r n))]
                                        (when (seq sep)
                                          (let [term (nth c n)
                                                ts (cond
                                                     (and (symbol? term) (not (sx/variable? term))
                                                          (nm/individual? term))
                                                     #{term}
                                                     (sx/variable? term)
                                                     (let [v (rule-var-terms kb tax inv unsafe
                                                                             {:antecedent ants} term memo
                                                                             nm/individual?)]
                                                       (if (= :any v) :any v))
                                                     :else #{})]
                                            (if (= :any ts)
                                              (unary sep)
                                              (membership-handles-at kb ts sep))))))
                                    (range 1 (count c)))))))
              rules)))))

(defn- uncovered-declarations
  "The `(arg P n T')` declarations `context` sees whose `T'` is `t` or a spec of it and
  whose memberships no stored one covers, as distinct `[P n]` pairs: every such
  declaration under the constraint-only reading, and under the entailing reading those
  whose `T'` `arity/mintable-type?` refuses."
  [kb t context]
  (let [tax     (reasoning/taxonomy kb)
        ix      (:index kb)
        minted? (if argument/*assertive-arg-types?* #(arity/mintable-type? kb %) (constantly false))]
    (distinct
     (for [s (tax/specs tax t context)
           :when (and (symbol? s) (pos? (reads/stored-count-with-arg-global ix 3 s)) (not (minted? s)))
           [_ b] (res/matches-visible kb (list 'arg '?p '?n s) context)
           :let [p (get b '?p) n (get b '?n)]
           :when (and (symbol? p) (pos-int? n))]
       [p n]))))

(defn- open-candidates
  "The individuals at argument `n` of a stored fact of `P` or a predicate below it, for
  each `[P n]` of `uncovered-declarations`, stated in a context `context` sees, each
  narrowed to `context`'s ancestor set.  A candidate set, which `ArgTypeProver` filters
  through the ground test."
  [kb t context]
  (let [tax  (reasoning/taxonomy kb)
        ix   (:index kb)
        seen (when (res/visible-supporter-fn kb context) (set (tax/context-up tax context)))]
    (distinct
     (for [[p n] (uncovered-declarations kb t context)
           p'    (tax/specs tax p context)
           a     (reads/as-stored-atoms-at-global ix p' n)
           :when (and (nm/individual? a)
                      (or (nil? seen) (seq (reads/as-stored-contexts-with-arg-in ix p' n a seen))))]
       a))))

(defn- open-type-goal?
  "Is `goal` `(t ?x)`, a constant type over an open argument, with a declaration
  `uncovered-declarations` finds?"
  [kb goal context]
  (let [[t x] goal]
    (and (symbol? t) (not (pvar? t)) (pvar? x)
         (boolean (seq (uncovered-declarations kb t context))))))

(defrecord ArgTypeProver []
  Prover
  ;; `(Type Individual)`, and `(Type ?x)` where a declaration no stored membership covers can type an individual
  (applicable? [_ kb goal context]
    (and (sequential? goal) (= 1 (count (rest goal)))
         (or (nm/individual? (second goal)) (open-type-goal? kb goal context))))
  (est-bindings [_ _ _ _] 3)
  (cost         [_ _ _ _] :lookup)               ; lazy scan of the individual's believed sentexes — the ground test stops at the first witness
  (completeness [_ _ _ _] 50)                  ; augments stored type facts
  (solve [_ kb goal context]
    (let [[t x] goal]
      (if (pvar? x)
        ;; each candidate kept by the ground test, so the open answers are the ground ones
        (distinct
         (concat
          (for [a (open-candidates kb t context)
                :when (some #(= t %) (inferred-types kb a context))]
            {x a})
          (for [[super _ _ _ _ a] (backward-arg-derivations kb x context t)
                :when (or (pvar? t) (= t super))]
            {x a})))
        (let [types (inferred-types kb x context)]
          (if (pvar? t)
            (distinct
             (concat (map (fn [ty] {t ty}) types)
                     (map (fn [[super _ _ _ _ _]] {t super})
                          (backward-arg-derivations kb x context nil))))
            ;; ground `(Type x)`: `some` short-circuits the lazy `inferred-types` at the
            ;; first sentex that witnesses `t`, so a ground membership never types x in full
            (if (or (some #(= t %) types)
                    (seq (backward-arg-derivations kb x context t)))
              [{}] []))))))

  SupportingProver
  ;; Both sets are empty, for `TransitivePredicateProver`'s reason: the functors answered
  ;; are every type and the functors read every predicate.  `vantage/post-hoc` reaches
  ;; `solve-with-support` through `placeable-prover?`.
  (support-functors [_] #{})
  (support-sources  [_] #{})
  ;; One pair per derivation and route rather than per binding, so a binding two usages
  ;; derive appears once for each with its own handles.  The bindings in order of first
  ;; appearance are `solve`'s.
  (solve-with-support [_ kb goal context]
    (let [[t x] goal]
      (distinct
       (concat
        (for [a   (if (pvar? x) (open-candidates kb t context) [x])
              d   (type-derivations kb a context)
              :when (or (pvar? t) (= t (first d)))
              sup (derivation-supports kb d context)]
          [(cond (pvar? t) {t (first d)} (pvar? x) {x a} :else {}) sup])
        (for [[super usage c via ty a] (backward-arg-derivations
                                        kb x context
                                        (when (and (symbol? t) (not (pvar? t))) t))
              :when (or (pvar? t) (= t super))
              sup (derivation-supports kb [super usage c via ty] context)
              :when (or (nil? (:admit? res/*conclusion-check*))
                        ((:admit? res/*conclusion-check*) (:sentence usage) sup))]
          [(cond (pvar? t) {t super} (pvar? x) {x a} :else {}) sup]))))))

;; ---- the argument-type meta-predicates, answered up genl ----------------
;; `(arg petMammal 1 animal)` succeeds off a stored `(arg petMammal 1 mammal)` when
;; `(genl mammal animal)`, as `check` walks it, so `assert` and `ask` agree.  A bounded
;; closure walk answers here instead of declaring the meta-predicates `transitiveInArg`,
;; which would route every `arg`/`genlArg` lookup through the preservation prover.  The
;; predicate position reaches down; an unconditional type reaches up, except `interArg`'s
;; trigger, which is contravariant.  On-demand and non-materializing, so it follows belief.
(def ^:private meta-constraint-shape
  "By functor: the goal-list index of the predicate, the position-number indices that must
  match a stored declaration exactly, the type indices that reach UP `genl` (covariant) and
  those that reach DOWN (contravariant).  Only `interArg`'s trigger is contravariant; the
  homogeneity constraints hold their type in `:fixed`.  The table covers the whole
  `:argument-constraint` family, `quotedArg` included, so `ask` agrees with
  `checks/declaration-reader` and the entry point (docs/argtypes.md)."
  '{arg      {:pred 1 :fixed [2] :types-up [3]}
    genlArg     {:pred 1 :fixed [2] :types-up [3]}
    quotedArg   {:pred 1 :fixed [2] :types-up [3]}
    interArg {:pred 1 :fixed [2 4] :types-up [5] :types-down [3]}
    ;; `argArg` names positions only, so both are fixed and only the predicate descends
    argArg   {:pred 1 :fixed [2 3]}
    ;; `interArgEqual`'s trigger is a value compared by `=`, so it is fixed with both
    ;; positions, and its target type reads up genl as `arg`'s does
    interArgEqual {:pred 1 :fixed [2 3 4] :types-up [5]}
    ;; the covering constraints: an every-position form has no fixed position, a tail
    ;; form fixes its start and reads its one type up genl as the singular forms do
    args           {:pred 1 :types-up [2]}
    argsGenl        {:pred 1 :types-up [2]}
    argAndRest      {:pred 1 :fixed [2] :types-up [3]}
    argAndRestGenl  {:pred 1 :fixed [2] :types-up [3]}
    quotedArgAndRest {:pred 1 :fixed [2] :types-up [3]}
    ;; the homogeneity constraints: the one type is trigger and target at once, so it is
    ;; covariant as a target and contravariant as a trigger and reaches neither way —
    ;; `(interArgs R animal)` convicts a reptile beside a plant that `(interArgs R
    ;; mammal)` admits, and the narrower one convicts a mammal beside a reptile the wider
    ;; one admits.  The type and the start match a stored declaration exactly, and only
    ;; the predicate position descends.
    interArgs       {:pred 1 :fixed [2]}
    interArgAndRest {:pred 1 :fixed [2 3]}})

(def meta-constraint-functors
  "The argument constraints this prover answers along the `genl` closure, as a set —
  `meta-constraint-shape`'s keys.  Public because `predicates/check-facets` holds it and
  `checks/constraint-declaration-functors` to enumerating exactly it, so a spelling one
  reads and the other omits cannot mean two things."
  (set (keys meta-constraint-shape)))

(defn- meta-generalizes?
  "Does a stored declaration on `goal`'s predicate or a super-predicate answer `goal`
  once each type position is read the way its variance allows?"
  [kb goal context]
  (when-let [{:keys [pred fixed types-up types-down]} (meta-constraint-shape (nm/functor goal))]
    (let [tax  (reasoning/taxonomy kb)
          k    (nm/functor goal)
          gvec (vec goal)
          qp   (nth gvec pred)]
      (boolean
       (some
        (fn [p']
          (let [probe (cons k (map (fn [i] (if (= i pred) p' (symbol (str "?g" i))))
                                   (range 1 (count gvec))))]
            (some
             (fn [[_h b]]
               (let [sval (fn [i] (if (= i pred) p' (get b (symbol (str "?g" i)))))]
                 (and (every? #(= (sval %) (nth gvec %)) fixed)
                      ;; covariant: the stored type sits at or below the queried one
                      (every? #(tax/genl? tax (sval %) (nth gvec %) context) types-up)
                      ;; contravariant: the queried type sits at or below the stored one
                      (every? #(tax/genl? tax (nth gvec %) (sval %) context) types-down))))
             (res/matches-visible kb probe context))))
        (res/constraining-predicates kb k qp context))))))

(defrecord MetaConstraintProver []   ; (arg/genlArg/quotedArg/interArg P n T …) up the genl closure
  Prover
  (applicable? [_ _ goal _]
    (and (sequential? goal)
         (contains? meta-constraint-shape (nm/functor goal))
         (empty? (sx/free-vars goal))))
  (est-bindings [_ _ _ _] 1)
  (cost         [_ _ _ _] :compute)   ; a closure walk, not a lookup — like TransitiveInArgProver
  (completeness [_ _ _ _] 50)         ; augments FactProver's stored match, never shadows it
  (solve [_ kb goal context]
    (if (meta-generalizes? kb goal context) [{}] [])))

;; ---- rules (backward chaining through the engine) -----------------------

(defn candidate-rules
  "Rules concluding the goal's predicate or a spec of it, at argument heads the goal's do not
  exclude (`res/goal-heads`), restricted to the backward-capable ones.  A rule concluding a
  subtype answers a supertype goal, and `subsuming-unify` binds the goal variable to the
  subtype instance.  Each carries its `exceptWhen` guard (`parse-rule`).

  A rule is not a candidate when the asking context cannot see it, when the KB no longer
  believes it, or when a believed visibility `except` hides it.

  The result is in content order, `[sentence context]` under `nm/compare-form`, since
  `prove-within`'s `:max-results` and the node engine's frontier truncate on this list."
  [kb goal context]
  (when (sequential? goal)
    (let [hidden? (exc/hidden-fn kb context)
          ;; the ancestor set `rule-visible-from?` reads, so the index fetches no rule the
          ;; filter below would drop
          visible (when (and (symbol? context) (not (sx/variable? context)))
                    (tax/context-up (reasoning/taxonomy kb) context))]
      (->> (res/concluding-rule-handles kb (first goal) context visible (res/goal-heads goal))
           (map #(p/get-sentex (:records kb) %))
           (filter rules/backward-sentex?)
           (filter #(res/rule-believed? kb (:id %)))
           (filter #(res/rule-visible-from? kb context (:context %)))
           (remove #(and hidden? (hidden? (:id %))))
           (nm/sort-by-content-key (juxt sx/sentence-of :context))
           (map #(parse-rule kb % context))))))

;; ---- the engine ---------------------------------------------------------

(def default-provers
  [(->TransitivityProver) (->GenlMonadProver) (->ContextPartsProver) (->SliceOrderProver) (->ForeverProver)
   (->DisjointnessProver) (->CommonGenlProver)
   (->TransitivePredicateProver) (->TransitiveInArgProver) (->SymmetricProver) (->InverseProver) (->ReflexiveProver)
   (->EvaluableProver) (->ExpressionKindProver) (->NonemptyProver) (->StoredLengthProver) (->ResultTypeProver) (->ArgPositionProver) (->DifferentProver) (->ProxyTermProver) (->EqualityProver) (->EqualityUnificationProver) (->EvaluateProver) (->QuantityProver)
   (->AdmitsArgnumProver)
   (->UnknownProver) (->ThereExistsProver) (->ForallProver) (->ClosedExtentProver)
   (->StoredSentenceProver) (->MonotonicReadProver)
   (->DefnSufficientProver) (->DefnNecessaryNegationProver) (->DisjointnessNegationProver)
   (->NegatesProver)
   (->StructureProver)
   (->CoveringProver)
   (->AggregateProver) (->BeliefProjectionProver)
   ;; FactProver before ArgTypeProver and MetaConstraintProver: all are :lookup /
   ;; completeness 50, so vector order breaks the stable-sort tie in the union path.  The
   ;; stored fact is the cheaper witness, and the union is lazy + `distinct`, so a consumer
   ;; taking one answer gets it before the inferred-type scan is forced.
   (->FactProver) (->MetaConstraintProver) (->ArgTypeProver)])

(def default-prover-functors
  "The functor names each `default-provers` member claims in its `applicable?` by name,
  keyed by the member's class.  A member that reads a stored declaration, a taxonomy
  property or the goal's shape claims no fixed name and maps to `#{}`.  `quality/unmentioned`
  reads the union, and `query_status_test` walks `default-provers` so a new member with no
  entry fails there.  `sx/deferred-predicates` and the KB's evaluatables are read beside
  this map, not through it."
  {TransitivityProver        transitive-predicates
   GenlMonadProver           #{'genlMonad}
   ContextPartsProver        #{'cxMonadOf 'cxTimeOf}
   SliceOrderProver          (set (keys slice-orders))
   ForeverProver             #{'subintervalOf 'includesInstant}
   DisjointnessProver        #{'disjoint}
   CommonGenlProver          (set (keys common-genl-predicates))
   TransitivePredicateProver #{}
   TransitiveInArgProver     #{}
   SymmetricProver           #{}
   InverseProver             #{}
   ReflexiveProver           #{}
   EvaluableProver           evaluable-predicates
   ExpressionKindProver      expression-kind-predicates
   NonemptyProver            #{'nonempty}
   StoredLengthProver        #{'storedTupleLength}
   ResultTypeProver          #{}
   ArgPositionProver         #{'argN}
   DifferentProver           #{'different}
   ProxyTermProver           #{'proxy_term}
   EqualityProver            closure-equations
   EqualityUnificationProver closure-equations
   EvaluateProver            #{'evaluate}
   QuantityProver            measure-comparisons
   AdmitsArgnumProver        #{'admitsArgnum}
   UnknownProver             #{sx/unknown-functor}
   ThereExistsProver         #{sx/there-exists-functor}
   ForallProver              #{sx/forall-functor}
   ClosedExtentProver        #{}
   StoredSentenceProver      #{sx/stored-sentence-functor}
   MonotonicReadProver       #{sx/monotonic-read-functor}
   DefnSufficientProver      #{}
   DefnNecessaryNegationProver #{}
   DisjointnessNegationProver #{}
   NegatesProver             #{}
   StructureProver           (into (set (keys sx/structure-relations))
                                   (keys sx/structure-predicates))
   CoveringProver            #{}
   AggregateProver           (set (keys sx/aggregate-functors))
   BeliefProjectionProver    #{}
   FactProver                #{}
   MetaConstraintProver      meta-constraint-functors
   ArgTypeProver             #{}})

(defn registry [kb] (if-let [pv (:provers kb)] @pv default-provers))

(defn- static-reading
  "`static-reading` answers `r` when it is a constant, and nil when it is a fn read per goal."
  [r]
  (when (or (number? r) (keyword? r)) r))

(defn describe-prover
  "`describe-prover` answers one registered prover as a map.  `:name` is the record's
  simple class name and `:pred` an `EvaluatableFn`'s predicate.  `:answers` holds the
  functor names it claims and `:sources` the functors it reads.  `:cost` and
  `:completeness` hold the values that do not depend on the goal, `:arities` and `:result`
  an evaluatable's arities and output slot, and `:default?` whether it is a built-in.

  `:answers` is nil for a prover whose claimed names this namespace does not know; a
  supporting prover reports its non-empty `support-functors`, else its default entry."
  [kb p]
  (let [support?   (cap/has? SupportingProver p)
        evaluable? (instance? EvaluatableFn p)
        fn?        (or (instance? FnProver p) (instance? SupportingFnProver p))]
    {:name (or (not-empty (.getSimpleName (class p))) (.getName (class p)))
     :pred (when evaluable? (:pred p))
     :arities (when evaluable? (not-empty (:arities p)))
     :result (when evaluable? (:result p))
     :answers (cond
                evaluable? #{(:pred p)}
                support?   (or (not-empty (support-functors p))
                               (get default-prover-functors (class p)))
                :else      (get default-prover-functors (class p)))
     :sources (when support? (support-sources p))
     :cost (cond
             evaluable? (:cost-tier p)
             fn?        (static-reading (:cost-of p))
             :else      (try (cost p kb nil nil) (catch Throwable _ nil)))
     :completeness (cond
                     evaluable? (:complete p)
                     fn?        (static-reading (:complete p))
                     :else      (try (completeness p kb nil nil) (catch Throwable _ nil)))
     :default? (some #(identical? % p) default-provers)}))

;; ---- the optional reasoners ----------------------------------------------
;; Resolved at runtime by name, so loading this namespace loads none of the leaf
;; algebras (docs/qcn.md).  `vaelii.core/reasoners` and `add-reasoner` are the public
;; surface; a KB records the names it registered (`vaelii.impl.kb/add-reasoners!`).

(def reasoner-vars
  "The reasoners a KB can register by name, and the var holding each one's constructor.
  `vaelii.core/reasoner` documents each one."
  '{:rcc8        vaelii.impl.space/spatial-prover
    :cardinal    vaelii.impl.orientation/orientation-prover
    :relative    vaelii.impl.relative/relative-prover
    :distance    vaelii.impl.distance/distance-prover
    :allen       vaelii.impl.interval/allen-prover
    :point       vaelii.impl.point/point-prover
    :duration    vaelii.impl.duration/duration-prover
    :metric-time vaelii.impl.stp/stp-prover
    :sign        vaelii.impl.sign/sign-prover
    :calendar    vaelii.impl.calendar/calendar-prover
    :includes-instant vaelii.impl.point/includes-instant-prover
    :tightest-start-bound vaelii.impl.point-order/tightest-start-bound-prover
    :brave-cautious vaelii.impl.asp.prover/brave-cautious-prover})

(defn reasoner-names
  "The names of the optional reasoners, sorted."
  []
  (vec (sort (keys reasoner-vars))))

(defn check-reasoner-name!
  "`nm`, or a refusal naming the reasoners there are.  `:unknown-option`: naming a
  reasoner that does not exist is a bad argument from a caller, never something a
  sentence can be checked into."
  [nm]
  (when-not (contains? reasoner-vars nm)
    (throw (ex-info (str "no such reasoner: " (pr-str nm) " — want one of "
                         (str/join ", " (map pr-str (reasoner-names))))
                    {:type :unknown-option :mismatch :bad-value :reasoner nm
                     :known (reasoner-names)})))
  nm)

(defn reasoner
  "The prover the reasoner named `nm` registers, or `check-reasoner-name!`'s refusal."
  [nm]
  ((requiring-resolve (reasoner-vars (check-reasoner-name! nm)))))

;; ---- which provers are even worth asking ---------------------------------

(defn fact-prover?
  "Is this *the* stored-fact prover — the one that answers by matching the store, and
  whose answers therefore each name a sentex with a context?"
  [pr] (instance? FactProver pr))

(defn applicable-provers
  "The applicable provers for `goal`, in registry order.

  One function rather than three copies of the same `filterv`: `solve-goal-with`
  decides what runs, `est-goal` decides whether a complete estimate exists, and `plan`
  reports both — so a sweep that drifted between them would make the diagnostic lie
  about the dispatch it is there to explain.  A literal holding `sx/no-match` at a term
  position (`res/names-no-match?`) names no term there, so only the stored-fact prover
  reads it, and it matches nothing (docs/nat.md, Read path)."
  [kb provers goal context]
  (filterv #(budget/checked-call
             (fn [] (applicable? % kb goal context)))
           (if (res/names-no-match? kb goal) (filterv fact-prover? provers) provers)))

;; Membership tests for the lookup-to-query stack (vaelii.impl.levels), which runs
;; the engine over a *subset* of the registry: level 5 with the transitive provers
;; alone, level 6 with everything except backward chaining.  Knowing which record is
;; which belongs here, next to the records.

(defn transitive-prover?
  "Does this prover compute a transitive closure — genl/genlCx through the cached
  taxonomy, or a predicate declared `(transitive P)`?"
  [pr] (or (instance? TransitivityProver pr) (instance? TransitivePredicateProver pr)))

(defn placeable-prover?
  "Does every answer `pr` gives name the stored sentexes it rests on, one answer per
  derivation, and rest on no absence?  The stored-fact prover's answers each name a
  match; `ArgTypeProver`'s carry their usage and declaration (`solve-with-support`).  Both
  give one answer per `genl` route a subsumption crosses (`subsumption-routes`).

  `vaelii.impl.vantage` asks it of every applicable prover to decide whether a literal is
  inside post-hoc placement's domain.  A walk over stored hops is outside it, since its
  support names one chain where several chains may derive the pair.  An answer resting on
  an absence is outside it too: the unscoped pass sees facts a view context does not, so it can
  lose an answer the view context gives."
  [pr] (or (instance? FactProver pr) (instance? ArgTypeProver pr)))

;; ---- which registered provers can say what their answer rests on ---------

(defonce ^{:private true
           :doc "`[registry-vector {:answers #{functor} :sources #{functor}}]`, memoized against the
  registry's **identity**.

  A volatile pair rather than a map, for `qcn-kb/registered-calculi`'s reason: the
  overwhelmingly common registry is the `default-provers` vector itself, so one entry
  answers every KB that registered nothing *and* every stretch of writing on one that
  did.  A `swap!` on the registry produces a new value, so it simply misses and
  recomputes; last write wins and the pair is written as one value, so a lost race costs a
  recomputation and cannot answer wrongly."}
  registry-support
  (volatile! nil))

(defn- support-summary
  "The registered `SupportingProver`s' functors, as `{:answers … :sources … :reading …
  :provers …}`: what they answer with support, what they read to do it, `{source
  answers}` pairing each source with the functors of the provers reading it, and the
  provers themselves.

  A miss is a `cap/has?` scan of the registry plus two set unions; a
  hit is a deref and an identity compare.  Empty on both keys for the shipped registry
  minus nothing — `QuantityProver` is in `default-provers`, so the answers set is the
  measure comparisons even for a KB that registered no prover of its own."
  [kb]
  (let [pv (registry kb)
        [reg answer] @registry-support]
    (if (identical? pv reg)
      answer
      (let [ps (filterv #(cap/has? SupportingProver %) pv)
            v  {:answers (into #{} (mapcat support-functors) ps)
                :sources (into #{} (mapcat support-sources) ps)
                :reading (reduce (fn [m pr]
                                   (let [fs (support-functors pr)]
                                     (reduce #(update %1 %2 (fnil into #{}) fs)
                                             m (support-sources pr))))
                                 {} ps)
                :provers ps}]
        (vreset! registry-support [pv v])
        v))))

(defn support-answered-preds
  "The functors a registered `SupportingProver` answers — the antecedents forward chaining
  discharges through `solve-goal-with-support` so the firing carries what the answer rested
  on."
  [kb]
  (:answers (support-summary kb)))

(defn- claimed-functors
  "The functors a registered prover claims by class: a default prover's
  `default-prover-functors`, an `EvaluatableFn`'s predicate, or a `SupportingProver`'s
  non-empty `support-functors`.  Nil when the prover is one whose answer set this
  namespace cannot name — an arbitrary `add-prover` function or record, or a
  `SupportingProver` outside the default map whose `support-functors` is empty."
  [pr]
  (cond
    (contains? default-prover-functors (class pr)) (get default-prover-functors (class pr))
    (instance? EvaluatableFn pr)                   #{(:pred pr)}
    (cap/has? SupportingProver pr)                 (not-empty (support-functors pr))
    :else                                          nil))

(defn prover-answerable?
  "Could a registered prover answer `goal`, or some instantiation of its variables, in
  `context`?  False only when no prover applies to `goal` as written, no registered prover
  could answer its functor on another instantiation, and its functor carries no `:modal`
  mark or inherit declaration a prover reads.  The `:transitive`, `:symmetric`,
  `:reflexive` and inverse provers apply as written, so `applicable-provers` decides them.
  A `FactProver` is left out: the caller asks `rewrite-query/fact-matches` for stored
  matches.  A registered prover whose answer set this namespace cannot name makes every
  goal prover-answerable, so a caller pruning on false keeps every prover's answers."
  [kb goal context]
  (let [pv (registry kb)
        f  (when (sequential? goal) (first goal))]
    (or (boolean (seq (remove fact-prover? (applicable-provers kb pv goal context))))
        (boolean
         (and (symbol? f)
              (not (sx/variable? f))
              (or (some (fn [pr]
                          (let [claimed (claimed-functors pr)]
                            (or (nil? claimed) (contains? claimed f))))
                        pv)
                  (tax/has-prop? (reasoning/taxonomy kb) :modal f context)
                  (seq (inherit/positions kb f context))))))))

(defn support-est-override
  "An `:est-override` for `vaelii.impl.plan/order` that costs a literal a registered
  `SupportingProver` answers by that prover's `est-bindings`, the largest where several
  apply, and returns nil for every other goal so the index model ranks it.

  Forward chaining (`vaelii.impl.chain/planned-join`) plans with this beside
  `evaluatable-est-override`.  The join answers such a literal by computation as well as
  by matching, so its stored-row count is not its fan-out: `includesInstant` stores no rows
  and reports `deferred-est` for an open argument, which places it after its binders."
  [kb]
  (let [{:keys [answers provers]} (support-summary kb)]
    (fn [goal bound]
      (when (and (sequential? goal) (contains? answers (first goal)))
        (let [ps   (filterv #(and (contains? (support-functors %) (first goal))
                                  (applicable? % kb goal '?ctx))
                            provers)
              ests (map #(est-bindings % kb goal '?ctx) ps)]
          (when (seq ests) (est-under (reduce max ests) ps kb goal '?ctx bound)))))))

(defn open-kind-goal?
  "Is `goal` `(k ?v)`, `k` an expression kind and `?v` a variable, with
  `ExpressionKindProver` registered?  It answers none while `?v` is open, as
  `quoted-form` is nil for a variable."
  [kb goal]
  (and (sequential? goal) (= 2 (count goal))
       (contains? expression-kind-predicates (first goal))
       (sx/variable? (second goal))
       (boolean (some #(instance? ExpressionKindProver %) (:provers (support-summary kb))))))

(defn open-kind-unanswered?
  "Is `goal` an `open-kind-goal?` that no registered prover answers with support at
  `contexts`: no `SupportingProver` other than `ExpressionKindProver` applicable at one of
  `contexts` (`applicable-provers`)?  Any other prover's answer carries an empty support it
  does not report (`solve-goal-reporting-support`), which a forward join drops
  (`chain/solve-computed`)."
  [kb goal contexts]
  (and (open-kind-goal? kb goal)
       (every? (fn [p]
                 (or (instance? ExpressionKindProver p)
                     (not-any? #(applicable? p kb goal %) contexts)))
               (:provers (support-summary kb)))))

(defn separation-est-override
  "An `:est-override` for `vaelii.impl.plan/order` that costs a `disjoint` literal by
  `DisjointnessProver`'s `est-bindings`, and returns nil for every other goal.  Forward
  chaining (`vaelii.impl.chain/planned-join`) answers the literal from the separations as
  well as from the stored sentences, so its stored-row count is not its fan-out.  A goal
  with both ends open waits for a binder (`chain/open-ends`) and is answered from the
  stored sentences alone, so it takes the index model's estimate, which costs no read of
  the separation declarations."
  [kb]
  (fn [goal _bound]
    (when (and (binary-pred? goal 'disjoint)
               (or (ground? (second goal)) (ground? (nth goal 2))))
      (est-bindings (->DisjointnessProver) kb goal '?ctx))))

(defn relation-moved-answers
  "The functors the registered `ExpressionKindProver` answers that what the KB states of a
  relation can move: those at or above a kind `stated-kinds` gives, read globally because
  the re-join reads every context.  Nil when no `ExpressionKindProver` is registered."
  [kb]
  (when-let [pr (first (filter #(instance? ExpressionKindProver %) (:provers (support-summary kb))))]
    (let [tx (reasoning/taxonomy kb)
          fs (support-functors pr)]
      (not-empty (into #{} (mapcat #(tax/genls-global-among tx % fs)) stated-kind-floor)))))

(defn quoted-anywhere?
  "Does a stored sentex hold a quoting function's application (`sx/quoting-functors`)?
  One term-index fetch per quoting function, belief unread (`reads/as-stored-with-term`)."
  [kb]
  (boolean (some #(seq (reads/as-stored-with-term (:index kb) %)) sx/quoting-functors)))

(defn quoted-head?
  "Does a stored sentex hold a quoted application `(F (r …))` whose head is `r`, `F` a
  quoting function?  One term-index intersection per quoting function names the
  candidates (`reads/as-stored-with-terms`), and each candidate's record is read for the
  form; belief is unread."
  [kb r]
  (let [recs (:records kb)]
    (boolean
     (some (fn [f]
             (some (fn [h]
                     (when-let [rec (p/get-sentex recs h)]
                       (some #(and (sequential? %) (= 2 (count %)) (= f (first %))
                                   (sequential? (second %)) (= r (first (second %))))
                             (tree-seq sequential? seq (sx/sentence-of rec)))))
                   (reads/as-stored-with-terms (:index kb) [f r])))
           sx/quoting-functors))))

(defn- relation-membership?
  "Is `s` a membership `(T r)` of a symbol in a type `T` at or below `relation`, which can
  move `r`'s kind (`stated-kinds`), with a quoted application headed by `r` stored
  (`quoted-head?`)?  The type test is a lookup in `relation`'s subtypes, read globally
  (`tax/specs-global`), which the taxonomy holds until a `genl` edge moves, and only a
  membership that passes it reads the term index."
  [kb s]
  (and (seq? s) (= 2 (count s))
       (let [t (first s)]
         (and (symbol? t) (not (sx/variable? t)) (symbol? (second s))
              (contains? (tax/specs-global (reasoning/taxonomy kb) 'relation) t)
              (quoted-head? kb (second s))))))

(defn- length-read?
  "Does a stored rule, in any context, carry an antecedent on `storedTupleLength`?  Every
  context, because `special/rules-taking` re-joins the rules stated in any.  The rule index
  read once and held as `:length?` in the `:engine-rules` atom until `kb/note-engine-rule-moved!`
  or `kb/forget-engine-rules!` drops it; a fill installs only over the generation it read."
  [kb]
  (let [read #(boolean (seq (reads/as-stored-rules-by-antecedent-global
                             (:index kb) 'storedTupleLength)))]
    (if-let [a (reasoning/engine-rules kb)]
      (loop []
        (let [held @a]
          (if (contains? held :length?)
            (:length? held)
            (let [r? (read)]
              (if (compare-and-set! a held (assoc held :length? r?)) r? (recur))))))
      (read))))

(defn stored-length-moved?
  "Does the positive fact `s` arriving or leaving move what a registered
  `StoredLengthProver` answers to a rule?  It moves the answer when a stored rule reads
  `storedTupleLength` (`length-read?`) and at most one fact of `s`'s functor is stored at
  its length, in any context.  That fact is then the length's first or its last left.  The count fetches every context
  because `storedTupleLength` is defined over them all, and is not read while no rule
  reads the predicate."
  [kb s]
  (and (seq? s) (symbol? (first s)) (not (sx/variable? (first s)))
       (not= sx/not-functor (first s))
       (some #(instance? StoredLengthProver %) (:provers (support-summary kb)))
       (length-read? kb)
       (<= (reads/stored-count-shape-tuples-global (:index kb) (first s) (dec (count s))) 1)))

(defn support-answers-reading
  "The functors answered by the registered `SupportingProver`s that read `src`, or nil
  when none reads it: the answers the datum `s`, on `src`, can move.  A supporter reads a
  `genl` path up to the goal's predicate, so an edge `s` installs (`tax/installed-edges`)
  moves only the answers at or above its upper end.  Those are read globally, because the
  re-join reads every context.  The read walks down from the answers
  (`tax/genls-global-among`), so its cost does not grow with the upper end's depth.  A membership that can move a relation's
  kind (`relation-membership?`) moves `relation-moved-answers` whatever its functor, and a
  length's first or last fact (`stored-length-moved?`) moves `storedTupleLength`."
  [kb src s]
  (let [read (when-let [answers (not-empty (get (:reading (support-summary kb)) src))]
               (if (contains? tax/edge-installing-functors src)
                 (let [tx (reasoning/taxonomy kb)]
                   (not-empty (into #{} (mapcat (fn [[_ super]] (tax/genls-global-among tx super answers)))
                                    (tax/installed-edges s))))
                 answers))]
    (cond-> (if-let [moved (when (relation-membership? kb s) (relation-moved-answers kb))]
              (into (or read #{}) moved)
              read)
      (stored-length-moved? kb s) (-> (or #{}) (conj 'storedTupleLength)))))

(defn support-delta-source?
  "Does the datum `s`, on `src`, move a `SupportingProver`'s answers only as a supporter
  of them: is `src` a functor some registered supporter reads, not one a `genl` edge is
  derived from (`tax/edge-installing-functors`), and `s` not a membership moving a relation's
  kind (`relation-membership?`)?  Then an answer `s` makes newly given names `s` in its
  support, by the protocol's second obligation (`prover-types/SupportingProver`), and
  the re-join `s` owes keeps only the rows that rest on it (`chain/run-owed-rejoin`).
  The caller asks it of a positive datum only: a negation defeats a row, and the answer
  it widens rests on what remains."
  [kb src s]
  (boolean (and (contains? (:reading (support-summary kb)) src)
                (not (contains? tax/edge-installing-functors src))
                (not (relation-membership? kb s)))))

(defn support-source-preds
  "The functors a registered `SupportingProver` *reads*.  A datum on one of these moves an
  answer no antecedent of the rule names, so it re-joins the rules carrying a
  `support-answered-preds` antecedent (`chain/fire-rules-for`) rather than triggering them
  — which is what makes such a firing independent of whether the table or the facts
  arrived first."
  [kb]
  (:sources (support-summary kb)))

(defn held-contexts
  "The contexts holding a stored fact on one of `preds`, either polarity, or one of the
  sentexes the handles `also` name, as a set: each predicate's predicate-extent children,
  with no record fetch, and one record fetch per handle of `also`.

  Read from the store rather than from belief, which over-approximates in the safe
  direction: a context whose only such fact is defeated is listed, reads nothing, and
  answers nothing."
  [kb preds also]
  (let [idx  (:index kb)
        recs (:records kb)]
    (-> #{}
        (into (mapcat #(first (reads/as-stored-contexts-with-functor-global idx %))) preds)
        (into (keep (fn [h] (:context (p/get-sentex recs h)))) also))))

(defn source-contexts
  "Every context worth answering a support-carrying goal at, given `preds`: the contexts
  holding one of those facts (`held-contexts`), and the contexts where two or more of them meet
  (`tax/meet-closure`).  A caller passes the whole registry's sources (`support-source-preds`),
  which over-approximates harmlessly and shares one read across a run.

  A reading is what a view context sees through its `genlCx` ancestor set, so a context inheriting
  two contexts closes a metric network neither closes alone (`qcn-kb/reader-contexts`).  A
  wildcard context would read every context into one reading that no view context has.  Resident on
  the KB's `:qcn` atom, keyed by the change clock.  `also` names further handles whose contexts
  are parties to the meet: declarations a reading needs beside its facts."
  ([kb preds] (source-contexts kb preds nil))
  ([kb preds also]
   (observe/cached
    (:clock kb) (reasoning/qcn kb) [::source-contexts preds also]
    (fn [_stale]
      (tax/meet-closure (reasoning/taxonomy kb) (held-contexts kb preds also))))))

(defn- adjacent-edge-contexts
  "The contexts supporting a `genl` edge out of each type of `subs` or into each type of
  `supers`, through every active edge: one adjacency read per type and one supporter
  read per edge."
  [tx subs supers]
  (into #{}
        (comp cat (remove nil?))
        (concat (for [a subs, b (tax/direct-genls-global tx a)] (tax/edge-contexts tx :genl [a b]))
                (for [b supers, a (tax/direct-specs-global tx b)] (tax/edge-contexts tx :genl [a b])))))

(defn nonempty-contexts
  "The contexts a forward join asks the ground `(nonempty C)` `g` at, or nil for any other
  goal: `source-contexts` over `preds` with the subtypes of `C` added, so every context
  holding a member reads the answer, and the contexts stating a `genl` edge into one of
  those subtypes are parties to the meet.  The subtypes are read over every context, and
  each context asks the answer from its own vantage."
  [kb preds g]
  (when-let [c (nonempty-type g)]
    (let [tx (reasoning/taxonomy kb)
          ss (tax/specs-global tx c)]
      (tax/meet-closure tx (into (held-contexts kb (into (set preds) ss) nil)
                                 (adjacent-edge-contexts tx nil ss))))))

(defn nonempty-source?
  "Can `s` arriving, leaving or moving in belief move what a registered `NonemptyProver`
  answers?  True of a membership `(T x)` of a ground term in a constant type, of a
  sentence installing a `genl` edge (`tax/installed-edges`) and of a `genlCx` edge.  A
  shape test and a scan of the registered supporters; no index fetch."
  [kb s]
  (boolean
   (and (seq? s)
        (let [f (first s)]
          (or (and (= 2 (count s)) (symbol? f) (not (sx/variable? f)) (not= sx/not-functor f)
                   (sx/ground-term? (second s)))
              (= 'genlCx f)
              (and (contains? tax/edge-installing-functors f) (seq (tax/installed-edges s)))))
        (some #(instance? NonemptyProver %) (:provers (support-summary kb))))))

(defn- supporter-contexts
  "The contexts stating a supporter of one of the taxonomy keys `ks`, believed or not; a
  supporter with no recorded context adds none."
  [tx ks]
  (into #{} (comp (mapcat #(vals (tax/supporters tx %))) (remove nil?)) ks))

(defn- prover-ingredient-contexts
  "The contexts holding a stored fact that every answer `pr` gives `goal` rests on, or
  nil for a prover this does not describe: one arm per prover in docs/contexts.md's
  ingredient table.  A superset is harmless; a context missed is a view context the joint
  reading never asks.  The `genl` closures, the inverse partners and the `negates`
  declarations are read through every edge: a context holding a fact its own view contexts
  cannot use is asked, and answers nothing."
  [kb pr goal]
  (let [tx (reasoning/taxonomy kb)
        f  (nm/functor goal)
        held #(held-contexts kb % nil)]
    (cond
      (instance? ArgTypeProver pr)
      (if (pvar? (second goal))
        (held (into #{} (mapcat #(tax/specs-global tx (first %)))
                    (uncovered-declarations kb f '?ctx)))
        (held-contexts kb nil (reads/as-stored-with-term (:index kb) (second goal))))

      (instance? SymmetricProver pr) (held (tax/specs-global tx f))
      (instance? TransitivePredicateProver pr)
      (held (into (tax/specs-global tx f) (tax/inverses-under tx f)))
      (instance? InverseProver pr)
      (held (if (sx/negation? goal)
              (into #{} (mapcat #(tax/genls-global tx %)) (tax/inverses-over tx (first (second goal))))
              (into #{} (mapcat #(tax/specs-global tx %)) (tax/inverses-under tx f))))
      (instance? MetaConstraintProver pr) (held #{f})
      (instance? ReflexiveProver pr) (set (vals (tax/prop-supporter-contexts tx :reflexive f)))

      (and (instance? TransitivityProver pr) (= 'genl f))
      (let [[_ a b] goal]
        (if (or (ground? a) (ground? b))
          (adjacent-edge-contexts tx (when (ground? a) [a]) (when (ground? b) [b]))
          (held tax/edge-installing-functors)))
      (instance? CommonGenlProver pr)
      (let [[_ _ types] (or (common-genl-goal goal) (common-genl-negation goal))]
        (adjacent-edge-contexts tx types nil))
      (or (instance? DisjointnessProver pr) (instance? DisjointnessNegationProver pr))
      (held (conj tax/separation-functors 'disjoint))
      (instance? NegatesProver pr)
      (supporter-contexts tx (map (fn [[p r]] (tax/negates-key p r))
                                  (tax/negates-over tx (first (second goal)))))
      (instance? CoveringProver pr)
      (supporter-contexts tx (map (fn [[whole parts kind]] (tax/cover-key whole parts kind))
                                  (tax/covers-naming tx f)))
      (instance? ClosedExtentProver pr) (held '#{closed_extent_predicate closedExtentForArg})
      (instance? DefnSufficientProver pr) (held '#{defnSufficient defnIff})
      (instance? DefnNecessaryNegationProver pr) (held '#{defnNecessary defnIff})
      (instance? TransitiveInArgProver pr)
      (into #{} (keep :in)
            (inherit/positions kb (nm/functor (second (inherit/goal-verdict goal))) '?ctx))
      (or (instance? EqualityProver pr) (instance? EqualityUnificationProver pr))
      (held-contexts kb '#{sameAs equals rewriteOf} (map :handle (tax/rewrite-rules tx)))

      ;; a calculus prover (`qcn-kb/CalculusProver`):
      ;; the facts that put a node into its network
      (map? (:calculus pr)) (held (:context-predicates (:calculus pr)))
      (cap/has? SupportingProver pr) (held (support-sources pr)))))

(defn backing-contexts
  "The contexts a registered `BackingContexts` prover answers `goal`'s predicate in, for
  the joint read: a context named only in a prover's configuration is in no `genlCx` edge
  and holds no stored fact, so `vantage/readers` finds it only here.  A local read of
  each backing prover's configuration; no network call."
  [kb goal]
  (when (sequential? goal)
    (let [pred (nm/functor goal)]
      (into #{}
            (for [pr (registry kb)
                  :when (and (cap/has? BackingContexts pr) (cap/has? BackingProver pr))
                  ctx (backed-contexts pr)
                  :when (backs? pr kb pred ctx)]
              ctx)))))

(defn ingredient-contexts
  "The contexts holding a stored fact some answer of a computed prover to `goal` rests on:
  `prover-ingredient-contexts` of every prover `goal` dispatches to at `'?ctx` other than the
  stored-fact prover, plus the contexts a `BackingContexts` prover answers `goal` in.  A
  context outside the `genlCx` lattice sees only itself, so it answers a computed goal only
  when it holds every ingredient; these are the contexts `vantage/readers` adds for it."
  [kb goal]
  (when (sequential? goal)
    (into (backing-contexts kb goal)
          (comp (remove fact-prover?)
                (mapcat #(prover-ingredient-contexts kb % goal)))
          (applicable-provers kb (registry kb) goal '?ctx))))

(defn- goal-cost-rank [pr kb goal context]
  (cost-rank (budget/checked-call
              (fn [] (cost pr kb goal context)))))

(defn- dispatch-provers
  "The prover dispatch itself, with `run` saying what one prover's answers look like:
  raw bindings for `solve-goal-with`, `[bindings support]` pairs for
  `solve-goal-with-support`.  One function rather than two copies, so the two cannot
  disagree about which prover answers a goal."
  [kb provers goal context run]
  (let [run        (fn [prover]
                     (budget/check-unit!)
                     (let [answers (budget/checked-call #(run prover))]
                       (budget/checked-seq answers)))
        applicable (applicable-provers kb provers goal context)
        complete   (sole-prover kb applicable goal context)]
    (if complete
      (run complete)
      (->> applicable
           ;; `goal-cost-rank` calls each prover's `cost` — an index/taxonomy count for
           ;; some — so rank once per prover, not once per comparison of the dispatch sort
           (nm/sort-by-content-key #(goal-cost-rank % kb goal context) compare)
           (res/lazy-mapcat run)
           distinct))))

(defn solve-goal-with
  "Raw solution bindings for `goal` in `context` from an explicit prover list.

  Lazy: provers are ordered by `cost` tier and expanded one at a time through
  `res/lazy-mapcat`, so an expensive prover is never invoked if the consumer stops early.
  The complete-prover branch runs one prover; when several complete provers apply, the one
  with the fewest `est-bindings` runs."
  [kb provers goal context]
  (dispatch-provers kb provers goal context #(solve % kb goal context)))

(defn solve-goal
  "Raw solution bindings for `goal` in `context` via the applicable provers."
  [kb goal context]
  (solve-goal-with kb (registry kb) goal context))

(defn- answers-with-support
  "One prover's answers as `[bindings support]` pairs: its own support when it implements
  `SupportingProver`, and an **empty** support otherwise.  Empty is complete for a prover
  that reads nothing stored, and names none of the facts a prover that reads the store
  without implementing the protocol (`FactProver`) read."
  [pr kb goal context]
  (if (cap/has? SupportingProver pr)
    (solve-with-support pr kb goal context)
    (map (fn [b] [b #{}]) (solve pr kb goal context))))

(defn solve-goal-with-support
  "`solve-goal`'s support-carrying twin: each solution as `[bindings support]`, where `support`
  is the handles of the stored sentexes the answer was read from (`SupportingProver`), empty
  for any other prover (`answers-with-support`).

  Forward chaining is the caller: a firing stores a conclusion that must be withdrawable,
  and the handles must come with the bindings in one read.  Deduped on the pair, so one
  binding reached with different support survives as two justifications."
  [kb goal context]
  (dispatch-provers kb (registry kb) goal context #(answers-with-support % kb goal context)))

(defn solve-goal-reporting-support
  "The answers the `SupportingProver`s among the registry give `goal`, as
  `[bindings support]`.  An empty support means the answer read nothing stored.  A sole
  complete prover that does not implement `SupportingProver` leaves `goal` unanswered; no
  other prover is asked."
  [kb goal context]
  (dispatch-provers kb (registry kb) goal context
                    #(when (cap/has? SupportingProver %) (solve-with-support % kb goal context))))

(def ^:private ^:dynamic *mirror-depth*
  "How many mirror delegations are on the stack.  The mirror of a mirror is the original
  goal, so unbounded delegation loops.  Two levels admit every one-mirror-plus-one-partner
  composition; past the bound the mirror falls back to the raw stored read."
  0)

(defn- fact-match-supports
  "`{bindings #{handle …}}` for the stored matches `FactProver` returns for `goal`."
  [kb goal context]
  (reduce (fn [m [h b]] (update m b (fnil conj #{}) h))
          {} (rewrite-query/fact-matches kb goal context)))

(defn- fan-mirrors-every-predicate?
  "Does the fact read of a `pred` literal at `context` probe both argument orders of every
  predicate it reads: is each predicate of its fan (`res/sub-predicates` and
  `res/swapped-sub-predicates`) symmetric at `context`?"
  [kb pred context]
  (let [tx (reasoning/taxonomy kb)]
    (every? #(tax/has-prop? tx :symmetric % context)
            (concat (res/sub-predicates kb pred context)
                    (res/swapped-sub-predicates kb pred context)))))

(defn- solve-mirrored
  "Solutions for the mirrored spelling of the symmetric `(pred a b)` — `(pred b a)`
  through the engine minus this prover, so the mirror composes with facts, the closures,
  preservation and the partner spellings rather than reading storage alone.  The fact
  prover is left out too when `fan-mirrors-every-predicate?`, since the fact read of
  `(pred a b)` already read both orders of every stored row."
  [kb pred a b context]
  (if (< *mirror-depth* 2)
    (binding [*mirror-depth* (inc *mirror-depth*)]
      (let [skip? (if (fan-mirrors-every-predicate? kb pred context)
                    #(or (instance? SymmetricProver %) (fact-prover? %))
                    #(instance? SymmetricProver %))
            pv    (remove skip? (registry kb))]
        ;; realized inside the binding: the depth guard is dynamic, and a lazy answer
        ;; escaping the scope would re-enter at depth zero — the loop this bounds
        (doall (solve-goal-with kb pv (list pred b a) context))))
    (map second (res/matches-visible kb (list pred b a) context))))

(defn- solve-inverted
  "Solutions for the inverted spelling of `(pred a b)`, the partner predicate with the
  arguments swapped, through the engine over a prover list minus `InverseProver`, so a
  mutual `(inverse P Q)` + `(inverse Q P)` cannot re-enter.  The delegation composes with
  the other metadata provers and facts.  Every declared partner of the predicate or a
  sub-predicate is asked and the solutions unioned and deduped, so the answer does not
  depend on declaration order."
  [kb goal context]
  (let [neg? (sx/negation? goal)
        [_ a b] (if neg? (second goal) goal)
        pv (remove #(instance? InverseProver %) (registry kb))]
    (->> (inverted-partners kb goal context)
         (sort)                                  ; content-keyed, so the order is stable
         (res/lazy-mapcat #(solve-goal-with kb pv (cond->> (list % b a) neg? (list 'not)) context))
         distinct)))

(defn- solve-mirrored-with-support
  "`solve-mirrored` carrying the support of the prover that answered the mirrored goal,
  with the mirrored fact's own handles added."
  [kb pred a b context]
  (let [goal (list pred b a)]
    (if (< *mirror-depth* 2)
      (binding [*mirror-depth* (inc *mirror-depth*)]
        (let [skip? (if (fan-mirrors-every-predicate? kb pred context)
                      #(or (instance? SymmetricProver %) (fact-prover? %))
                      #(instance? SymmetricProver %))
              pv    (remove skip? (registry kb))
              facts (fact-match-supports kb goal context)]
          (doall (map (fn [[b sup]] [b (into sup (get facts b))])
                      (dispatch-provers kb pv goal context
                                        #(answers-with-support % kb goal context))))))
      (map (fn [[h b]] [b #{h}]) (res/matches-visible kb goal context)))))

(defn- solve-inverted-with-support
  "`solve-inverted` carrying the support of the prover that answered the inverted goal,
  with the partner fact's own handles added."
  [kb goal context]
  (let [neg? (sx/negation? goal)
        [_ a b] (if neg? (second goal) goal)
        pv (remove #(instance? InverseProver %) (registry kb))]
    (->> (inverted-partners kb goal context)
         (sort)
         (mapcat (fn [partner]
                   (let [g (cond->> (list partner b a) neg? (list 'not))
                         facts (fact-match-supports kb g context)]
                     (map (fn [[bnd sup]] [bnd (into sup (get facts bnd))])
                          (dispatch-provers kb pv g context
                                            #(answers-with-support % kb g context))))))
         distinct)))

(defn est-goal
  "How many bindings the registry expects to produce for `goal`, or **nil** when it has no
  authoritative answer.

  Only a complete prover's estimate is returned, mirroring `solve-goal-with`, which runs it
  alone.  With none, `vaelii.impl.plan` uses the index model instead.  The one partial
  estimate is `deferred-est`, from an applicable prover that computes the goal from an open
  argument, so the goal waits for its binders."
  [kb goal context]
  (let [applicable (applicable-provers kb (registry kb) goal context)]
    (if-let [complete (sole-prover kb applicable goal context)]
      (est-bindings complete kb goal context)
      (when (some #(= deferred-est (budget/checked-call
                                    (fn [] (est-bindings % kb goal context))))
                  applicable)
        deferred-est))))

(defn registry-est-override
  "`est-goal` as the `:est-override` a backward chainer plans with (`res/prove-from`,
  `res/initial-prove-stack`), for an executor whose leaf is the registry and only such an
  executor.  The index model is wrong for that leaf: a `genl` conjunct costs the cached
  closure's size, not the stored edges the trie counts.  Memoized on the goal, or on the
  goal and its bound variables at `deferred-est`, so `plan/order` does not re-estimate every
  remaining literal on every pick."
  [kb context]
  (let [est   (memoize (fn [goal] (est-goal kb goal context)))
        under (memoize (fn [goal bound]
                         (est-under deferred-est (applicable-provers kb (registry kb) goal context)
                                    kb goal context bound)))]
    (fn [goal bound]
      (let [e (est goal)]
        (if (= deferred-est e)
          (under goal (into #{} (filter (set bound)) (sx/form-variables goal)))
          e)))))

(defn conjunctive-provers
  "The registered provers implementing `ConjunctiveProver`."
  [kb]
  (filterv #(cap/has? ConjunctiveProver %) (registry kb)))

(defn- no-other-answerer?
  "Does no other prover answer `lit` at `context`?  A stored fact matching `lit` makes
  `FactProver` an answerer."
  [kb pr lit context]
  (and (empty? (res/matches-visible kb lit context))
       (empty? (remove fact-prover?
                       (remove #(identical? pr %)
                               (applicable-provers kb (registry kb) lit context))))))

(defn- conjunctive-claimant
  "The first `ConjunctiveProver` claim over `literals` covering `first-lit` that passes the
  engine's checks.  Each claimed literal is applicable to the prover; no other prover
  answers a claimed literal or a comparison filter, and a stored fact makes `FactProver`
  an answerer.  When `rules-can-fire?` is true, no claimed literal or filter has a
  candidate rule.  Returns `[prover claim]` or nil."
  [kb provers literals first-lit context rules-fn rules-can-fire?]
  (some (fn [pr]
          (when-let [claim (claim-conjunction pr kb literals context)]
            (let [lits   (vec (:literals claim))
                  filts  (vec (:filters claim))
                  in-set (set literals)
                  ok?    (and (>= (count lits) 2)
                              (every? in-set lits)
                              (every? in-set filts)
                              (some #{first-lit} lits)
                              (every? #(and (applicable? pr kb % context)
                                            (no-other-answerer? kb pr % context))
                                      lits)
                              (every? #(no-other-answerer? kb pr % context) filts)
                              (or (not rules-can-fire?)
                                  (not-any? #(seq (rules-fn %)) (concat lits filts))))]
              (when ok? [pr claim]))))
        provers))

(defn- conjunctive-solver
  "The `:group-solver` `prove-from` consults before its ordered join, or nil when no
  registered prover implements `ConjunctiveProver`.  Given the frame's `goals`,
  `bindings`, `context`, `rules-fn` and `rules-can-fire?`, the solver returns a claim
  `{:remove #{index ...} :literals [literal ...] :vars #{var ...} :solve (fn [project]
  bindings)}` or nil."
  [kb]
  (when-let [cps (seq (conjunctive-provers kb))]
    (fn [goals bindings context rules-fn rules-can-fire?]
      (let [subst     (mapv (fn [g]
                              (if (and (seq? g) (symbol? (first g)))
                                (res/substitute g bindings)
                                g))
                            goals)
            first-lit (first subst)]
        (when (and (seq? first-lit) (symbol? (first first-lit))
                   (not (sx/deferred-literal? first-lit)))
          (when-let [[pr claim] (conjunctive-claimant kb cps subst first-lit context
                                                      rules-fn rules-can-fire?)]
            (let [forms  (into (set (:literals claim)) (:filters claim))
                  remove (into #{} (keep-indexed (fn [i g]
                                                   (when (and (seq? g)
                                                              (contains? forms g))
                                                     i)))
                               subst)]
              {:remove   remove
               :literals (vec (:literals claim))
               :vars     (sx/form-variables (vec (:literals claim)))
               :solve    (fn [project]
                           (solve-claimed pr kb claim context {:project project}))})))))))

(defn registry-bounds
  "Search bounds whose leaf is the prover registry: `solve-goal`, costed by
  `registry-est-override`.  A backward search then answers a literal it does not rewrite by
  transitivity, an evaluable, a calculus or an inferred argument type as well as by a
  stored fact, so a rule expansion never answers less than `ask` does.  When a registered
  prover implements `ConjunctiveProver`, `:group-solver` lets the search answer a claimed
  group of literals in one read before its ordered join."
  [kb context]
  (let [group-solver (conjunctive-solver kb)]
    (cond-> {:leaf-solver  solve-goal
             :est-override (registry-est-override kb context)}
      group-solver (assoc :group-solver group-solver))))

;; ---- exceptWhen: evaluating a rule's exception ---------------------------
;; This lives here because three consumers must agree on it: forward chaining, the
;; recursive chainer (`vaelii.impl.resolution`) and the node engine
;; (`vaelii.impl.inference`).  An exception that blocked a rule forward but not backward
;; would make two of them disagree about the same rule.  It runs over the registry, which
;; expands no rule.

(defn condition-normalizer
  "A `ground-goal -> ground-goal` rewriting a block condition's substituted conjunct to the
  normal form `context` answers under, or nil when the KB holds no merge and no equation.
  Both the bindings a firing substituted in and the conjunct's own constants may name a
  spelling a later merge retired, and an unrewritten goal means *not excepted*.  The
  rewrite is scoped to `context`; a goal `res/goal-held-as-spelled?` exempts is exempt here
  as in `kb/rewrite-goal`."
  [kb context]
  (let [tx (reasoning/taxonomy kb)]
    (when-not (and (nil? (tax/merged-term-pred tx)) (empty? (tax/rewrite-rules tx)))
      (let [visible?   (res/visible-supporter-fn kb context)
            rules      (res/rewrite-rules-in kb visible?)
            ac         (res/ac-operators-in kb visible?)
            mention-at (res/mention-at kb (reasoning/taxonomy kb))]
        (fn [goal]
          (if (res/goal-held-as-spelled? goal)
            goal
            (rewrite/normalize-sentence rules (res/representative-term kb visible? goal)
                                        ac mention-at)))))))

(defn exception-holds?
  "Does `except` — a rule's `exceptWhen` query, a vector of literals — hold under
  `bindings`, evaluated in `context`?  The substituted conjuncts are put in `context`'s
  normal form (`condition-normalizer`) and joined by `conjunction-solutions`, stopping at
  the first solution.  An unanswerable or empty exception does not hold.  See
  docs/exceptions.md."
  [kb except bindings context]
  (as-guard #(conjunction-derivable? kb except bindings context (condition-normalizer kb context))))

(defn exception-visible-from?
  "Does `context` see the exception `entry` (a `rule-exception-entries` element)?  An
  `exceptWhen` is a sentex, so a context reasons with the exceptions its `genlCx` ancestor
  set holds, as it does with rules.  An open `?ctx` or nil `context` sees every exception."
  [kb context entry]
  (res/rule-visible-from? kb context (:context entry)))

(defn stored-exception-metas
  "The exceptWhen meta-sentexes stored naming the rule at `handle`, believed or not:
  what `rule-exception-entries` reads before it filters by belief."
  [kb handle]
  (into []
        (comp (map #(p/get-sentex (:records kb) %))
              (filter some?)
              (filter #(sx/exceptWhen-meta? (:sentence %)))
              (filter #(= handle (sx/exceptWhen-rule-handle (:sentence %)))))
        (reads/as-stored-naming-handle (:index kb) handle)))

(defn rule-exception-entries
  "The believed exceptWhen exceptions of the rule at `handle`, each as
  `{:context c :handle h :query q}`: `q` is one conjunction (a vector of literals) in the
  rule's canonical variables, and `c` and `h` are its meta-sentex's context and handle.
  The callers read it only for a rule in the watched-rule set."
  [kb handle]
  (into []
        (comp (filter #(jtms/in? (reasoning/tms kb) (:id %)))
              (map (fn [msx] {:context (:context msx)
                              :handle  (:id msx)
                              :query   (sx/exception-query-conjuncts (:sentence msx))})))
        (stored-exception-metas kb handle)))

(defn firing-strength
  "The class a firing of the rule `rsx` at `handle` confers on its conclusion, before its
  antecedents cap it: `:default` for a `set/defaultRule`, and for a **guarded** rule, one
  with an `(unknown S)` antecedent or an `exceptWhen` stored against it; `:monotonic`
  otherwise.  A guarded conclusion goes OUT when a blocker arrives, so it is never
  `:monotonic` (docs/nmtms.md).

  The exceptions are taken as stored, so the class is a function of stored content.
  `dropping-id` is an exception meta-sentex on its way out, which the read leaves out."
  [kb handle rsx watched? dropping-id]
  (if (or (:defeasible rsx)
          (rules/has-naf? rsx)
          (and watched?
               (some (fn [mh]
                       (and (not= dropping-id mh)
                            (when-let [m (p/get-sentex (:records kb) mh)]
                              (and (sx/exceptWhen-meta? (:sentence m))
                                   (= handle (sx/exceptWhen-rule-handle (:sentence m)))))))
                     (reads/as-stored-naming-handle (:index kb) handle))))
    :default
    :monotonic))

(defn rule-exceptions
  "The conjunctions of `rule-exception-entries`, evaluated block-if-**any**-holds.

  The two-argument arity reads every believed exception wherever it is stored, which the
  re-check index, the stratification graph and the candidate narrowing over-approximate
  safely.  The three-argument arity keeps only the exceptions `context` sees."
  ([kb handle]
   (mapv :query (rule-exception-entries kb handle)))
  ([kb handle context]
   (into []
         (comp (filter #(exception-visible-from? kb context %))
               (map :query))
         (rule-exception-entries kb handle))))

(defn negated-recheck-bodies
  "The symbol-headed bodies of the negated literals rule `rh` re-checks: in its `unknown`
  antecedents, its aggregate bodies and the queries of its believed exceptWhen
  meta-sentexes."
  [kb rh]
  (when-let [rsx (p/get-sentex (:records kb) rh)]
    (into []
          (keep (fn [l] (when (and (seq? l) (= 'not (first l)))
                          (let [b (second l)]
                            (when (and (seq? b) (symbol? (first b))) b)))))
          (concat (when (rules/rule? rsx)
                    (concat (rules/naf-queries rsx)
                            (mapcat rules/watched-literals (rules/aggregate-queries rsx))))
                  (mapcat rules/watched-literals (mapcat identity (rule-exceptions kb rh)))))))

(defn closed-extent-rules
  "The handles of the stored rules a closed-extent grant on `pred` makes read a
  `(not (pred …))` as negation as failure, deduplicated: each with a closed
  `(not (pred …))` antecedent, and each watched under `not` that re-checks one
  (`negated-recheck-bodies`).  Read as stored, whether a grant on `pred` stands or not."
  [kb pred]
  (let [idx    (:index kb)
        top    (filter #(when-let [rsx (p/get-sentex (:records kb) %)]
                          (and (rules/rule? rsx)
                               (seq (rules/closed-negative-antecedents (:antecedent rsx)))))
                       (reads/as-stored-rules-by-antecedent-global idx [:not pred]))
        nested (filter #(some (fn [b] (= pred (first b))) (negated-recheck-bodies kb %))
                       (reads/watched-rules-on idx 'not))]
    (distinct (concat top nested))))

(defn closed-extent-supports
  "The handles each of which alone answers the ground `(not (P …))` literal `l` at level 6
  where it is visible, in any context and in the reading in force: each grant a
  `ClosedExtentProver` answer rests on, and each stored `l`.  Nil when no grant covers `l`,
  and nil when a prover other than `ClosedExtentProver` and `FactProver` answers `l` in
  some context, since that answer names no handle."
  [kb l]
  (let [b (second l)
        p (nm/functor b)]
    (when-not (seq (take 1 (solve-goal-with kb (remove #(or (instance? ClosedExtentProver %)
                                                            (instance? FactProver %))
                                                       (registry kb))
                                            l '?ctx)))
      (when-let [gs (seq (concat (res/matches-visible kb (list 'closed_extent_predicate p) '?ctx)
                                 (filter (fn [[_ bd]] (arg-grant-covers? b bd))
                                         (res/matches-visible kb (list 'closedExtentForArg p '?n '?v) '?ctx))))]
        (into [] (comp (map first) (distinct)) (concat gs (res/matches-visible kb l '?ctx)))))))

(defn exceptions-block?
  "Is a firing of rule `handle` blocked by any of its exceptWhen exceptions under
  `bindings`, evaluated in `context`?  Block-if-**any**-conjunction-holds, over the
  exceptions `context` sees.  An ordinary rule pays nothing past the watched-rule
  membership read."
  [kb handle bindings context]
  (boolean (some #(exception-holds? kb % bindings context)
                 (rule-exceptions kb handle context))))

(defn rule-guard
  "The firing guard for a rule handle, or nil when the rule carries no exception.

  A guard is a predicate on a firing's completed bindings that is **true when the firing
  is permitted** — false exactly when one of the rule's exceptions holds.  Attaching it to
  the parsed rule map is what lets the backward chainers construct the argument and then
  discard it.

  Backward there is no placement context, so the exception is evaluated in the **query's**
  context, the context the caller is asking from."
  [kb rule-sentex context]
  (let [h (:id rule-sentex)]
    (when (and h (reads/watched-rule? (:index kb) h) (seq (rule-exceptions kb h context)))
      (fn [bindings] (not (exceptions-block? kb h bindings context))))))

(defn parse-rule
  "A rule sentex as the chainers' parsed map — antecedents, consequent, the `exceptWhen`
  guard if it has one, and the rule's own `:handle`."
  [kb rule-sentex context]
  {:antecedents (:antecedent rule-sentex)
   :consequent  (:consequent rule-sentex)
   :guard       (rule-guard kb rule-sentex context)
   :handle      (:id rule-sentex)})

(defn- goal-vars [goal] (sx/form-variables goal))

(defn- project
  "Project raw solution bindings onto `goal`'s variables and dedup — the shape `ask`
  returns.  Lazy, so a bounded caller (`ask-within`) still pays per result."
  [goal sols]
  (let [gvars (goal-vars goal)]
    (distinct (map (fn [b] (res/resolve-vars b gvars)) sols))))

(defn ask
  "Answer `goal` in `context`; solution binding maps projected to the goal's
  variables (a ground goal yields [{}] when provable, [] otherwise)."
  [kb goal context]
  (project goal (solve-goal kb goal context)))

(defn- excluded-backer
  "The first `BackingProver` the ceiling excluded that would answer `goal` at `context`,
  or nil.  A capped query over a backed predicate would otherwise answer from the stored
  facts alone and report `:complete`; `cost-capped-provers` refuses it instead."
  [kb goal context capped]
  (when (sequential? goal)
    (let [kept (set capped)]
      (some (fn [p]
              (when (and (not (contains? kept p))
                         (cap/has? BackingProver p)
                         (budget/checked-call (fn [] (applicable? p kb goal context))))
                p))
            (registry kb)))))

(defn cost-capped-provers
  "The registry minus provers whose `cost` tier exceeds `max-cost` (a tier keyword,
  see `cost-tiers`); a nil `max-cost` keeps them all.  `:lookup` drops the `:compute` and
  `:search` tiers, and `:compute` drops the `:search` tier's `EqualityUnificationProver`.

  A `max-cost` outside the tiers is **refused** (`:unknown-option`), not taken as no
  ceiling.  A ceiling that excludes a `BackingProver` which would answer `goal` is refused
  as `:backed-excluded`: the answer would otherwise come from the stored facts alone and
  report `:complete`."
  [kb goal context max-cost]
  (if (nil? max-cost)
    (registry kb)
    (let [ceiling (or (cost-rank max-cost)
                      (throw (ex-info (str "no such cost tier: " (pr-str max-cost)
                                           " — want one of " (pr-str cost-tiers))
                                      {:type :unknown-option :mismatch :bad-value :max-cost max-cost
                                       :known cost-tiers})))
          capped  (filterv (fn [p]
                             (or (<= (goal-cost-rank p kb goal context) ceiling)
                                 ;; `unknown` is closed-world: dropping its prover does not leave the
                                 ;; query merely incomplete, it INVERTS the answer — an empty result
                                 ;; for `(unknown S)` means "S is derivable" — and the engine would
                                 ;; report that as `:complete`.  Kept past the cap: it is applicable
                                 ;; only to `unknown` goals, so retaining it narrows nothing else, and
                                 ;; a wrong answer outranks a best-effort cost bound.  `thereExists`
                                 ;; and the aggregates under-report rather than invert, so they stay
                                 ;; droppable.
                                 (instance? UnknownProver p)))
                           (registry kb))]
      (when-let [p (excluded-backer kb goal context capped)]
        (throw (ex-info (str "a backing prover is excluded by :max-cost " (pr-str max-cost)
                             ": " (nm/functor goal) " is backed by a source whose prover's cost"
                             " tier is above the ceiling — raise :max-cost or drop it")
                        {:type :backed-excluded :predicate (nm/functor goal)
                         :max-cost max-cost :prover (.getSimpleName (class p))})))
      capped)))

(defn ask-capped
  "`ask`, but only provers at or below the `max-cost` tier participate (nil = all).
  A goal answerable only by a dropped tier yields nothing — the effect the
  qualitative bound asks for — unless a `BackingProver` the ceiling excluded would
  answer it, which is refused as `:backed-excluded`.  Lazy, for
  `vaelii.core/ask-within` to `budget/collect`."
  [kb goal context max-cost]
  (project goal (solve-goal-with kb (cost-capped-provers kb goal context max-cost) goal context)))

(defn plan
  "The applicable provers for a goal, their estimates, and which of them actually run.

  When one prover may answer the goal alone, every other applicable prover is shadowed:
  reported, never invoked.  Each entry carries `:runs?`, and a shadowed one carries
  `:shadowed-by` naming the prover that displaced it.  A prover that claims `completeness` 100
  but does not run alone, because a source none of the applicable provers reads bears on the
  goal, carries `:guarded-by` naming the channels (`shadowing-channels`).  Entries are in the
  order the engine would consult them: a single complete prover, else cheapest `cost` tier
  first."
  [kb goal context]
  ;; Each estimate is asked once and carried, and the channels once for the goal — a
  ;; plan that re-asked them per decision would cost several times what it reports on.
  (let [entries  (into [] (map (fn [pr]
                                 {:prover       (-> pr class .getSimpleName)
                                  :est-bindings (est-bindings pr kb goal context)
                                  :cost         (cost pr kb goal context)
                                  :completeness (completeness pr kb goal context)}))
                       (applicable-provers kb (registry kb) goal context))
        channels (shadowing-channels kb goal context)
        winner   (when (empty? channels)
                   (->> entries
                        (filter #(>= (:completeness %) 100))
                        (sort-by :est-bindings)
                        first))]
    (if winner
      (cons (assoc winner :runs? true)
            (for [e entries :when (not (identical? e winner))]
              (assoc e :runs? false :shadowed-by (:prover winner))))
      (for [e (sort-by #(cost-rank (:cost %)) entries)]
        (cond-> (assoc e :runs? true)
          (and (seq channels) (>= (:completeness e) 100))
          (assoc :guarded-by channels))))))

;; ---- what this namespace holds ------------------------------------------

(defn- trim-closures
  "Drop cached reaches from `kb`'s closure cache until the members held are at most `target`,
  keeping the entries iteration reaches first, and answer how many members went.  The trim
  keeps whole reaches up to the target rather than dropping the map wholesale as `:clear`
  does."
  [kb ^long target]
  (if-let [a (reasoning/closures kb)]
    (let [before (long (:members @a 0))]
      (when (> before target)
        (swap! a (fn [c]
                   (loop [es (seq (:entries c)) kept (transient {}) m 0]
                     (let [e (first es)]
                       (if (and e (<= (+ m (count (val e))) target))
                         (recur (next es) (assoc! kept (key e) (val e)) (+ m (count (val e))))
                         (assoc c :members m :entries (persistent! kept))))))))
      (max 0 (- before (long (:members @a 0)))))
    0))

(caches/register-cache
 {:cache    :closure-answers
  :label    "Closure answers"
  :scope    :kb
  :unit     "members"
  :limit    (caches/limit-thunk :closure-answers #'*closure-answer-limit*)
  :counters :kb
  :note     (str "One declared-transitive predicate's reach from one node, in one "
                 "direction, seen from one context — the answer an open-argument ask "
                 "computes. The whole map carries one change clock, so any mutation "
                 "(a relabel included, which is what makes it follow belief) retires "
                 "every entry at once. Bounded by total MEMBERS rather than entries, "
                 "since an entry is a whole reach set: a reach larger than the bound is "
                 "never stored, and a total that reaches it drops the map wholesale.")
  :read     (fn [kb] {:entries (or (some-> (reasoning/closures kb) deref :members) 0)})
  :clear    (fn [kb] (let [a (reasoning/closures kb)
                           n (if a (:members @a 0) 0)]
                       (some-> a (reset! {}))
                       n))
  :trim     (fn [kb target] (trim-closures kb target))})

(caches/register-derived
 {:id :R2 :label "Closure answers" :cache :closure-answers :kind :cache :keyed-by :node
  :holds-content? false
  :reads [:index :M1]
  :retired-by (assoc (caches/on-every :G*) :caches-cleared :W)
  :computed :read :imaged? false :at [[:closures]]
  :live (fn [kb] (let [c (some-> (reasoning/closures kb) deref)]
                   (if (== (observe/change-clock (:clock kb)) (long (:clock c -1))) (count (:entries c)) 0)))
  :note "one clock for the whole map: a write retires every entry"})

(caches/register-derived
 {:id :K10 :label "Prover registry summary" :kind :cache :keyed-by :value :reads []
  :holds-content? false
  :retired-by (caches/on-every :I) :computed :read :imaged? false :var #'registry-support
  :value (fn [_] @registry-support)
  :note "one slot, compared by identity against the prover registry vector of the KB read; a read of a KB holding another vector replaces it"})
