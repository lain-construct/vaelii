;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.io.semantic
  "Semantic keys: a canonical value naming a sentence by sense identity and structure,
  resolved under the KB's equality partition plus a caller's `:with` equality and symmetric
  facts; the indexed lookup by key; and the equality-requirement resolution order.  See
  docs/sync.md."
  (:require [clojure.set :as set]
            [clojure.string :as str]
            [vaelii.impl.io.canonical :as canonical]
            [vaelii.impl.io.digest :as digest]
            [vaelii.impl.io.theory :as theory]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]))

(def key-format
  "The `:format` value every semantic key carries."
  :vaelii/semantic-key)

(def key-format-version
  "The semantic key format version."
  1)

(def equality-kinds
  "The equality fact kinds a `:with` map may carry."
  #{:rewriteOf :sameAs :equals})

(def ^:private equality-predicates '#{rewriteOf sameAs equals})

(def ^:private with-keys #{:equality :symmetric})

;; ---- the `:with` facts ----------------------------------------------------

(defn- bad-with!
  "Refuse a malformed `:with` map or fact `:unknown-option`."
  [msg data]
  (throw (ex-info (str "semantic-key :with " msg)
                  (merge {:type :unknown-option :mismatch :bad-value :option :with} data))))

(defn- equality-fact
  "One normalized `:with` equality fact `{:kind :from :to}`, or refuse it.  `:from` and
  `:to` are symbols: the equality partition holds symbols (docs/equality.md)."
  [f]
  (when-not (map? f)
    (bad-with! "equality facts must be maps" {:value f}))
  (let [{:keys [kind from to]} f]
    (when-not (contains? equality-kinds kind)
      (bad-with! "equality :kind must be :rewriteOf, :sameAs or :equals" {:value f}))
    (when-not (symbol? from)
      (bad-with! "an equality fact's :from must be a symbol" {:value f}))
    (when-not (symbol? to)
      (bad-with! "an equality fact's :to must be a symbol" {:value f}))
    {:kind kind :from from :to to}))

(defn normalize-with
  "The normalized `:with` map of `opts`: `{:equality [...] :symmetric [...]}` sorted and
  deduplicated, or the empty maps when `opts` names none.  A malformed `:with` refuses
  `:unknown-option`."
  [opts]
  (let [w (:with opts)]
    (when-not (or (nil? w) (map? w))
      (throw (ex-info (str "semantic-key :with must be a map, got " (pr-str w))
                      {:type :unknown-option :mismatch :not-a-map :option :with})))
    (when-let [unknown (and (map? w) (seq (sort-by nm/print-key (remove with-keys (keys w)))))]
      (throw (ex-info (str "unknown semantic-key :with option" (when (next unknown) "s") " "
                           (str/join ", " (map pr-str unknown))
                           " — :with reads :equality, :symmetric")
                      {:type :unknown-option :mismatch :unknown-key :unknown (vec unknown)
                       :options [:equality :symmetric]})))
    (let [eqs0 (:equality w)
          syms (:symmetric w)]
      (when-not (or (nil? eqs0) (sequential? eqs0))
        (bad-with! "must take :equality as a collection of equality facts" {:value eqs0}))
      (when-not (or (nil? syms) (sequential? syms))
        (bad-with! "must take :symmetric as a collection of predicates" {:value syms}))
      (let [eqs (mapv equality-fact eqs0)]
        (doseq [s syms]
          (when-not (symbol? s)
            (bad-with! "must take predicate symbols in :symmetric" {:value s})))
        {:equality  (vec (nm/by-print-key (distinct eqs)))
         :symmetric (vec (nm/by-print-key (distinct syms)))}))))

;; ---- the combined equality partition and symmetric marks ------------------

(defn- combined-partition
  "The engine's equality partition over the KB's active equality edges and preferences plus
  `with`'s equality facts, elected by `tax/equality-partition`.  With no `:with` equality
  fact the live partition's class and member maps answer directly."
  [kb with]
  (let [tx  (reasoning/taxonomy kb)
        eqs (:equality with)]
    (if (seq eqs)
      (let [edges (into (tax/equality-edges tx)
                        (map (fn [{:keys [from to]}] (tax/equality-pair from to)) eqs))
            prefs (into (tax/equality-prefs tx)
                        (keep (fn [{:keys [kind from to]}]
                                (when (= :rewriteOf kind) [from to]))
                              eqs))]
        (tax/equality-partition edges prefs))
      (let [e (:equality @tx)]
        {:class (:class e {}) :members (:members e {})}))))

(defn- class-members
  "The combined equality class of `t`, or `#{t}` when nothing merged it."
  [st t]
  (let [part (:part st)
        r    (get-in part [:class t] t)]
    (get-in part [:members r] #{t})))

(defn- class-rep
  "`t`'s combined-partition equality representative, or `t` itself."
  [st t]
  (get-in (:part st) [:class t] t))

(defn- new-state
  "The per-computation state: the KB, its taxonomy and store marks, `with`, and the combined
  partition with the symmetric class members `with` declares."
  [kb with]
  (let [tx   (reasoning/taxonomy kb)
        part (combined-partition kb with)
        sym-with (into #{}
                       (mapcat (fn [p]
                                 (if (symbol? p)
                                   (get-in part [:members (get-in part [:class p] p)] #{p})
                                   #{p})))
                       (:symmetric with))]
    {:kb kb :tax tx :with with :part part
     :marks (res/store-marks kb)
     :sym-with sym-with}))

(defn- symmetric-functor?
  "Is the resolved functor `f` symmetric under the KB's active symmetric declarations or
  `with`'s `:symmetric`, by its own equality class?"
  [st f]
  (and (symbol? f)
       (or (contains? (:sym-with st) f)
           (some #((:symmetric? (:marks st)) %) (class-members st f)))))

(defn- commuting-groups-of
  "The KB's active commuting groups of the functor `f`, by its own equality class."
  [st f]
  (when (symbol? f)
    (let [groups-of (:groups-of (:marks st))]
      (into #{} (mapcat #(groups-of % nil)) (class-members st f)))))

(defn- class-members-or-self
  "The equality class members of `f`, or `[f]` when `f` is not a symbol."
  [st f]
  (if (symbol? f) (class-members st f) [f]))

(defn- combined-marks
  "The store's canonicalization marks with the combined symmetric and commuting marks and
  each term mark read over the functor's equality class."
  [st]
  (let [marks (:marks st)
        members (fn [f] (class-members-or-self st f))
        assoc? (:associative? marks)
        idem?  (:idempotent? marks)
        meet   (:meet-order marks)
        dist   (:distinct-from marks)
        opaque? (:opaque? marks)
        mention (:mention-at? marks)]
    (assoc marks
           :symmetric?    #(symmetric-functor? st %)
           :groups-of     (fn [f _arity] (commuting-groups-of st f))
           :associative?  (fn [f] (boolean (some assoc? (members f))))
           :idempotent?   (fn [f] (boolean (some idem? (members f))))
           :meet-order    (fn [f]
                            (let [cs (keep meet (members f))]
                              (when (seq cs)
                                (fn [a b] (boolean (some #(% a b) cs))))))
           :distinct-from (fn [f]
                            (let [ns (keep dist (members f))]
                              (when (seq ns) (apply min ns))))
           :opaque?       (fn [f] (boolean (some opaque? (members f))))
           :mention-at?   (fn [f n] (boolean (some #(mention % n) (members f)))))))

;; ---- term resolution ------------------------------------------------------

(defn- new-issues
  "Fresh issue and used-fact accumulators for one key computation."
  []
  {:unresolved (atom #{})
   :ambiguous (atom #{})
   :used (atom #{})
   :used-sym (atom #{})})

(defn- merge-issues!
  "Fold `src`'s issues and used facts into `dst`."
  [dst src]
  (swap! (:unresolved dst) into @(:unresolved src))
  (swap! (:ambiguous dst) into @(:ambiguous src))
  (swap! (:used dst) into @(:used src))
  (swap! (:used-sym dst) into @(:used-sym src)))

(defn- note-class!
  "Record the combined equality class of `t` as used when it has more than one member."
  [st issues t]
  (let [members (class-members st t)]
    (when (> (count members) 1)
      (swap! (:used issues) conj (class-rep st t)))
    members))

(defn- lexeme-senses
  "The distinct objects stored positive `(sense l s)` facts link to lexeme `l`, sorted by
  print key.  A link whose object is a lexeme, or `l` itself, is kept; the caller resolves
  it through the combined partition.  The sense layer is schema, so the read covers every
  context."
  [kb l]
  (let [hs   (reads/as-stored-with-args (:index kb) 'sense [[1 l]])
        recs (:records kb)]
    (->> hs
         (keep (fn [h]
                 (when-let [sx (p/get-sentex recs h)]
                   (let [s (:sentence sx)]
                     (when (and (seq? s) (= 'sense (first s)) (= l (second s)))
                       (let [o (nth s 2 nil)]
                         (when (symbol? o) o)))))))
         distinct
         nm/by-print-key)))

(defn- resolve-symbol
  "Resolve symbol `t` to its combined-partition representative or its lexeme's sense
  identity.  A lexeme whose links resolve to several distinct senses is `{:ambiguous {...}}`;
  one whose links are none and whose class holds no non-lexeme is `{:unresolved {...}}`.
  A lexeme with no link whose class holds a non-lexeme (a sense or type merged with it)
  keeps itself.  A cycle answers the symbol that closed it."
  [st issues t]
  (loop [t t, seen #{}]
    (if (contains? seen t)
      t
      (do
        (note-class! st issues t)
        (let [r (class-rep st t)]
          (cond
            (not= r t) (recur r (conj seen t))
            (nm/lexeme? t)
            (let [rs (->> (lexeme-senses (:kb st) t)
                          (map (fn [s]
                                 (note-class! st issues s)
                                 (class-rep st s)))
                          distinct
                          nm/by-print-key
                          vec)]
              (case (count rs)
                0 (if (some #(not (nm/lexeme? %)) (class-members st t))
                    t
                    (let [d {:term t :reason :no-sense-link}]
                      (swap! (:unresolved issues) conj d)
                      {:unresolved d}))
                1 (recur (first rs) (conj seen t))
                (let [d {:lexeme t :senses rs}]
                  (swap! (:ambiguous issues) conj d)
                  {:ambiguous d})))
            :else t))))))

;; `resolve-form` keys a reference through `compute-key`, which resolves the target's
;; sentence through `resolve-form`: the one cycle in this namespace.
(declare compute-key)

(defn- resolve-reference
  "Resolve a `(sentexHandle n)` reference: `{:reference <target key>}`, a back-reference
  distance when `n` is on `path`, or an unresolved component when no record has `n`."
  [st issues form path]
  (let [h (sx/handle-id form)
        i (.indexOf ^java.util.List (vec path) h)]
    (if (>= i 0)
      {:reference {:backref (- (dec (count path)) i)}}
      (if-let [tsx (p/get-sentex (:records (:kb st)) h)]
        (let [r (compute-key st (sx/sentence-of tsx) (:context tsx) (conj path h))]
          (merge-issues! issues (:issues r))
          {:reference (:key r)})
        (let [d {:reference form :handle h :reason :dangling-reference}]
          (swap! (:unresolved issues) conj d)
          {:unresolved d})))))

(defn- held-as-written?
  "Is an application of functor `f` held as written: a quoting functor, or one `:opaque?`
  names (`natFormula`, `rewriteOf`, a reifiable function)?"
  [marks f]
  (or (sx/quoting-functor? f) (boolean ((:opaque? marks) f))))

(defn- mention-position?
  "Is argument position `pos` (1-based) of an application of `f` a mention position
  (`:mention-at?`, from `quotedArg` and `quotedArgAndRest`)?"
  [marks f pos]
  (boolean ((:mention-at? marks) f pos)))

(defn- resolve-form
  "Resolve every term of `form` under `st` except in the positions the engine's canonical
  constructor holds as written: symbols through `resolve-symbol`, references through the
  store, variables and values kept.  The functor resolves first; an application whose
  resolved functor is `held-as-written?` (`natFormula`, `rewriteOf`, a reifiable function)
  and an argument at a mention position of the resolved functor stay as written."
  [st marks issues form path]
  (cond
    (sx/sentex-handle? form) (resolve-reference st issues form path)
    (sx/quote-form? form)    form
    (sx/variable? form)      form
    (vector? form)           (mapv #(resolve-form st marks issues % path) form)
    (sequential? form)
    (let [f  (first form)
          rf (if (symbol? f)
               (resolve-symbol st issues f)
               (resolve-form st marks issues f path))]
      (if (and (symbol? rf) (held-as-written? marks rf))
        (apply list rf (rest form))
        (apply list rf
               (map-indexed (fn [i a]
                              (if (and (symbol? rf) (mention-position? marks rf (inc i)))
                                a
                                (resolve-form st marks issues a path)))
                            (rest form)))))
    (symbol? form)           (resolve-symbol st issues form)
    :else                    form))

;; ---- sentence canonicalization --------------------------------------------

(defn- canonical-sentex
  "The canonical sentex for the resolved `sentence` in `context`: the read-mode NAT
  resolution, the rule respellings and the engine's canonical constructor under the
  combined `marks`."
  [st marks sentence context]
  (let [kb (:kb st)
        s  (or (nat-read/resolve-for-read kb sentence context true) sentence)
        s  (res/respell-applications kb s context)]
    (sx/sentex s context marks)))

(defn- base-canonical-sentex
  "The canonical sentex for a raw `sentence` in `context`, as `vaelii.core/digest` reads
  it: the read-mode NAT resolution and the store's canonical constructor with the store
  marks."
  [kb sentence context]
  (res/kb-sentex kb (or (nat-read/resolve-for-read kb sentence context true) sentence) context))

(defn- fold-comparisons
  "`form` with every non-dotted comparison folded onto its canonical sibling with the
  arguments reversed (`greaterThan` to `lessThan`), stopping at quoted forms, applications
  whose resolved functor is `held-as-written?` and mention positions, which stay as
  written."
  [marks form]
  (cond
    (sx/quote-form? form) form
    (and (seq? form) (seq form) (held-as-written? marks (first form))) form
    (vector? form) (mapv #(fold-comparisons marks %) form)
    (sequential? form)
    (let [f (first form)
          walked (apply list
                        (fold-comparisons marks f)
                        (map-indexed (fn [i a]
                                       (if (and (symbol? f) (mention-position? marks f (inc i)))
                                         a
                                         (fold-comparisons marks a)))
                                     (rest form)))]
      (if-let [sib (and (seq walked) (not (sx/dotted? walked))
                        (sx/comparison-siblings (first walked)))]
        (apply list sib (reverse (rest walked)))
        walked))
    :else form))

(defn- canonical-variables
  "`form` with every variable renamed `?var0`, `?var1`, … by first occurrence; each `_`
  gets a fresh variable.  A `(Quote …)` constant keeps its variables as written; a
  `Quasiquote` template's free variables are renamed.  A rule from `sx/sentex` already
  carries the engine's numbering."
  [form]
  (let [n (volatile! 0)
        m (volatile! {})
        fresh (fn [] (let [v (symbol (str "?var" @n))] (vswap! n inc) v))]
    (letfn [(walk [x]
              (cond
                (sx/quote-form? x) x
                (and (sx/variable? x) (= '_ x)) (fresh)
                (sx/variable? x) (or (get @m x)
                                     (let [v (fresh)] (vswap! m assoc x v) v))
                (vector? x) (mapv walk x)
                (sequential? x) (apply list (map walk x))
                :else x))]
      (walk form))))

(defn- note-symmetric-facts!
  "Record each resolved symmetric predicate whose argument order the canonicalization
  normalizes: a binary application with sortable arguments in `form`, at any depth the
  engine's canonical walk enters.  The walk stops at a quoted form, an application held as
  written, and a mention position."
  [st marks issues form]
  (let [opaque?  (:opaque? marks)
        mention? (:mention-at? marks)]
    (letfn [(walk [x]
              (cond
                (sx/quote-form? x) nil
                (and (seq? x) (sx/quoting-functor? (first x))) nil
                (vector? x) (run! walk x)
                (seq? x)
                (let [f (first x)]
                  (when-not (opaque? f)
                    (when (and (symbol? f) (= 3 (count x)) (not (sx/dotted? x))
                               (every? sx/sortable-term? (rest x))
                               (symmetric-functor? st f))
                      (swap! (:used-sym issues) conj (class-rep st f)))
                    (doseq [[i a] (map-indexed vector (rest x))]
                      (when-not (and (symbol? f) (mention? f (inc i)))
                        (walk a)))))
                :else nil))]
      (walk form))))

(defn- compute-key
  "Compute the semantic key of `sentence` in `context` under `st`, keying a
  `(sentexHandle n)` reference as a frame below `path`.  A reifiable application resolves
  to its stored constant as `canonical-sentex` reads it; terms resolve next and the
  engine's constructor then canonicalizes the resolved sentence under the combined marks.
  Answers `{:key key :issues issues}`."
  [st sentence context path]
  (let [issues   (new-issues)
        marks    (combined-marks st)
        reified  (or (nat-read/resolve-for-read (:kb st) sentence context true) sentence)
        resolved (resolve-form st marks issues reified path)
        folded   (fold-comparisons marks resolved)
        _        (note-symmetric-facts! st marks issues folded)
        csx      (canonical-sentex st marks folded context)
        form0    (sx/sentence-of csx)
        form1    (if (some? (:antecedent csx)) form0 (canonical-variables form0))
        ctx1     (canonical-variables (resolve-form st marks issues context path))
        unres    (vec (nm/by-print-key @(:unresolved issues)))
        amb      (vec (nm/by-print-key @(:ambiguous issues)))
        status   (cond (seq unres) :unresolved (seq amb) :ambiguous :else :ok)
        key      {:format key-format
                  :format-version key-format-version
                  :context ctx1
                  :sentence form1
                  :status status
                  :unresolved unres
                  :ambiguous amb}]
    {:key key :issues issues}))

;; ---- the key cache --------------------------------------------------------

(def ^:private cache-max-entries
  "The most semantic-key entries one KB's cache holds for one generation; past it the
  entries are dropped and refilled."
  4096)

(defn- cache-generation
  "The value a semantic-key cache entry is keyed by: the taxonomy atom, its rebuild epoch
  and the store's change clock, which every write, taxonomy change and relabel moves."
  [kb]
  (let [tx (reasoning/taxonomy kb)]
    [tx (tax/relation-epoch tx) (observe/change-clock (:clock kb))]))

(defn- cache-entry
  "`compute`'s value, cached on `kb` under `k` for the current generation.  A different
  generation replaces the entries, and the cache holds at most `cache-max-entries`."
  [kb k compute]
  (let [cache (:semantic-key-cache kb)
        gen   (cache-generation kb)]
    (if-not cache
      (compute)
      (let [hit (let [c @cache]
                  (when (and c (= gen (:generation c)))
                    (find (:entries c) k)))]
        (if (some? hit)
          (val hit)
          (let [v (compute)]
            (swap! cache
                   (fn [c]
                     (let [entries (if (and c (= gen (:generation c))) (:entries c) {})
                           entries (if (>= (count entries) cache-max-entries) {} entries)]
                       {:generation gen :entries (assoc entries k v)})))
            v))))))

;; ---- the facts a key used -------------------------------------------------

(defn- equality-facts
  "The combined-partition equality facts in the classes `used` names: the KB's believed
  active equality records and the `:with` facts whose endpoints lie in the class."
  [st used]
  (let [kb     (:kb st)
        tx     (:tax st)
        recs   (:records kb)
        part   (:part st)
        w-eqs  (:equality (:with st))]
    (->> used
         (mapcat (fn [rep]
                   (let [members (get-in part [:members rep] #{rep})
                         handles (into #{} (mapcat #(tax/equality-supporters tx %)) members)
                         kb-facts (for [h handles
                                        :let [sx (p/get-sentex recs h)]
                                        :when sx
                                        :let [s (sx/sentence-of sx)
                                              k (first s)]
                                        :when (contains? equality-predicates k)
                                        :let [[_ a b] s]
                                        :when (and (symbol? a) (symbol? b))]
                                    {:kind (keyword (name k)) :from a :to b})
                         w-facts  (for [{:keys [kind from to]} w-eqs
                                        :when (and (contains? members from)
                                                   (contains? members to))]
                                    {:kind kind :from from :to to})]
                     (concat kb-facts w-facts))))
         distinct
         nm/by-print-key
         vec)))

(defn- key-facts
  "Build the `{:equality [...] :symmetric [...]}` map from a key entry's used classes and
  symmetric predicates."
  [st used used-sym]
  {:equality  (equality-facts st used)
   :symmetric (vec (nm/by-print-key used-sym))})

(defn- key-entry-of
  "The cache entry for `sentence` in `context`: its key, the classes and symmetric
  predicates it used, and the facts it used."
  [st sentence context]
  (let [r        (compute-key st sentence context [])
        used     @(get-in r [:issues :used])
        used-sym @(get-in r [:issues :used-sym])]
    {:key      (:key r)
     :used     used
     :used-sym used-sym
     :facts    (key-facts st used used-sym)}))

(defn- record-key-entry-of
  "The cache entry for stored sentex `sx`: its key."
  [st sx]
  {:key (:key (compute-key st (sx/sentence-of sx) (:context sx) []))})

(defn- record-key-entry
  "The cached key entry for stored sentex `sx` at handle `h` under `st`'s `with`."
  [kb st h sx]
  (cache-entry kb [:record (:with st) h]
               #(record-key-entry-of st sx)))

;; ---- the public operations ------------------------------------------------

(defn semantic-key
  "The semantic key of `sentence` in `context` under the KB's equality partition plus
  `opts`'s `:with` facts: a canonical value `{:format :vaelii/semantic-key ...}`.  Terms
  resolve first: a lexeme's `sense` links resolving to one sense map it to that sense; a
  lexeme with several distinct senses is ambiguous, and one with no link is unresolved.
  An equality-class member maps to the representative; a `(sentexHandle n)` maps to its
  target's key. The constructor canonicalizes the resolved sentence; the key folds
  comparisons below a literal head, numbers a fact's variables and resolves the context.
  See docs/sync.md."
  ([kb sentence context] (semantic-key kb sentence context nil))
  ([kb sentence context opts]
   (let [with (normalize-with opts)]
     (:key (cache-entry kb [:key with sentence context]
                        #(key-entry-of (new-state kb with) sentence context))))))

(defn semantic-key-digest
  "`\"sha256:\"` plus the hex SHA-256 of the canonical encoding of `semantic-key`'s value,
  for wire use."
  ([kb sentence context] (semantic-key-digest kb sentence context nil))
  ([kb sentence context opts]
   (canonical/digest (semantic-key kb sentence context opts))))

(defn semantic-key-facts
  "The equality and symmetric facts the key of `sentence` in `context` used, as
  `{:equality [{:kind :from :to} ...] :symmetric [p ...]}`; both vectors are sorted.
  Shares the key cache with `semantic-key`, so a cached key answers without building
  the combined partition again."
  ([kb sentence context] (semantic-key-facts kb sentence context nil))
  ([kb sentence context opts]
   (let [with (normalize-with opts)
         e    (cache-entry kb [:key with sentence context]
                           #(key-entry-of (new-state kb with) sentence context))]
     (:facts e))))

(defn- check-key!
  "Refuse a value that is not a semantic key value of this format version `:shape`."
  [key]
  (when-not (and (map? key) (= key-format (:format key))
                 (contains? key :sentence) (contains? key :context))
    (throw (ex-info (str "find-by-semantic-key takes a semantic key value from `semantic-key`,"
                         " got " (pr-str key))
                    {:type :shape :key key :message "not a semantic key value"})))
  (when-not (= key-format-version (:format-version key))
    (throw (ex-info (str "find-by-semantic-key reads semantic key format version "
                         key-format-version ", got " (pr-str (:format-version key)))
                    {:type :shape :key key :expected-version key-format-version
                     :message "unsupported semantic key format version"})))
  key)

(defn- resolves-to
  "Does symbol `x` resolve to the resolved symbol `t` under `st`?  The same walk as
  `resolve-symbol`, without recording the classes or issues; a symbol the walk re-enters
  is the symbol `resolve-symbol` answers."
  [st x t]
  (loop [x x, seen #{}]
    (if (contains? seen x)
      (= x t)
      (let [r (class-rep st x)]
        (cond
          (not= r x) (recur r (conj seen x))
          (nm/lexeme? x)
          (let [rs (->> (lexeme-senses (:kb st) x)
                        (map #(class-rep st %))
                        distinct)]
            (cond
              (= 1 (count rs)) (recur (first rs) (conj seen x))
              (and (empty? rs)
                   (some #(not (nm/lexeme? %)) (class-members st x))) (= x t)
              :else false))
          :else (= x t))))))

(defn- sense-link-lexemes
  "The lexemes `l` with a stored positive `(sense l m)` link to `m`, lexeme or not, read
  from the index's object posting."
  [kb m]
  (let [recs (:records kb)]
    (into #{}
          (keep (fn [h]
                  (when-let [sx (p/get-sentex recs h)]
                    (let [s (sx/sentence-of sx)]
                      (when (and (seq? s) (= 'sense (first s))
                                 (nm/lexeme? (second s))
                                 (= m (nth s 2 nil)))
                        (second s))))))
          (reads/as-stored-with-args (:index kb) 'sense [[2 m]]))))

(defn- expanded-terms
  "The stored symbols that resolve to resolved symbol `t` under `st`, the inverse of
  `resolve-symbol`.  They are the members of `t`'s combined equality class, every lexeme
  whose sense links resolve to one sense representative in the set, and those lexemes'
  equality-class members, closed to a fixpoint."
  [st t]
  (if-not (symbol? t)
    #{}
    (let [step (fn [acc]
                 (into acc
                       (comp (mapcat #(class-members st %))
                             (mapcat #(sense-link-lexemes (:kb st) %))
                             (filter #(resolves-to st % t))
                             (mapcat #(class-members st %)))
                       acc))]
      (loop [acc (class-members st t)]
        (let [next (step acc)]
          (if (= next acc) acc (recur next)))))))

(defn- candidate-handles
  "Handles of stored fact sentexes that can carry `key`'s sentence: the functor extent over
  its equality class and lexeme forms, narrowed by each ground atomic argument's expanded
  argument-root posting and scoped to the context's class.  A rule reads the rule extent."
  [st key]
  (let [kb       (:kb st)
        sentence (:sentence key)
        ctxs     (when (symbol? (:context key)) (class-members st (:context key)))]
    (if-not (seq ctxs)
      #{}
      (if (and (seq? sentence) (sx/implies? sentence))
        (reads/as-stored-rules-in (:index kb) :rule ctxs)
        (let [body (if (and (seq? sentence) (= 'not (first sentence)) (= 2 (count sentence)))
                     (second sentence)
                     sentence)]
          (if-not (and (seq? body) (seq body))
            #{}
            (let [f        (first body)
                  args     (rest body)
                  fs       (expanded-terms st f)
                  sym?     (symmetric-functor? st f)
                  pos-terms (when-not sym?
                              (keep-indexed (fn [i a]
                                              (when (and (symbol? a) (not (sx/variable? a)))
                                                (let [ts (expanded-terms st a)]
                                                  (when (seq ts) [(inc i) ts]))))
                                            args))
                  arg-handles (fn [pos ts]
                                (reduce (fn [a t]
                                          (into a (reads/as-stored-with-args-in
                                                   (:index kb) nil [[pos t]] ctxs)))
                                        #{} ts))]
              (if (seq fs)
                (let [hs (reduce (fn [acc g]
                                   (into acc (reads/as-stored-with-args-in
                                              (:index kb) g [] ctxs)))
                                 #{} fs)]
                  (reduce (fn [acc [pos ts]]
                            (set/intersection acc (arg-handles pos ts)))
                          hs pos-terms))
                (if (seq pos-terms)
                  (reduce (fn [acc [pos ts]]
                            (let [hs (arg-handles pos ts)]
                              (if (nil? acc) hs (set/intersection acc hs))))
                          nil pos-terms)
                  #{})))))))))

(defn- find-matches
  "The theory-record matches for `key` under `st`: candidates from the index, each record's
  semantic key compared with `key` and its record digest reported."
  [kb st key]
  (->> (candidate-handles st key)
       (keep (fn [h]
               (when-let [sx (p/get-sentex (:records kb) h)]
                 (when-let [d (theory/record-digest-of kb h sx)]
                   (let [e (record-key-entry kb st h sx)]
                     (when (= key (:key e))
                       {:handle h :digest d}))))))
       (sort-by :digest)
       vec))

(defn find-by-semantic-key
  "Look up `key` (a value from `semantic-key`) among the KB's theory records, candidates
  from the functor, argument and rule indexes.  Answers `{:status :found :matches
  [{:handle h :digest d} ...]}`, `{:status :none}`, `{:status :ambiguous :matches [...]}`
  or `{:status :unresolved :terms [...]}`; `opts` carries the same `:with` facts the key
  was computed with.  A key with an ambiguous component reports `:ambiguous` with its
  `:terms`; a resolved key with several matches reports `:ambiguous` with its `:matches`."
  ([kb key] (find-by-semantic-key kb key nil))
  ([kb key opts]
   (check-key! key)
   (let [with  (normalize-with opts)
         unres (:unresolved key)
         amb   (:ambiguous key)]
     (if (or (= :unresolved (:status key)) (seq unres))
       {:status :unresolved :terms (vec unres)}
       (let [st      (new-state kb with)
             matches (find-matches kb st key)]
         (cond
           (or (= :ambiguous (:status key)) (seq amb))
           {:status :ambiguous :matches matches :terms (vec amb)}
           (empty? matches) {:status :none}
           (= 1 (count matches)) {:status :found :matches matches}
           :else {:status :ambiguous :matches matches}))))))

(defn- digest-match
  "The theory records whose record digest is `requirement`'s `:digest`, read through the
  content-digest index for its sentence in its context; nil when no digest is named."
  [kb requirement]
  (let [{:keys [sentence context digest]} requirement]
    (when (string? digest)
      (try
        (let [csx  (base-canonical-sentex kb sentence context)
              base (digest/unstored-digest kb csx)]
          (->> (theory/digest-handles kb base)
               (keep (fn [h]
                       (when-let [sx (p/get-sentex (:records kb) h)]
                         (when (= digest (theory/record-digest-of kb h sx))
                           {:handle h :digest digest}))))
               (sort-by :digest)
               vec))
        (catch clojure.lang.ExceptionInfo _ nil)))))

(defn- strip-requirement
  "`with` without the equality or symmetric fact `requirement` itself states."
  [with requirement]
  (let [s (:sentence requirement)
        f (when (seq? s) (first s))]
    (cond
      (contains? equality-predicates f)
      (let [[_ a b] s
            k (keyword (name f))]
        (update with :equality
                (fn [eqs]
                  (vec (remove (fn [{:keys [kind from to]}]
                                 (and (= kind k)
                                      (or (and (= from a) (= to b))
                                          (and (not= :rewriteOf k) (= from b) (= to a)))))
                               eqs)))))
      (= 'symmetric f)
      (let [[_ p] s]
        (update with :symmetric (fn [ps] (vec (remove #{p} ps)))))
      :else with)))

(defn resolve-equality-requirement
  "Resolve an `:equality` requirement map (`:sentence`, `:context`, optional `:digest`):
  by exact record digest through the content-digest index first, then by the semantic key
  of its sentence and the indexed lookup computed without the requirement itself.  `opts`
  carries the already-resolved `:with` facts.  Answers the lookup shape."
  ([kb requirement] (resolve-equality-requirement kb requirement nil))
  ([kb requirement opts]
   (when-not (and (map? requirement) (contains? requirement :sentence)
                  (contains? requirement :context))
     (throw (ex-info "resolve-equality-requirement takes a requirement map with :sentence and :context"
                     {:type :shape :requirement requirement})))
   (let [with (normalize-with opts)
         dm   (digest-match kb requirement)]
     (if (seq dm)
       (if (= 1 (count dm))
         {:status :found :matches dm}
         {:status :ambiguous :matches dm})
       (let [with' (strip-requirement with requirement)
             key   (semantic-key kb (:sentence requirement) (:context requirement)
                                 {:with with'})]
         (find-by-semantic-key kb key {:with with'}))))))
