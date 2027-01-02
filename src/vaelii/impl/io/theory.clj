;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.io.theory
  "The theory root: the asserted theory's records (premises, rules and inert sentexes),
  the per-record digest that folds kind, strength and rule fields into the content digest,
  the SHA-256 Merkle root over them, and the `:content-digest` index family.  See
  docs/sync.md."
  (:require [vaelii.impl.io.canonical :as canonical]
            [vaelii.impl.io.digest :as digest]
            [vaelii.impl.io.merkle :as merkle]
            [vaelii.impl.kv :as kv]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.progress :as progress]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.sentex :as sx]))

;; ---- the theory selection -------------------------------------------------

(defn- premise-handles
  "The premise handles of `kb`: the record store's premise set."
  [kb]
  (p/premise-ids (:records kb)))

(defn- inert-handles
  "The handles of the inert sentexes of `kb`: stored sentexes that are no premise and
  whose provenance carries the `:inert` mark `assert-inert` writes or `mark-inert!` adds.
  The selection reads the record store and its provenance, not the TMS."
  [kb]
  (let [recs     (:records kb)
        premises (premise-handles kb)
        all      (p/sentex-ids recs)]
    (filter (fn [h]
              (and (not (contains? premises h))
                   (true? (:inert (p/get-provenance recs h)))))
            all)))

(defn premise-records
  "Every live premise of `kb`, as records.  A premise **is** a sentex whose `:strength`
  is non-nil, and `p/premise-ids` is the set of them."
  [kb]
  (let [recs (:records kb)
        ids  (premise-handles kb)]
    (with-open [r (progress/start ::premise-records "text export: read the premise records"
                                  (count ids))]
      (into [] (keep (fn [h] (progress/tick! r) (p/get-sentex recs h))) ids))))

(defn inert-records
  "Every inert sentex of `kb` (`assert-inert`), as records: a stored sentex that is no
  premise and whose provenance carries the `:inert` mark `assert-inert` writes or
  `mark-inert!` adds.  The selection reads the record store and its provenance, not the
  TMS, so an unbuilt belief does not change it."
  [kb]
  (let [recs (:records kb)]
    (with-open [r (progress/start ::inert-records "text export: read the inert records"
                                  (count (p/sentex-ids recs)))]
      (into [] (keep (fn [h] (progress/tick! r) (p/get-sentex recs h))) (inert-handles kb)))))

(defn- rule?
  "Is `sx` a rule sentex?"
  [sx]
  (some? (:antecedent sx)))

(defn- identity-value
  "The value hashed for one theory record: its content digest `base`, kind, strength and,
  for a rule, its engines as a sorted vector, defeasible mark and effect.  `:varmap` holds
  only the author's variable names for the canonical variables, so two rules differing
  only there state one theory; provenance fields are bookkeeping rather than knowledge.
  The handle is not hashed either."
  [base kind sx]
  (let [rule? (rule? sx)]
    [base kind (:strength sx)
     (when rule? [(vec (sort (:engines sx))) (:defeasible sx) (:effect sx)])]))

(defn- references
  "Every `(sentexHandle n)` form in `form`, depth-first."
  [form]
  (cond
    (sx/sentex-handle? form) [form]
    (sequential? form)       (mapcat references form)
    :else                    nil))

(defn- check-references!
  "Throw `:dangling-reference` when a `(sentexHandle n)` reachable from `sx` names no
  stored sentex.  A reference to a derived sentex is allowed: its content digest is
  embedded, a function of the theory and the engine."
  [recs sx]
  (letfn [(walk [sx visited]
            (doseq [ref (references (sx/sentence-of sx))]
              (let [h (sx/handle-id ref)]
                (when-not (contains? visited h)
                  (let [target (p/get-sentex recs h)]
                    (when (nil? target)
                      (throw (ex-info (str "the theory record " (pr-str (sx/sentence-of sx))
                                           " in " (:context sx) " names " (pr-str ref)
                                           ": no stored sentex has handle " h
                                           " — a theory root hashes records by content and a"
                                           " dangling reference has no content to resolve to")
                                      {:type :dangling-reference
                                       :sentence (sx/sentence-of sx)
                                       :context (:context sx)
                                       :reference ref
                                       :handle h})))
                    (walk target (conj visited h)))))))]
    (walk sx #{(:id sx)})))

(defn- has-handle-ref?
  "Does `sx`'s sentence hold a `(sentexHandle n)` reference?"
  [sx]
  (some sx/sentex-handle? (tree-seq sequential? seq (sx/sentence-of sx))))

(defn- theory-pairs
  "The theory records of `kb` as a lazy sequence of `[sentex kind]`, premises first and
  then inert sentexes.  Throws `:dangling-reference` when a reachable reference names no
  record."
  [kb]
  (let [recs (:records kb)
        pair (fn [h kind]
               (when-let [sx (p/get-sentex recs h)]
                 (check-references! recs sx)
                 [sx kind]))]
    (concat (keep (fn [h]
                    (when-let [sx (p/get-sentex recs h)]
                      (check-references! recs sx)
                      [sx (if (rule? sx) :rule :premise)]))
                  (premise-handles kb))
            (keep (fn [h] (pair h :inert)) (inert-handles kb)))))

(defn- base-digest-of
  "The base content digest of `sx` at `h`: `digest/digest` for a stored record naming a
  handle, else `digest/unstored-digest`, which needs no stored record.  `digest/digest`
  answers nil when `h` names no record, so an unstored record falls through."
  [kb h sx]
  (if (has-handle-ref? sx)
    (or (digest/digest kb h) (digest/unstored-digest kb sx))
    (digest/unstored-digest kb sx)))

(defn- entry-base-digest
  "The base content digest of `sx` for the theory digest stream: `dg` (a shared
  `digest/digester`) when the sentence names a handle, else `digest/unstored-digest`."
  [kb dg sx]
  (if (has-handle-ref? sx)
    (or (dg (:id sx)) (digest/digest kb (:id sx)))
    (digest/unstored-digest kb sx)))

(defn- swap-at!
  "Swap the digest, kind and handle at `i` and `j` in the parallel arrays."
  [^objects ds ^bytes ks ^longs hs i j]
  (when (not= i j)
    (let [d (aget ds i) k (aget ks i) h (aget hs i)]
      (aset ds i (aget ds j)) (aset ks i (aget ks j)) (aset hs i (aget hs j))
      (aset ds j d) (aset ks j k) (aset hs j h))))

(defn- sort-entries!
  "Sort the parallel arrays in place by digest string."
  [^objects ds ^bytes ks ^longs hs]
  (letfn [(partition! [lo hi]
            (let [pivot (aget ds hi)]
              (loop [i lo j lo]
                (if (< j hi)
                  (if (neg? (.compareTo ^String (aget ds j) ^String pivot))
                    (do (swap-at! ds ks hs i j) (recur (inc i) (inc j)))
                    (recur i (inc j)))
                  (do (swap-at! ds ks hs i hi) i)))))
          (qsort! [lo hi]
            (when (< lo hi)
              (let [p (partition! lo hi)]
                (qsort! lo (dec p))
                (qsort! (inc p) hi))))]
    (when (pos? (alength ds))
      (qsort! 0 (dec (alength ds))))))

(defn- entries
  "The theory records of `kb` as parallel arrays: sorted digest strings, a byte kind code
  per record and a long handle per record.  No vector of maps or tuples is built."
  [kb]
  (let [dg (digest/digester kb)
        [ds ks hs] (reduce (fn [[ds ks hs] [sx kind]]
                             (let [base (entry-base-digest kb dg sx)]
                               [(conj! ds (canonical/digest (identity-value base kind sx)))
                                (conj! ks (case kind :premise 0 :rule 1 :inert 2))
                                (conj! hs (long (:id sx)))]))
                           [(transient []) (transient []) (transient [])]
                           (theory-pairs kb))]
    (let [^objects ds (object-array (persistent! ds))
          ^bytes ks (byte-array (persistent! ks))
          ^longs hs (long-array (persistent! hs))]
      (sort-entries! ds ks hs)
      {:digests ds :kinds ks :handles hs})))

(defn theory-digests
  "The theory's records of `kb` as a lazy sequence in content order, sorted by digest:
  `{:digest \"sha256:…\" :kind :premise|:rule|:inert :handle h}`.  The sorted state is
  the digest strings and compact kind and handle arrays, not a vector of maps.  The theory
  is every premise in the record store's premise set and every inert sentex carrying the
  `:inert` provenance mark; derived sentexes, justifications, TMS labels and belief are not
  read.  A `(sentexHandle n)` naming no stored sentex refuses `:dangling-reference`."
  [kb]
  (lazy-seq
   (let [{:keys [digests kinds handles]} (entries kb)
         ^objects ds digests
         ^bytes ks kinds
         ^longs hs handles
         n (alength ds)]
     (letfn [(step [i]
               (lazy-seq
                (when (< i n)
                  (cons {:digest (aget ds i)
                         :kind (case (aget ks i) 0 :premise 1 :rule :inert)
                         :handle (aget hs i)}
                        (step (inc i))))))]
       (step 0)))))

;; ---- the content-digest index family --------------------------------------

(defn- kind-of-record
  "The theory kind of the stored record `sx` at `h`: `:rule` or `:premise` from its
  strength, `:inert` from its provenance mark, nil for a record outside the theory."
  [recs h sx]
  (cond
    (some? (:strength sx)) (if (rule? sx) :rule :premise)
    (true? (:inert (p/get-provenance recs h))) :inert
    :else nil))

(defn- aliased-handle?
  "Is `h` a fork alias forwarding to another handle rather than a stored record handle?"
  [kb h]
  (when-let [a (:aliases (:records kb))]
    (contains? @a h)))

(defn content-digest-of
  "The base content digest of `sx` at `h` — the key of the `:content-digest` index
  family — or nil when `sx` is outside the theory, `h` is a fork alias, or `sx` holds a
  value the encoding refuses.  A dangling reference encodes its handle number, as
  `vaelii.core/digest` does."
  ([kb h]
   (when-not (aliased-handle? kb h)
     (when-let [sx (p/get-sentex (:records kb) h)]
       (content-digest-of kb h sx))))
  ([kb h sx]
   (let [recs (:records kb)]
     (when-not (aliased-handle? kb h)
       (try
         (when (kind-of-record recs h sx)
           (base-digest-of kb h sx))
         (catch clojure.lang.ExceptionInfo e
           (if (#{:not-encodable :not-canonicalizable} (:type (ex-data e)))
             nil
             (throw e))))))))

(defn record-digest-of
  "The record digest of `sx` at `h` in `kb` as its kind says, or nil when `sx` is outside
  the theory, names a dangling handle, or holds a value the encoding refuses."
  [kb h sx]
  (let [recs (:records kb)]
    (try
      (when-let [kind (kind-of-record recs h sx)]
        (check-references! recs sx)
        (canonical/digest (identity-value (base-digest-of kb h sx) kind sx)))
      (catch clojure.lang.ExceptionInfo e
        (if (#{:dangling-reference :not-encodable :not-canonicalizable} (:type (ex-data e)))
          nil
          (throw e))))))

(defn digest-of
  "The record digest of the theory record at `h`, computed on lookup from the record; nil
  when the record is not in the theory or names a dangling handle."
  [kb h]
  (when-let [sx (p/get-sentex (:records kb) h)]
    (record-digest-of kb h sx)))

(defn naming-handles
  "Handles of stored sentexes whose sentence transitively names `h` through a
  `(sentexHandle n)` term, read from the term index; cycle-safe and excluding `h`."
  [kb h]
  (if-not (integer? h)
    []
    (let [idx (:index kb)]
      (loop [queue (vec (remove #{h} (reads/as-stored-naming-handle idx h)))
             seen  #{h}
             out   []]
        (if (seq queue)
          (let [r (peek queue)]
            (if (contains? seen r)
              (recur (pop queue) seen out)
              (let [more (remove seen (reads/as-stored-naming-handle idx r))]
                (recur (into (pop queue) more) (conj seen r) (conj out r)))))
          out)))))

(defn capture-digests
  "A map of handle to current base content digest for each handle in `handles` and every
  stored sentex transitively naming one of them, nil included for handles outside the
  theory."
  [kb handles]
  (let [hs  (filter integer? handles)
        all (into (into #{} hs)
                  (mapcat #(naming-handles kb %))
                  hs)]
    (into {} (map (fn [h] [h (content-digest-of kb h)])) all)))

(def ^:dynamic *removed-digests*
  "A `{handle content-digest}` map of the base content digests an in-flight removal
  already retired, so `sentex-removed!` takes the old digest without fetching the record
  again."
  {})

(defn with-index-digest
  "Run `f` with `digest` carried into the next `index-sentex` or `unindex-sentex!` batch
  as its `:content-digest` family op."
  [digest f]
  (binding [kv/*index-digest* digest] (f)))

(defn- digest-op! [kb op digest h]
  (when-let [ix (:index kb)]
    (p/family-apply! ix [[op :content-digest [digest] h]])))

(defn- delete-empty-digest!
  "Drop the overlay's `[:content-digest digest]` key when no member remains under it, so
  a fork index carries no empty family key a reindex would not."
  [kb digest]
  (let [ix (:index kb)
        be (:backend ix)]
    (when (and (map? be) (contains? be :overlay)
               (empty? (reads/as-stored-digest-handles ix digest)))
      (p/kv-delete be [:content-digest digest]))))

(defn replace-digest!
  "Retire `old` and post `new` in the `:content-digest` index family for `h` when they
  differ.  The key is the base content digest."
  [kb h old new]
  (when (not= old new)
    (when old
      (digest-op! kb :retire old h)
      (delete-empty-digest! kb old))
    (when new (digest-op! kb :post new h)))
  new)

(defn apply-captured-digests!
  "Retire each handle's captured old base content digest and post its current one."
  [kb captured]
  (doseq [[h old] captured]
    (replace-digest! kb h old (content-digest-of kb h))))

(defn updating-digest!
  "Run `f`, then update the `:content-digest` index family for `h`: retire its previous
  base content digest when it changed and post the new one.  Answers `f`'s value."
  [kb h f]
  (let [old (content-digest-of kb h)
        v   (f)
        new (content-digest-of kb h)]
    (replace-digest! kb h old new)
    v))

(defn rebuild-digest-index!
  "Post every theory record's base content digest to the `:content-digest` index family,
  in batches.  `reindex` calls this after clearing and rebuilding the index."
  [kb]
  (let [recs (:records kb)]
    (doseq [chunk (partition-all 4096 (concat (premise-handles kb) (inert-handles kb)))]
      (let [ops (into [] (keep (fn [h]
                                 (when-let [sx (p/get-sentex recs h)]
                                   (when-let [d (content-digest-of kb h sx)]
                                     [:post :content-digest [d] h]))))
                      chunk)]
        (when (seq ops)
          (p/family-apply! (:index kb) ops))))))

(defn digest-handles
  "The handles of the theory records whose base content digest is `digest`, read from
  the `:content-digest` index family; empty when no theory record has that digest.  A
  record digest (kind, strength and rule fields folded in) is computed on lookup from
  the record."
  [kb digest]
  (reads/as-stored-digest-handles (:index kb) digest))

(defn sync-overlay-digest-index!
  "Rewrite the `:content-digest` family of `kb`'s fork index to the theory records `kb`
  holds.  With `handles`, only those handles and the stored sentexes that transitively
  name them are re-posted.  Each changed handle is added under its current base content
  digest and removed from a base digest it no longer has.  Without `handles` the whole
  family is rewritten.  A plain index has nothing to sync."
  ([kb] (sync-overlay-digest-index! kb nil))
  ([kb handles]
   (let [okv (:backend (:index kb))]
     (when (and (map? okv) (contains? okv :overlay) (contains? okv :base))
       (let [ov      (:overlay okv)
             base    (:base okv)]
         (if (nil? handles)
           (let [desired (reduce (fn [m h]
                                   (if-let [d (content-digest-of kb h)]
                                     (update m d (fnil conj #{}) h)
                                     m))
                                 {}
                                 (concat (premise-handles kb) (inert-handles kb)))
                 base-ks (into #{} (comp (filter #(and (vector? (first %))
                                                       (= :content-digest (first (first %)))))
                                         (map first))
                               (p/kv-entries base))
                 raw-ks  (into #{} (keep (fn [[k _]]
                                           (cond
                                             (and (vector? k) (= :content-digest (first k))) k
                                             (and (vector? k)
                                                  (= :vaelii.impl.overlay.kv/removed (first k))
                                                  (vector? (second k))
                                                  (= :content-digest (first (second k))))
                                             (second k))))
                               (p/kv-entries ov))]
             (doseq [k (into (set (keys desired)) (concat base-ks raw-ks))]
               (if-let [hs (get desired (second k))]
                 (p/kv-put okv k hs)
                 (p/kv-delete okv k))))
           (let [base-records (:base (:records kb))
                 base-kb      {:records base-records}
                 affected     (vec (into (into #{} handles)
                                         (mapcat #(naming-handles kb %))
                                         handles))
                 desired      (into {} (keep (fn [h]
                                               (when-let [d (content-digest-of kb h)]
                                                 [h [:content-digest d]])))
                                    affected)]
             (doseq [h affected]
               (let [d-new  (some-> (get desired h) second)
                     d-base (when-let [sx (p/get-sentex base-records h)]
                              (content-digest-of base-kb h sx))]
                 (when d-new
                   (let [k [:content-digest d-new]]
                     (when-not (p/kv-member? okv k h)
                       (p/kv-add-to-set okv k h))))
                 (when (and d-base (not= d-base d-new))
                   (let [k [:content-digest d-base]]
                     (p/kv-remove-from-set okv k h)
                     (when (zero? (long (p/kv-count okv k)))
                       (p/kv-delete okv k)))))))))))))

;; ---- the root -------------------------------------------------------------

(defn theory-root
  "The theory root report of `kb` and `engine`: `{:root \"sha256:…\" :counts {:premises n
  :rules n :inert n :total n} :engine engine}`.  `:root` is the Merkle root over the
  sorted digests `theory-digests` answers; `:counts` partitions literal premises, rule
  premises and inert sentexes.  With `:cache?` (default true) the root and counts are
  cached on the KB keyed by the store's change clock and recomputed after any write."
  ([kb] (theory-root kb nil))
  ([kb engine] (theory-root kb engine {}))
  ([kb engine {:keys [cache?] :or {cache? true}}]
   (let [cache (:theory-cache kb)
         now   (some-> (:clock kb) observe/change-clock)
         hit   (when (and cache? cache now)
                 (let [e @cache] (when (and e (== now (long (:clock e)))) e)))]
     (if hit
       {:root (:root hit) :counts (:counts hit) :engine engine}
       (let [tally (volatile! {:premise 0 :rule 0 :inert 0})
             root  (merkle/root
                    (map (fn [{:keys [digest kind]}]
                           (vswap! tally update kind (fnil inc 0))
                           digest)
                         (theory-digests kb)))
             c     @tally
             counts {:premises (:premise c 0)
                     :rules    (:rule c 0)
                     :inert    (:inert c 0)
                     :total    (+ (:premise c 0) (:rule c 0) (:inert c 0))}]
         (when (and cache? cache now)
           (reset! cache {:clock now :root root :counts counts}))
         {:root root :counts counts :engine engine})))))
