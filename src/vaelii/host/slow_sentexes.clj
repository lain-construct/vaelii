;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.host.slow-sentexes
  "Measure one retract and one assert of every retractable premise sentex on an in-memory
  fork, rank the slowest, and render the result as Markdown.  See docs/operations.md."
  (:require [clojure.string :as str]
            [vaelii.core :as v]
            [vaelii.host.lines :as lines]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.progress :as progress]
            [vaelii.impl.sentex :as sx]))

(def default-top
  "How many rows each section of `report` lists when the caller names no count."
  10)

(defn- aligned-meta-sentence
  "Rewrite an exceptWhen meta's canonical query to the target rule's authored variables,
  which `assert` expects."
  [kb sentence]
  (if (sx/exceptWhen-meta? sentence)
    (let [target (v/sentex kb (v/handle-id (nth sentence 2)))
          vm     (:varmap target)]
      (if (seq vm)
        (list 'exceptWhen (sx/rename-vars (second sentence) vm) (nth sentence 2))
        sentence))
    sentence))

(defn- round-trip-parts
  "The sentence, context and assert options that restore the premise at `h`."
  [kb h]
  (when-let [s (v/sentex kb h)]
    (let [strength (or (:strength s) :default)]
      {:sentence (aligned-meta-sentence kb (lines/wrapped-sentence s))
       :context  (:context s)
       :opts     (cond-> {} (not= :default strength) (assoc :strength strength))})))

(defn- timed
  "Run `f` and answer `{:ms ms :value value}`, or `{:ms ms :error {:type :message}}`."
  [f]
  (let [t0 (System/nanoTime)]
    (try
      (let [value (f)]
        {:ms (/ (- (System/nanoTime) t0) 1e6)
         :value value})
      (catch Throwable e
        {:ms (/ (- (System/nanoTime) t0) 1e6)
         :error {:type (or (:type (ex-data e)) :internal-error)
                 :message (or (ex-message e) (.getName (class e)))}}))))

(defn- asserted-handle [result]
  (if (sequential? result) (first result) result))

(defn- premise-handles
  "The sorted handles of premise sentexes in `kb` that are not inert and not a mint rule."
  [kb]
  (->> (v/handles kb)
       (filter (fn [h]
                 (let [s (v/sentex kb h)]
                   (and s (v/premise? kb h) (not (:inert s))
                        (nil? (v/mint-rule-kind s))))))
       (sort)))

(defn- belief-snapshot
  "A content-keyed snapshot of every stored sentex's own-context belief."
  [kb]
  (reduce (fn [m h]
            (if-let [s (v/sentex kb h)]
              (update m [(v/sentence-of s) (:context s) (:strength s)]
                      (fnil conj #{}) (boolean (v/believed? kb h)))
              m))
          {}
          (v/handles kb)))

(defn- believed-at?
  "The literal `sentence`'s belief answer at `context`, or nil for a rule or a refused read."
  [kb sentence context]
  (if (and (seq? sentence) (not= 'implies (first sentence)))
    (try (boolean (v/ask? kb sentence context))
         (catch Throwable _ nil))
    nil))

(defn- sentence-classes
  "The defeat-classes of the believed sentexes with `sentence` visible from `context`."
  [kb sentence context]
  (into #{}
        (keep (fn [h]
                (when-let [s (v/sentex kb h)]
                  (when (and (= sentence (v/sentence-of s))
                             (v/believed? kb h context))
                    (v/defeat-class kb h)))))
        (v/handles kb)))

(defn- belief-preserved?
  "Do the two content-keyed snapshots give the same belief answer and defeat-class set at
  each changed key's context?  A redundant derived copy beside an already-believed
  ancestor does not change the answer; a changed answer or class does."
  [base fork before after]
  (let [ks (into (set (keys before)) (keys after))]
    (every? (fn [k]
              (let [bv (get before k ::absent)
                    av (get after k ::absent)]
                (or (= bv av)
                    (let [[sentence context _] k
                          b (believed-at? base sentence context)
                          f (believed-at? fork sentence context)]
                      (and (some? b) (some? f) (= b f)
                           (or (false? b)
                               (= (sentence-classes base sentence context)
                                  (sentence-classes fork sentence context))))))))
            ks)))

(defn- measure-one
  "Run one timed retract and assert of base handle `orig` at fork handle `h`.  Answers
  `{:status :ok :row …}` or the status `:missing`, `:skipped`, `:diverged`, `:error` or
  `:belief-mismatch`."
  [base fork orig h base-belief belief?]
  (let [p (round-trip-parts fork h)]
    (if-not p
      {:status :missing}
      (let [before (v/sentex-count fork)
            rt (timed #(v/retract! fork h))
            where {:sentence (:sentence p) :context (:context p)}]
        (if-let [err (:error rt)]
          (if (= :uncleared-forcing (:type err))
            (assoc where :status :skipped :op :retract :error err)
            (assoc where :status :error :op :retract :error err))
          (let [at (timed #(v/assert fork (:sentence p) (:context p) (:opts p)))]
            (if-let [err (:error at)]
              (assoc where :status :error :op :assert :error err)
              (let [after (v/sentex-count fork)
                    row {:handle orig
                         :context (:context p)
                         :sentence (:sentence p)
                         :retract-ms (:ms rt)
                         :assert-ms (:ms at)}
                    snap-ok? (if belief?
                               (belief-preserved? base fork base-belief (belief-snapshot fork))
                               true)]
                (cond
                  (not= before after) {:status (if snap-ok? :diverged :belief-mismatch) :row row}
                  (not snap-ok?)      {:status :belief-mismatch :row row}
                  :else               {:status :ok :row row})))))))))

(defn measure
  "Measure one retract and one assert of each retractable premise sentex of `kb` on an
  in-memory fork, so `kb` is not changed.  `opts` takes `:limit` (a count of premises,
  default all) and `:belief?` (default true; false skips the kb-wide belief snapshot).
  Progress lines log at `:info` through `vaelii.impl.progress`.  Answers
  `{:stored n :premises n :measured n :rows [...] :errors [...] :skipped [...]
  :diverged [...] :belief-checked? bool :elapsed-ms n}`."
  [kb {:keys [limit belief?] :or {belief? true}}]
  (let [handles (vec (premise-handles kb))
        premises (count handles)
        selected (if limit (vec (take limit handles)) handles)
        ordered (vec (reverse selected))
        total (count ordered)
        stored (v/sentex-count kb)
        base-belief (when belief? (belief-snapshot kb))
        t0 (System/nanoTime)
        fork* (volatile! nil)
        close-fork! (fn []
                      (when-let [f @fork*]
                        (vreset! fork* nil)
                        (try (v/close! f) (catch Throwable _ nil))))
        open-fork! (fn []
                     (close-fork!)
                     (vreset! fork* (v/fork kb))
                     @fork*)]
    (try
      (with-open [r (progress/start ::measure
                                    "slow-sentexes: measure the premise round-trips"
                                    total)]
        (let [{:keys [rows errors skipped diverged]}
              (if (empty? ordered)
                {:rows [] :errors [] :skipped [] :diverged []}
                (do
                  (open-fork!)
                  (let [first-orig (first ordered)
                        warm (try
                               (let [p (round-trip-parts @fork* first-orig)]
                                 (when p
                                   (let [before (v/sentex-count @fork*)
                                         rt (timed #(v/retract! @fork* first-orig))]
                                     (when-not (:error rt)
                                       (let [at (timed #(v/assert @fork* (:sentence p)
                                                                  (:context p) (:opts p)))]
                                         (when-not (:error at)
                                           (let [h2 (asserted-handle (:value at))]
                                             (when (and h2 (= before (v/sentex-count @fork*))
                                                        (or (not belief?)
                                                            (belief-preserved? kb @fork* base-belief
                                                                               (belief-snapshot @fork*))))
                                               h2))))))))
                               (catch Throwable _ nil))
                        pairs (if warm
                                (assoc (mapv (fn [h] [h h]) ordered) 0 [first-orig warm])
                                (do (open-fork!) (mapv (fn [h] [h h]) ordered)))]
                    (loop [i 0, rows [], errors [], skipped [], diverged []]
                      (if (= i total)
                        {:rows rows :errors errors :skipped skipped :diverged diverged}
                        (let [[orig h] (nth pairs i)
                              first-res (measure-one kb @fork* orig h base-belief belief?)
                              retry? (#{:missing :error :belief-mismatch} (:status first-res))
                              res (if retry?
                                    (do (open-fork!)
                                        (measure-one kb @fork* orig orig base-belief belief?))
                                    first-res)
                              status (:status res)
                              row (:row res)
                              [rows errors skipped diverged reopen?]
                              (case status
                                :ok [(cond-> rows row (conj row)) errors skipped diverged false]
                                :skipped [rows errors
                                          (conj skipped (merge (select-keys res [:sentence :context])
                                                               {:handle orig :op (:op res)
                                                                :error (:error res)}))
                                          diverged false]
                                :diverged [(cond-> rows row (conj row)) errors skipped
                                           (cond-> diverged row (conj row)) true]
                                :belief-mismatch [(cond-> rows row (conj row))
                                                  (conj errors
                                                        (merge (select-keys row [:sentence :context])
                                                               {:handle orig :op :belief
                                                                :error {:type :belief-mismatch
                                                                        :message "kb-wide belief differs from the base after add-back"}}))
                                                  skipped diverged true]
                                :missing [rows
                                          (conj errors
                                                (if-let [bs (v/sentex kb orig)]
                                                  {:handle orig :op :missing
                                                   :sentence (v/sentence-of bs)
                                                   :context (:context bs)}
                                                  {:handle orig :op :missing}))
                                          skipped diverged false]
                                :error [rows
                                        (conj errors (merge (select-keys res [:sentence :context])
                                                            {:handle orig :op (:op res)
                                                             :error (:error res)}))
                                        skipped diverged true])]
                          (when reopen? (open-fork!))
                          (progress/tick! r)
                          (recur (inc i) rows errors skipped diverged)))))))]
          (let [elapsed-ms (/ (- (System/nanoTime) t0) 1e6)]
            {:stored stored
             :premises premises
             :measured (count rows)
             :rows rows
             :errors errors
             :skipped skipped
             :diverged diverged
             :belief-checked? belief?
             :elapsed-ms elapsed-ms})))
      (finally (close-fork!)))))

(defn- clip [s n]
  (if (> (count s) n) (str (subs s 0 n) "...") s))

(defn- row-line [row primary]
  (let [r (:retract-ms row)
        a (:assert-ms row)
        [first-ms first-label second-ms second-label]
        (if (= primary :retract) [r "retract" a "assert"] [a "assert" r "retract"])]
    (format "- %s %.3f ms, %s %.3f ms — handle %s — %s — %s"
            first-label first-ms second-label second-ms
            (:handle row) (:context row) (clip (pr-str (:sentence row)) 240))))

(defn- error-line [{:keys [handle op error sentence context]}]
  (let [where (if (and context sentence)
                (str context " — " (clip (pr-str sentence) 240) " — handle " handle)
                (str "handle " handle))]
    (if error
      (format "- %s %s: [%s] %s" where (name op) (:type error) (:message error))
      (format "- %s %s" where (name op)))))

(defn- skipped-line [skipped]
  (let [types (frequencies (map #(get-in % [:error :type]) skipped))]
    (format "Skipped %d non-retractable premise%s%s."
            (count skipped)
            (if (= 1 (count skipped)) "" "es")
            (if (seq types)
              (str " (" (str/join ", "
                                  (for [[t n] (sort-by (comp nm/name-key key) types)]
                                    (str n " " (name t))))
                   ")")
              ""))))

(defn report
  "Render `measure`'s answer as Markdown, listing the `top` slowest retract and assert
  rows, the belief check, skipped premises and errors."
  ([data] (report data default-top))
  ([data top]
   (let [{:keys [stored premises measured rows errors skipped diverged belief-checked? elapsed-ms]} data
         skipped (or skipped [])
         diverged (or diverged [])
         belief-checked? (not (false? belief-checked?))
         belief-mismatches (count (filter #(= :belief (:op %)) errors))
         retract (take top (nm/sort-by-content-key
                            (juxt #(- (:retract-ms %)) :sentence :context) rows))
         assert-rows (take top (nm/sort-by-content-key
                                (juxt #(- (:assert-ms %)) :sentence :context) rows))]
     (str "# KB slow sentexes\n\n"
          (format "Measured %d of %d retractable premise sentexes (%d stored) on an in-memory fork in %.1f s."
                  measured premises stored (/ elapsed-ms 1000.0))
          "\n\n"
          (if-not belief-checked?
            "KB-wide belief check skipped."
            (if (zero? measured)
              "No add-backs to check."
              (if (zero? belief-mismatches)
                "KB-wide belief matched the base after every add-back."
                (format "KB-wide belief differed after %d of %d add-backs."
                        belief-mismatches measured))))
          (when (seq diverged)
            (format "\n%d add-back%s changed the stored sentex count%s."
                    (count diverged)
                    (if (= 1 (count diverged)) "" "s")
                    (if belief-checked? " with belief preserved" "")))
          (when (seq skipped) (str "\n" (skipped-line skipped)))
          "\n\nThe KB is unchanged; the fork is dropped after the run.\n"
          "\n## Slowest retract (top " (count retract) ")\n\n"
          (if (seq retract)
            (str/join "\n" (map #(row-line % :retract) retract))
            "No premise sentexes measured.")
          "\n\n## Slowest assert (top " (count assert-rows) ")\n\n"
          (if (seq assert-rows)
            (str/join "\n" (map #(row-line % :assert) assert-rows))
            "No premise sentexes measured.")
          (when (seq errors)
            (str "\n\n## Errors\n\n" (str/join "\n" (map error-line errors))))
          "\n"))))
