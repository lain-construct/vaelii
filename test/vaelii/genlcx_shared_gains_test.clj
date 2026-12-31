;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.genlcx-shared-gains-test
  "One settle computes `tax/move-gains` once per moved `genlCx` edge and hands the answer to
  the drain, the argument check and the mint sweep (`tax/held-gains`).

  The named graphs ask one edge through separate `move-batch`es, as those three callers do,
  and change one input between two asks.  Each expects the answer a computation of its own
  gives.  The seeded worlds load twice, once with every answer computed where it is asked,
  and compare every stored sentex by handle and every violation."
  (:require [clojure.test :refer [deftest is testing]]
            [vaelii.core :as v]
            [vaelii.genlcx-move-gain-test :as gain]
            [vaelii.impl.decide.argument :as argument]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.special :as special]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu])
  (:import [java.util Random]))

(def ^:private M :monotonic)

(defn- cx [sub super] [(list 'genlCx sub super) 'CxUniverse M])

(defn- with-world
  "`f` of a fresh KB holding the writes `base` and then the one edit `edit`."
  [base edit f]
  (let [w (@#'gain/run-world base edit false)]
    (try (f (:kb w)) (finally (@#'gain/close! w)))))

(defn- in-one-settle
  "`(f)` with the table one settle binds."
  [f]
  (binding [tax/*held-gains* (volatile! nil)] (f)))

(defn- counted
  "`(f)` and the edges `move-gains` ran for, in order: `[answer edges]`."
  [f]
  (let [ran  (atom [])
        body @#'tax/move-gains]
    (with-redefs-fn {#'tax/move-gains (fn [t under up edge off usable?]
                                        (swap! ran conj edge)
                                        (body t under up edge off usable?))}
      #(let [x (f)] [x @ran]))))

(defn- move
  "The move of `[sub super]` in the batch `batch`, built and not forced."
  [kb [sub super] batch]
  (#'special/context-move* kb #{} sub super batch nil))

(defn- answer [m] [@(:gains m) @(:displaced m)])

(defn- gained
  "`{reader contexts}` of the forced move `m`."
  [m]
  (into {} (for [{:keys [gain readers]} @(:gains m), r readers] [r gain])))

(defn- alone
  "What the move of `edge` without the edges `mask` answers when nothing is shared."
  [kb edge mask]
  (answer (move kb edge (set mask))))

(defn- each-order [xs f] (doseq [ys [xs (reverse xs)]] (testing (pr-str ys) (f ys))))

;; ---- what an answer depends on -----------------------------------------

(deftest the-other-moved-edges-are-part-of-the-question
  (with-world [(cx 'CxR 'CxP) (cx 'CxR 'CxA) (cx 'CxA 'CxP)] []
    (fn [kb]
      (let [edge  '[CxR CxP]
            walks (atom 0)
            count-of (fn [g] (fn [& args] (swap! walks inc) (apply g args)))]
        (each-order '[[#{[CxR CxP]} {}]
                      [#{[CxR CxP] [CxR CxA]} {CxR #{CxA CxP}}]]
                    (fn [asks]
                      (in-one-settle
                       #(doseq [[mask want] (concat asks asks)
                                :let [m (move kb edge (tax/move-batch kb mask :test))]]
                          (is (= want (gained m)))
                          (is (= (alone kb edge mask) (answer m)))))
                      (testing "the walk that skips the one edge is the same under both"
                        (reset! walks 0)
                        (with-redefs-fn {#'tax/up-besides  (count-of @#'tax/up-besides)
                                         #'tax/start-exits (count-of @#'tax/start-exits)}
                          (fn []
                            (in-one-settle
                             #(is (= [[#{} 1] [#{} 1]]
                                     (mapv (fn [[mask _]] [(:raw (move kb edge (tax/move-batch kb mask :test))) @walks])
                                           asks)))))))))))))

(deftest a-caller-that-refuses-the-only-other-path-keeps-its-own-answer
  (with-world [(cx 'CxLow 'CxMid) (cx 'CxMid 'CxTop) (cx 'CxLow 'CxTop)] []
    (fn [kb]
      (let [batch  #(tax/move-batch kb '#{[CxLow CxTop]} :test)
            ask    (fn [refuses?]
                     (let [b (batch)]
                       (gained (tax/context-move (reasoning/taxonomy kb) 'CxLow 'CxTop #{}
                                                 (if refuses? #(not= '[CxMid CxTop] [%1 %2]) (:usable? b))
                                                 b))))]
        (each-order [[false {}] [true '{CxLow #{CxTop}}]]
                    (fn [asks]
                      (in-one-settle
                       #(doseq [[refuses? want] (concat asks asks)]
                          (is (= want (ask refuses?)))))))))))

(deftest a-move-under-an-except-answers-nil-beside-one-that-does-not
  (with-world [(cx 'CxR 'CxP)] []
    (fn [kb]
      (let [ask #(let [b (tax/move-batch kb '#{[CxR CxP]} :test)]
                   @(:gains (tax/context-move (reasoning/taxonomy kb) 'CxR 'CxP % (:usable? b) b)))]
        (each-order '[[#{} #{CxP}] [#{CxR} nil]]
                    (fn [asks]
                      (in-one-settle
                       #(doseq [[ctxs want] (concat asks asks)]
                          (is (= want (:gain (first (ask ctxs)))))))))))))

;; ---- when an answer stands ---------------------------------------------

(def ^:private fan
  [(cx 'CxReader 'CxLeft) (cx 'CxReader 'CxRight) (cx 'CxReader 'CxOther)])

(def ^:private fan-edges '#{[CxReader CxLeft] [CxReader CxRight]})

(def ^:private left '[CxReader CxLeft])

(defn- deny! [kb] (v/assert kb '(not (genlCx CxReader CxOther)) 'CxElsewhere))

(deftest a-move-built-before-a-write-and-forced-after-it-reads-the-newer-index
  (with-world fan []
    (fn [kb]
      (let [batch #(tax/move-batch kb fan-edges :test)
            three '{CxReader #{CxLeft CxRight CxOther}}
            two   '{CxReader #{CxLeft CxRight}}]
        (in-one-settle
         (fn []
           (let [early (move kb left (batch))]
             (is (= two (gained (move kb left (batch)))))
             (let [h      (deny! kb)
                   denied (move kb left (batch))]
               (is (= three (gained early)) "built before the denial")
               (v/retract! kb h)
               (is (= two (gained denied)) "built before the retraction")))))))))

(deftest a-denial-is-seen-before-the-clock-moves
  ;; the batches read a clock no write moves, so only the check for a `genlCx` body stored in
  ;; both polarities separates the asks
  (with-world fan []
    (fn [kb]
      (let [frozen (observe/new-clock)
            ask    #(gained (move kb left (assoc (tax/move-batch kb fan-edges :test) :clock frozen)))]
        (in-one-settle
         (fn []
           (is (= '#{CxLeft CxRight} (get (ask) 'CxReader)))
           (let [h (deny! kb)]
             (is (= '#{CxLeft CxRight CxOther} (get (ask) 'CxReader)))
             (is (= '#{CxLeft CxRight CxOther} (get (ask) 'CxReader)))
             (v/retract! kb h)
             (is (= '#{CxLeft CxRight} (get (ask) 'CxReader))))))
        (testing "a settle whose first caller meets the denial"
          (in-one-settle
           (fn []
             (let [h (deny! kb)]
               (is (= '#{CxLeft CxRight CxOther} (get (ask) 'CxReader)))
               (v/retract! kb h)
               (is (= '#{CxLeft CxRight} (get (ask) 'CxReader)))))))))))

(deftest a-write-between-two-callers-is-answered-anew
  ;; under the frozen clock the graph alone separates the asks
  (doseq [frozen [nil (observe/new-clock)]]
    (with-world [(cx 'CxR 'CxA) (cx 'CxR 'CxB)] []
      (fn [kb]
        (let [batch #(cond-> (tax/move-batch kb '#{[CxR CxB]} :test) frozen (assoc :clock frozen))
              ask   #(gained (move kb '[CxR CxB] (batch)))]
          (in-one-settle
           (fn []
             (is (= '{CxR #{CxB}} (ask)))
             (let [h (v/assert kb '(genlCx CxA CxB) 'CxUniverse {:strength M})]
               (is (= {} (ask)) "CxA leads to CxB now")
               (v/retract! kb h)
               (is (= '{CxR #{CxB}} (ask))))
             (v/assert kb '(genlCx CxLow CxR) 'CxUniverse {:strength M})
             (is (= '{CxR #{CxB} CxLow #{CxB}} (ask)) "a new reader"))))))))

(deftest a-reader-added-after-the-move-was-built-is-answered-for
  ;; the readers under the edge are read when the move is forced, and the graph when it is
  ;; built.  The clock stands still, so the readers alone separate the asks
  (with-world [(cx 'CxR 'CxP)] []
    (fn [kb]
      (let [frozen (observe/new-clock)
            built  #(move kb '[CxR CxP] (assoc (tax/move-batch kb '#{[CxR CxP]} :test) :clock frozen))
            [a b]  [(built) (built)]]
        (in-one-settle
         (fn []
           (is (= '{CxR #{CxP}} (gained a)))
           (v/assert kb '(genlCx CxLow CxR) 'CxUniverse {:strength M})
           (is (= '#{CxR CxLow CxP CxUniverse} (:seen @(:displaced b))))))))))

(deftest each-move-keeps-the-readers-it-first-saw
  ;; `:under` is a delay of its own: the first move forces it before the write and the second
  ;; after it.  Both hold the old graph and force their gains at the same later clock value
  (doseq [order [[0 1] [1 0]]]
    (with-world [(cx 'CxR 'CxP)] []
      (fn [kb]
        (let [built #(move kb '[CxR CxP] (tax/move-batch kb '#{[CxR CxP]} :test))
              moves [(built) (built)]]
          (in-one-settle
           (fn []
             (is (= '#{CxR} @(:under (moves 0))))
             (v/assert kb '(genlCx CxLow CxR) 'CxUniverse {:strength M})
             (let [seen (into {} (map (fn [i] [i (:seen @(:displaced (moves i)))])) order)]
               (is (= '{0 #{CxR CxP CxUniverse} 1 #{CxR CxLow CxP CxUniverse}} seen)
                   (pr-str order))))))))))

(deftest a-batch-does-not-keep-a-retired-table
  ;; a drain builds its shown and hidden moves together and keeps them for its report, so a
  ;; move nobody forced can outlive the table its batch last read
  (with-world [(cx 'CxR 'CxP) (cx 'CxR 'CxQ)] []
    (fn [kb]
      (let [batch (tax/move-batch kb '#{[CxR CxP] [CxR CxQ]} :test)
            shown (move kb '[CxR CxP] batch)
            cold  (move kb '[CxR CxQ] batch)
            own   (move kb '[CxR CxQ] '#{[CxR CxP] [CxR CxQ]})]
        (in-one-settle
         (fn []
           (answer shown)
           (let [table (peek @tax/*held-gains*)
                 kept  (tree-seq coll? seq @(:mask batch))]
             (is (= 1 (count (:answers @table))) "the table was read")
             (is (= (:token @table) (first @(:mask batch))) "the batch knows which table it read")
             (is (not-any? #(identical? table %) kept))
             (is (not-any? #(instance? clojure.lang.IDeref %) kept))
             (v/assert kb '(genlCx CxLow CxR) 'CxUniverse {:strength M})
             (is (= (answer own) (answer cold)) "as one built beside it that shares nothing")
             (is (not (identical? table (peek @tax/*held-gains*))) "a fresh table")
             (is (= (:token @(peek @tax/*held-gains*)) (first @(:mask batch)))))))))))

;; ---- how often the answer is computed ----------------------------------

(defn- runs
  "How many times `move-gains` ran while `f` ran."
  [f]
  (count (second (counted f))))

(deftest a-held-answer-serves-equal-questions-at-one-clock-value
  (with-world fan []
    (fn [kb]
      (let [batch #(tax/move-batch kb fan-edges :test)
            ask   (fn ([] (runs #(answer (move kb left (batch)))))
                    ([b] (runs #(answer (move kb left b)))))]
        (testing "outside a settle each caller computes"
          (is (= [1 1] [(ask) (ask)])))
        (in-one-settle
         (fn []
           (is (= [1 0 0] [(ask) (ask) (ask)]) "three batches of equal edges")
           (testing "a clock that moved computes again"
             (observe/note-change (:clock kb))
             (is (= [1 0] [(ask) (ask)])))
           (testing "the clock is read when the move is forced"
             (let [early (move kb left (batch))]
               (observe/note-change (:clock kb))
               (is (= 1 (runs #(answer early))))
               (is (= 0 (ask)) "the answer is held under the clock it was computed at")))
           (testing "no batch, and an edge the batch does not hold, compute each time"
             (is (= [1 1] [(ask nil) (ask nil)]))
             (let [b (tax/move-batch kb '#{[CxReader CxRight]} :test)]
               (is (= [1 1] [(ask b) (ask b)]))))))
        (testing "the next settle starts with nothing held"
          (is (= 1 (in-one-settle ask))))))))

(deftest a-nil-answer-is-held-as-one
  (with-world fan []
    (fn [kb]
      (let [ask #(answer (move kb left (tax/move-batch kb fan-edges :test)))]
        (with-redefs-fn {#'tax/move-gain-readers 0}
          (fn [] (in-one-settle
                  #(is (= [[[nil nil] [nil nil]] [left]] (counted (fn [] [(ask) (ask)])))))))))))

(deftest every-answer-is-held-within-the-limit
  (with-world fan []
    (fn [kb]
      (let [weight  #(:weight @(peek @tax/*held-gains*))
            edges   '[[CxReader CxLeft] [CxReader CxRight] [CxReader CxOther]]
            ask-all (fn []
                      (let [b (tax/move-batch kb edges :test)]
                        (mapv (fn [e] (let [x (answer (move kb e b))] [x (weight)])) edges)))
            wants   (mapv #(alone kb % edges) edges)
            full    (in-one-settle #(do (ask-all) (weight)))
            held    (fn [limit]
                      (with-redefs-fn {#'tax/held-gain-limit limit}
                        (fn [] (in-one-settle #(let [first-asks (ask-all)
                                                     [again ran] (counted ask-all)]
                                                 [(into first-asks again) (count ran)])))))]
        (doseq [readers [1024 0]
                limit   (range (+ 2 (long full)))]
          (with-redefs-fn {#'tax/move-gain-readers readers}
            #(let [[asks _] (held limit)]
               (is (every? (fn [[_ w]] (<= w limit)) asks) (str "limit " limit))
               (is (= (if (pos? readers) (into wants wants) (repeat 6 [nil nil])) (map first asks))))))
        (is (= [3 0] [(second (held 0)) (second (held full))]))
        (is (< 0 (second (held (dec full))) 3) "a full table keeps the answers it holds")))))

;; ---- the settle --------------------------------------------------------

(def ^:private tops '[CxT0 CxT1 CxT2 CxT3 CxT4])

(def ^:private slice
  "One edit wires a new context under five that each hold declared facts, whose mints the
  mint sweep reads."
  [(into [['(genl kind_t thing) 'CxUniverse M] ['(arg declR 1 kind_t) 'CxUniverse M]
          ['(functional fnR) 'CxUniverse M]]
         (mapcat (fn [p] [(cx p 'CxUniverse)
                          [(list 'declR (symbol (str "D" p)) 'Z) p M]
                          [(list 'fnR (symbol (str "F" p)) (symbol (str "G" p))) p M]]))
         tops)
   (into [['(declR Dnew Z) 'CxNew M]] (map #(cx 'CxNew %)) tops)])

(defn- edit! [kb edit] (v/edit! kb {:add (mapv (fn [[s c st]] (if st [s c {:strength st}] [s c])) edit)}))

(defn- alone-in-a-settle
  "`(f)` with every answer computed where it is asked."
  [f]
  (with-redefs-fn {#'tax/held-gains (fn [t under up edge off usable?]
                                      (#'tax/move-gains t under up edge off usable?))}
    f))

(defn- runs-per-edge [[base edit]]
  (binding [argument/*assertive-arg-types?* true]
    (with-world base []
      (fn [kb] (frequencies (second (counted #(edit! kb edit))))))))

(deftest one-settle-computes-each-moved-edge-once
  (let [edges (map #(vector 'CxNew %) tops)]
    (is (= (zipmap edges (repeat 1)) (runs-per-edge slice)))
    (testing "and three times with nothing shared"
      (is (= (zipmap edges (repeat 3)) (alone-in-a-settle #(runs-per-edge slice)))))
    (testing "and three times while a `genlCx` body is stored in both polarities"
      (is (= (zipmap edges (repeat 3))
             (runs-per-edge (update slice 0 conj ['(not (genlCx CxT0 CxT1)) 'CxT4 nil]
                                    (cx 'CxT0 'CxT1))))))
    (testing "and again after a merge the drain itself derives"
      (let [ran (vals (runs-per-edge (update slice 0 conj ['(fnR Fa Ga) 'CxT0 M] ['(fnR Fa Gb) 'CxT1 M])))]
        (is (every? #{1 2} ran))
        (is (some #{2} ran))))))

;; ---- seeded worlds -----------------------------------------------------

(defn- contents
  "Every stored sentex of `kb` by handle: its sentence, context, belief, supersession and
  justifications, and every violation filed.  Two loads of one world allocate the same
  handles, so equal contents are equal stores."
  [kb]
  (let [tms  (reasoning/tms kb)
        held (jtms/superseded tms)]
    {:sentexes   (into (sorted-map)
                       (for [c  (tax/context-down-global (reasoning/taxonomy kb) 'CxUniverse)
                             sx (v/sentexes-in-context kb c)
                             :let [h (:id sx)]]
                         [h [(v/sentence-of sx) c (jtms/in? tms h) (get held h)
                             (into #{} (comp (keep #(jtms/justification tms %))
                                             (map (juxt :informant (comp vec :antecedents))))
                                   (jtms/supports tms h))]]))
     :violations (mapv #(dissoc % :at :time) (v/violations kb))}))

(defn- believed-at
  "The sentences each context of `kb` answers for the predicates the worlds state."
  [kb]
  (into {} (for [c (tax/context-down-global (reasoning/taxonomy kb) 'CxUniverse)
                 q '[(y_kind ?x) (yRel ?x ?y) (kind_t ?x) (sub_kind_t ?x) (dog_t ?x) (cat_t ?x) (aboveR ?x ?y)
                     (aboveQ ?x ?y) (fnR ?x ?y) (declR ?x ?y) (equals ?x ?y)]]
             [[c q] (set (v/ask kb q c))])))

(defn- later-edit!
  "The edit after the one that moves the edges: retracts, excepts or denies one of the edges
  `moved`, or wires a further context under two of the world's."
  [kb seed moved]
  (let [rng   (Random. (long (+ 7000 seed)))
        [s c] (nth moved (.nextInt rng (count moved)))]
    (case (int (mod seed 4))
      0 (v/retract! kb (v/handle-of kb s c))
      1 (v/assert kb (list 'except (v/sentex-handle (v/handle-of kb s c))) 'CxUniverse {:strength M})
      2 (v/assert kb (list 'not s) 'CxN1)
      3 (edit! kb [(cx 'CxLast 'CxL3) (cx 'CxLast 'CxN2) ['(declR I0 I1) 'CxLast M]]))))

(defn- world
  "`[base edit]` for `seed`: `gen-world`'s, with shapes only the later callers read.  A
  membership in an upper context convicts a declared fact of a lower one, which the argument
  check reads.  Another subsumes a mint there, which the mint sweep reads.  In half the
  worlds the edge from CxP to CxR takes a mint's place at CxP (`:displaced`)."
  [seed]
  (let [rng         (Random. (long (+ 5000 seed)))
        [base edit] (@#'gain/gen-world seed)
        pick        #(tu/pick rng %)
        displaced?  (.nextBoolean rng)]
    [(cond-> (into base (for [[f cxs] '[[(cat_t J0) [CxN1 CxN2]] [(declR J0 Y) [CxL2 CxL3]]
                                        [(sub_kind_t J1) [CxN1 CxN2]] [(declR J1 Y) [CxL2 CxL3]]]]
                          [f (pick cxs) M]))
       ;; every fifth world holds a `genlCx` body in both polarities before the edit
       (zero? (mod seed 5)) (conj ['(not (genlCx CxL1 CxUniverse)) 'CxN1 nil])
       displaced? (into [(cx 'CxX 'CxUniverse) (cx 'CxY 'CxUniverse) (cx 'CxP 'CxX) (cx 'CxP 'CxY)
                         (cx 'CxR 'CxX) (cx 'CxR 'CxY)
                         ['(genl y_kind thing) 'CxUniverse M] ['(arg yRel 1 y_kind) 'CxY M]
                         ['(yRel J2 Z) 'CxX M]]))
     (cond-> edit displaced? (conj (cx 'CxP 'CxR)))]))

(defn- history
  "What the world of `seed` stores after its edit and again after `later-edit!`, and how
  often `move-gains` ran."
  [seed assertive?]
  (let [[base edit] (world seed)
        moved (filterv #(= 'genlCx (ffirst %)) edit)]
    (when (seq moved)
      (with-bindings {#'gain/*assertive?*              assertive?
                      #'argument/*assertive-arg-types?* assertive?}
        (with-world base []
          (fn [kb]
            (let [[h ran] (counted (fn []
                                     (edit! kb edit)
                                     (let [settled [(contents kb) (believed-at kb)]]
                                       (later-edit! kb seed moved)
                                       {:settled settled :later [(contents kb) (believed-at kb)]})))]
              (assoc h :ran (count ran)))))))))

(def ^:private world-seeds (range 40))

(deftest seeded-worlds-agree-with-every-answer-computed-where-it-is-asked
  (println "genlcx-shared-gains-test: gen-world seeds" (first world-seeds) "to" (last world-seeds))
  (let [saved (for [assertive? [true false]
                    seed       world-seeds
                    :let [shared (history seed assertive?)]
                    :when shared
                    :let [own (alone-in-a-settle #(history seed assertive?))]]
                (do (doseq [k [:settled :later]]
                      (is (= (k own) (k shared)) (str "seed " seed " " k (when-not assertive? ", constraint-only"))))
                    (- (:ran own) (:ran shared))))]
    (is (every? (complement neg?) saved))
    (is (< 20 (count (filter pos? saved))) "worlds that shared an answer")))

(deftest a-table-that-hands-later-callers-an-empty-answer-disagrees
  ;; the comparison can fail: the table here holds each answer with no reader in it
  (let [hold @#'tax/hold-gains!
        wrong (fn [table mask edge under answer]
                (hold table mask edge under (some-> answer (assoc :groups [] :displaced #{})))
                answer)
        differs (fn [assertive? seed]
                  (not= (:settled (alone-in-a-settle #(history seed assertive?)))
                        (:settled (with-redefs-fn {#'tax/hold-gains! wrong} #(history seed assertive?)))))]
    (is (some (partial differs true) world-seeds) "the mint sweep")
    (is (some (partial differs false) world-seeds) "the argument check")))
