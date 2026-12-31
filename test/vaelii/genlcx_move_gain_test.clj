;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.genlcx-move-gain-test
  "A `genlCx` move's sweeps read per group of readers by what the group gains
  (`tax/context-move`'s `:gains`, `special/move-groups`), and hold what the whole sweep
  holds (`checks/*whole-move-sweeps?*`).

  Each world is one KB loaded twice with the same writes, the second write an edit
  adding `genlCx` edges and the facts of the contexts they bring in, once with the sweeps
  split and once whole.  The judge compares, per context: the stored sentences, the
  believed ones, and each stored sentence's justifications as `[informant antecedents]`
  read by content, a `genlCx` antecedent left out, and a mint drawn over a restated twin
  left out (`over-restatement?`).  The shapes the split must still see are each a case:

  - **the edge shows nothing**: a lower context full of marked and declared facts gains
    an empty context, as `(genlCx CxWell CxData)` does over a large store;
  - **a non-empty new parent** holding the converse of a lower anti-symmetric fact, the
    other half of a functional clash, a declared fact, and a membership a stored mint is
    subsumed by;
  - **a parent stating a mark, a declaration or a `genl` edge**, which makes a pair or a
    meeting of facts the readers already saw (`plain-gain?` refuses the gain side);
  - **an `except`** the readers see, which can hide a fact of the gain;
  - **a defeat** the edge gives a conflict to place;
  - **a membership** the edge shows, which convicts a declared fact under the
    constraint-only reading (the argument holds);
  - **a placement a more general one displaces**, where the edge wires a context that
    already saw both ingredients above it;
  - and a seeded random world over all of them, diamonds included, under either
    argument-type reading.

  `the-gain-guard-is-needed` breaks the guard (`plain-gain?` always true) and asserts
  the judge then disagrees on a world that needs it."
  (:require [clojure.set :as set]
            [clojure.test :refer [deftest is testing]]
            [taoensso.trove :as trove]
            [vaelii.core :as v]
            [vaelii.impl.capabilities :as cap]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.decide.argument :as argument]
            [vaelii.impl.graph :as graph]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.memory :as mem]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.settle :as settle]
            [vaelii.impl.special :as special]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu])
  (:import [java.util Random]))

;; ---- loading -----------------------------------------------------------

(defonce ^:private space-counter (atom 0))

(def ^:private ^:dynamic *assertive?*
  "The argument-type reading a world loads under: assertive, as the full KB's, or the
  constraint-only reading, where an argument conviction holds a fact out."
  true)

(defn- run-world
  "A fresh KB on a space of its own, `base` asserted one by one and `edit` applied as one
  `v/edit!`, with the move's sweeps split or `whole?`.  Each write is `[sentence context
  strength]`, or in `base` `[:except i context]`, an except of the `i`th write.  Returns
  `{:kb :space}`."
  [base edit whole?]
  (let [space [::gain (swap! space-counter inc)]
        kb    (v/open-kb {:backend :memory :space space :recover? false})]
    (binding [argument/*assertive-arg-types?* *assertive?*
              checks/*whole-move-sweeps?*   whole?]
      (reduce (fn [hs [s c st]]
                (conj hs (if (= :except s)
                           (v/assert kb (list 'except (v/sentex-handle (nth hs c))) st)
                           (v/assert kb s c (if st {:strength st} {})))))
              [] base)
      (v/edit! kb {:add (mapv (fn [[s c st]] (if st [s c {:strength st}] [s c])) edit)}))
    {:kb kb :space space}))

(defn- close! [{:keys [kb space]}]
  (try (v/close! kb)
       (finally (mem/drop-record-space! space) (mem/drop-index-space! space))))

(deftest a-settle-shares-only-the-walk-over-the-current-context-graph
  (let [{:keys [kb] :as world} (run-world [] [] false)
        base  '{CxReader #{CxParent}}
        wider (update base 'CxReader conj 'CxOther)
        walks (atom 0)
        reach graph/reach-all
        rounds (atom 0)
        walk  (fn [reader fwd usable?]
                (reset! walks 0)
                (with-redefs [graph/reach-all (fn [starts adj]
                                                (when (= starts [reader]) (swap! walks inc))
                                                (reach starts adj))]
                  (let [m (#'tax/move-gains {:genlCx {:fwd fwd}} #{reader} #{}
                                            [reader 'CxParent] #{} usable?)]
                    [@walks (:seen m) (:gain (first (:groups m)))])))
        probe (partial walk 'CxReader)
        all   (constantly true)
        step  (deref #'settle/settle*)]
    (try
      (with-redefs-fn
        {#'settle/settle*
         (fn [k]
           (swap! rounds inc)
           (testing "the first move walks both graphs, the next only the one without the edge"
             (is (= '[2 #{CxReader CxParent CxUniverse} #{CxParent}] (probe base all)))
             (is (= '[1 #{CxReader CxParent CxUniverse} #{CxParent}] (probe base all))))
           (testing "an equal but distinct forward map starts a fresh cache"
             (let [twin (with-meta base {:copy true})]
               (is (= [2 1] (repeatedly 2 #(first (probe twin all)))))))
           (testing "a new parent changes the full walk, a new visibility check changes only the gain"
             (is (= '[2 #{CxReader CxParent CxOther CxUniverse} #{CxParent}] (probe wider all)))
             (is (= '[1 #{CxReader CxParent CxOther CxUniverse} #{CxParent CxOther}]
                    (probe wider (fn [_ p] (not= p 'CxOther))))))
           (testing "losing the parent walks again even on a graph visited earlier"
             (is (= '[2 #{CxReader CxParent CxUniverse} #{CxParent}] (probe base all))))
           (testing "an oversized set stays local and the old graph is dropped"
             (with-redefs-fn {#'tax/move-ancestor-limit 3}
               #(do (is (= 2 (first (probe wider all))))
                    (is (= 2 (first (probe wider all))))
                    (is (= 2 (first (probe base all))))
                    (is (= 1 (first (probe base all)))))))
           (testing "two readers of the same graph share one allowance"
             (let [both (assoc base 'CxSecond '#{CxParent})]
               (with-redefs-fn {#'tax/move-ancestor-limit 3}
                 #(is (= [2 2 1 2]
                         (mapv (fn [r] (first (walk r both all)))
                               '[CxReader CxSecond CxReader CxSecond]))))))
           (testing "the next settle begins with the same graph and reader as this one ends with"
             (is (= 2 (first (probe base all)))))
           (step k))}
        #(dotimes [_ 2] (settle/settle kb)))
      (is (= 2 @rounds))
      (is (= [2 2] (repeatedly 2 #(first (probe base all)))) "no sharing outside a settle")
      (finally (close! world)))))

;; ---- reading -----------------------------------------------------------

(defn- render
  "`form` with every `(sentexHandle h)` replaced by the content of the sentex it names."
  [kb form]
  (cond
    (and (seq? form) (= 'sentexHandle (first form)))
    (let [sx (v/sentex kb (second form))]
      [:h (when sx (render kb (v/sentence-of sx))) (:context sx)])
    (seq? form) (apply list (map #(render kb %) form))
    :else form))

(defn- over-restatement?
  "Is the justification `j` a mint drawn over a restated twin: an argument-type
  informant with a fact antecedent the equality closure restated (`rewriteOf`)?  The
  whole sweep reads every fact below the edge again, a twin among them, and draws the
  mints the twin's own arrival does not, so a KB that never swept them holds none (the
  writes asserted singly agree with the split here).  Neither side counts them."
  [tms j]
  (and (contains? '#{arg args argAndRest argArg genlArg argsGenl argAndRestGenl
                     interArg interArgs interArgAndRest interArgEqual}
                  (:informant j))
       (some (fn [a] (some #(= 'rewriteOf (:informant (jtms/justification tms %)))
                           (jtms/supports tms a)))
             (:antecedents j))))

(defn- reading
  "Per context of `ctxs`: `{C {:stored #{S} :in #{S} :justs {S #{[informant #{antecedent}]}}}}`,
  every handle read by content, without the mints drawn over a restated twin
  (`over-restatement?`) and the sentences resting on nothing else."
  [kb ctxs]
  (let [tms  (reasoning/tms kb)
        recs (:records kb)
        ;; a `genlCx` antecedent is the witness path a firing found first, and the two
        ;; sweeps can draw a mint again over another path that stands as well
        ;; (`genlcx_move_oracle_test` leaves them out for the same reason)
        key  (fn [h] (when-let [sx (p/get-sentex recs h)]
                       (let [s (v/sentence-of sx)]
                         (when-not (and (seq? s) (= 'genlCx (first s)))
                           [(render kb s) (:context sx)]))))
        js   (fn [h] (into [] (comp (keep #(jtms/justification tms %))
                                    (remove #(over-restatement? tms %)))
                           (jtms/supports tms h)))
        kept? (fn [sx] (or (jtms/premise? tms (:id sx))
                           (empty? (jtms/supports tms (:id sx)))
                           (seq (js (:id sx)))))]
    (into {}
          (for [c ctxs
                :let [sxs (filterv kept? (v/sentexes-in-context kb c))]]
            [c {:stored (into #{} (map #(render kb (v/sentence-of %))) sxs)
                :in     (into #{} (comp (filter #(jtms/in? tms (:id %)))
                                        (map #(render kb (v/sentence-of %))))
                              sxs)
                :justs  (into {} (for [sx sxs]
                                   [(render kb (v/sentence-of sx))
                                    (into #{} (map (fn [j] [(str (:informant j))
                                                            (into #{} (keep key) (:antecedents j))]))
                                          (js (:id sx)))]))}]))))

(defn- world-contexts
  "Every context of the world: each write's, and each a `genlCx` write names, since a
  context stating nothing can hold a mint."
  [base edit]
  (into (sorted-set) (map str)
        (concat ['CxUniverse]
                (map (fn [[s c st]] (if (= :except s) st c)) base)
                (map second edit)
                (for [[s] (concat base edit)
                      :when (and (seq? s) (= 'genlCx (first s)))
                      c (rest s)]
                  c))))

(defn- disagreements
  "Where the split and the whole reading of the world `base` + `edit` differ, as
  `[context kind split whole]` rows."
  [base edit]
  (let [ctxs  (map symbol (world-contexts base edit))
        split (run-world base edit false)
        whole (run-world base edit true)]
    (try
      (let [a (reading (:kb split) ctxs)
            b (reading (:kb whole) ctxs)]
        (vec (for [c ctxs
                   k [:stored :in :justs]
                   :let [x (get-in a [c k]) y (get-in b [c k])]
                   :when (not= x y)]
               [c k (if (map? x) (into {} (remove (fn [[s j]] (= j (get y s)))) x) (set/difference x y))
                (if (map? y) (into {} (remove (fn [[s j]] (= j (get x s)))) y) (set/difference y x))])))
      (finally (close! split) (close! whole)))))

(defn- reads-of
  "What `pred` holds per context after the edit, split: `{context #{sentence}}` for the
  stored sentences `pred` keeps."
  [base edit pred]
  (let [w (run-world base edit false)]
    (try
      (into {} (for [c (map symbol (world-contexts base edit))]
                 [c (into #{} (comp (map v/sentence-of) (filter pred)) (v/sentexes-in-context (:kb w) c))]))
      (finally (close! w)))))

;; ---- the shapes --------------------------------------------------------

(def ^:private M :monotonic)

(def ^:private upper
  "The marks and declarations every world states in CxUniverse."
  [['(anti_symmetric aboveR) 'CxUniverse nil]
   ['(functional fnR) 'CxUniverse nil]
   ['(genl kind_t thing) 'CxUniverse M]
   ['(genl sub_kind_t kind_t) 'CxUniverse M]
   ['(arg declR 1 kind_t) 'CxUniverse M]
   ['(disjoint dog_t cat_t) 'CxUniverse M]])

(defn- lower
  "`n` of each shape stored in `ctx`: anti-symmetric and functional facts with no partner
  yet, declared facts (each mints a `kind_t` membership) and plain facts."
  [ctx n]
  (vec (mapcat (fn [i]
                 [[(list 'aboveR (symbol (str "A" i)) (symbol (str "B" i))) ctx M]
                  [(list 'fnR (symbol (str "F" i)) (symbol (str "G" i))) ctx M]
                  [(list 'declR (symbol (str "D" i)) 'Dthing) ctx M]
                  [(list 'plainR (symbol (str "P" i)) 'Pthing) ctx nil]])
               (range n))))

(def ^:private chain-edit
  "A large store's edit: two fresh contexts in a chain, the lower one wired under them,
  and facts stated in the upper fresh one."
  (fn [facts]
    (into [['(genlCx CxW CxUniverse) 'CxUniverse M]
           ['(genlCx CxD CxW) 'CxUniverse M]
           ['(genlCx CxL CxD) 'CxUniverse M]]
          facts)))

(def ^:private base-l
  (into (conj upper ['(genlCx CxL CxUniverse) 'CxUniverse M]) (lower 'CxL 6)))

(deftest an-edge-showing-an-empty-context-agrees
  (is (= [] (disagreements base-l (chain-edit [])))))

(deftest an-edge-showing-plain-facts-agrees
  (testing "the converse of a lower anti-symmetric fact, a functional clash, a declared
            fact, and a membership a lower mint is subsumed by"
    (let [edit (chain-edit [['(aboveR B0 A0) 'CxW M]
                            ['(fnR F1 H1) 'CxW M]
                            ['(declR E0 Dthing) 'CxW M]
                            ['(sub_kind_t D2) 'CxW M]
                            ['(plainR Wx Wy) 'CxW nil]
                            ['(comment Wx "a word") 'CxW nil]])]
      (is (= [] (disagreements base-l edit)))
      (testing "and the edge does merge at the lower context"
        (let [eqs (reads-of base-l edit #(= 'equals (first %)))]
          (is (contains? (get eqs 'CxL) '(equals A0 B0)))
          (is (contains? (get eqs 'CxL) '(equals G1 H1))))))))

(deftest a-parent-stating-a-mark-or-an-edge-agrees
  (testing "a mark over two lower facts that already clash under it"
    (let [base (into base-l [['(aboveS C0 C1) 'CxL M] ['(aboveS C1 C0) 'CxL M]])]
      (is (= [] (disagreements base (chain-edit [['(anti_symmetric aboveS) 'CxW nil]]))))))
  (testing "a `genl` edge bringing a lower predicate under a marked one"
    (let [base (into base-l [['(aboveT C0 C1) 'CxL M] ['(aboveR C1 C0) 'CxL M]])]
      (is (= [] (disagreements base (chain-edit [['(genl aboveT aboveR) 'CxW M]]))))))
  (testing "a declaration over lower facts"
    (let [base (into base-l [['(declS C0 C1) 'CxL M]])]
      (is (= [] (disagreements base (chain-edit [['(arg declS 1 kind_t) 'CxW M]])))))))

(deftest an-except-the-readers-see-agrees
  (let [n (count base-l)]
    (testing "an except in the lower context of a fact the readers already see, whose
              converse the edge shows"
      (is (= [] (disagreements (into base-l [['(aboveR B3 A3) 'CxUniverse M] [:except n 'CxL]])
                               (chain-edit [['(aboveR A3 B3) 'CxW M]])))))
    (testing "an except in the lower context of a lower fact, whose converse the edge shows"
      (is (= [] (disagreements (conj base-l [:except 19 'CxL])
                               (chain-edit [['(aboveR B3 A3) 'CxW M]])))))))

(deftest an-except-no-reader-under-sub-sees-agrees
  (let [base (into base-l [['(genlCx CxFar CxUniverse) 'CxUniverse M]
                           ['(plainR Fx Fy) 'CxFar nil]
                           [:except 6 'CxFar]])]
    (is (= [] (disagreements base (chain-edit [['(aboveR B0 A0) 'CxW M]
                                               ['(fnR F1 H1) 'CxW M]
                                               ['(declR E0 Dthing) 'CxW M]
                                               ['(plainR Wx Wy) 'CxW nil]]))))))

(deftest a-defeat-the-edge-places-agrees
  (testing "two default memberships the edge makes clash under a disjointness"
    (let [base (into base-l [['(dog_t Rex) 'CxL :default]])]
      (is (= [] (disagreements base (chain-edit [['(cat_t Rex) 'CxW :default]])))))))

;; ---- a seeded random world ---------------------------------------------

(defn- gen-world
  "`[base edit]` for `seed`: lower contexts under CxUniverse and two upper ones, each
  holding facts, marks and declarations of every shape, and an edit adding one to three
  edges from a lower context to an upper one or to another lower one, with a fact more."
  [seed]
  (let [rng   (Random. (long seed))
        olds  '[CxL1 CxL2 CxL3]
        news  '[CxN1 CxN2]
        inds  '[I0 I1 I2 I3]
        fact  (fn [ctx]
                (let [a (tu/pick rng inds) b (tu/pick rng inds)]
                  (case (int (.nextInt rng 9))
                    0 [(list 'aboveR a b) ctx M]
                    1 [(list 'fnR a b) ctx M]
                    2 [(list 'declR a b) ctx M]
                    3 [(list 'sub_kind_t a) ctx M]
                    4 [(list 'kind_t a) ctx M]
                    5 [(list (tu/pick rng '[dog_t cat_t]) a) ctx :default]
                    6 [(list 'aboveQ a b) ctx M]
                    7 [(tu/pick rng '[(genl aboveQ aboveR) (anti_symmetric aboveQ) (arg aboveQ 2 kind_t)]) ctx M]
                    8 [(list 'plainR a b) ctx nil])))
        dag   [['(disjoint kind_t cat_t) 'CxUniverse M]
               ['(genlCx CxL1 CxUniverse) 'CxUniverse M]
               [(list 'genlCx 'CxL2 (tu/pick rng '[CxUniverse CxL1])) 'CxUniverse M]
               [(list 'genlCx 'CxL3 (tu/pick rng '[CxUniverse CxL1 CxL2])) 'CxUniverse M]]
        base  (-> upper (into dag) (into (repeatedly (+ 6 (.nextInt rng 8)) #(fact (tu/pick rng olds)))))
        n1    [(list 'genlCx 'CxN1 (tu/pick rng '[CxUniverse CxL1])) 'CxUniverse M]
        n2    [(list 'genlCx 'CxN2 (tu/pick rng '[CxUniverse CxN1])) 'CxUniverse M]
        ;; diamonds: a second parent of CxN2, and lower contexts already under the fresh
        ;; ones, so a placement can sit below a context the edit wires above it
        extra (into (if (zero? (.nextInt rng 2)) [] [['(genlCx CxN2 CxL1) 'CxUniverse M]])
                    (repeatedly (.nextInt rng 3)
                                #(vector (list 'genlCx (tu/pick rng '[CxL2 CxL3]) (tu/pick rng news))
                                         'CxUniverse M)))
        under (into [] (distinct)
                    (repeatedly (inc (.nextInt rng 3))
                                #(vector (list 'genlCx (tu/pick rng '[CxL2 CxL3]) (tu/pick rng (into news '[CxL1])))
                                         'CxUniverse M)))
        ;; the fresh contexts hold their content before the edit wires the lower ones
        ;; under them, so the move, not each fact's arrival, is what meets it
        base  (-> base (conj n1 n2) (into (distinct) extra)
                  (into (repeatedly (+ 1 (.nextInt rng 4)) #(fact (tu/pick rng news)))))
        edit  (-> []
                  (into (remove (fn [[[_ a b] :as e]] (or (= a b) (and (= a 'CxL2) (= b 'CxL3))
                                                          (some #{e} extra))))
                        under)
                  (into (repeatedly (.nextInt rng 2) #(fact (tu/pick rng news)))))]
    [base edit]))

(deftest a-placement-a-wired-context-displaces-agrees
  ;; CxP and CxR each see the fact's context and the declaration's, so each holds the
  ;; mint; the edge puts CxR above CxP, and CxP's placement goes.  CxP files mints of
  ;; its own, so a sweep reading the gain's records would choose that side and miss it
  (let [base (-> upper
                 (into [['(genlCx CxX CxUniverse) 'CxUniverse M]
                        ['(genlCx CxY CxUniverse) 'CxUniverse M]
                        ['(genlCx CxZ CxUniverse) 'CxUniverse M]
                        ['(genlCx CxP CxX) 'CxUniverse M]
                        ['(genlCx CxP CxY) 'CxUniverse M]
                        ['(genlCx CxP CxZ) 'CxUniverse M]
                        ['(genlCx CxR CxX) 'CxUniverse M]
                        ['(genlCx CxR CxY) 'CxUniverse M]
                        ['(genl y_kind thing) 'CxUniverse M]
                        ['(genl z_kind thing) 'CxUniverse M]
                        ['(arg yRel 1 y_kind) 'CxY M]
                        ['(arg zRel 1 z_kind) 'CxZ M]
                        ['(yRel I0 Z) 'CxX M]
                        ['(plainR Q0 Q1) 'CxR nil]])
                 (into (for [i (range 8)] [(list 'zRel (symbol (str "J" i)) 'Z) 'CxX M])))
        edit [['(genlCx CxP CxR) 'CxUniverse M]]]
    (doseq [prune? [true false]]
      (binding [checks/*prune-subsumed-mints?* prune?]
        (is (= [] (disagreements base edit)) (str "pruning " prune?))
        (is (not (contains? (get (reads-of base edit #{'(y_kind I0)}) 'CxP) '(y_kind I0))))))
    (testing "and a sweep that reads no displaced context disagrees"
      (binding [checks/*prune-subsumed-mints?* false]
        (with-redefs-fn {#'special/edge-mint-plan
                         (let [o @#'special/edge-mint-plan]
                           (fn [& a] (some-> (apply o a) (assoc :displaced #{}))))}
          #(is (seq (disagreements base edit))))))))

(deftest the-mint-sweep-walks-up-once-from-each-lower-end
  (let [base (into upper '[[(genlCx CxX CxUniverse) CxUniverse :monotonic]
                           [(genlCx CxY CxUniverse) CxUniverse :monotonic]
                           [(genlCx CxR CxUniverse) CxUniverse :monotonic]
                           [(genlCx CxS CxUniverse) CxUniverse :monotonic]
                           [(sub_kind_t D0) CxX :monotonic]
                           [(sub_kind_t D1) CxY :monotonic]
                           [(declR D0 Dthing) CxR :monotonic]
                           [(declR D1 Dthing) CxS :monotonic]
                           [(plainR Q0 Q1) CxX :monotonic]])
        except [[:except (dec (count base)) 'CxS]]
        edit '[[(genlCx CxR CxX) CxUniverse :monotonic]
               [(genlCx CxS CxX) CxUniverse :monotonic]
               [(genlCx CxR CxX) CxS :monotonic]
               [(genlCx CxR CxY) CxUniverse :monotonic]
               [(genlCx CxS CxY) CxUniverse :monotonic]]
        plan   @#'special/edge-mint-plan
        seen   tax/context-seen
        now    (volatile! nil)
        plans  (atom [])
        walked (atom [])]
    (binding [checks/*prune-subsumed-mints?* true]
      (doseq [[base walks] [[base {}] [(into base except) '{[CxR CxR] 1 [CxS CxS] 1}]]]
        (reset! plans [])
        (reset! walked [])
        (is (= [] (disagreements base edit)))
        (with-redefs-fn {#'special/edge-mint-plan
                         (fn [kb sx & more]
                           (vreset! now (second (:sentence sx)))
                           (try (swap! plans conj (second (:sentence sx)))
                                (apply plan kb sx more)
                                (finally (vreset! now nil))))
                         #'tax/context-seen
                         (fn [t sub] (when @now (swap! walked conj [@now sub])) (seen t sub))}
          #(close! (run-world base edit false)))
        (is (= '{CxR 3 CxS 2} (frequencies @plans)) "an edge stated twice has a plan for each record")
        (is (= 2 (count (dedupe @plans))) "one context's edges at a time, so one walk is held at a time")
        (is (= walks (frequencies @walked)) "no except stored, no walk; else one for each lower end")))))

(deftest seeded-worlds-agree
  ;; 600 seeds agree under either reading but seed 59 under the assertive one, where
  ;; the whole sweep withholds a mint at CxL2 that the split holds, as the fact's own
  ;; arrival after the edges does.  Before the diamonds, seed 134 differed the same
  ;; way: two functional clashes compete through one term and the sweep merges the one
  ;; it meets first, as their arrival in either order does
  (doseq [assertive? [true false]
          seed (range 24)
          :let [[base edit] (gen-world seed)
                d (binding [*assertive?* assertive?] (disagreements base edit))]]
    (is (= [] d) (str "seed " seed (when-not assertive? ", constraint-only")))))

(defn- placements
  "The contexts of `ctxs` storing `s` once `writes` are loaded in order, the last as the
  edit, with the sweeps split or `whole?`."
  [writes whole? s ctxs]
  (let [w (run-world (pop writes) [(peek writes)] whole?)]
    (try
      (into (sorted-set)
            (filter (fn [c] (some #{s} (map v/sentence-of (v/sentexes-in-context (:kb w) c)))))
            ctxs)
      (finally (close! w)))))

(defn- merge-world
  "The writes of a world where the context `hi` and the context `lo` under it both see
  the pair `f0` (in CxL1) and `f1` (in `hi`) under `mark`: `hi` through the edge
  `(genlCx hi CxL1)`, `lo` through `hi` and through CxN2 under `n2-super`."
  [mark f0 f1 hi lo n2-super]
  [['(genlCx CxL1 CxUniverse) 'CxUniverse M]
   [f0 'CxL1 M]
   [(list 'genlCx lo hi) 'CxUniverse M]
   [(list 'genlCx 'CxN2 n2-super) 'CxUniverse M]
   [(list 'genlCx lo 'CxN2) 'CxUniverse M]
   [f1 hi M]
   [mark 'CxUniverse nil]
   [(list 'genlCx hi 'CxL1) 'CxUniverse M]])

(defn- rotations [ws] (for [i (range (count ws))] (into (subvec ws i) (subvec ws 0 i))))

(def ^:private merge-pairs
  [['(anti_symmetric aboveR) '(aboveR I2 I0) '(aboveR I0 I2)]
   ['(functional fnR) '(fnR A1 I0) '(fnR A1 I2)]])

(deftest a-merge-lands-at-the-most-general-reader-in-every-order
  ;; The edge `(genlCx hi CxL1)` gives the two readers different gains, so they are two
  ;; groups, and `lo` sees the merge `hi` holds.  The second spelling of the pair is
  ;; there because an unordered iteration of `#{CxH4 CxK4}` visits the lower context first
  (doseq [[mark f0 f1] merge-pairs
          [hi lo]      '[[CxL2 CxL3] [CxH4 CxK4]]
          :let [ws  (merge-world mark f0 f1 hi lo 'CxUniverse)
                got (for [w      (rotations ws)
                          whole? [false true]]
                      (placements w whole? '(equals I0 I2) [hi lo 'CxL1 'CxN2]))]]
    (is (= (repeat (* 2 (count ws)) #{hi}) got) (str (first mark) " " hi))))

(defn- believed-below-except
  "Whether `lo` believes `(equals I0 I2)` once `writes` are loaded in order, the last as
  the edit, and an `except` of the merge `hi` stores is asserted in `hi`; nil when `hi`
  stores none."
  [writes whole? hi lo]
  (let [w  (run-world (pop writes) [(peek writes)] whole?)
        kb (:kb w)]
    (try
      (when-let [h (v/handle-of kb '(equals I0 I2) hi)]
        (binding [checks/*whole-move-sweeps?* whole?]
          (v/assert kb (list 'except (list 'sentexHandle h)) hi {:strength M}))
        (boolean (seq (v/ask kb '(equals I0 I2) lo))))
      (finally (close! w)))))

(deftest a-merge-below-a-more-general-one-is-retired-in-every-order
  ;; CxN2 sits under CxL1, so `lo` sees both facts and the mark through CxN2 before `hi`
  ;; sees CxL1, and stores the merge first in the orders that write `(genlCx hi CxL1)`
  ;; late.  `hi`'s merge then covers it, and an `except` of `hi`'s merge hides the pair
  ;; at `lo` in every order.  In the second world `lo` holds its own merge as a sibling
  ;; of `hi` until the edge `(genlCx lo hi)` puts it under `hi`
  (doseq [[mark f0 f1] merge-pairs
          :let [sibling [['(genlCx CxA CxUniverse) 'CxUniverse M]
                         ['(genlCx CxB CxUniverse) 'CxUniverse M]
                         [f0 'CxA M]
                         [f1 'CxB M]
                         [mark 'CxUniverse nil]
                         ['(genlCx CxQ CxA) 'CxUniverse M]
                         ['(genlCx CxQ CxB) 'CxUniverse M]
                         ['(genlCx CxL3 CxA) 'CxUniverse M]
                         ['(genlCx CxL3 CxB) 'CxUniverse M]
                         ['(genlCx CxL3 CxQ) 'CxUniverse M]]]
          [ws hi lo] [[(merge-world mark f0 f1 'CxL2 'CxL3 'CxL1) 'CxL2 'CxL3]
                      [sibling 'CxQ 'CxL3]]
          :let [got (for [w      (rotations ws)
                          whole? [false true]]
                      [(placements w whole? '(equals I0 I2) [hi lo]) (believed-below-except w whole? hi lo)])]]
    (is (= (repeat (* 2 (count ws)) [#{hi} false]) got) (str (first mark) " " hi))))

(defn- stored-in
  "The contexts of `ctxs` storing `s` in `kb`."
  [kb s ctxs]
  (into (sorted-set) (filter (fn [c] (some #{s} (map v/sentence-of (v/sentexes-in-context kb c))))) ctxs))

(deftest a-merge-whose-cover-an-except-hides-is-derived-again-in-every-order
  ;; CxL3 sees the pair through CxL2 and through CxN2 under CxL1.  An `except` of the
  ;; edge `(genlCx CxL2 CxL1)` stated in CxL2 hides CxL2's merge from CxL3, since the
  ;; merge rests on that edge, so the merge covers nothing at CxL3 and CxL3 derives its own
  (doseq [[mark f0 f1] merge-pairs
          :let [ws  (merge-world mark f0 f1 'CxL2 'CxL3 'CxL1)
                got (for [w      (rotations ws)
                          whole? [false true]]
                      (let [{:keys [kb] :as world} (run-world (pop w) [(peek w)] whole?)]
                        (try
                          (binding [checks/*whole-move-sweeps?* whole?]
                            (v/assert kb (list 'except (v/sentex-handle (v/handle-of kb '(genlCx CxL2 CxL1) 'CxUniverse)))
                                      'CxL2 {:strength M}))
                          [(stored-in kb '(equals I0 I2) '[CxL2 CxL3]) (boolean (seq (v/ask kb '(equals I0 I2) 'CxL3)))]
                          (finally (close! world)))))]]
    (is (= (repeat (* 2 (count ws)) ['#{CxL2 CxL3} true]) got) (str (first mark)))))

(deftest a-merge-a-class-above-covers-is-retired-in-every-order
  ;; CxL2 merges I0 and I1, and CxL1 holds I1 and I2 in one class by a merge or by a
  ;; stated equality, so CxL3 sees I0 and I2 in one class: it derives no merge of the pair
  ;; when the class arrives first, and its merge is retired when the class arrives last
  (doseq [[label i12] [[:merged '[[(aboveR I2 I1) CxL1 :monotonic] [(aboveR I1 I2) CxL1 :monotonic]]]
                       [:stated '[[(equals I1 I2) CxL1 :monotonic]]]]
          :let [ws  (into '[[(genlCx CxL1 CxUniverse) CxUniverse :monotonic]
                            [(genlCx CxL2 CxL1) CxUniverse :monotonic]
                            [(genlCx CxL3 CxL2) CxUniverse :monotonic]
                            [(anti_symmetric aboveR) CxUniverse nil]
                            [(aboveR I1 I0) CxL1 :monotonic]
                            [(aboveR I0 I1) CxL2 :monotonic]
                            [(aboveR I2 I0) CxL1 :monotonic]
                            [(aboveR I0 I2) CxL3 :monotonic]]
                          i12)
                got (for [w      (rotations ws)
                          whole? [false true]]
                      (placements w whole? '(equals I0 I2) '[CxL1 CxL2 CxL3]))]]
    (is (= (repeat (* 2 (count ws)) #{}) got) (str label))))

(deftest a-recover-retires-a-stored-merge-a-more-general-one-covers
  ;; with `special/covered-merges` answering nil, the orders that write
  ;; `(genlCx CxL2 CxL1)` late store CxL3's merge beside CxL2's.  `recover` retires
  ;; CxL3's, and an `except` of CxL2's merge then hides the pair at CxL3
  (doseq [[mark f0 f1] merge-pairs
          :let [ws  (merge-world mark f0 f1 'CxL2 'CxL3 'CxL1)
                got (for [w (rotations ws)]
                      (let [{:keys [kb] :as world} (with-redefs [special/covered-merges (constantly nil)]
                                                     (run-world (pop w) [(peek w)] false))]
                        (try
                          (let [written (stored-in kb '(equals I0 I2) '[CxL2 CxL3])]
                            (v/recover kb)
                            (let [recovered (stored-in kb '(equals I0 I2) '[CxL2 CxL3])]
                              (v/assert kb (list 'except (v/sentex-handle (v/handle-of kb '(equals I0 I2) 'CxL2)))
                                        'CxL2 {:strength M})
                              [written recovered (boolean (seq (v/ask kb '(equals I0 I2) 'CxL3)))]))
                          (finally (close! world)))))]]
    (is (some #(= '#{CxL2 CxL3} (first %)) got) (str (first mark) ": an order stores both merges"))
    (is (= (repeat (count ws) ['#{CxL2} false]) (map rest got)) (str (first mark)))))

(deftest a-seeded-world-edited-or-asserted-singly-in-another-order-believes-alike
  ;; `seeded-worlds-agree` loads each world in its generated order, the edit as one
  ;; `v/edit!`; this asserts every write of the world singly in a shuffled order.  Seed 7
  ;; stores a merge at CxL3 that a merge at CxL2 covers in the shuffled order
  (doseq [seed [7]
          :let [[base edit] (gen-world seed)
                ctxs (map symbol (world-contexts base edit))
                l    (java.util.ArrayList. ^java.util.Collection (into base edit))
                _    (java.util.Collections/shuffle l (Random. (+ 1000 seed)))
                ws   (vec l)
                a    (run-world base edit false)
                b    (run-world ws [] false)]]
    (try
      (let [ra (reading (:kb a) ctxs)
            rb (reading (:kb b) ctxs)]
        (is (= [] (vec (for [c ctxs
                             :let [x (get-in ra [c :in]) y (get-in rb [c :in])]
                             :when (not= x y)]
                         [c (set/difference x y) (set/difference y x)])))
            (str "seed " seed)))
      (finally (close! a) (close! b)))
    (is (= [] (disagreements (pop ws) [(peek ws)])) (str "seed " seed ": split and whole"))))

(deftest an-edge-giving-a-membership-convicts-alike
  ;; constraint-only: the edge shows the lower context a membership that convicts a
  ;; declared fact stated there, through the disjointness of the declared type
  (let [base (into upper [['(genl cat_t thing) 'CxUniverse M]
                          ['(disjoint kind_t cat_t) 'CxUniverse M]
                          ['(genlCx CxL CxUniverse) 'CxUniverse M]
                          ['(genlCx CxW CxUniverse) 'CxUniverse M]
                          ['(cat_t I0) 'CxW M]
                          ['(declR I0 Y) 'CxL M]
                          ['(declR I1 Y) 'CxL M]])
        edit [['(genlCx CxL CxW) 'CxUniverse M]]
        in   (fn [] (let [w (run-world base edit false)]
                      (try (:in (get (reading (:kb w) ['CxL]) 'CxL)) (finally (close! w)))))]
    (binding [*assertive?* false]
      (is (= [] (disagreements base edit)))
      (testing "the edge holds the convicted fact out and leaves the other in"
        (let [in (in)]
          (is (not (contains? in '(declR I0 Y))))
          (is (contains? in '(declR I1 Y)))))
      (testing "and a sweep that reads no hold the gain moves disagrees"
        (with-redefs-fn {#'checks/gained-ends-candidates
                         (fn [& _] (when-not checks/*whole-move-sweeps?* []))}
          #(is (seq (disagreements base edit))))))))

(deftest a-batch-shares-only-the-same-masked-walk
  (let [{:keys [kb] :as world} (run-world [] [] false)
        fwd  '{CxReader #{CxLeft CxRight CxOther}}
        rel  {:fwd fwd :gen 1}
        l    '[CxReader CxLeft]
        r    '[CxReader CxRight]
        off  #{l r}
        b    (tax/move-batch kb off :test)
        ok?  (:usable? b)
        read-gains (fn [g e mask pred]
                     (#'tax/move-gains {:genlCx g} #{'CxReader} #{} e mask pred))
        probe (fn [g e batch pred]
                (let [n (atom 0)
                      reach graph/reach-all
                      want (read-gains g e (:edges batch) pred)]
                  (with-redefs [graph/reach-all (fn [starts adj]
                                                  (when (= starts '[CxReader]) (swap! n inc))
                                                  (reach starts adj))]
                    (is (= want (read-gains g e batch pred))))
                  @n))]
    (try
      (binding [tax/*move-ancestors* nil]
        (testing "two moves under one mask reuse the second walk only"
          (is (= 2 (probe rel l b ok?)))
          (is (= 1 (probe rel r b ok?))))
        (testing "a different predicate, an extra excluded edge, and a separate batch walk locally"
          (is (= 2 (probe rel r b (fn [_ p] (not= p 'CxOther)))))
          (is (= 2 (probe rel '[CxReader CxOther] b ok?)))
          (let [other (tax/move-batch kb off :test)]
            (is (= 2 (probe rel r other (:usable? other))))))
        (testing "each snapshot key expires the walk independently"
          (is (= 1 (probe rel l b ok?)))
          (observe/note-change (:clock kb))
          (is (= 2 (probe rel l b ok?)))
          (is (= 1 (probe rel l b ok?)))
          (is (= 2 (probe (assoc rel :gen 2) r b ok?)))
          (is (= 2 (probe rel l b ok?)))
          (is (= 2 (probe (assoc rel :fwd (assoc fwd 'CxOther #{'CxAbove})) l b ok?))))
        (testing "an oversized walk is not retained"
          (with-redefs-fn {#'tax/move-ancestor-limit 1}
            #(is (= [2 2] (mapv (fn [e] (probe rel e b ok?)) [l r]))))))
      (finally (close! world)))))

(deftest a-denial-between-two-forces-changes-the-second-gain
  (let [{:keys [kb] :as world} (run-world [] '[[(genlCx CxReader CxLeft) CxUniverse]
                                               [(genlCx CxReader CxRight) CxUniverse]
                                               [(genlCx CxReader CxOther) CxUniverse]] false)]
    (try
      (let [edges  '#{[CxReader CxLeft] [CxReader CxRight]}
            frozen (observe/new-clock)
            batch  (assoc (tax/move-batch kb edges :test) :clock frozen)
            tick   (observe/change-clock frozen)
            move   (fn [parent mask] (#'special/context-move* kb #{} 'CxReader parent mask nil))
            left   (move 'CxLeft batch)
            right  (move 'CxRight batch)
            local  (move 'CxRight edges)
            before @(:gains left)]
        (is (= '#{CxLeft CxRight} (:gain (first before))))
        (let [h (v/assert kb '(not (genlCx CxReader CxOther)) 'CxElsewhere)]
          (is (= tick (observe/change-clock frozen)) "the denial is visible before the clock ticks")
          (is (not ((:usable? batch) 'CxReader 'CxOther)))
          (is (= '#{CxLeft CxRight CxOther} (:gain (first @(:gains right)))))
          (is (= @(:gains local) @(:gains right)))
          (is (= @(:displaced local) @(:displaced right)))
          (v/retract! kb h)
          (is (= before @(:gains (move 'CxLeft batch))))))
      (finally (close! world)))))

(def ^:private detour
  '[[(genlCx CxReader CxLeft) CxUniverse]
    [(genlCx CxReader CxOther) CxUniverse]
    [(genlCx CxReader CxRight) CxUniverse]
    [(genlCx CxOther CxLeft) CxUniverse]])

(defn- detour-moves
  "The moves of CxReader -> CxLeft and -> CxRight as one batch with a stopped clock, and
  the first again with its opposition read at every edge."
  [kb]
  (let [edges '#{[CxReader CxLeft] [CxReader CxRight]}
        batch (assoc (tax/move-batch kb edges :test) :clock (observe/new-clock))
        move  (fn [parent off] (#'special/context-move* kb #{} 'CxReader parent off nil))]
    {:batch batch :move move :left (move 'CxLeft batch) :right (move 'CxRight batch)
     :by-edge #(move 'CxLeft edges)}))

(defn- held-by
  "Every object reachable from `root` through collections, delays and the locals that
  functions close over."
  [root]
  (let [seen   (java.util.IdentityHashMap.)
        fields (fn [o] (for [^java.lang.reflect.Field f (.getDeclaredFields (class o))
                             :when (not (java.lang.reflect.Modifier/isStatic (.getModifiers f)))]
                         (do (.setAccessible f true) (.get f o))))]
    (loop [todo [root]]
      (if (empty? todo)
        (vec (.keySet seen))
        (let [o (peek todo)]
          (if (.containsKey seen o)
            (recur (pop todo))
            (do (.put seen o true)
                (recur (into (pop todo)
                             (cond (coll? o)                           (seq o)
                                   (or (delay? o) (fn? o))             (fields o)
                                   (instance? clojure.lang.Volatile o) [@o]
                                   :else                               nil))))))))))

(deftest a-reverse-walk-nobody-ran-does-not-keep-its-batch
  (let [{:keys [kb] :as world} (run-world [] detour false)]
    (try
      (let [{:keys [batch left right]} (detour-moves kb)
            holds? (fn [m x] (boolean (some #(identical? x %) (held-by m))))]
        (is (holds? left (:exits batch)) "a move whose gains nobody read holds its batch")
        (doseq [m [left right]]
          @(:gains m)
          @(:displaced m)
          (is (not (realized? (:gained-below m))) "as when a sweep skips it and the drain keeps the move")
          (doseq [k [:cache :exits :mask]]
            (is (not (holds? m (k batch))) (str k)))))
      (finally (close! world)))))

(deftest a-batch-looks-its-edges-up-by-hash
  (let [{:keys [kb] :as world} (run-world [] detour false)
        compared (atom 0)
        ordered  (into (sorted-set-by (fn [a b] (swap! compared inc) (compare a b)))
                       '#{[CxReader CxLeft] [CxReader CxRight]})]
    (try
      (let [move  #(#'special/context-move* kb #{} 'CxReader 'CxLeft (tax/move-batch kb % :test) nil)
            plain @(:gains (move (into #{} ordered)))
            m     (move ordered)]
        (reset! compared 0)
        (is (= plain @(:gains m)))
        (is (seq plain))
        (is (zero? @compared) "the drain's edges come sorted by name, and a walk asks for each edge it meets"))
      (finally (close! world)))))

(deftest a-walk-with-no-edge-opposed-looks-up-no-edge
  (let [{:keys [kb] :as world} (run-world [] detour false)
        lookups (atom 0)
        lookup  reads/stored-opposed?
        answers (fn [m] [(:raw m) (:moved m) @(:gains m) @(:displaced m) @(:gained-below m)])
        counted (fn [f] (reset! lookups 0)
                  (with-redefs [reads/stored-opposed? (fn [i b] (swap! lookups inc) (lookup i b))]
                    [(f) @lookups]))]
    (try
      (let [{:keys [by-edge]} (detour-moves kb)
            [per-edge n] (counted #(answers (by-edge)))]
        (is (pos? n) "the reference looks each edge up")
        (testing "from a fresh batch, whose first build walks alone and second labels the exits"
          (let [[[batch got] n] (counted #(let [{:keys [batch left right]} (detour-moves kb)]
                                            (answers right)
                                            [batch (answers left)]))]
            (is (= [per-edge 0] [got n]))
            (is (some map? (vals (first @(peek @(:exits batch))))) "the second build labeled them"))))
      (testing "with an unrelated edge opposed each edge is looked up again"
        (let [h (v/assert kb '(not (genlCx CxReader CxRight)) 'CxElsewhere)
              {:keys [batch move by-edge]} (detour-moves kb)
              [got n] (counted #(answers (move 'CxLeft batch)))]
          (is (pos? n))
          (is (= (answers (by-edge)) got))
          (testing "and a denial of the edge walked blocks it, until retracted"
            (let [d (v/assert kb '(not (genlCx CxReader CxOther)) 'CxElsewhere)
                  with-d (answers (move 'CxLeft batch))]
              (is (= (answers (by-edge)) with-d))
              (is (not= got with-d))
              (v/retract! kb d)
              (is (= got (answers (move 'CxLeft batch))))))
          (v/retract! kb h)))
      (finally (close! world)))))

(deftest a-denial-between-the-forces-of-one-move-reaches-its-later-walk
  (let [{:keys [kb] :as world} (run-world [] detour false)]
    (try
      (testing "the reverse walk of a move whose gains were read before the denial"
        (let [{:keys [left by-edge]} (detour-moves kb)]
          @(:gains left)
          (is (= #{} @(:gained-below (by-edge))) "the detour through CxOther keeps the reader")
          (let [h (v/assert kb '(not (genlCx CxReader CxOther)) 'CxElsewhere)]
            (is (contains? @(:gained-below left) 'CxReader))
            (is (= @(:gained-below (by-edge)) @(:gained-below left)))
            (v/retract! kb h))))
      (testing "a sibling built with the first move and forced after the denial"
        (let [{:keys [left right move]} (detour-moves kb)
              fresh #(move 'CxRight '#{[CxReader CxLeft] [CxReader CxRight]})
              before @(:gains (fresh))]
          @(:gains left)
          (let [h (v/assert kb '(not (genlCx CxReader CxOther)) 'CxElsewhere)]
            (is (not= before @(:gains right)))
            (is (= @(:gains (fresh)) @(:gains right)))
            (v/retract! kb h))))
      (finally (close! world)))))

(deftest a-move-with-another-route-reads-no-reader-below-its-parent
  (let [{:keys [kb] :as world} (run-world [] detour false)
        starts (atom [])
        reach  graph/reach-all
        forced (fn [m] (reset! starts [])
                 (with-redefs [graph/reach-all (fn [s adj] (swap! starts conj (set s)) (reach s adj))]
                   [@(:gained-below m) (boolean (some #{'#{CxLeft} '#{CxRight}} @starts))]))
        write! (fn [f] (let [{:keys [left by-edge]} (detour-moves kb)
                             undo (f)
                             got  (forced left)]
                         (is (= @(:gained-below (by-edge)) (first got)))
                         (undo)
                         got))]
    (try
      (let [{:keys [left right]} (detour-moves kb)]
        (is (= [#{} false] (forced left)) "CxReader reaches CxLeft through CxOther")
        (is (= [true true] (update (forced right) 0 contains? 'CxReader)) "CxRight has one route"))
      (testing "the other route leaves after the move is built"
        (is (= [true true]
               (update (write! #(do (v/retract! kb (v/handle-of kb '(genlCx CxOther CxLeft) 'CxUniverse))
                                    (fn [] (v/assert kb '(genlCx CxOther CxLeft) 'CxUniverse))))
                       0 contains? 'CxReader))))
      (testing "or is denied after it"
        (is (= [true true]
               (update (write! #(let [d (v/assert kb '(not (genlCx CxOther CxLeft)) 'CxElsewhere)]
                                  (fn [] (v/retract! kb d))))
                       0 contains? 'CxReader))))
      (finally (close! world)))))

(deftest the-short-answer-is-the-walks-over-any-graph
  (let [{:keys [kb] :as world} (run-world [] [] false)
        below  (fn [edges moved]
                 (let [t (tax/create-taxonomy)]
                   (doseq [[h [a b]] (map-indexed vector edges)] (tax/add-genlCx t a b (inc h)))
                   (let [batch (tax/move-batch kb moved :test)]
                     (vec (for [[a b] moved
                                :let [m (tax/context-move t a b #{} (:usable? batch) batch)]]
                            [@(:gained-below m)
                             @(:gained-below (tax/context-move t a b #{} (:usable? batch) moved))
                             (contains? (:raw m) b)])))))
        rnd    (Random. 5008)
        nodes  '[CxA CxB CxC CxD CxE CxUniverse]
        pick   #(nodes (.nextInt rnd (count nodes)))
        edge   #(first (remove (partial apply =) (repeatedly (fn [] [(pick) (pick)]))))]
    (try
      (let [[[got want raw?]] (below '[[CxUniverse CxP] [CxR CxP]] '#{[CxR CxP]})]
        (is (= want got) "a replayed store can hold an edge out of CxUniverse, which assertion refuses")
        (is (contains? want 'CxR) "the walk down follows no implicit edge")
        (is (not raw?) "though the walk up does"))
      (let [rows (vec (for [_ (range 400)
                            :let [edges (set (repeatedly (+ 2 (.nextInt rnd 9)) edge))
                                  moved (into #{(edge)} (take 2) (tu/shuffled rnd (vec edges)))]
                            [got want :as row] (below edges moved)]
                        (do (is (= want got) (pr-str edges moved))
                            row)))]
        (is (< 100 (count (remove peek rows))) "moves with another route")
        (is (< 100 (count (filter (comp seq second) rows))) "moves that give a reader something"))
      (finally (close! world)))))

(deftest the-short-answer-reads-the-readers-when-the-walk-would
  (let [{:keys [kb] :as world} (run-world [] detour false)]
    (try
      (let [{:keys [left]} (detour-moves kb)]
        (is (= #{} @(:gained-below left)))
        (v/assert kb '(genlCx CxLow CxReader) 'CxUniverse)
        (is (= '#{CxReader} @(:under left))))
      (finally (close! world)))))

(defn- displaced-by-pairs
  "`move-gains`' `:displaced` without the edges of `mask`, comparing every pair of the
  contexts a reader meets."
  [fwd under mask]
  (let [walk    (fn [skip r]
                  (graph/reach-all [r] (fn [n] (remove #(contains? skip [n %])
                                                       (#'tax/with-root-parents n (get fwd n #{}))))))
        after   (memoize (partial walk #{}))
        without (memoize (partial walk mask))
        gain    (fn [r] (into #{} (remove (without r)) (after r)))
        gainers (into #{} (filter (comp seq gain)) under)]
    (into #{}
          (filter (fn [p]
                    (let [k (into #{} (for [c (after p)
                                            :when (and (not= c p) (or ((gain p) c) (gainers c)))
                                            x (after c)
                                            :when ((without p) x)]
                                        x))]
                      (and (seq k)
                           (not-any? #(and (not= % p) (every? (without %) k)) k)))))
          under)))

(deftest the-displaced-readers-match-a-comparison-of-every-pair
  (let [rnd   (java.util.Random. 403)
        nodes '[CxA CxB CxC CxD CxE CxF CxUniverse]
        sizes (for [_ (range 600)
                    :let [fwd   (reduce (fn [m _] (let [a (nodes (.nextInt rnd 6)) b (nodes (.nextInt rnd 7))]
                                                    (cond-> m (not= a b) (update a (fnil conj #{}) b))))
                                        {} (range (+ 4 (.nextInt rnd 8))))
                          sub   (first (keys fwd))
                          edge  [sub (first (fwd sub))]
                          under (into #{} (filter #(contains? (graph/reach-all [%] (fn [n] (get fwd n #{}))) sub)) nodes)
                          want  (displaced-by-pairs fwd under #{edge})]]
                (do (is (= want (:displaced (#'tax/move-gains {:genlCx {:fwd fwd}} under #{} edge #{} (constantly true))))
                        (pr-str fwd edge))
                    [(count want) (- (count under) (count want))]))]
    (is (< 50 (count (filter (comp pos? first) sizes))) "graphs with a displaced reader")
    (is (< 50 (count (filter (comp pos? second) sizes))) "graphs with one that keeps its place")))

(defn- displaced-in-turn
  "`:displaced` for each `[fwd edge mask]` of `moves`, asked in one settle's table, beside
  what `displaced-by-pairs` finds, and the table at the end."
  [moves]
  (binding [tax/*move-ancestors* (volatile! nil)]
    (let [rows (vec (for [[fwd [sub :as edge] mask] moves
                          :let [sees  (fn [r] (graph/reach-all [r] #(#'tax/with-root-parents % (get fwd % #{}))))
                                under (into #{} (filter #(contains? (sees %) sub)) (keys fwd))]]
                      [(displaced-by-pairs fwd under (conj mask edge))
                       (:displaced (#'tax/move-gains {:genlCx {:fwd fwd}} under #{} edge mask (constantly true)))]))]
      {:want (mapv first rows) :got (mapv second rows) :held @tax/*move-ancestors*})))

(deftest a-readers-merged-ancestors-serve-every-edge-of-one-graph
  (testing "two contexts that see each other: the reader stays in what the other's walk reaches"
    (let [ring '{CxP #{CxQ} CxQ #{CxP}}
          both '#{[CxP CxQ] [CxQ CxP]}]
      (is (= {:want '[#{CxP CxQ} #{CxP CxQ}] :got '[#{CxP CxQ} #{CxP CxQ}]}
             (dissoc (displaced-in-turn [[ring '[CxP CxQ] both] [ring '[CxQ CxP] both]]) :held)))))
  (testing "a cycle whose readers both gain through a third context"
    (let [fwd '{CxP #{CxQ} CxQ #{CxP CxX}}
          {:keys [want got]} (displaced-in-turn (for [e '[[CxQ CxX] [CxP CxQ] [CxQ CxP]], m '[#{} #{[CxQ CxP]} #{[CxP CxQ]}]] [fwd e m]))]
      (is (= want got))))
  (testing "equal gaining readers and an equal gain under two masks"
    (let [fwd '{CxP #{CxQ CxR} CxQ #{CxX CxR}}]
      (is (= '[#{} #{CxP}]
             (:got (displaced-in-turn [[fwd '[CxQ CxX] #{}] [fwd '[CxQ CxR] '#{[CxQ CxX]}]]))))))
  (testing "a graph that lost an edge starts again"
    (let [wide '{CxP #{CxQ CxY} CxQ #{CxX CxY}}
          less '{CxP #{CxQ CxY} CxQ #{CxX}}
          {:keys [want got]} (displaced-in-turn [[wide '[CxQ CxX] #{}] [less '[CxQ CxX] #{}] [wide '[CxQ CxX] #{}]])]
      (is (= want got))
      (is (not (contains? (second got) 'CxP))))))

(deftest merged-ancestors-match-every-pair-over-any-graph
  (let [rnd   (Random. 642)
        nodes '[CxA CxB CxC CxD CxE CxF]
        graph (fn [] (reduce (fn [m _] (let [a (nodes (.nextInt rnd 6)) b (nodes (.nextInt rnd 6))]
                                         (cond-> m (not= a b) (update a (fnil conj #{}) b))))
                             {} (range (+ 5 (.nextInt rnd 9)))))
        moves (fn [fwd]
                (let [edges (tu/shuffled rnd (vec (for [[a bs] fwd, b bs] [a b])))]
                  (for [e edges] [fwd e (into #{} (take (.nextInt rnd 3)) (tu/shuffled rnd edges))])))
        rows  (vec (for [_ (range 300)
                         :let [fwd (graph)
                               [a bs] (first fwd)
                               less (update fwd a disj (first bs))
                               {:keys [want got held]} (displaced-in-turn (concat (moves fwd) (moves less) (moves fwd)))]]
                     (do (is (= want got) (pr-str fwd))
                         [(count (filter seq want)) (count (:unions (nth held 3 nil)))])))]
    (is (< 200 (count (filter (comp pos? first) rows))) "graphs with a displaced reader")
    (is (< 200 (count (filter (comp pos? second) rows))) "graphs that kept a merged set")))

(defn- star
  "`n` contexts under CxS, which gains CxX: the forward map, and the readers that gain."
  [n]
  (let [leaves (map #(symbol (str "CxLeaf" %)) (range n))]
    [(into '{CxS #{CxX}} (map (fn [l] [l '#{CxS}])) leaves) (into '#{CxS} leaves)]))

(deftest merged-ancestors-past-the-limit-are-not-kept
  (let [[fwd under] (star 40)
        ask   (fn [limit]
                (with-redefs-fn {#'tax/held-gain-limit limit}
                  #(let [{:keys [got held]} (displaced-in-turn [[fwd '[CxS CxX] #{}] [fwd '[CxS CxX] #{}]])
                         unions (:unions (nth held 3 nil))]
                     {:got got
                      :terms (reduce + (for [[gainers by-reader] unions]
                                         (reduce + (count gainers) (map count (vals by-reader)))))
                      :readers (reduce + (map count (vals unions)))})))
        full  (ask 1048576)]
    (is (= (count under) (:readers full)))
    (doseq [limit [1 20 41 60 100]
            :let [small (ask limit)]]
      (is (= (:got full) (:got small)) (str limit))
      (is (>= (long limit) (+ (long (:terms small)) (long (:readers small))))
          (str "gaining readers, their keys and merged sets held under " limit)))
    (is (zero? (long (:readers (ask 41)))) "41 gaining readers fill the limit, so not even an empty set is kept")
    (is (pos? (long (:readers (ask 100)))) "a limit with room for some keeps those")))

(deftest a-kept-merged-set-is-read-without-a-walk
  (let [[fwd under] (star 3)
        again (into #{} (reverse (sort under)))
        walk  (fn [r] (graph/reach-all [r] #(#'tax/with-root-parents % (get fwd % #{}))))
        ask   (fn [after gainers p] (#'tax/candidate-union fwd after gainers p))]
    (binding [tax/*move-ancestors* (volatile! nil)]
      (#'tax/move-ancestors fwd 'CxS)
      (doseq [p '[CxS CxLeaf0]
              :let [want (ask walk under p)]]
        (is (= want (ask (fn [r] (throw (ex-info "walked again" {:reader r}))) again p)) (str p)))
      (is (= #{} (ask walk under 'CxS)) "an empty set is kept as one"))))

(deftest contexts-in-a-cycle-share-one-walk-without-the-edge
  (let [ring   (mapv #(symbol (str "CxN" %)) (range 8))
        fwd    (into '{CxP #{CxS CxN0} CxS #{CxN0}} (map (fn [a b] [a #{b}]) ring (rest (cycle ring))))
        reach  graph/reach-all
        asked? (atom false)
        walked (atom #{})]
    (with-redefs [graph/reach-all (fn [starts adj]
                                    (reset! asked? false)
                                    (let [seen (reach starts adj)]
                                      (when @asked? (swap! walked into starts))
                                      seen))]
      (is (= #{} (:displaced (#'tax/move-gains {:genlCx {:fwd fwd}} '#{CxP} #{} '[CxP CxS] #{}
                                               (fn [_ _] (reset! asked? true)))))))
    (is (= 1 (count (filter @walked ring))) "every context of the cycle sees the others, so the first one held answers for all")))

(deftest a-batch-kept-local-by-a-denial-is-logged-once
  (let [{:keys [kb] :as world} (run-world [] '[[(genlCx CxReader CxLeft) CxUniverse]
                                               [(genlCx CxReader CxRight) CxUniverse]
                                               [(genlCx CxReader CxOther) CxUniverse]] false)
        edges  '#{[CxReader CxLeft] [CxReader CxRight]}
        lines  (fn []
                 (let [seen  (atom [])
                       batch (tax/move-batch kb edges :drain)]
                   (binding [trove/*log-fn* (fn [_ns _coords _level id payload]
                                              (when (= id ::tax/batch-walks-local)
                                                (swap! seen conj (:data (force payload)))))]
                     (doseq [parent '[CxLeft CxRight]]
                       @(:gains (#'special/context-move* kb #{} 'CxReader parent batch nil))))
                   @seen))]
    (try
      (is (= [] (lines)) "a batch that shares its walks logs nothing")
      (v/assert kb '(not (genlCx CxReader CxOther)) 'CxElsewhere)
      (is (= [{:caller :drain :edges 2}] (lines)) "two moves, one line, no edge named")
      (finally (close! world)))))

(deftest the-gain-guard-is-needed
  ;; with the guard broken, a mark stated where the edge brings the reader is read as a
  ;; plain fact, and the pair it convicts among the facts the reader already saw goes
  ;; unmerged.  The mark is stated before the edge, so its own arrival merged nothing.
  (let [base (into base-l [['(genlCx CxW CxUniverse) 'CxUniverse M]
                           ['(anti_symmetric aboveS) 'CxW nil]
                           ['(aboveS C0 C1) 'CxL M] ['(aboveS C1 C0) 'CxL M]])
        edit [['(genlCx CxL CxW) 'CxUniverse M]]]
    (is (= [] (disagreements base edit)))
    (is (contains? (get (reads-of base edit #(= 'equals (first %))) 'CxL) '(equals C0 C1)))
    (with-redefs-fn {#'special/plain-gain? (fn [_ _ _] true)}
      #(is (seq (disagreements base edit))))))

(defn- whole-store-blocks
  "Ask every context edge as newly believed, as on a cold restart."
  [kb]
  (let [asked (volatile! #{})
        answer (special/subsumed-mint-blocks kb (delay (throw (ex-info "forced moved" {})))
                                             #{} asked (constantly true) false 100)]
    (is (seq @asked))
    answer))

(deftest a-whole-store-with-no-surplus-still-withdraws
  (doseq [asserted? [false true]]
    (let [base  (into upper [['(genlCx CxX CxUniverse) 'CxUniverse M]
                             ['(declR X Y) 'CxX M]])
          edit  (cond-> [['(sub_kind_t X) 'CxX M]]
                  asserted? (conj ['(kind_t X) 'CxX M]))
          world (binding [checks/*prune-subsumed-mints?* false] (run-world base edit false))]
      (try
        (binding [argument/*assertive-arg-types?* true
                  checks/*prune-subsumed-mints?* true]
          (let [calls (atom 0)
                plan  @#'special/edge-mint-plan
                ans   (with-redefs-fn {#'special/edge-mint-plan
                                       (fn [& args] (swap! calls inc) (apply plan args))}
                        #(whole-store-blocks (:kb world)))]
            (is (zero? @calls))
            (is (nil? (:surplus ans)))
            (is (= (if asserted? 0 1) (count (:withdrawn ans)) (count (:blocked ans))))))
        (finally (close! world))))))

(defn- check-surplus-hints [kb jid]
  (let [j       (jtms/justification (reasoning/tms kb) jid)
        handles (vec (distinct (cons (:consequence j) (take 2 (:antecedents j)))))
        hints   (atom [])
        missing Integer/MAX_VALUE
        ids     (lazy-cat [missing jid] (throw (ex-info "read past first chunk" {})))]
    (with-redefs-fn {#'special/mint-hint-chunk 2
                     #'cap/prefetcher (fn [_] (fn [hs] (swap! hints conj (vec hs))))}
      (fn []
        (is (true? (#'special/some-surplus? kb ids)))
        (is (= [handles] @hints) "no second chunk, even with a missing support")
        (reset! hints [])
        (is (true? (#'special/some-surplus? kb [missing missing jid])))
        (is (= [[] handles] @hints) "an empty first chunk must not hide a later hit")))))

(deftest a-stale-placement-still-needs-the-edge-test
  (let [base  (for [[s c] '[[(genlCx CxX CxUniverse) CxUniverse]
                            [(genlCx CxY CxUniverse) CxUniverse]
                            [(genlCx CxP CxX) CxUniverse]
                            [(genlCx CxP CxY) CxUniverse]
                            [(genlCx CxR CxX) CxUniverse]
                            [(genlCx CxR CxY) CxUniverse]
                            [(genl y_kind thing) CxUniverse]
                            [(arg yRel 1 y_kind) CxY]
                            [(yRel I0 Z) CxX]
                            [(y_kind I0) CxP]]]
                [s c M])
        edit  [['(genlCx CxP CxR) 'CxUniverse M]]
        world (with-redefs [special/surplus-placements (constantly nil)]
                (run-world base edit false))]
    (try
      (binding [argument/*assertive-arg-types?* true
                checks/*prune-subsumed-mints?* true]
        (doseq [whole? [false true]]
          (let [calls (atom 0)
                plan  @#'special/edge-mint-plan
                ans   (binding [checks/*whole-move-sweeps?* whole?]
                        (with-redefs-fn {#'special/edge-mint-plan
                                         (fn [& args] (swap! calls inc) (apply plan args))}
                          #(whole-store-blocks (:kb world))))]
            (when-not whole? (is (pos? @calls) "stale split must plan edges"))
            (is (= (if whole? 1 0) (count (:surplus ans))))
            (when whole? (check-surplus-hints (:kb world) (first (:surplus ans))))
            (is (empty? (:withdrawn ans)))
            (is (empty? (:blocked ans))))))
      (finally (close! world)))))
