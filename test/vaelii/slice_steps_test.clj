;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.slice-steps-test
  "The context reads answer alike whether the containment of two literal times is a stored
  `genlCx` edge or is read from the index of literal times.  Two copies of one taxonomy are
  compared: one reads the stored edges alone, and the other has lost each edge the index
  answers for."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

(defn- iso [y m d h] (format "%04d-%02d-%02dT%02d:00:00" y m d h))

(defn- random-time [^java.util.Random r]
  (let [n #(+ (long %1) (.nextInt r (int (- (long %2) (long %1)))))
        y (n 1999 2002) m (n 1 4) d (n 1 4) h (n 0 4)
        i (list 'InstantFn y m d h 0 0)]
    (case (int (n 0 7))
      0 (list 'YearFn y)
      1 (list 'MonthFn y m)
      2 (list 'DayFn y m d)
      3 i
      4 (list 'IntervalAfterFn i)
      5 (list 'IntervalBeforeFn i)
      (list 'DatetimeRangeFn (iso y m d h) (iso (+ y (n 1 3)) (n 1 5) (n 1 5) h)))))

(defn- stored-only
  "A copy of `tax` that orders no slice from the index, so it reads the stored edges."
  [tax]
  (doto (tax/detached-copy tax)
    (swap! #(-> % (assoc :slice-orders {}) (update-in [:genlCx :gen] inc)))))

(defn- index-only
  "`[copy n]`: a copy of `tax` without the `n` stored edges the index answers for, less the
  edges of `keep`, which are stated as well."
  [tax keep]
  (let [copy  (tax/detached-copy tax)
        pairs (for [[a b] (:edges (:genlCx @tax))
                    :when (and (not (contains? keep [a b])) (contains? (@#'tax/containments @tax :fwd a) b))]
                [a b])]
    (doseq [[a b] pairs]
      (swap! copy update :genlCx
             #(-> (@#'tax/deactivate % a b) (update :edge-ctxs dissoc [a b]))))
    ;; an edge that leaves keeps the depths it raised, which would stand in for the ones a
    ;; relation that never stored it has
    (swap! copy update :genlCx #(@#'tax/repair-depths (assoc % :depth {})))
    [copy (count pairs)]))

(defn- reads
  "Every answer compared, by name: whole-set reads, reads of each of `cs`, of each pair of
  `ps` and of each move of `es`."
  [t cs ps es]
  (let [per  (fn [f] (into {} (map (juxt identity #(f t %))) cs))
        pair (fn [f] (into {} (map (fn [[a b :as p]] [p (f t a b)])) ps))
        pass (tax/pass-reach t es)]
    {:contexts     (tax/contexts t)
     :up           (per tax/context-up)
     :up-global    (per tax/context-up-global)
     :down         (per tax/context-down)
     :down-global  (per tax/context-down-global)
     :parents      (per tax/context-parents-global)
     :children     (per tax/context-children-global)
     :min-parents  (per tax/min-context-parents)
     :max-children (per tax/max-context-children)
     :specificity  (per tax/context-specificity)
     :seen-below   (per tax/context-seen)
     :sees         (pair tax/sees?)
     :sees-global  (pair tax/genlCx?-global)
     :reaches      (pair tax/genlCx-stored?-global)
     :meets        (pair #(tax/maximal-common-descendant-contexts %1 [%2 %3]))
     :common       (pair #(tax/common-descendants %1 [%2 %3]))
     :seen-with    (per #(tax/contexts-seen-with-global %1 %2 cs))
     :meet-closure (tax/meet-closure t (take 7 cs))
     :down-union   (tax/context-down-union t (take 3 cs))
     :below-root   (tax/context-down-union t ['CxUniverse])
     :moves        (into {} (for [[a b :as e] es
                                  :let [m (tax/context-move t a b nil (constantly true))]]
                              [e (-> (select-keys m [:raw :moved :shown :up])
                                     (assoc :under @(:under m) :seen @(:seen m) :below @(:below m)
                                            :gained-below @(:gained-below m) :gains @(:gains m)
                                            :displaced @(:displaced m)))]))
     :pass         (into {} (for [e es] [e [((:under-of pass) e) ((:seen-of pass) e) ((:below-of pass) e)]]))}))

(defn- differing [a b]
  (into {} (for [[k va] a
                 :let [vb (get b k)]
                 :when (not= va vb)]
             [k (if (map? va)
                  (take 2 (for [[x y] va :when (not= y (get vb x))] [x :stored y :index (get vb x)]))
                  [:stored va :index vb])])))

(defn- unsupported
  "The pairs of `ps` where `t`'s witness for the reach is not what `sees?` calls for: one
  exactly where the reader sees the context, of stored facts alone, each naming a slice,
  ordering slices or stating a `genlCx` edge.  Asked with and without a class read, and
  through `reach-supports`."
  [kb t ps]
  (let [heads '#{natFormula contextArgSubrelation genlCx}
        fact? (fn [[h c]] (and (integer? h) (contains? heads (first (:sentence (v/sentex kb h))))
                               (= c (:context (v/sentex kb h)))))
        cls   (constantly :monotonic)]
    (into []
          (for [[a b] ps
                :when (not= b 'CxUniverse)
                :let  [sees? (tax/sees? t a b)
                       paths [(tax/reach-support t :genlCx a b a)
                              (tax/reach-support t :genlCx a b a cls)]
                       every-path (tax/reach-supports t :genlCx a b a cls)]
                :when (not (and (every? #(= sees? (some? %)) paths)
                                (= sees? (boolean (seq every-path)))
                                (every? #(every? fact? %) (concat paths every-path))))]
            [a b sees? paths]))))

(tu/deftest-kb the-reads-agree-with-and-without-the-stored-containments
  (doseq [s '[(unreifiable_function YearFn) (unreifiable_function MonthFn) (unreifiable_function DayFn)
              (unreifiable_function DatetimeRangeFn)]]
    (v/assert kb s 'CxUniverse))
  ;; few stated edges leave slices no edge touches, and an `except` has each reader walk
  ;; the edges it sees
  (doseq [[seed tries except?] (for [seed (range 8)] [seed (if (even? seed) 14 5) (< 3 seed)])]
    (tu/with-terms [Rain CxTmpA CxTmpB CxTmpC CxTmpD CxTmpE CxTmpF]
      (let [cxfn   (symbol (str (gensym "CxTmpStep") "Fn"))
            _      (doseq [s [(list 'result cxfn 'context)
                              (list 'contextArgSubrelation cxfn 2 'subintervalOf)
                              (list 'contextArgSubrelation cxfn 2 'subtimeOf)]]
                     (v/assert kb s 'CxUniverse))
            r      (java.util.Random. (long seed))
            pick   (fn [xs] (nth xs (.nextInt r (count xs))))
            times  (distinct (repeatedly 14 #(random-time r)))
            slices (mapv #(:context (v/sentex kb (v/assert kb (list 'weather Rain) (list cxfn 'CxMonad %)))) times)
            plain  [CxTmpA CxTmpB CxTmpC CxTmpD CxTmpE CxTmpF]
            all    (into slices plain)
            ;; stated edges into, out of and between the slices; one that closes a cycle is refused
            stated (into #{} (keep (fn [_]
                                     (let [a (pick all) b (pick all)]
                                       (when (and (not= a b)
                                                  (try (v/assert kb (list 'genlCx a b) 'CxUniverse)
                                                       (catch clojure.lang.ExceptionInfo _ nil)))
                                         [a b]))))
                         (range tries))
            hidden (when except?
                     (let [[a b] (first stated)
                           h (v/handle-of kb (list 'genlCx a b) 'CxUniverse)]
                       (v/assert kb (list 'except (list 'sentexHandle h)) (pick slices))))
            t      (reasoning/taxonomy kb)
            [b n]  (index-only t stated)
            cs     (conj all 'CxUniverse 'CxMonad)
            ps     (for [x cs, y cs :when (not= x y)] [x y])
            es     (vec (take 6 stated))
            before (reads (stored-only t) cs ps es)]
        (testing (str "seed " seed)
          (is (< 10 (long n)) "the index answers for enough edges to mean something")
          (is (< 1 (count stated)) "some edges are stated")
          (is (= except? (some? hidden) (boolean (@#'tax/relation-filter-active? @t :genlCx))))
          (is (= {} (differing before (reads b cs ps es))))
          (is (= [] (take 3 (unsupported kb b ps))) "every step has stored facts to rest on"))
        (when hidden (v/retract! kb hidden))))))

(tu/deftest-kb a-declaration-that-is-overruled-or-excepted-orders-no-slice
  ;; A placed defeat and an `except` hide a declaration whose label stays IN, and the flat
  ;; cache keeps it.
  (tu/with-terms [CxTmpOrderedFn]
    (let [t      (reasoning/taxonomy kb)
          s      (list 'contextArgSubrelation CxTmpOrderedFn 2 'subintervalOf)
          orders #(get-in @t [:slice-orders CxTmpOrderedFn])
          no     (v/assert kb (list 'not s) 'CxUniverse {:strength :monotonic})
          h      (v/assert kb s 'CxUniverse)]
      (is (= [false nil] [(v/believed? kb h) (orders)]) "overruled as it is stored")
      (v/retract! kb no)
      (is (= [true #{[2 'subintervalOf]}] [(v/believed? kb h) (orders)]) "in force once nothing overrules it")
      (let [ex (v/assert kb (list 'except (list 'sentexHandle h)) 'CxUniverse)]
        (is (nil? (orders)) "excepted")
        (v/retract! kb ex)
        (is (= #{[2 'subintervalOf]} (orders)) "and back")))))

(defn- without-stored
  "A copy of `tax` holding only the stated `genlCx` edges `stated`, its slices settled, so
  each containment is answered by the index."
  [tax stated]
  (let [[copy _] (index-only tax (set stated))]
    (tax/settle-slices! copy)
    copy))

(tu/deftest-kb a-loop-that-an-order-closes-turns-its-containments-off
  ;; `outer -> bridge -> inner` is stated while nothing orders the two slices; then an order
  ;; arrives, or one that was overruled comes back (Syne, Ari).  A stated edge straight from
  ;; outer to inner is the shortest such loop.
  (doseq [how [:declared-last :released], direct? [false true]]
    (tu/with-terms [Rain CxTmpBridge]
      (let [cxfn  (symbol (str (gensym "CxTmpLoop") "Fn"))
            _     (doseq [s ['(unreifiable_function YearFn) '(unreifiable_function MonthFn)
                             (list 'result cxfn 'context)]]
                    (v/assert kb s 'CxUniverse))
            order (list 'contextArgSubrelation cxfn 2 'subintervalOf)
            no    (when (= how :released) (v/assert kb (list 'not order) 'CxUniverse {:strength :monotonic}))
            _     (when no (v/assert kb order 'CxUniverse))
            slice #(:context (v/sentex kb (v/assert kb (list 'weather Rain) (list cxfn 'CxMonad %))))
            outer (slice '(YearFn 2000))
            mid   (slice '(DatetimeRangeFn "2000-02-01T00:00:00" "2000-08-01T00:00:00"))
            inner (slice '(MonthFn 2000 5))
            path  (if direct? [[outer inner]] [[outer CxTmpBridge] [CxTmpBridge inner]])
            hs    (mapv (fn [[a b]] (v/assert kb (list 'genlCx a b) 'CxUniverse)) path)
            _     (if no (v/retract! kb no) (v/assert kb order 'CxUniverse))
            tax   (reasoning/taxonomy kb)
            state (fn [stated] (let [t (without-stored tax stated)]
                                 [(tax/sees? t outer inner) (tax/sees? t inner outer)
                                  (tax/sees? t inner mid) (tax/sees? t mid outer)]))]
        (testing [how :direct direct?]
          (is (= [true false false false] (state path)) "the stated path stands and every containment in the loop is off")
          (v/retract! kb (first hs))
          (is (= [false true true true] (state (rest path))) "with the path broken they are back on"))))))

(tu/deftest-kb slices-at-equal-bounds-are-one-context-and-no-loop
  ;; Two slices at one extent, ordered both ways by monotonic facts, are merged, so no pair
  ;; is left to see each other.  A stated edge from either name holds for both, and the
  ;; edge that would lead back is refused (Janus).
  (tu/with-terms [Rain CxTmpThird]
    (let [cxfn  (symbol (str (gensym "CxTmpEqual") "Fn"))
          _     (doseq [s ['(unreifiable_function YearFn) (list 'result cxfn 'context)
                           (list 'contextArgSubrelation cxfn 2 'subintervalOf)]]
                  (v/assert kb s 'CxUniverse))
          slice #(:context (v/sentex kb (v/assert kb (list 'weather Rain) (list cxfn 'CxMonad %))))
          a     (slice '(YearFn 2000))
          b     (slice '(DatetimeRangeFn "2000-01-01T00:00:00" "2000-12-31T23:59:59"))
          home  #(or (kb/context-home kb %) %)]
      (is (= (home a) (home b)) "the two names are one context")
      (v/assert kb (list 'genlCx b CxTmpThird) 'CxUniverse)
      (is (= [true true] [(v/sees? kb (home a) CxTmpThird) (v/sees? kb a CxTmpThird)]))
      (is (= {} (:slice-loops @(reasoning/taxonomy kb))))
      (is (= ::refused (try (v/assert kb (list 'genlCx CxTmpThird a) 'CxUniverse)
                            (catch clojure.lang.ExceptionInfo _ ::refused)))
          "the edge that would close a loop through it is refused")
      (is (v/sees? kb (home a) CxTmpThird)))))
