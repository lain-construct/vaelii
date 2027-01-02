;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.aggregate-test
  "`agg/count` and its four siblings, as goals and as rule antecedents.  See
  docs/aggregate.md."
  (:require [clojure.string :as str]
            [clojure.test :refer [are deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.types.prover :as prover-types]
            [vaelii.order-independence-test :as oi]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(defn- one
  "The single binding of `k` an aggregate answers with, or nil when it answers nothing.
  Asserts the 'exactly one answer or none' invariant on the way past."
  [kb goal k]
  (let [sols (v/ask kb goal 'CxWell)]
    (is (>= 1 (count sols)) "an aggregate yields exactly one answer or none")
    (get (first sols) k)))

;; ---- shape: free variables and projection -------------------------------

(deftest free-vars-subtracts-the-aggregate-s-own-slots
  (testing "the reduction variable is projected out, like a thereExists binder"
    (is (= #{} (sx/free-vars '(agg/count ?n ?v (ancestorOf ?v Tom))))))
  (testing "the grouping variable is what an earlier antecedent must supply"
    (is (= '#{?x} (sx/free-vars '(agg/count ?n ?v (ancestorOf ?v ?x))))))
  (testing "a bound ?n contributes nothing either — it is the operator's output"
    (is (= #{} (sx/free-vars '(agg/sum 3 ?v (mass ?v Tom))))))
  (testing "the trailing uniquifier variables are local to the census"
    (is (= #{} (sx/free-vars '(agg/sum ?n ?v (p ?v) ?k))))
    (is (= '#{?x} (sx/free-vars '(agg/sum ?n ?v (ancestorOf ?v ?x) ?k))))
    (is (= #{} (sx/free-vars '(agg/sum ?n ?v (p ?v) ?k1 ?k2))))))

(deftest an-aggregate-is-deferred-so-it-never-outruns-its-binders
  (doseq [f (keys sx/aggregate-functors)]
    (is (sx/deferred-literal? (list f '?n '?v (list 'p '?v '?x)))
        (str f " must be held back past the literals that bind its grouping"))))

;; ---- the five operators over a hand-built extent -------------------------

(defn- extent!
  "Assert `(pred Owner v)` for each v, in `CxWell`, and hand back the sentences."
  [kb pred owner vs]
  (mapv (fn [v] (let [s (list pred owner v)] (v/assert kb s 'CxWell) s)) vs))

(tu/deftest-kb the-five-operators-reduce-the-distinct-values-and-bind-only-n
  ;; docs/aggregate.md's opening example: the two 1s are one value, and the one answer
  ;; binds `?n` alone
  (tu/with-terms [scoreOf Team]
    (extent! kb scoreOf Team [3 1 4 1 5])
    (are [op n] (= [{'?n n}] (v/ask kb (list op '?n '?v (list scoreOf Team '?v)) 'CxWell))
      'agg/count 4
      'agg/sum   13
      'agg/min   1
      'agg/max   5
      'agg/avg   3.25)))

(tu/deftest-kb a-merged-pair-counts-once
  (tu/with-terms [knows Ada Alan Turing]
    (v/assert kb (list knows Ada Alan) 'CxWell)
    (v/assert kb (list knows Ada Turing) 'CxWell)
    (let [g (list 'agg/count '?n '?v (list knows Ada '?v))]
      (is (= 2 (one kb g '?n)) "two names, two values — before the merge")
      (v/assert kb (list 'sameAs Alan Turing) 'CxWell)
      (is (= 1 (one kb g '?n))
          "one thing, one value — distinctness is by the equality closure's representative"))))

(tu/deftest-kb a-compound-value-is-distinct-by-the-representatives-inside-it
  (tu/with-terms [knows Ada Alan Turing NameFn]
    (v/assert kb (list knows Ada (list NameFn Alan)) 'CxWell)
    (v/assert kb (list knows Ada (list NameFn Turing)) 'CxWell)
    (let [g (list 'agg/count '?n '?v (list knows Ada '?v))]
      (is (= 2 (one kb g '?n)))
      (v/assert kb (list 'sameAs Alan Turing) 'CxWell)
      (is (= 1 (one kb g '?n)) "the two applications name one thing once the arguments merge"))))

(tu/deftest-kb the-census-counts-only-the-merges-its-own-context-can-see
  (tu/with-terms [knows Ada Alan Turing CxLow]
    (v/assert kb (list 'genlCx CxLow 'CxWell) 'CxUniverse
              {:strength :monotonic})
    (v/assert kb (list knows Ada Alan) 'CxWell)
    (v/assert kb (list knows Ada Turing) 'CxWell)
    (v/assert kb (list 'sameAs Alan Turing) CxLow)
    (let [g (list 'agg/count '?n '?v (list knows Ada '?v))]
      (is (= 1 (get (tu/sole-answer (v/ask kb g CxLow)) '?n))
          "the context that was told of the merge counts one")
      (is (= 2 (get (tu/sole-answer (v/ask kb g 'CxWell)) '?n))
          "and the one above it still counts two"))))

(tu/deftest-kb the-check-arm-compares-numbers-with-==
  (tu/with-terms [scoreOf Team]
    (extent! kb scoreOf Team [2 4])
    (are [op n holds?] (= holds? (v/ask? kb (list op n '?v (list scoreOf Team '?v)) 'CxWell))
      'agg/count 2   true
      'agg/count 3   false
      'agg/count 2.0 true
      'agg/avg   3   true                     ; the mean is the double 3.0
      'agg/avg   4   false)))

;; ---- the empty body: where the five differ -------------------------------

(tu/deftest-kb count-and-sum-answer-over-nothing-the-others-do-not
  (tu/with-terms [scoreOf Nobody]
    (let [g (fn [op] (list op '?n '?v (list scoreOf Nobody '?v)))]
      (is (= 0 (one kb (g 'agg/count) '?n)) "count of an empty group is 0")
      (is (= 0 (one kb (g 'agg/sum) '?n)) "sum of an empty group is 0 — the identity")
      (testing "min / max / avg over nothing have no answer — not nil, not zero"
        (doseq [op '[agg/min agg/max agg/avg]]
          (is (empty? (v/ask kb (g op) 'CxWell))
              (str op " must yield no binding at all over an empty body")))))))

;; ---- numbers, measures, and what is neither ------------------------------

(tu/deftest-kb a-non-numeric-value-is-an-error-filed-once
  (tu/with-terms [likesThing Ann Cake Pie]
    (v/assert kb (list likesThing Ann Cake) 'CxWell)
    (v/assert kb (list likesThing Ann Pie) 'CxWell)
    (v/clear-violations! kb)
    (let [g (fn [op] (list op '?n '?v (list likesThing Ann '?v)))]
      (is (= 2 (one kb (g 'agg/count) '?n))
          "counting is the one reduction that never reads the values")
      (doseq [op '[agg/sum agg/min agg/max agg/avg]]
        (is (empty? (v/ask kb (g op) 'CxWell)) (str op " cannot reduce symbols")))
      (let [vs (filter #(= :aggregate (:violation %)) (v/violations kb))]
        (is (= 4 (count vs)) "each refusal is recorded, not swallowed")
        (is (every? #(str/includes? (:message %) "numbers or measures") vs)))
      (dotimes [_ 12] (v/ask kb (g 'agg/sum) 'CxWell))
      (is (= 4 (count (filter #(= :aggregate (:violation %)) (v/violations kb))))
          "twelve more reductions of one bad extent file nothing new"))))

(tu/deftest-kb a-measure-sum-is-normalized-and-rendered-in-the-base-unit
  (tu/with-terms [lengthOf Wall Metre Centimetre Length]
    ;; CxUniverse ships the vocabulary; the units themselves are an ontology's
    (v/assert kb (list 'dimensionOf Metre Length) 'CxWell {:strength :monotonic})
    (v/assert kb (list 'dimensionOf Centimetre Length) 'CxWell {:strength :monotonic})
    (v/assert kb (list 'conversionFactor Centimetre Metre 0.01) 'CxWell
              {:strength :monotonic})
    (v/assert kb (list lengthOf Wall (list 'QuantityFn 300 Centimetre)) 'CxWell)
    (v/assert kb (list lengthOf Wall (list 'QuantityFn 2 Metre)) 'CxWell)
    (is (= (list 'QuantityFn 5 Metre)
           (one kb (list 'agg/sum '?n '?v (list lengthOf Wall '?v)) '?n))
        "converted to base units, added there, and rendered back in the same unit")))

(tu/deftest-kb an-interval-measure-carries-through-sum-and-stops-min
  (tu/with-terms [spanOf Trip Metre Length]
    (v/assert kb (list 'dimensionOf Metre Length) 'CxWell {:strength :monotonic})
    (v/assert kb (list spanOf Trip (list 'QuantityIntervalFn 1 3 Metre)) 'CxWell)
    (v/assert kb (list spanOf Trip (list 'QuantityFn 10 Metre)) 'CxWell)
    (v/clear-violations! kb)
    (is (= (list 'QuantityIntervalFn 11 13 Metre)
           (one kb (list 'agg/sum '?n '?v (list spanOf Trip '?v)) '?n))
        "an interval in is an interval out")
    (is (= (list 'QuantityIntervalFn 5.5 6.5 Metre)
           (one kb (list 'agg/avg '?n '?v (list spanOf Trip '?v)) '?n))
        "and avg is linear in the bounds too")
    (testing "min and max need a total order, which interval bounds do not give"
      (doseq [op '[agg/min agg/max]]
        (is (empty? (v/ask kb (list op '?n '?v (list spanOf Trip '?v)) 'CxWell))))
      (is (= 2 (count (filter #(str/includes? (str (:message %)) "partially ordered")
                              (v/violations kb))))
          "refused with the reason, not silently"))))

(tu/deftest-kb point-measures-do-order-so-min-and-max-answer
  (tu/with-terms [spanOf Trip Metre Centimetre Length]
    (v/assert kb (list 'dimensionOf Metre Length) 'CxWell {:strength :monotonic})
    (v/assert kb (list 'dimensionOf Centimetre Length) 'CxWell {:strength :monotonic})
    (v/assert kb (list 'conversionFactor Centimetre Metre 0.01) 'CxWell
              {:strength :monotonic})
    (v/assert kb (list spanOf Trip (list 'QuantityFn 250 Centimetre)) 'CxWell)
    (v/assert kb (list spanOf Trip (list 'QuantityFn 4 Metre)) 'CxWell)
    (is (= (list 'QuantityFn 2.5 Metre)
           (one kb (list 'agg/min '?n '?v (list spanOf Trip '?v)) '?n))
        "compared in base units, so the smaller is the one with the smaller magnitude *there*")
    (is (= (list 'QuantityFn 4 Metre)
           (one kb (list 'agg/max '?n '?v (list spanOf Trip '?v)) '?n)))))

(tu/deftest-kb a-measure-average-and-a-measure-checked-rather-than-bound
  (tu/with-terms [spanOf Trip Metre Length]
    (v/assert kb (list 'dimensionOf Metre Length) 'CxWell {:strength :monotonic})
    (v/assert kb (list spanOf Trip (list 'QuantityFn 2 Metre)) 'CxWell)
    (v/assert kb (list spanOf Trip (list 'QuantityFn 4 Metre)) 'CxWell)
    (is (= (list 'QuantityFn 3 Metre)
           (one kb (list 'agg/avg '?n '?v (list spanOf Trip '?v)) '?n))
        "the mean is linear in the bounds, so it renders as a point")
    (testing "check mode over a non-number compares the rendered measure"
      (is (v/ask? kb (list 'agg/avg (list 'QuantityFn 3 Metre) '?v
                           (list spanOf Trip '?v))
                  'CxWell))
      (is (not (v/ask? kb (list 'agg/avg (list 'QuantityFn 9 Metre) '?v
                                (list spanOf Trip '?v))
                       'CxWell))))))

(tu/deftest-kb a-goal-no-prover-claims-answers-empty
  (tu/with-terms [scoreOf Team]
    (extent! kb scoreOf Team [1 2])
    (is (= [{'?n 2}] (v/ask kb (list 'agg/count '?n '?v (list scoreOf Team '?v)) 'CxWell)))
    (is (empty? (v/ask kb (list 'agg/count '?n 7 (list scoreOf Team 7)) 'CxWell))
        "a constant in the reduction slot")
    (is (empty? (v/ask kb (list 'agg/count '?n '?v (list 'and (list scoreOf Team '?v)
                                                         (list 'lessThan '?y 2)))
                       'CxWell))
        "a census variable only a computed conjunct reads, answered empty and not refused")
    (is (empty? (v/ask kb (list 'agg/count '?n '?v (list scoreOf Team '?v) '?k) 'CxWell))
        "a uniquifier variable the body does not bind")
    (let [body (list scoreOf Team '?v)]
      (doseq [[label goal] [["a constant trailing argument"
                             (list 'agg/count '?n '?v body 5)]
                            ["the output variable as a trailing argument"
                             (list 'agg/count '?n '?v body '?n)]
                            ["a list as a trailing argument"
                             (list 'agg/count '?n '?v body (list '?k1 '?k2))]
                            ["a compound term as a trailing argument"
                             (list 'agg/count '?n '?v body (list 'PairFn '?v))]
                            ["the anonymous wildcard as a trailing argument"
                             (list 'agg/count '?n '?v body '_)]
                            ["a dotted trailing argument"
                             (list 'agg/count '?n '?v body '. '?k)]
                            ["an aggregate shorter than its three arguments"
                             (list 'agg/count '?n '?v)]]]
        (is (empty? (v/ask kb goal 'CxWell)) label)))))

(tu/deftest-kb a-mixed-dimension-extent-is-refused-rather-than-added
  (tu/with-terms [measureOf Thing Metre Sec Length Duration]
    (v/assert kb (list 'dimensionOf Metre Length) 'CxWell {:strength :monotonic})
    (v/assert kb (list 'dimensionOf Sec Duration) 'CxWell {:strength :monotonic})
    (v/assert kb (list measureOf Thing (list 'QuantityFn 2 Metre)) 'CxWell)
    (v/assert kb (list measureOf Thing (list 'QuantityFn 3 Sec)) 'CxWell)
    (v/clear-violations! kb)
    (is (empty? (v/ask kb (list 'agg/sum '?n '?v (list measureOf Thing '?v)) 'CxWell))
        "metres plus seconds is not a sum")
    (is (seq (filter #(= :aggregate (:violation %)) (v/violations kb))))))

;; ---- not assertible ------------------------------------------------------

(tu/deftest-kb none-of-the-five-is-assertible
  (tu/with-terms [scoreOf Team]
    (doseq [f (keys sx/aggregate-functors)]
      ;; ground, so the refusal is the wff arm's rather than the ground check's — an
      ;; aggregate written the ordinary way is refused twice over
      (let [e (try (v/assert kb (list f 1 Team (list scoreOf Team 1)) 'CxWell)
                   nil
                   (catch clojure.lang.ExceptionInfo e e))]
        (is (some? e) (str f " must be refused as a stored fact"))
        (is (= :not-well-formed (:type (ex-data e))))
        (is (str/includes? (ex-message e) (str f " is not assertible"))
            "the message names the query form, as unknown's and different's do")))
    (testing "and the open form an author would actually write is refused too"
      (is (thrown? clojure.lang.ExceptionInfo
                   (v/assert kb (list 'agg/count 1 '?v (list scoreOf Team '?v))
                             'CxWell))))))

(tu/deftest-kb each-slot-of-the-five-is-typed
  ;; A result, a value, a sentence body and a homogeneous uniquifier tail.  A count is
  ;; how many, 0 over nothing.  The other four reduce a number or a measure of one
  ;; dimension, and no shipped type is their union, so their result and value are a
  ;; thing of any kind.
  (doseq [[f result] '{agg/count non_negative_integer agg/sum thing agg/avg thing
                       agg/min thing agg/max thing}]
    (is (= [#{result} '#{thing} '#{formula} '#{thing} '#{thing}]
           (mapv #(into #{} (map :type) (res/arg-constraints-at kb f 'CxUniverse %))
                 [1 2 3 4 5]))
        (str f "'s result, value, body and uniquifier tail"))))

(tu/deftest-kb each-aggregate-is-unbounded-arity-with-a-floor-of-three
  (doseq [f (keys sx/aggregate-functors)]
    (is (v/isa? kb f 'unbounded_arity_predicate 'CxUniverse)
        (str f " is an unbounded-arity predicate"))
    (is (v/ask? kb (list 'arityMin f 3) 'CxUniverse)
        (str f " has arityMin 3"))))

;; ---- the uniquifier: the reduction is distinct by a tuple ---------------

(tu/deftest-kb a-uniquifier-makes-equal-values-count-once-per-key
  (tu/with-terms [inRoom earCount Cat1 Cat2 Cat3 Room]
    (doseq [c [Cat1 Cat2 Cat3]]
      (v/assert kb (list inRoom c Room) 'CxWell)
      (v/assert kb (list earCount c 2) 'CxWell))
    (let [body (list 'and (list inRoom '?c Room) (list earCount '?c '?e))]
      (is (= 2 (one kb (list 'agg/sum '?n '?e body) '?n))
          "without a uniquifier the distinct value is {2}")
      (is (= 6 (one kb (list 'agg/sum '?n '?e body '?c) '?n))
          "the tuple (?e ?c) is distinct per cat, so each 2 contributes")
      (is (= 3 (one kb (list 'agg/count '?n '?e body '?c) '?n))
          "count counts distinct tuples")
      (is (= 2.0 (one kb (list 'agg/avg '?n '?e body '?c) '?n)))
      (is (= 2 (one kb (list 'agg/min '?n '?e body '?c) '?n)))
      (is (= 2 (one kb (list 'agg/max '?n '?e body '?c) '?n)))
      (is (= 6 (one kb (list 'agg/sum '?n '?e body '?c '?e) '?n))
          "two trailing arguments name two uniquifier variables"))))

(tu/deftest-kb each-trailing-argument-adds-one-uniquifier-variable
  (tu/with-terms [inRoom earCount Cat1 Room1 Room2]
    (v/assert kb (list inRoom Cat1 Room1) 'CxWell)
    (v/assert kb (list inRoom Cat1 Room2) 'CxWell)
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [body (list 'and (list inRoom '?c '?r) (list earCount '?c '?e))]
      (is (= 2 (one kb (list 'agg/sum '?n '?e body) '?n)))
      (is (= 2 (one kb (list 'agg/sum '?n '?e body '?c) '?n)))
      (is (= 4 (one kb (list 'agg/sum '?n '?e body '?c '?r) '?n))
          "the second room gives a second tuple for the one cat"))))

(tu/deftest-kb a-rule-keeps-two-uniquifier-variables-in-the-tuple
  (tu/with-terms [room inRoom earCount roomEarTotal Cat1 Room Room1 Room2 Room3]
    (v/assert kb (list room Room) 'CxWell)
    (doseq [r [Room1 Room2]] (v/assert kb (list inRoom Cat1 r) 'CxWell))
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (v/assert kb (list 'implies
                       (list 'and (list room Room)
                             (list 'agg/sum '?n '?e
                                   (list 'and (list inRoom '?c '?r)
                                         (list earCount '?c '?e))
                                   '?c '?r))
                       (list roomEarTotal Room '?n))
              'CxWell {:direction :forward})
    (is (= 4 (one kb (list roomEarTotal Room '?n) '?n))
        "the two rooms give two tuples for the one cat")
    (v/assert kb (list inRoom Cat1 Room3) 'CxWell)
    (is (= 6 (one kb (list roomEarTotal Room '?n) '?n))
        "a third room re-joins the rule")))

(tu/deftest-kb a-backward-rule-joins-an-aggregate-with-a-uniquifier
  (tu/with-terms [room inRoom earCount earTotal Cat1 Cat2 Cat3 Room]
    (v/assert kb (list room Room) 'CxWell)
    (doseq [c [Cat1 Cat2 Cat3]]
      (v/assert kb (list inRoom c Room) 'CxWell)
      (v/assert kb (list earCount c 2) 'CxWell))
    (v/assert kb (list 'set/backwardRule
                       (list 'implies
                             (list 'and (list room '?r)
                                   (list 'agg/sum '?n '?e
                                         (list 'and (list inRoom '?c '?r)
                                               (list earCount '?c '?e))
                                         '?c))
                             (list earTotal '?r '?n)))
              'CxWell)
    (is (some #(= 6 (get % '?n))
              (v/prove kb (list earTotal Room '?n) 'CxWell))
        "the backward proof evaluates the aggregate in the goal's context")))

(tu/deftest-kb a-uniquifier-is-distinct-through-the-equality-closure
  (tu/with-terms [inRoom earCount Cat1 Cat2 Room]
    (doseq [c [Cat1 Cat2]]
      (v/assert kb (list inRoom c Room) 'CxWell)
      (v/assert kb (list earCount c 2) 'CxWell))
    (let [g (list 'agg/sum '?n '?e
                  (list 'and (list inRoom '?c Room) (list earCount '?c '?e))
                  '?c)]
      (is (= 4 (one kb g '?n)) "two cats, two tuples")
      (v/assert kb (list 'sameAs Cat1 Cat2) 'CxWell)
      (is (= 2 (one kb g '?n)) "one thing, one tuple"))))

(tu/deftest-kb a-merged-key-keeps-two-values-and-counts-once-per-tuple
  (tu/with-terms [inRoom earCount Cat1 Cat2 Room]
    (doseq [c [Cat1 Cat2]]
      (v/assert kb (list inRoom c Room) 'CxWell))
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (v/assert kb (list earCount Cat2 4) 'CxWell)
    (v/assert kb (list 'sameAs Cat1 Cat2) 'CxWell)
    (let [body (list 'and (list inRoom '?c Room) (list earCount '?c '?e))]
      (is (= 2 (one kb (list 'agg/count '?n '?e body '?c) '?n))
          "the merged key carries two values, so both tuples remain")
      (is (= 6 (one kb (list 'agg/sum '?n '?e body '?c) '?n))))))

(tu/deftest-kb a-uniquifier-merge-is-scoped-to-the-asking-context
  (tu/with-terms [inRoom earCount Cat1 Cat2 Room CxLow]
    (v/assert kb (list 'genlCx CxLow 'CxWell) 'CxUniverse {:strength :monotonic})
    (doseq [c [Cat1 Cat2]]
      (v/assert kb (list inRoom c Room) 'CxWell)
      (v/assert kb (list earCount c 2) 'CxWell))
    (v/assert kb (list 'sameAs Cat1 Cat2) CxLow)
    (let [g (list 'agg/count '?n '?e
                  (list 'and (list inRoom '?c Room) (list earCount '?c '?e))
                  '?c)]
      (is (= 1 (get (tu/sole-answer (v/ask kb g CxLow)) '?n))
          "the context that sees the merge counts one tuple")
      (is (= 2 (get (tu/sole-answer (v/ask kb g 'CxWell)) '?n))
          "the context above it counts two"))))

(tu/deftest-kb a-compound-uniquifier-value-merges-inside-the-key
  (tu/with-terms [inRoom earCount label Cat1 Cat2 Room PairFn Alan Turing]
    (doseq [c [Cat1 Cat2]]
      (v/assert kb (list inRoom c Room) 'CxWell)
      (v/assert kb (list earCount c 2) 'CxWell))
    (v/assert kb (list label Cat1 (list PairFn Alan Turing)) 'CxWell)
    (v/assert kb (list label Cat2 (list PairFn Turing Alan)) 'CxWell)
    (let [g (list 'agg/count '?n '?e
                  (list 'and (list inRoom '?c Room)
                        (list earCount '?c '?e)
                        (list label '?c '?k))
                  '?k)]
      (is (= 2 (one kb g '?n)) "two compound keys, two tuples")
      (v/assert kb (list 'sameAs Alan Turing) 'CxWell)
      (is (= 1 (one kb g '?n)) "the inner merge makes one key"))))

(tu/deftest-kb a-compound-uniquifier-merge-is-scoped-to-the-asking-context
  (tu/with-terms [inRoom earCount label Cat1 Cat2 Room PairFn Alan Turing CxLow]
    (v/assert kb (list 'genlCx CxLow 'CxWell) 'CxUniverse {:strength :monotonic})
    (doseq [c [Cat1 Cat2]]
      (v/assert kb (list inRoom c Room) 'CxWell)
      (v/assert kb (list earCount c 2) 'CxWell))
    (v/assert kb (list label Cat1 (list PairFn Alan Turing)) 'CxWell)
    (v/assert kb (list label Cat2 (list PairFn Turing Alan)) 'CxWell)
    (v/assert kb (list 'sameAs (list PairFn Alan Turing) (list PairFn Turing Alan)) CxLow)
    (let [g (list 'agg/count '?n '?e
                  (list 'and (list inRoom '?c Room)
                        (list earCount '?c '?e)
                        (list label '?c '?k))
                  '?k)]
      (is (= 1 (get (tu/sole-answer (v/ask kb g CxLow)) '?n))
          "the context that sees the compound merge counts one tuple")
      (is (= 2 (get (tu/sole-answer (v/ask kb g 'CxWell)) '?n))
          "the context above it counts two"))))

(tu/deftest-kb a-generator-minting-a-malformed-aggregate-tail-is-refused
  (tu/with-terms [opOf Marker node out A B C]
    (v/assert kb (list opOf 'agg/count Marker) 'CxWell)
    (doseq [n [A B C]] (v/assert kb (list node n) 'CxWell))
    (v/clear-violations! kb)
    (v/assert kb (list 'implies
                       (list 'and (list opOf '?op Marker) (list node '?x))
                       (list 'implies
                             (list 'and (list node '?x) (list '?op 1 2))
                             (list out '?x)))
              'CxWell {:direction :forward})
    (is (empty? (filter #(and (:antecedent %) (= out (first (:consequent %))))
                        (v/sentexes-in-context kb 'CxWell)))
        "a short aggregate tail in a minted rule stores nothing")
    (is (some #(= :not-well-formed (:violation %)) (v/violations kb))
        "the dropped mint is recorded :not-well-formed")
    (v/clear-violations! kb)
    (v/assert kb (list 'implies
                       (list 'and (list opOf '?op Marker)
                             (list node '?x) (list node '?y) (list node '?z))
                       (list 'implies
                             (list 'and (list node '?x) (list node '?y)
                                   (list '?op '?z '?x '. '?y))
                             (list out '?z)))
              'CxWell {:direction :forward})
    (is (empty? (filter #(and (:antecedent %) (= out (first (:consequent %))))
                        (v/sentexes-in-context kb 'CxWell)))
        "a dotted aggregate tail in a minted rule stores nothing")
    (is (some #(= :not-well-formed (:violation %)) (v/violations kb))
        "the dropped dotted mint is recorded :not-well-formed")
    (v/clear-violations! kb)
    (v/assert kb (list 'implies
                       (list 'and (list opOf '?op Marker) (list node '?x))
                       (list 'implies
                             (list 'and (list node '?x)
                                   (list '?op '?n '?v (list node '?x) '_))
                             (list out '?x)))
              'CxWell {:direction :forward})
    (is (empty? (filter #(and (:antecedent %) (= out (first (:consequent %))))
                        (v/sentexes-in-context kb 'CxWell)))
        "a wildcard aggregate tail in a minted rule stores nothing")
    (is (some #(and (= :not-well-formed (:violation %))
                    (str/includes? (str (get-in % [:detail :message])) "uniquifier"))
              (v/violations kb))
        "the wildcard tail is recorded :not-well-formed")
    (v/clear-violations! kb)
    (v/assert kb (list 'implies
                       (list 'and (list opOf '?op Marker) (list node '?x))
                       (list 'set/oneJustificationRule
                             (list 'implies
                                   (list 'and (list node '?x) (list '?op 1 2))
                                   (list out '?x))))
              'CxWell {:direction :forward})
    (is (empty? (filter #(and (:antecedent %) (= out (first (:consequent %))))
                        (v/sentexes-in-context kb 'CxWell)))
        "a short aggregate tail under set/oneJustificationRule in a minted rule stores nothing")
    (is (some #(= :not-well-formed (:violation %)) (v/violations kb))
        "the dropped mint under set/oneJustificationRule is recorded :not-well-formed")
    (v/clear-violations! kb)
    (v/assert kb (list 'implies
                       (list 'and (list opOf '?op Marker) (list node '?x))
                       (list 'set/softConstraint 2
                             (list 'implies
                                   (list 'and (list node '?x) (list '?op 1 2))
                                   (list out '?x))))
              'CxWell {:direction :forward})
    (is (empty? (filter #(and (:antecedent %) (= out (first (:consequent %))))
                        (v/sentexes-in-context kb 'CxWell)))
        "a short aggregate tail under a priority soft constraint in a minted rule stores nothing")
    (is (some #(= :not-well-formed (:violation %)) (v/violations kb))
        "the dropped mint under a priority soft constraint is recorded :not-well-formed")
    (is (empty? (filter #(= 2 (:sentence %)) (v/sentexes-in-context kb 'CxWell)))
        "no priority integer is stored as a literal")))

(tu/deftest-kb a-priority-soft-constraint-wraps-a-rule-on-every-path
  (tu/with-terms [p q A]
    (let [sentence (list 'set/softConstraint 2 (list 'implies (list p A) (list q A)))
          peeled   (sx/peel-rule-wrapper sentence)]
      (is (= (list 'implies (list p A) (list q A)) (peek peeled))
          "the priority level is skipped and the rule inside is peeled")
      (is (= :soft (nth peeled 4)))
      (is (empty? (v/check kb sentence 'CxWell)))
      (is (integer? (v/assert kb sentence 'CxWell)))
      (let [e (try (v/assert-inert kb sentence 'CxWell) nil
                   (catch clojure.lang.ExceptionInfo e e))]
        (is (= :not-indexable (:type (ex-data e))))
        (is (empty? (filter #(= 2 (:sentence %)) (v/sentexes-in-context kb 'CxWell))))))))

(tu/deftest-kb a-strength-wrapper-in-a-quantifier-binder-is-not-a-formula-position
  (tu/with-terms [q A]
    (let [sentence (list 'implies
                         (list 'thereExists (list 'set/monotonic '?y) (list q '?y))
                         (list q A))
          e (try (v/assert kb sentence 'CxWell)
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (= :not-well-formed (:type (first (v/check kb sentence 'CxWell))))))))

(tu/deftest-kb a-rewrite-rule-on-the-value-is-order-independent
  (doseq [fact-first? [true false]]
    (tu/with-terms [scoreOf Team total FfFn Aa CxLow]
      (v/assert kb (list 'genlCx CxLow 'CxWell) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list 'equals (list FfFn Aa) 3) CxLow {:strength :monotonic})
      (let [fact #(v/assert kb (list scoreOf Team (list FfFn Aa)) 'CxWell)
            rule #(v/assert kb (list 'set/forwardRule
                                     (list 'implies
                                           (list 'agg/sum '?n '?v (list scoreOf Team '?v))
                                           (list total Team '?n)))
                            CxLow)]
        (if fact-first? (do (fact) (rule)) (do (rule) (fact)))
        (is (= 3 (get (tu/sole-answer (v/ask kb (list 'agg/sum '?n '?v (list scoreOf Team '?v)) CxLow)) '?n)))
        (is (= 1 (get (tu/sole-answer (v/ask kb (list 'agg/count '?n '?v (list scoreOf Team '?v)) CxLow)) '?n)))
        (is (v/ask? kb (list total Team 3) CxLow))
        (is (empty? (v/ask kb (list 'agg/sum '?n '?v (list scoreOf Team '?v)) 'CxWell))
            "the rewrite rule is not visible in CxWell")
        (is (= 1 (get (tu/sole-answer (v/ask kb (list 'agg/count '?n '?v (list scoreOf Team '?v)) 'CxWell)) '?n)))))))

(tu/deftest-kb the-census-count-agrees-with-different-on-merged-terms
  (tu/with-terms [memberOf Group Alan Turing PairFn FfFn Aa]
    (let [terms [Alan Turing
                 (list PairFn Alan Turing) (list PairFn Turing Alan)
                 (list FfFn Aa) 3]]
      (doseq [t terms] (v/assert kb (list memberOf Group t) 'CxWell))
      (v/assert kb (list 'sameAs Alan Turing) 'CxWell)
      (v/assert kb (list 'sameAs (list PairFn Alan Turing) (list PairFn Turing Alan)) 'CxWell)
      (v/assert kb (list 'equals (list FfFn Aa) 3) 'CxWell)
      (let [same-class? (fn [a b] (empty? (v/ask kb (list 'different a b) 'CxWell)))
            classes (reduce (fn [cs t]
                              (if (some #(same-class? t (first %)) cs)
                                (mapv (fn [c] (if (same-class? t (first c)) (conj c t) c)) cs)
                                (conj cs [t])))
                            [] terms)
            n (get (tu/sole-answer (v/ask kb (list 'agg/count '?n '?v (list memberOf Group '?v)) 'CxWell)) '?n)]
        (is (= (count classes) n))))))

(tu/deftest-kb the-uniquifier-check-arm-compares-the-tuple-count
  (tu/with-terms [inRoom earCount Cat1 Cat2 Cat3 Room]
    (doseq [c [Cat1 Cat2 Cat3]]
      (v/assert kb (list inRoom c Room) 'CxWell)
      (v/assert kb (list earCount c 2) 'CxWell))
    (let [body (list 'and (list inRoom '?c Room) (list earCount '?c '?e))]
      (is (v/ask? kb (list 'agg/count 3 '?e body '?c) 'CxWell))
      (is (not (v/ask? kb (list 'agg/count 2 '?e body '?c) 'CxWell)))
      (is (v/ask? kb (list 'agg/sum 6 '?e body '?c) 'CxWell))
      (is (not (v/ask? kb (list 'agg/sum 2 '?e body '?c) 'CxWell))))))

(tu/deftest-kb a-uniquifier-variable-named-outside-the-aggregate-is-refused
  ;; a group variable is fixed per group, so a key constant per group adds nothing to
  ;; the tuple; the key is a census variable, bound by the body
  (tu/with-terms [inRoom earCount catEars Cat1 Room]
    (v/assert kb (list inRoom Cat1 Room) 'CxWell)
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [e (try (v/assert kb (list 'implies
                                    (list 'and (list inRoom '?c Room)
                                          (list 'agg/sum '?n '?e (list earCount '?c '?e) '?c))
                                    (list catEars '?c '?n))
                           'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :quantifier-not-local (:type (ex-data e))))
      (is (= '[?c] (:leaked (ex-data e))))
      (is (str/includes? (ex-message e) "uniquifier")))))

(tu/deftest-kb a-uniquifier-named-in-an-exception-query-is-refused
  (tu/with-terms [inRoom earCount earTotal Cat1 Room]
    (v/assert kb (list inRoom Cat1 Room) 'CxWell)
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [sentence (list 'exceptWhen
                         (list inRoom '?c Room)
                         (list 'implies
                               (list 'and (list earCount Cat1 2)
                                     (list 'agg/count '?n '?e (list earCount '?c '?e) '?c))
                               (list earTotal Room '?n)))
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :quantifier-not-local (:type (ex-data e))))
      (is (str/includes? (ex-message e) "uniquifier"))
      (is (= :quantifier-not-local (:type (first (v/check kb sentence 'CxWell))))
          "check reports the same refusal"))))

(tu/deftest-kb a-handle-exception-naming-a-uniquifier-is-refused
  (tu/with-terms [inRoom earCount earTotal Cat1 Room]
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [rule (list 'implies
                     (list 'and (list earCount Cat1 2)
                           (list 'agg/count '?n '?e (list earCount '?c '?e) '?c))
                     (list earTotal Room '?n))
          h (v/assert kb rule 'CxWell {:direction :forward})
          meta (list 'exceptWhen (list inRoom '?c Room) (sx/sentex-handle h))
          e (try (v/assert kb meta 'CxWell)
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :quantifier-not-local (:type (ex-data e))))
      (is (= :quantifier-not-local (:type (first (v/check kb meta 'CxWell))))))))

(tu/deftest-kb a-reduction-variable-named-in-an-exception-query-is-refused
  (tu/with-terms [earCount earTotal Cat1 Room]
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [sentence (list 'exceptWhen
                         (list earCount '?v 2)
                         (list 'implies
                               (list 'and (list earCount Cat1 2)
                                     (list 'agg/count '?n '?v (list earCount '?c '?v) '?c))
                               (list earTotal Room '?n)))
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :quantifier-not-local (:type (ex-data e))))
      (is (= '[?v] (:leaked (ex-data e))))
      (is (= :quantifier-not-local (:type (first (v/check kb sentence 'CxWell))))))
    (let [rule (list 'implies
                     (list 'and (list earCount Cat1 2)
                           (list 'agg/count '?n '?v (list earCount '?c '?v) '?c))
                     (list earTotal Room '?n))
          h (v/assert kb rule 'CxWell {:direction :forward})
          meta (list 'exceptWhen (list earCount '?v 2) (sx/sentex-handle h))
          e (try (v/assert kb meta 'CxWell)
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :quantifier-not-local (:type (ex-data e))))
      (is (= '[?v] (:leaked (ex-data e))))
      (is (= :quantifier-not-local (:type (first (v/check kb meta 'CxWell))))))))

;; The aggregate body's wildcard does not make the exception's wildcard escape; the
;; exception's wildcard is refused :exception-not-closed.
(tu/deftest-kb a-wildcard-in-an-exception-is-refused-as-the-exception-s-wildcard
  (tu/with-terms [node inRoom earCount out Cat1 Room]
    (v/assert kb (list node Room) 'CxWell)
    (v/assert kb (list inRoom Cat1 Room) 'CxWell)
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [sentence (list 'exceptWhen
                         (list earCount '_ 2)
                         (list 'implies
                               (list 'and (list node '?x)
                                     (list 'agg/count '?n '?v
                                           (list 'and (list inRoom '?v '?x)
                                                 (list earCount '?v '_))))
                               (list out '?x '?n)))
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :exception-not-closed (:type (ex-data e))))
      (is (str/includes? (ex-message e) "wildcard"))
      (is (= :exception-not-closed (:type (first (v/check kb sentence 'CxWell))))
          "the aggregate body's wildcard does not make the exception's wildcard escape"))))

(tu/deftest-kb a-malformed-uniquifier-in-an-exception-query-is-refused
  (tu/with-terms [earCount earTotal Cat1]
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [bad (list 'agg/count 1 '?e (list earCount '?c '?e) 5)
          rule (list 'implies (list earCount '?c 2) (list earTotal '?c 1))
          sentence (list 'exceptWhen bad rule)
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (str/includes? (ex-message e) "uniquifier"))
      (is (= :not-well-formed (:type (first (v/check kb sentence 'CxWell))))))
    (let [h (v/assert kb (list 'implies (list earCount '?c 2) (list earTotal '?c 1))
                      'CxWell {:direction :forward})
          bad (list 'agg/count 1 '?e (list earCount '?c '?e) 5)
          meta (list 'exceptWhen bad (sx/sentex-handle h))
          e (try (v/assert kb meta 'CxWell)
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (str/includes? (ex-message e) "uniquifier"))
      (is (= :not-well-formed (:type (first (v/check kb meta 'CxWell))))))))

(tu/deftest-kb a-census-local-body-variable-in-an-exception-is-refused
  (tu/with-terms [node inRoom earCount out Cat1 Room]
    (v/assert kb (list node Room) 'CxWell)
    (v/assert kb (list inRoom Cat1 Room) 'CxWell)
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [rule (list 'implies
                     (list 'and (list node '?x)
                           (list 'agg/count '?n '?v
                                 (list 'and (list inRoom '?v '?x)
                                       (list earCount '?v '?e))))
                     (list out '?x '?n))
          sentence (list 'exceptWhen (list earCount '?e 2) rule)
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :naf-not-closed (:type (ex-data e))))
      (is (str/includes? (ex-message e) "aggregate antecedent is not closed"))
      (is (= :naf-not-closed (:type (first (v/check kb sentence 'CxWell))))))
    (let [rule (list 'implies
                     (list 'and (list node '?x)
                           (list 'agg/count '?n '?v
                                 (list 'and (list inRoom '?v '?x)
                                       (list earCount '?v '?e))))
                     (list out '?x '?n))
          h (v/assert kb rule 'CxWell {:direction :forward})
          meta (list 'exceptWhen (list earCount '?e 2) (sx/sentex-handle h))
          e (try (v/assert kb meta 'CxWell)
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :naf-not-closed (:type (ex-data e))))
      (is (= :naf-not-closed (:type (first (v/check kb meta 'CxWell))))))))

(tu/deftest-kb a-keyed-aggregate-is-closed-inside-an-unknown-and-an-exception
  (tu/with-terms [t p out flagged blocked guarded A B C D]
    (v/assert kb (list t A) 'CxWell)
    (is (some? (v/assert kb (list 'implies
                                  (list 'and (list t A)
                                        (list 'unknown
                                              (list 'agg/count 1 '?v
                                                    (list p A '?v '?k) '?k)))
                                  (list out A))
                         'CxWell {:direction :forward})))
    (is (v/ask? kb (list out A) 'CxWell))
    (is (some? (v/assert kb (list 'implies
                                  (list 'and (list t A)
                                        (list 'unknown
                                              (list 'agg/count 0 '?v
                                                    (list p A '?v '?k) '?k)))
                                  (list flagged A))
                         'CxWell {:direction :forward})))
    (is (not (v/ask? kb (list flagged A) 'CxWell))
        "count 0 is reached, so the unknown over it is false")
    (is (some? (v/assert kb (list 'implies
                                  (list 'and (list t A)
                                        (list 'unknown
                                              (list 'thereExists '?y
                                                    (list 'agg/count 1 '?v
                                                          (list p A '?v '?k) '?k))))
                                  (list blocked A))
                         'CxWell {:direction :forward})))
    (is (v/ask? kb (list blocked A) 'CxWell))
    (let [sentence (list 'exceptWhen
                         (list 'agg/count 2 '?w (list p A '?w '?j) '?j)
                         (list 'implies (list t A) (list guarded A)))]
      (is (some? (v/assert kb sentence 'CxWell {:direction :forward})))
      (is (empty? (v/check kb sentence 'CxWell))))
    (is (v/ask? kb (list guarded A) 'CxWell))
    (let [h1 (v/assert kb (list p A B C) 'CxWell)
          _  (v/assert kb (list p A B D) 'CxWell)]
      (is (not (v/ask? kb (list guarded A) 'CxWell))
          "two tuples match the exception and block the rule")
      (v/retract! kb h1)
      (is (v/ask? kb (list guarded A) 'CxWell))
      (is (not (v/ask? kb (list blocked A) 'CxWell))
          "count 1 is reached, so the unknown over it is false"))
    (let [rule (list 'implies (list t A) (list out A))
          h (v/assert kb rule 'CxWell {:direction :forward})
          meta (list 'exceptWhen
                     (list 'agg/count 2 '?w (list p A '?w '?j) '?j)
                     (sx/sentex-handle h))]
      (is (some? (v/assert kb meta 'CxWell)))
      (is (empty? (v/check kb meta 'CxWell))))))

(tu/deftest-kb a-rule-authored-with-var0-takes-an-exception
  (tu/with-terms [p q r pairOf linkedTo chainPair chainLink A B C]
    (let [rule (list 'implies (list p '?var0) (list q '?var0))
          sentence (list 'exceptWhen (list r '?var0) rule)]
      (is (some? (v/assert kb sentence 'CxWell {:direction :forward})))
      (is (empty? (v/check kb sentence 'CxWell))))
    (let [rule (list 'implies (list p '?var0) (list q '?var0))
          h (v/assert kb rule 'CxWell {:direction :forward})
          meta (list 'exceptWhen (list r '?var0) (sx/sentex-handle h))]
      (is (some? (v/assert kb meta 'CxWell)))
      (is (empty? (v/check kb meta 'CxWell))))
    (let [rule (list 'implies (list pairOf '?var1 '?var0) (list linkedTo '?var1 '?var0))
          sentence (list 'exceptWhen (list r '?var0) rule)]
      (is (some? (v/assert kb sentence 'CxWell {:direction :forward})))
      (is (empty? (v/check kb sentence 'CxWell))))
    (let [rule (list 'implies (list chainPair '?x '?var0) (list chainLink '?x '?var0))
          sentence (list 'exceptWhen (list r '?var0) rule)]
      (is (some? (v/assert kb sentence 'CxWell {:direction :forward})))
      (is (empty? (v/check kb sentence 'CxWell))))
    (v/assert kb (list p A) 'CxWell)
    (v/assert kb (list p B) 'CxWell)
    (v/assert kb (list r A) 'CxWell)
    (is (not (v/ask? kb (list q A) 'CxWell))
        "the exception blocks the binding of ?var0")
    (is (v/ask? kb (list q B) 'CxWell))
    (v/assert kb (list pairOf A B) 'CxWell)
    (v/assert kb (list pairOf A C) 'CxWell)
    (v/assert kb (list r B) 'CxWell)
    (is (not (v/ask? kb (list linkedTo A B) 'CxWell))
        "the cyclic varmap aligns ?var0 to the second argument")
    (is (v/ask? kb (list linkedTo A C) 'CxWell))
    (v/assert kb (list chainPair A B) 'CxWell)
    (v/assert kb (list chainPair A C) 'CxWell)
    (is (not (v/ask? kb (list chainLink A B) 'CxWell))
        "the chain rule aligns ?var0 to the second argument, not the first")
    (is (v/ask? kb (list chainLink A C) 'CxWell))))

(tu/deftest-kb a-malformed-tail-inside-a-forall-is-refused
  (tu/with-terms [node p out A]
    (let [sentence (list 'implies
                         (list 'forall '?y
                               (list 'implies
                                     (list 'and (list node '?y) (list 'agg/count 1 2))
                                     (list p '?y)))
                         (list out A))
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (= :not-well-formed (:type (first (v/check kb sentence 'CxWell))))))
    (let [sentence (list 'implies
                         (list 'forall '?y
                               (list 'implies
                                     (list 'and (list node '?y)
                                           (list 'agg/count '?n '?v (list p '?v) '. '?k))
                                     (list p '?y)))
                         (list out A))
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (= :not-well-formed (:type (first (v/check kb sentence 'CxWell))))))
    (let [sentence (list 'exceptWhen
                         (list 'unknown
                               (list 'forall '?y
                                     (list 'implies
                                           (list 'and (list node '?y) (list 'agg/count 1 2))
                                           (list p '?y))))
                         (list 'implies (list node A) (list out A)))
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (= :not-well-formed (:type (first (v/check kb sentence 'CxWell))))))))

(tu/deftest-kb a-malformed-tail-inside-a-disjunction-or-a-brave-read-is-refused
  (tu/with-terms [p q out A]
    (doseq [[label sentence] [["a short tail in an or antecedent"
                               (list 'implies
                                     (list 'or (list p A)
                                           (list 'and (list q A) (list 'agg/count 1 2)))
                                     (list out A))]
                              ["a dotted tail in an or antecedent"
                               (list 'implies
                                     (list 'or (list p A)
                                           (list 'agg/count '?n '?v (list q '?v) '. '?k))
                                     (list out A))]
                              ["a short tail under bravely"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'bravely (list 'agg/count 1 2)))
                                     (list out A))]
                              ["a short tail under cautiously in an exception"
                               (list 'exceptWhen
                                     (list 'cautiously (list 'agg/count 1 2))
                                     (list 'implies (list p A) (list out A)))]
                              ["a short tail under wrong-arity bravely"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'bravely (list 'agg/count 1 2) (list q A)))
                                     (list out A))]
                              ["a dotted tail under wrong-arity bravely"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'bravely
                                                 (list 'agg/count '?n '?v (list q '?v) '. '?k)
                                                 (list q A)))
                                     (list out A))]
                              ["a short tail under wrong-arity unknown"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'unknown (list 'agg/count 1 2) (list q A)))
                                     (list out A))]
                              ["a short tail under wrong-arity thereExists"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'thereExists '?x (list 'agg/count 1 2) (list q A)))
                                     (list out A))]
                              ["a short tail under wrong-arity forall"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'forall '?x (list 'agg/count 1 2) (list q A)))
                                     (list out A))]
                              ["a short tail under wrong-arity stored"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'stored (list 'agg/count 1 2) (list q A)))
                                     (list out A))]
                              ["a short tail under wrong-arity monotonic"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'monotonic (list 'agg/count 1 2) (list q A)))
                                     (list out A))]
                              ["a short tail under wrong-arity exists"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'exists '?x (list 'agg/count 1 2) (list q A)))
                                     (list out A))]
                              ["a short tail under wrong-arity cautiously in an exception"
                               (list 'exceptWhen
                                     (list 'cautiously (list 'agg/count 1 2) (list q A))
                                     (list 'implies (list p A) (list out A)))]
                              ["a short tail under a strength-wrapped exception query"
                               (list 'exceptWhen
                                     (list 'set/monotonic (list 'agg/count 1 2))
                                     (list 'implies (list p A) (list out A)))]
                              ["a short tail under set/oneJustificationRule"
                               (list 'set/oneJustificationRule
                                     (list 'implies
                                           (list 'and (list p A) (list 'agg/count 1 2))
                                           (list out A)))]
                              ["a short tail in a priority soft constraint consequent"
                               (list 'set/softConstraint 2
                                     (list 'implies (list p A) (list 'agg/count 1 2)))]]]
      (let [e (try (v/assert kb sentence 'CxWell {:direction :forward})
                   nil
                   (catch clojure.lang.ExceptionInfo e e))]
        (is (= :not-well-formed (:type (ex-data e))) label)
        (is (= :not-well-formed (:type (first (v/check kb sentence 'CxWell)))) label)))
    (let [h (v/assert kb (list 'implies (list p A) (list out A)) 'CxWell {:direction :forward})
          meta (list 'exceptWhen
                     (list 'cautiously (list 'agg/count 1 2) (list q A))
                     (sx/sentex-handle h))
          e (try (v/assert kb meta 'CxWell)
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (= :not-well-formed (:type (first (v/check kb meta 'CxWell))))))))

(tu/deftest-kb a-wrong-arity-quantifier-binder-is-refused
  (tu/with-terms [p q r out A]
    (doseq [[label sentence] [["forall binder holding a short aggregate"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'forall (list 'agg/count 1 2)
                                                 (list q A) (list r A)))
                                     (list out A))]
                              ["thereExists binder holding a short aggregate"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'thereExists (list 'agg/count 1 2)
                                                 (list q A) (list r A)))
                                     (list out A))]
                              ["exists binder holding a short aggregate"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'exists (list 'agg/count 1 2)
                                                 (list q A) (list r A)))
                                     (list out A))]
                              ["a vector binder holding a short aggregate"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'forall [(list 'agg/count 1 2)]
                                                 (list q A) (list r A)))
                                     (list out A))]
                              ["a forall with only a binder"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'forall (list 'agg/count 1 2)))
                                     (list out A))]
                              ["plain wrong-arity forall"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'forall '?x (list q A) (list r A)))
                                     (list out A))]
                              ["plain wrong-arity thereExists"
                               (list 'implies
                                     (list 'and (list p A) (list 'thereExists '?x))
                                     (list out A))]
                              ["plain wrong-arity exists"
                               (list 'implies
                                     (list 'and (list p A) (list 'exists '?x))
                                     (list out A))]
                              ["a wrong-arity thereExists in an exception"
                               (list 'exceptWhen
                                     (list 'thereExists (list 'agg/count 1 2)
                                           (list q A) (list r A))
                                     (list 'implies (list p A) (list out A)))]]]
      (let [e (try (v/assert kb sentence 'CxWell {:direction :forward})
                   nil
                   (catch clojure.lang.ExceptionInfo e e))]
        (is (= :not-well-formed (:type (ex-data e))) label)
        (is (= :not-well-formed (:type (first (v/check kb sentence 'CxWell)))) label)))
    (let [h (v/assert kb (list 'implies (list p A) (list out A))
                      'CxWell {:direction :forward})
          meta (list 'exceptWhen
                     (list 'forall (list 'agg/count 1 2) (list q A) (list r A))
                     (sx/sentex-handle h))
          e (try (v/assert kb meta 'CxWell)
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (= :not-well-formed (:type (first (v/check kb meta 'CxWell))))))))

;; A set/monotonic or set/inert wrapper at a misplaced formula position is refused :shape,
;; including inside an or alternative and a wrong-arity wrapper.
(tu/deftest-kb a-misplaced-strength-wrapper-is-refused-as-shape
  (tu/with-terms [p q out A]
    (doseq [[label sentence] [["set/inert around an aggregate"
                               (list 'set/inert (list 'agg/count 1 2))]
                              ["set/inert around a malformed rule"
                               (list 'set/inert (list 'implies (list p A)))]
                              ["set/monotonic in an antecedent"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'set/monotonic (list 'agg/count 1 2)))
                                     (list q A))]
                              ["a wrong-arity set/monotonic on an exception query"
                               (list 'exceptWhen
                                     (list 'set/monotonic (list 'agg/count 1 2) (list q A))
                                     (list 'implies (list p A) (list q A)))]
                              ["set/monotonic in an or antecedent"
                               (list 'implies
                                     (list 'or (list 'set/monotonic (list 'agg/count 1 2))
                                           (list p A))
                                     (list q A))]
                              ["set/monotonic in an or antecedent with a malformed rule"
                               (list 'implies
                                     (list 'or (list 'set/monotonic (list 'implies (list p A)))
                                           (list q A))
                                     (list out A))]
                              ["set/monotonic under wrong-arity bravely"
                               (list 'implies
                                     (list 'and (list p A)
                                           (list 'bravely
                                                 (list 'set/monotonic (list 'agg/count 1 2))
                                                 (list q A)))
                                     (list q A))]
                              ["set/monotonic in a priority soft constraint consequent"
                               (list 'set/softConstraint 2
                                     (list 'implies (list p '?x)
                                           (list 'set/monotonic (list q '?x))))]
                              ["set/inert in a priority soft constraint consequent"
                               (list 'set/softConstraint 2
                                     (list 'implies (list p '?x)
                                           (list 'set/inert (list q '?x))))]
                              ["set/monotonic in an asp/atMost pattern"
                               (list 'asp/atMost 2 '?x (list 'set/monotonic (list p '?x)))]
                              ["set/monotonic in an asp/atLeast pattern"
                               (list 'asp/atLeast 2 '?x (list 'set/monotonic (list p '?x)))]
                              ["set/monotonic in an asp/softAtMost pattern"
                               (list 'asp/softAtMost 2 '?x (list 'set/monotonic (list p '?x)))]
                              ["set/monotonic in an asp/atMostSum body"
                               (list 'asp/atMostSum 2 '?w '?v
                                     (list 'set/monotonic (list p '?v '?w)))]
                              ["set/monotonic in an asp/minimize body"
                               (list 'asp/minimize 1 '?w
                                     (list 'and (list p '?w)
                                           (list 'set/monotonic (list q '?w))))]]]
      (let [e (try (v/assert kb sentence 'CxWell)
                   nil
                   (catch clojure.lang.ExceptionInfo e e))]
        (is (= :shape (:type (ex-data e))) label)
        (is (= :shape (:type (first (v/check kb sentence 'CxWell)))) label)))))

(tu/deftest-kb a-nested-there-exists-binder-in-an-exception-is-refused
  (tu/with-terms [t p q out A]
    (v/assert kb (list t A) 'CxWell)
    (let [rule (list 'implies
                     (list 'and (list t A)
                           (list 'unknown
                                 (list 'thereExists '?y (list p '?y))))
                     (list out A))
          sentence (list 'exceptWhen (list q '?y) rule)
          e (try (v/assert kb sentence 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :quantifier-not-local (:type (ex-data e))))
      (is (= '[?y] (:leaked (ex-data e))))
      (is (= :quantifier-not-local (:type (first (v/check kb sentence 'CxWell))))))
    (let [rule (list 'implies
                     (list 'and (list t A)
                           (list 'unknown
                                 (list 'thereExists '?y (list p '?y))))
                     (list out A))
          h (v/assert kb rule 'CxWell {:direction :forward})
          meta (list 'exceptWhen (list q '?y) (sx/sentex-handle h))
          e (try (v/assert kb meta 'CxWell)
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :quantifier-not-local (:type (ex-data e))))
      (is (= :quantifier-not-local (:type (first (v/check kb meta 'CxWell))))))))

;; A standalone positive thereExists antecedent desugars to a rule variable, so its binder
;; may be named in an exception query.
(tu/deftest-kb a-standalone-there-exists-variable-in-an-exception-is-accepted
  (tu/with-terms [t p q out flagged A B C]
    (v/assert kb (list t A) 'CxWell)
    (let [rule (list 'implies
                     (list 'and (list t A)
                           (list 'thereExists '?y (list p '?y)))
                     (list out A))
          sentence (list 'exceptWhen (list q '?y) rule)]
      (is (some? (v/assert kb sentence 'CxWell {:direction :forward})))
      (is (empty? (v/check kb sentence 'CxWell))))
    (let [rule (list 'implies
                     (list 'and (list t A)
                           (list 'thereExists '?y (list p '?y)))
                     (list flagged A))
          h (v/assert kb rule 'CxWell {:direction :forward})
          meta (list 'exceptWhen (list q '?y) (sx/sentex-handle h))]
      (is (some? (v/assert kb meta 'CxWell)))
      (is (empty? (v/check kb meta 'CxWell))))
    (v/assert kb (list p B) 'CxWell)
    (v/assert kb (list q B) 'CxWell)
    (is (not (v/ask? kb (list out A) 'CxWell))
        "the exception blocks the binding where q holds of the binder's value")
    (is (not (v/ask? kb (list flagged A) 'CxWell)))
    (v/assert kb (list p C) 'CxWell)
    (is (v/ask? kb (list out A) 'CxWell))
    (is (v/ask? kb (list flagged A) 'CxWell))))

(tu/deftest-kb the-anonymous-wildcard-is-not-a-uniquifier
  (tu/with-terms [node inRoom earCount out Cat1 Room]
    (v/assert kb (list node Room) 'CxWell)
    (v/assert kb (list inRoom Cat1 Room) 'CxWell)
    (v/assert kb (list earCount Cat1 2) 'CxWell)
    (let [rule (list 'implies
                     (list 'and (list node '?x)
                           (list 'agg/count '?n '?v
                                 (list 'and (list inRoom '?v '?x)
                                       (list earCount '?v '_))
                                 '_))
                     (list out '?x '?n))
          e (try (v/assert kb rule 'CxWell {:direction :forward})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :not-well-formed (:type (ex-data e))))
      (is (str/includes? (ex-message e) "uniquifier"))
      (is (= :not-well-formed (:type (first (v/check kb rule 'CxWell))))))))

(tu/deftest-kb a-uniquifier-rule-is-grouped-and-maintained
  (tu/with-terms [room inRoom earCount earTotal Cat1 Cat2 Cat3 Room]
    (v/assert kb (list room Room) 'CxWell)
    (doseq [c [Cat1 Cat2]]
      (v/assert kb (list inRoom c Room) 'CxWell)
      (v/assert kb (list earCount c 2) 'CxWell))
    (v/assert kb (list 'implies
                       (list 'and (list room '?r)
                             (list 'agg/sum '?n '?e
                                   (list 'and (list inRoom '?c '?r)
                                         (list earCount '?c '?e))
                                   '?c))
                       (list earTotal '?r '?n))
              'CxWell {:direction :forward})
    (is (= 4 (one kb (list earTotal Room '?n) '?n))
        "the group variable ?r binds Room; the key ?c is local to the census")
    (v/assert kb (list inRoom Cat3 Room) 'CxWell)
    (v/assert kb (list earCount Cat3 2) 'CxWell)
    (is (= 6 (one kb (list earTotal Room '?n) '?n))
        "a third tuple re-joins the rule")
    (v/assert kb (list 'sameAs Cat1 Cat2) 'CxWell)
    (is (= 4 (one kb (list earTotal Room '?n) '?n))
        "an equality merges two keys, so two tuples become one")))

(tu/deftest-kb a-uniquifier-rule-is-maintained-on-retraction-and-defeat
  (tu/with-terms [room inRoom earCount earTotal Cat1 Cat2 Cat3 Room]
    (v/assert kb (list room Room) 'CxWell)
    (v/assert kb (list 'implies
                       (list 'and (list room '?r)
                             (list 'agg/sum '?n '?e
                                   (list 'and (list inRoom '?c '?r)
                                         (list earCount '?c '?e))
                                   '?c))
                       (list earTotal '?r '?n))
              'CxWell {:direction :forward})
    (let [h1 (v/assert kb (list inRoom Cat1 Room) 'CxWell)
          h2 (v/assert kb (list inRoom Cat2 Room) 'CxWell)]
      (v/assert kb (list earCount Cat1 2) 'CxWell)
      (v/assert kb (list earCount Cat2 2) 'CxWell)
      (is (= 4 (one kb (list earTotal Room '?n) '?n)))
      (v/retract! kb h2)
      (is (= 2 (one kb (list earTotal Room '?n) '?n)) "one tuple retracted")
      (v/retract! kb h1)
      (is (= 0 (one kb (list earTotal Room '?n) '?n)) "the sum over no tuples"))
    (let [h3 (v/assert kb (list inRoom Cat3 Room) 'CxWell {:strength :default})]
      (v/assert kb (list earCount Cat3 2) 'CxWell)
      (is (= 2 (one kb (list earTotal Room '?n) '?n)))
      (let [d (v/assert kb (list 'not (list inRoom Cat3 Room)) 'CxWell
                        {:strength :monotonic})]
        (is (not (v/believed? kb h3)))
        (is (= 0 (one kb (list earTotal Room '?n) '?n))
            "a defeated fact is not in the census")
        (v/retract! kb d)
        (is (= 2 (one kb (list earTotal Room '?n) '?n)))))))

(tu/deftest-kb two-aggregates-in-one-rule-keep-separate-tuples
  (tu/with-terms [room inRoom earCount bothTotals Cat1 Cat2 Room Room1 Room2]
    (v/assert kb (list room Room) 'CxWell)
    (v/assert kb (list inRoom Cat1 Room1) 'CxWell)
    (v/assert kb (list inRoom Cat1 Room2) 'CxWell)
    (v/assert kb (list inRoom Cat2 Room1) 'CxWell)
    (doseq [c [Cat1 Cat2]] (v/assert kb (list earCount c 2) 'CxWell))
    (v/assert kb (list 'implies
                       (list 'and (list room '?r)
                             (list 'agg/sum '?a '?e1
                                   (list 'and (list inRoom '?c1 '?r1)
                                         (list earCount '?c1 '?e1))
                                   '?c1)
                             (list 'agg/sum '?b '?e2
                                   (list 'and (list inRoom '?c2 '?r2)
                                         (list earCount '?c2 '?e2))
                                   '?c2 '?r2))
                       (list bothTotals '?r '?a '?b))
              'CxWell {:direction :forward})
    (is (v/ask? kb (list bothTotals Room 4 6) 'CxWell)
        "one key gives 4, two keys give 6, in the same rule")))

;; ---- in a rule antecedent: grouping and maintenance ----------------------

(defn- ancestor-world!
  "A DAG with `(transitive ancestorOf)` and one node per element of `edges`' union, plus
  the grouping rule.  Hands back the vocabulary the tests drive."
  [kb {:keys [node ancestorOf ancestorCount edges]}]
  (v/assert kb (list 'transitive ancestorOf) 'CxWell {:strength :monotonic})
  (doseq [n (into #{} cat edges)] (v/assert kb (list node n) 'CxWell))
  (doseq [[a b] edges] (v/assert kb (list ancestorOf a b) 'CxWell))
  (v/assert kb (list 'implies
                     (list 'and (list node '?x)
                           (list 'agg/count '?n '?a (list ancestorOf '?a '?x)))
                     (list ancestorCount '?x '?n))
            'CxWell {:direction :forward}))

(defn- counted
  "`{node -> n}` from the believed `(ancestorCount ?x ?n)` facts."
  [kb ancestorCount]
  (into {} (map (fn [sx] (let [[_ x n] (:sentence sx)] [x n])))
        (v/sentexes-matching kb (list ancestorCount '?x '?n) 'CxWell)))

(tu/deftest-kb a-transitive-ancestor-count-is-grouped-per-node
  (tu/with-terms [node ancestorOf ancestorCount A B C D E]
    ;; A -> B -> D,  A -> C -> D,  D -> E   (a diamond with a tail)
    (let [edges [[A B] [B D] [A C] [C D] [D E]]]
      (ancestor-world! kb {:node node :ancestorOf ancestorOf
                           :ancestorCount ancestorCount :edges edges})
      ;; the ancestor sets, computed independently of the engine
      (let [parents (reduce (fn [m [a b]] (update m b (fnil conj #{}) a)) {} edges)
            ancs    (fn ancs [x] (into #{} (mapcat #(conj (ancs %) %)) (parents x)))
            want    (into {} (for [n [A B C D E]] [n (count (ancs n))]))]
        (is (= {A 0 B 1 C 1 D 3 E 4} want) "the reference counts, by hand")
        (is (= want (counted kb ancestorCount))
            "one ?n per ?x — the grouping falls out of the binding discipline")))))

(tu/deftest-kb the-count-is-maintained-when-a-counted-fact-arrives-and-leaves
  (tu/with-terms [node ancestorOf ancestorCount P Q R]
    (ancestor-world! kb {:node node :ancestorOf ancestorOf
                         :ancestorCount ancestorCount :edges [[P Q]]})
    (v/assert kb (list node R) 'CxWell)
    (is (= {P 0 Q 1 R 0} (counted kb ancestorCount)) "the starting counts")
    (testing "assert: the old conclusion goes and the new one arrives"
      (let [h (v/assert kb (list ancestorOf R P) 'CxWell)]
        (is (= {P 1 Q 2 R 0} (counted kb ancestorCount))
            "R is an ancestor of P and, transitively, of Q")
        (testing "retract: and back, in the other direction"
          (v/retract! kb h)
          (is (= {P 0 Q 1 R 0} (counted kb ancestorCount))))))
    (testing "defeat: a believed (not …) withdraws the fact, so the count follows belief"
      (let [h (v/assert kb (list ancestorOf R P) 'CxWell {:strength :default})]
        (is (= {P 1 Q 2 R 0} (counted kb ancestorCount)))
        (let [d (v/assert kb (list 'not (list ancestorOf R P)) 'CxWell
                          {:strength :monotonic})]
          (is (not (v/believed? kb h)) "the stronger negation defeats the fact")
          (is (= {P 0 Q 1 R 0} (counted kb ancestorCount))
              "a defeated fact is stored but not believed, so it is not counted")
          (v/retract! kb d)
          (is (v/believed? kb h) "the fact revives...")
          (is (= {P 1 Q 2 R 0} (counted kb ancestorCount)) "...and so does the count"))))))

(tu/deftest-kb a-rule-no-aggregate-can-answer-is-refused-and-stores-nothing
  (doseq [[label build type unbound msg]
          [["a group variable no generator binds"
            (fn [{:keys [ancestorOf out]}]
              (list 'implies (list 'and (list 'agg/count '?n '?a (list ancestorOf '?a '?x)))
                    (list out '?x '?n)))
            :naf-not-closed nil "not closed"]
           ["the reduction variable named in the consequent"
            (fn [{:keys [node ancestorOf out]}]
              (list 'implies (list 'and (list node '?x)
                                   (list 'agg/count '?n '?a (list ancestorOf '?a '?x)))
                    (list out '?x '?a)))
            :quantifier-not-local nil nil]
           ["a constant in the reduction slot"
            (fn [{:keys [childOf out Team]}]
              (list 'implies (list 'and (list childOf Team '?s)
                                   (list 'agg/count '?n 7 (list childOf Team 7)))
                    (list out Team '?n)))
            :not-well-formed nil "not a variable"]
           ["a uniquifier that is not a variable"
            (fn [{:keys [childOf out Team]}]
              (list 'implies (list 'and (list childOf Team '?s)
                                   (list 'agg/count '?n '?c (list childOf Team '?c) Team))
                    (list out Team '?n)))
            :not-well-formed nil "uniquifier"]
           ["a uniquifier naming the output variable"
            (fn [{:keys [childOf out Team]}]
              (list 'implies (list 'and (list childOf Team '?s)
                                   (list 'agg/count '?n '?c (list childOf Team '?c) '?n))
                    (list out Team '?n)))
            :not-well-formed nil "uniquifier"]
           ["a uniquifier variable nothing binds"
            (fn [{:keys [node ancestorOf out]}]
              (list 'implies (list 'and (list node '?x)
                                   (list 'agg/count '?n '?a (list ancestorOf '?a '?x) '?k))
                    (list out '?x '?n)))
            :naf-not-closed '[?k] "no conjunct of it binds"]
           ["a uniquifier written as a list"
            (fn [{:keys [childOf out Team]}]
              (list 'implies (list 'and (list childOf Team '?s)
                                   (list 'agg/count '?n '?c (list childOf Team '?c)
                                         (list '?k1 '?k2)))
                    (list out Team '?n)))
            :not-well-formed nil "uniquifier"]
           ["a compound trailing argument"
            (fn [{:keys [childOf out Team]}]
              (list 'implies (list 'and (list childOf Team '?s)
                                   (list 'agg/count '?n '?c (list childOf Team '?c)
                                         (list 'PairFn '?c)))
                    (list out Team '?n)))
            :not-well-formed nil "uniquifier"]
           ["a uniquifier named only in the consequent"
            (fn [{:keys [childOf out Team]}]
              (list 'implies (list 'and (list childOf Team '?s)
                                   (list 'agg/count '?n '?c (list childOf Team '?c) '?k))
                    (list out Team '?k)))
            :quantifier-not-local nil "uniquifier"]
           ["a dotted uniquifier tail"
            (fn [{:keys [childOf out Team]}]
              (list 'implies (list 'and (list childOf Team '?s)
                                   (list 'agg/count '?n '?c (list childOf Team '?c) '. '?k))
                    (list out Team '?n)))
            :not-well-formed nil "dotted rest"]
           ["an aggregate shorter than its three arguments"
            (fn [{:keys [node out]}]
              (list 'implies (list 'and (list node '?x)
                                   (list 'agg/count '?n '?a))
                    (list out '?x '?n)))
            :not-well-formed nil "takes (?n ?v body)"]
           ["a disjunctive census body"
            (fn [{:keys [node childOf flagged out]}]
              (list 'implies (list 'and (list node '?x)
                                   (list 'agg/count '?n '?c (list 'or (list childOf '?x '?c)
                                                                  (list flagged '?c))))
                    (list out '?x '?n)))
            :not-well-formed nil "counted twice"]
           ["a comparison written above the count it reads"
            (fn [{:keys [node childOf flagged]}]
              (list 'implies (list 'and (list node '?x)
                                   (list 'lessThan 2 '?n)
                                   (list 'agg/count '?n '?c (list childOf '?x '?c)))
                    (list flagged '?x)))
            :naf-not-closed '[?n] nil]
           ["a computed literal reading what nothing writes"
            (fn [{:keys [node flagged]}]
              (list 'implies (list 'and (list node '?x) (list 'lessThan 2 '?n))
                    (list flagged '?x)))
            :naf-not-closed '[?n] nil]
           ["a count over what the rule concludes"
            (fn [{:keys [node flagged]}]
              (list 'implies (list 'and (list node '?x)
                                   (list 'agg/count '?n '?a (list flagged '?a)))
                    (list flagged '?x)))
            :not-stratified nil nil]
           ["a cycle through a census body's second conjunct"
            (fn [{:keys [node childOf flagged]}]
              (list 'implies (list 'and (list node '?x)
                                   (list 'agg/count '?n '?a (list 'and (list childOf '?x '?a)
                                                                  (list flagged '?a))))
                    (list flagged '?x)))
            :not-stratified nil nil]]]
    (testing label
      (tu/with-terms [node ancestorOf childOf flagged out Team]
        (let [before (v/sentex-count kb)
              e (try (v/assert kb (build {:node node :ancestorOf ancestorOf :childOf childOf
                                          :flagged flagged :out out :Team Team})
                               'CxWell {:direction :forward})
                     nil
                     (catch clojure.lang.ExceptionInfo e e))]
          (is (= type (:type (ex-data e))))
          (when unbound (is (= unbound (:unbound (ex-data e)))))
          (when msg (is (str/includes? (ex-message e) msg)))
          (is (= before (v/sentex-count kb)) "a refused rule stores nothing"))))))

;; ---- the census body is joined -------------------------------------------

(defn- sleepy-house!
  "Bob, three children, two of them asleep, and a sleeping stranger who is nobody's
  child.  Read conjunct by conjunct the count would be three children or three
  sleepers; joined it is two."
  [kb {:keys [person childOf asleep Bob Kid1 Kid2 Kid3 Stranger]}]
  (v/assert kb (list person Bob) 'CxWell)
  (doseq [k [Kid1 Kid2 Kid3]] (v/assert kb (list childOf Bob k) 'CxWell))
  (v/assert kb (list asleep Kid1) 'CxWell)
  (v/assert kb (list asleep Stranger) 'CxWell)
  (v/assert kb (list asleep Kid2) 'CxWell))

(defn- asleep-children
  "The census `(agg/count ?n ?c (and (childOf ?x ?c) (asleep ?c)))`, for `?x`."
  [childOf asleep x]
  (list 'agg/count '?n '?c (list 'and (list childOf x '?c) (list asleep '?c))))

(tu/deftest-kb how-many-of-bob-s-children-are-asleep
  (tu/with-terms [person childOf asleep Bob Kid1 Kid2 Kid3 Stranger]
    (sleepy-house! kb {:person person :childOf childOf :asleep asleep :Bob Bob
                       :Kid1 Kid1 :Kid2 Kid2 :Kid3 Kid3 :Stranger Stranger})
    (is (= 2 (one kb (asleep-children childOf asleep Bob) '?n))
        "two — not the three children, and not the three who are asleep")
    (testing "and the conjuncts are joined rather than read flat"
      (is (= 3 (one kb (list 'agg/count '?n '?c (list childOf Bob '?c)) '?n)))
      (is (= 3 (one kb (list 'agg/count '?n '?c (list asleep '?c)) '?n))))))

(defn- restful!
  "The rule *a parent with more than one sleeping child is restful*, over the joined
  census."
  [kb {:keys [person childOf asleep restful]}]
  (v/assert kb (list 'implies
                     (list 'and (list person '?x)
                           (asleep-children childOf asleep '?x)
                           (list 'lessThan 1 '?n))
                     (list restful '?x))
            'CxWell {:direction :forward}))

(tu/deftest-kb a-child-waking-lowers-the-joined-count-and-withdraws-the-firing
  (tu/with-terms [person childOf asleep restful Bob Kid1 Kid2 Kid3 Stranger]
    (let [world {:person person :childOf childOf :asleep asleep :Bob Bob
                 :Kid1 Kid1 :Kid2 Kid2 :Kid3 Kid3 :Stranger Stranger}]
      (restful! kb (assoc world :restful restful))
      (sleepy-house! kb world)
      (is (v/ask? kb (list restful Bob) 'CxWell)
          "two of Bob's children are asleep, so the rule fires")
      (testing "a child wakes: the count falls to one and the conclusion goes with it"
        (let [awake (v/assert kb (list 'not (list asleep Kid2)) 'CxWell
                              {:strength :monotonic})]
          (is (= 1 (one kb (asleep-children childOf asleep Bob) '?n))
              "the second conjunct's predicate is watched, so the census is re-taken")
          (is (not (v/ask? kb (list restful Bob) 'CxWell)))
          (is (nil? (v/handle-of kb (list restful Bob) 'CxWell))
              "withdrawn, not merely disbelieved")
          (testing "and retracting the waking restores both"
            (v/retract! kb awake)
            (is (= 2 (one kb (asleep-children childOf asleep Bob) '?n)))
            (is (v/ask? kb (list restful Bob) 'CxWell))))))))

(tu/deftest-kb the-joined-census-reads-the-same-in-either-arrival-order
  ;; each arm gets its own cast, so the second reads a baseline the first did not move
  (doseq [[label rule-first?] [["rule first" true] ["facts first" false]]]
    (testing label
      (tu/with-terms [person childOf asleep restful Bob Kid1 Kid2 Kid3 Stranger]
        (let [world  {:person person :childOf childOf :asleep asleep :Bob Bob
                      :Kid1 Kid1 :Kid2 Kid2 :Kid3 Kid3 :Stranger Stranger}
              rule!  #(restful! kb (assoc world :restful restful))
              facts! #(sleepy-house! kb world)]
          (if rule-first? (do (rule!) (facts!)) (do (facts!) (rule!)))
          (is (= 2 (one kb (asleep-children childOf asleep Bob) '?n)))
          (is (v/ask? kb (list restful Bob) 'CxWell)))))))

(defn- denied-census
  "The counts `(awakeCount H ?n)` reads after the `steps` in order and the retraction of
  the step `gone` (nil for none), for a rule counting the children `?c` of `H` with
  `(not (sleepsIn ?c Bed))`.  The denial of `K1` comes from a `negates` declaration and a
  tuple of the other side, or under `:separation` from a `disjoint` and a membership of
  the separated type; `K2` is denied nothing."
  [kb kind steps gone]
  (tu/with-terms [household childIn sleepsIn awakeIn sleeper waker awakeCount H K1 K2 Bed CxS]
    (v/assert kb (list 'genlCx CxS 'CxUniverse) 'CxUniverse)
    (doseq [s [(list household H) (list childIn H K1) (list childIn H K2)]] (v/assert kb s CxS))
    (let [neg (case kind
                :negates    (list 'not (list sleepsIn '?c Bed))
                :separation (list 'not (list sleeper '?c)))
          op  {:declare #(v/assert kb (case kind
                                        :negates    (list 'negates sleepsIn awakeIn)
                                        :separation (list 'disjoint sleeper waker))
                                   CxS)
               :deny    #(v/assert kb (case kind
                                        :negates    (list awakeIn K1 Bed)
                                        :separation (list waker K1))
                                   CxS)
               :rule    #(v/assert kb (list 'implies
                                            (list 'and (list household '?x)
                                                  (list 'agg/count '?n '?c
                                                        (list 'and (list childIn '?x '?c) neg)))
                                            (list awakeCount '?x '?n))
                                   CxS {:direction :forward})}
          hs  (into {} (map (fn [s] [s ((op s))])) steps)]
      (when gone (v/retract! kb (hs gone)))
      (set (map '?n (v/ask kb (list awakeCount H '?n) CxS))))))

(defn- denied-census-agrees!
  "For each of `orders` of `denied-census`'s steps, under each kind, assert that the count
  after the order, and after retracting the declaration or the denying fact, is 1 exactly
  while both are stored, and equals a fresh load of the final state with the rule asserted
  last.  The declaration and the denying fact are re-check keys of the census body, so
  each arriving or leaving after the rule re-takes the count."
  [kb orders]
  (doseq [kind  [:negates :separation]
          :let  [fresh (memoize #(denied-census kb kind (filterv % [:declare :deny :rule]) nil))]
          order orders
          gone  [nil :declare :deny]
          :let  [final (disj (set order) gone)]]
    (is (= #{(if (and (final :declare) (final :deny)) 1 0)} (fresh final)
           (denied-census kb kind order gone))
        (pr-str kind order gone))))

(tu/deftest-kb a-negated-census-conjunct-a-declaration-denies-reads-alike-in-sampled-orders
  ;; the `:default` twin of the walk below: the rule last, between, and first
  (denied-census-agrees! kb [[:declare :deny :rule] [:declare :rule :deny] [:rule :deny :declare]]))

(tu/deftest-kb ^:slow a-negated-census-conjunct-a-declaration-denies-reads-alike-in-every-order
  (denied-census-agrees! kb (oi/permutations [:declare :deny :rule])))

(tu/deftest-kb a-sum-joins-its-census-over-a-variable-local-to-the-body
  ;; `?p` is local to the census; the weights differ, since the sum is of distinct values
  (tu/with-terms [carries weightOf Bob Parcel1 Parcel2 Parcel3 Crate]
    (doseq [p [Parcel1 Parcel2 Parcel3]] (v/assert kb (list carries Bob p) 'CxWell))
    (doseq [[p w] [[Parcel1 2] [Parcel2 3] [Parcel3 5] [Crate 7]]]
      (v/assert kb (list weightOf p w) 'CxWell))
    (let [g (list 'agg/sum '?n '?w (list 'and (list carries Bob '?p)
                                         (list weightOf '?p '?w)))]
      (is (= 10 (one kb g '?n))
          "the parcels Bob carries — the crate he does not is not in the join"))))

;; ---- where the census is taken -------------------------------------------

(defn- counts-by-context
  [kb childCount]
  (into {} (map (fn [sx] [(:context sx) (nth (:sentence sx) 2)]))
        (v/sentexes-matching kb (list childCount '?x '?n) '?ctx)))

(defn- two-contexts!
  "`Left` and `Right` under `Root`, and the counting rule in `Root`."
  [kb {:keys [person childOf childCount Root Left Right]}]
  (doseq [c [Left Right]]
    (v/assert kb (list 'genlCx c Root) 'CxUniverse {:strength :monotonic}))
  (v/assert kb (list 'implies
                     (list 'and (list person '?x)
                           (list 'agg/count '?n '?c (list childOf '?x '?c)))
                     (list childCount '?x '?n))
            Root {:direction :forward}))

(tu/deftest-kb each-context-counts-what-it-sees-and-the-aggregate-does-not-place
  (tu/with-terms [person childOf childCount Ann CxRoot CxLeft CxRight]
    (let [world {:person person :childOf childOf :childCount childCount
                 :Root CxRoot :Left CxLeft :Right CxRight}]
      (two-contexts! kb world)
      (v/assert kb (list childOf Ann 'C1) CxLeft)
      (v/assert kb (list childOf Ann 'C2) CxLeft)
      (v/assert kb (list childOf Ann 'C3) CxRight)
      (testing "grouped on a fact only the root holds, the census is the root's"
        (v/assert kb (list person Ann) CxRoot)
        (is (= {CxRoot 0} (counts-by-context kb childCount))
            (str "the counted facts live below the placement, and the aggregate names no"
                 " handle — so it cannot pull the conclusion down to them")))
      (testing "grouped in each child, one firing per context with its own count"
        (v/assert kb (list person Ann) CxLeft)
        (v/assert kb (list person Ann) CxRight)
        (is (= {CxRoot 0 CxLeft 2 CxRight 1}
               (counts-by-context kb childCount))
            "one rule, three contexts, three answers")))))

(tu/deftest-kb the-counted-facts-are-not-in-the-justification
  ;; retraction reaches the conclusion through the re-check index, since no counted
  ;; fact is an antecedent of the firing
  (tu/with-terms [person childOf childCount Ann CxRoot CxLeft CxRight]
    (two-contexts! kb {:person person :childOf childOf :childCount childCount
                       :Root CxRoot :Left CxLeft :Right CxRight})
    (v/assert kb (list person Ann) CxLeft)
    (v/assert kb (list childOf Ann 'C1) CxLeft)
    (let [h2 (v/assert kb (list childOf Ann 'C2) CxLeft)]
      (is (= {CxLeft 2} (counts-by-context kb childCount)))
      (let [h    (v/handle-of kb (list childCount Ann 2) CxLeft)
            why  (tu/why-root kb h)
            cited (into #{} (map :sentence)
                        (mapcat :because (:support why)))]
        (is (= #{(list person Ann) (list 'genlCx CxLeft CxRoot)} cited)
            "the grouping fact and the edge the placement saw the rule over — no child is named")
        (is (not (contains? cited (list childOf Ann 'C1)))))
      (testing "and retracting a counted fact moves the count regardless"
        (v/retract! kb h2)
        (is (= {CxLeft 1} (counts-by-context kb childCount)))))))

;; ---- comparing a count ---------------------------------------------------

(defn- family!
  "Two people, one with three children and one with one."
  [kb {:keys [person childOf Ann Bob]}]
  (doseq [p [Ann Bob]] (v/assert kb (list person p) 'CxWell))
  (doseq [c ['C1 'C2 'C3]] (v/assert kb (list childOf Ann c) 'CxWell))
  (v/assert kb (list childOf Bob 'B1) 'CxWell))

(defn- holders
  "The individuals a unary conclusion is believed of."
  [kb pred]
  (into #{} (map (comp second :sentence)) (v/sentexes-matching kb (list pred '?x) 'CxWell)))

(tu/deftest-kb a-person-with-more-than-two-children
  (tu/with-terms [person childOf large_family Ann Bob]
    (let [world {:person person :childOf childOf :Ann Ann :Bob Bob}]
      (family! kb world)
      (v/assert kb (list 'implies
                         (list 'and (list person '?x)
                               (list 'agg/count '?n '?c (list childOf '?x '?c))
                               (list 'lessThan 2 '?n))
                         (list large_family '?x))
                'CxWell {:direction :forward})
      (is (= #{Ann} (holders kb large_family))
          "three children clears the bar and one does not")
      (testing "and the comparison is maintained against the count, both ways"
        (let [h1 (v/assert kb (list childOf Bob 'B2) 'CxWell)
              h2 (v/assert kb (list childOf Bob 'B3) 'CxWell)]
          (is (= #{Ann Bob} (holders kb large_family))
              "Bob crosses the threshold with no fact naming the conclusion")
          (v/retract! kb h2)
          (is (= #{Ann} (holders kb large_family))
              "and falls back below it — the firing rested on a count that moved")
          (v/retract! kb h1))))))

(tu/deftest-kb a-backward-only-rule-answers-a-compared-count-the-same-way
  ;; a `set/backwardRule` never fires forward, so only a backward chainer answers it
  (tu/with-terms [person childOf large_family Ann Bob]
    (family! kb {:person person :childOf childOf :Ann Ann :Bob Bob})
    (v/assert kb (list 'set/backwardRule
                       (list 'implies
                             (list 'and (list person '?x)
                                   (list 'agg/count '?n '?c (list childOf '?x '?c))
                                   (list 'lessThan 2 '?n))
                             (list large_family '?x)))
              'CxWell)
    (is (empty? (holders kb large_family)) "nothing is stored — it never fires forward")
    (is (v/query? kb (list large_family Ann) 'CxWell {:max-depth 2}))
    (is (not (v/query? kb (list large_family Bob) 'CxWell {:max-depth 2})))))

(tu/deftest-kb forward-and-backward-agree-about-a-compared-count
  (tu/with-terms [person childOf large_family Ann Bob]
    (family! kb {:person person :childOf childOf :Ann Ann :Bob Bob})
    (v/assert kb (list 'implies
                       (list 'and (list person '?x)
                             (list 'agg/count '?n '?c (list childOf '?x '?c))
                             (list 'lessThan 2 '?n))
                       (list large_family '?x))
              'CxWell {:direction :forward})
    (is (= #{Ann} (holders kb large_family))            "forward")
    (is (v/ask? kb (list large_family Ann) 'CxWell)        "ask, yes")
    (is (not (v/ask? kb (list large_family Bob) 'CxWell))  "ask, no")
    (is (seq (v/prove kb (list large_family Ann) 'CxWell)) "prove, yes")
    (is (empty? (v/prove kb (list large_family Bob) 'CxWell)) "prove, no")))

(tu/deftest-kb a-computed-literal-carries-a-later-one-along-with-it
  ;; the chain is aggregate -> evaluate -> comparison: `?d` is written by a literal that
  ;; is itself downstream of the count, so it moves to the placement phase too
  (tu/with-terms [person childOf roomFor Ann Bob]
    (family! kb {:person person :childOf childOf :Ann Ann :Bob Bob})
    (v/assert kb (list 'implies
                       (list 'and (list person '?x)
                             (list 'agg/count '?n '?c (list childOf '?x '?c))
                             (list 'evaluate '?d (list '+ '?n 1))
                             (list 'lessThan 3 '?d))
                       (list roomFor '?x '?d))
              'CxWell {:direction :forward})
    (is (= [(list roomFor Ann 4)]
           (map :sentence (v/sentexes-matching kb (list roomFor '?x '?d) 'CxWell)))
        "?d reaches the consequent, and the comparison on it decides the firing")))

(tu/deftest-kb an-unknown-may-read-a-count
  (tu/with-terms [person childOf banned allowed Ann Bob]
    (family! kb {:person person :childOf childOf :Ann Ann :Bob Bob})
    (v/assert kb (list 'implies
                       (list 'and (list person '?x)
                             (list 'agg/count '?n '?c (list childOf '?x '?c))
                             (list 'unknown (list banned '?n)))
                       (list allowed '?x))
              'CxWell {:direction :forward})
    (is (= #{Ann Bob} (holders kb allowed)) "nothing is banned yet")
    (let [h (v/assert kb (list banned 3) 'CxWell)]
      (is (= #{Bob} (holders kb allowed))
          "banning the count Ann's group has withdraws her conclusion")
      (v/retract! kb h))
    (is (= #{Ann Bob} (holders kb allowed)) "and gives it back")))

;; ---- the cost tier names the work ----------------------------------------

(tu/deftest-kb a-lookup-budget-drops-the-aggregate-and-compute-admits-it
  (tu/with-terms [scoreOf Team]
    (extent! kb scoreOf Team [1 2 3])
    (let [g (list 'agg/count '?n '?v (list scoreOf Team '?v))]
      (is (empty? (:results (v/ask-within kb g 'CxWell {:max-cost :lookup})))
          "a reduction must exhaust the body, which :lookup does not buy")
      (is (= 1 (count (:results (v/ask-within kb g 'CxWell {:max-cost :compute}))))
          ":compute is the tier it declares, and it runs there"))))

;; ---- nothing is stored ---------------------------------------------------

(tu/deftest-kb asking-an-aggregate-stores-nothing-and-creates-no-node
  (tu/with-terms [scoreOf Team]
    (extent! kb scoreOf Team [1 2])
    (let [sentexes (tu/sentex-ids kb)
          justs    (tu/justification-ids kb)]
      (doseq [f (keys sx/aggregate-functors)]
        (v/ask kb (list f '?n '?v (list scoreOf Team '?v)) 'CxWell))
      (is (= sentexes (tu/sentex-ids kb)) "no sentex — a count is recomputed, never cached")
      (is (= justs (tu/justification-ids kb)) "and no justification"))))

;; ---- every chainer reaches it -------------------------------------------

(tu/deftest-kb the-backward-chainers-answer-an-aggregate-too
  (tu/with-terms [scoreOf Team]
    (extent! kb scoreOf Team [4 5 6])
    (let [g (list 'agg/count '?n '?v (list scoreOf Team '?v))]
      (is (= [3] (map '?n (v/prove kb g 'CxWell))) "prove")
      (is (= [3] (map '?n (v/ask kb g 'CxWell))) "ask"))))

(tu/deftest-kb a-backward-rule-may-join-on-a-count
  (tu/with-terms [scoreOf Team squad tallied]
    (extent! kb scoreOf Team [1 2])
    (v/assert kb (list squad Team) 'CxWell)
    (v/assert kb (list 'set/backwardRule
                       (list 'implies
                             (list 'and (list squad '?t)
                                   (list 'agg/count '?n '?v (list scoreOf '?t '?v)))
                             (list tallied '?t '?n)))
              'CxWell)
    (is (= [2] (map '?n (v/query kb (list tallied Team '?n) 'CxWell {:max-depth 2})))
        "a rule expansion discharges the aggregate through the registry like any other literal")))

(tu/deftest-kb one-edit-and-n-asserts-reach-the-same-counts
  ;; `lein bench-aggchain` times the batch against one assert at a time
  (tu/with-terms [node ancestorOf ancestorCount A B C D]
    (let [edges [[A B] [B C] [C D]]]
      (ancestor-world! kb {:node node :ancestorOf ancestorOf
                           :ancestorCount ancestorCount :edges edges})
      (let [one-at-a-time (counted kb ancestorCount)]
        (doseq [[a b] edges] (v/retract! kb (v/handle-of kb (list ancestorOf a b) 'CxWell)))
        (is (= {A 0 B 0 C 0 D 0} (counted kb ancestorCount)) "back to an empty relation")
        (v/edit! kb {:add (mapv (fn [[a b]] [(list ancestorOf a b) 'CxWell]) edges)})
        (is (= one-at-a-time (counted kb ancestorCount))
            "the batch settles once and reaches the identical counts")))))

(tu/deftest-kb a-firing-a-moved-count-withdraws-leaves-no-refusal-in-either-arrival-order
  ;; the edit lands `(item Ann)` first, so the zero count fires and the settle withdraws
  ;; the firing once the counted fact lands beside it
  (tu/with-terms [item valueOf lacking Ann]
    (let [rh     (v/assert kb (list 'set/forwardRule
                                    (list 'implies
                                          (list 'and (list item '?o)
                                                (list 'agg/count 0 '?v (list valueOf '?o '?v)))
                                          (list lacking '?o)))
                           'CxWell)
          row    #(some (fn [r] (when (= rh (:rule r)) (select-keys r [:placed :refused :status])))
                        (v/chain-report kb))
          facts  [[(list item Ann) 'CxWell] [(list valueOf Ann 1) 'CxWell]]]
      (v/edit! kb {:add facts})
      (let [batched (row)]
        (doseq [[s c] facts] (v/retract! kb (v/handle-of kb s c)))
        (v/edit! kb {:add (vec (reverse facts))})
        (is (= {:placed 0 :refused 0 :status :silent} batched (row))
            "the withdrawn firing is not in the refusal record"))
      (v/retract! kb (v/handle-of kb (list valueOf Ann 1) 'CxWell))
      (is (v/believed? kb (v/handle-of kb (list lacking Ann) 'CxWell))
          "the count falling back to zero fires the rule"))))

;; ---- the index is derived, so a rebuild must restore the maintenance ----

(tu/deftest-kb reindex-rebuilds-the-re-check-posting-an-aggregate-rule-needs
  (tu/with-terms [node ancestorOf ancestorCount P Q R]
    (ancestor-world! kb {:node node :ancestorOf ancestorOf
                         :ancestorCount ancestorCount :edges [[P Q]]})
    (v/assert kb (list node R) 'CxWell)
    (v/reindex kb)
    (is (= {P 0 Q 1 R 0} (counted kb ancestorCount)) "the conclusions survive the rebuild")
    (let [h (v/assert kb (list ancestorOf R P) 'CxWell)]
      (is (= {P 1 Q 2 R 0} (counted kb ancestorCount))
          "and the count still moves — the posting came back")
      (v/retract! kb h)
      (is (= {P 0 Q 1 R 0} (counted kb ancestorCount))))))

;; ---- an aggregate under unknown ------------------------------------------

(tu/deftest-kb an-aggregate-under-unknown-works-because-both-are-level-6
  (tu/with-terms [scoreOf Team]
    (extent! kb scoreOf Team [1 2])
    (is (v/ask? kb (list 'unknown (list 'agg/count 9 '?v (list scoreOf Team '?v)))
                'CxWell)
        "the count is not 9, so the check fails, so the unknown holds")
    (is (not (v/ask? kb (list 'unknown (list 'agg/count 2 '?v (list scoreOf Team '?v)))
                     'CxWell))
        "the count *is* 2, so the check holds, so the unknown does not")))

(tu/deftest-kb an-unknown-over-aggregate-rechecks-on-the-body-s-predicate
  ;; the re-check key is the body's functor, since no fact carries `agg/count`
  (tu/with-terms [childOf soloChildIn Ana Bo Cy]
    (v/assert kb (list 'implies
                       (list 'and (list childOf '?c '?x)
                             (list 'unknown (list 'agg/count 2 '?v (list childOf '?v '?x))))
                       (list soloChildIn '?x))
              'CxWell {:direction :forward})
    (v/assert kb (list childOf Bo Ana) 'CxWell)
    (is (v/ask? kb (list soloChildIn Ana) 'CxWell)
        "one child: the count is not 2, the unknown holds, the rule concludes")
    (v/assert kb (list childOf Cy Ana) 'CxWell)
    (is (not (v/ask? kb (list soloChildIn Ana) 'CxWell))
        "two children: the arriving fact re-checks the rule and the conclusion is
        withdrawn, rather than kept on the census it was drawn at")))

(tu/deftest-kb an-unknown-over-aggregate-is-released-by-an-arrival-on-the-census-alone
  ;; the generator is `person`, so only the re-check can re-derive the conclusion when a
  ;; third child makes the count not 2 again (`rules/arrival-releasable?`)
  (tu/with-terms [person childOf twoless Ana Bo Cy Di]
    (v/assert kb (list 'implies
                       (list 'and (list person '?x)
                             (list 'unknown (list 'agg/count 2 '?v (list childOf '?v '?x))))
                       (list twoless '?x))
              'CxWell {:direction :forward})
    (v/assert kb (list person Ana) 'CxWell)
    (v/assert kb (list childOf Bo Ana) 'CxWell)
    (v/assert kb (list childOf Cy Ana) 'CxWell)
    (is (not (v/ask? kb (list twoless Ana) 'CxWell)) "two children: blocked")
    (v/assert kb (list childOf Di Ana) 'CxWell)
    (is (v/ask? kb (list twoless Ana) 'CxWell) "three children: released")))

;; ---- what level 6 does and does not reach --------------------------------

(tu/deftest-kb a-forward-derived-fact-is-counted
  (tu/with-terms [raw cooked burnt]
    (v/assert kb (list 'implies (list 'and (list raw '?x)) (list cooked '?x)) 'CxWell {:direction :forward})
    (doseq [n [1 2 3]] (v/assert kb (list raw (list 'DishFn n)) 'CxWell))
    (is (= 3 (one kb (list 'agg/count '?n '?v (list cooked '?v)) '?n))
        "nobody asserted a single (cooked …) and all three are counted")
    (is (= 0 (one kb (list 'agg/count '?n '?v (list burnt '?v)) '?n))
        "and a predicate nothing derives counts nothing, rather than failing")))

(tu/deftest-kb a-backward-only-conclusion-is-not-counted
  (tu/with-terms [raw cooked]
    (v/assert kb (list 'set/backwardRule
                       (list 'implies (list 'and (list raw '?x)) (list cooked '?x)))
              'CxWell)
    (doseq [n [1 2 3]] (v/assert kb (list raw (list 'DishFn n)) 'CxWell))
    (is (v/query? kb (list cooked '(DishFn 1)) 'CxWell {:max-depth 2})
        "backward chaining answers it goal by goal...")
    (is (= 0 (one kb (list 'agg/count '?n '?v (list cooked '?v)) '?n))
        "...but an aggregate body runs the registry, which expands no rule, so the
         census is empty")))

;; ---- the aggregate cannot outrun its binders, however it is written ------

(tu/deftest-kb writing-the-aggregate-first-does-not-run-it-first
  (tu/with-terms [node ancestorOf ancestorCount A B C]
    (v/assert kb (list 'transitive ancestorOf) 'CxWell {:strength :monotonic})
    (doseq [n [A B C]] (v/assert kb (list node n) 'CxWell))
    (v/assert kb (list ancestorOf A B) 'CxWell)
    (v/assert kb (list ancestorOf B C) 'CxWell)
    (v/assert kb (list 'implies
                       (list 'and
                             (list 'agg/count '?n '?a (list ancestorOf '?a '?x))
                             (list node '?x))
                       (list ancestorCount '?x '?n))
              'CxWell {:direction :forward})
    (is (= {A 0 B 1 C 2} (counted kb ancestorCount))
        "grouped per node, exactly as if the generator had been written first")))

;; ---- order independence --------------------------------------------------

(tu/deftest-kb the-keyed-tuple-count-does-not-depend-on-the-order-the-facts-arrived
  (let [answers
        (for [perm (tu/permutations [[:a 2] [:b 2] [:c 2]])]
          (tu/with-terms [inRoom earCount Cat1 Cat2 Cat3 Room]
            (let [term {:a Cat1 :b Cat2 :c Cat3}]
              (doseq [[k v] perm]
                (v/assert kb (list inRoom (term k) Room) 'CxWell)
                (v/assert kb (list earCount (term k) v) 'CxWell))
              (let [body (list 'and (list inRoom '?c Room) (list earCount '?c '?e))]
                [(one kb (list 'agg/count '?n '?e body '?c) '?n)
                 (one kb (list 'agg/sum '?n '?e body '?c) '?n)]))))]
    (is (= 6 (count answers)) "every permutation of the three cats")
    (is (= 1 (count (distinct answers)))
        (str "one answer, whatever the order — got " (pr-str (distinct answers))))
    (is (= [3 6] (first answers)))))

(tu/deftest-kb the-counts-do-not-depend-on-the-order-the-facts-arrived
  ;; each ordering gets its own cast, so the answer is keyed by the node's role
  (let [answers
        (for [perm (tu/permutations [[:a :b] [:b :c] [:c :d] [:a :d]])]
          (tu/with-terms [node ancestorOf ancestorCount A B C D]
            (let [term  {:a A :b B :c C :d D}
                  role  (into {} (map (fn [[k v]] [v k])) term)
                  edges (mapv (fn [[x y]] [(term x) (term y)]) perm)]
              (ancestor-world! kb {:node node :ancestorOf ancestorOf
                                   :ancestorCount ancestorCount :edges edges})
              (into {} (map (fn [[t n]] [(role t) n])) (counted kb ancestorCount)))))]
    (is (= 24 (count answers)) "every permutation of the four edges")
    (is (= 1 (count (distinct answers)))
        (str "one answer, whatever the order — got " (pr-str (distinct answers))))
    (is (= {:a 0 :b 1 :c 2 :d 3} (first answers)))))

(defn- cats-in-room!
  [kb reading reify?]
  (tu/with-terms [cat manx inRoom tailOf tailCount TailFn Cat1 Cat2 Cat3 Room Stripe]
    (let [census (list 'agg/count '?n '?t (list 'and (list inRoom '?c Room) (list tailOf '?c '?t)))
          check! (fn [n]
                   ;; The stored-only run never asks a goal that could refresh the census.
                   (is (= [(list tailCount Room n)]
                          (mapv :sentence (v/sentexes-matching kb (list tailCount Room '?n) 'CxWell))))
                   (when (= reading :also-ask)
                     (is (= n (one kb census '?n)))))]
      (when reify?
        (v/assert kb (list 'reifiable_function TailFn) 'CxUniverse))
      (v/assert kb (tu/except-rule (list manx '?c) [(list cat '?c)]
                                   (list tailOf '?c (list TailFn '?c))) 'CxWell)
      (v/assert kb (tu/fwd [census] (list tailCount Room '?n)) 'CxWell)
      (doseq [c [Cat1 Cat2 Cat3]]
        (v/assert kb (list cat c) 'CxWell)
        (v/assert kb (list inRoom c Room) 'CxWell))
      (check! 3)
      {:check! check!
       :exception (list manx Cat2)
       :exact (list tailOf Cat2 (list TailFn Cat2))
       :named (list tailOf Cat2 Stripe)
       :tails #(mapv (comp last :sentence)
                     (v/sentexes-matching kb (list tailOf Cat2 '?t) 'CxWell))})))

(tu/deftest-kb a-tail-observed-before-the-exception-outlives-the-default
  (doseq [reading [:stored-only :also-ask]]
    (testing reading
      (let [{:keys [check! exception exact]} (cats-in-room! kb reading false)
            observation (v/assert kb exact 'CxWell)]
        (check! 3)
        (v/assert kb exception 'CxWell)
        (check! 3)
        (v/retract! kb observation)
        (check! 2)))))

(tu/deftest-kb a-tail-observed-after-the-exception-counts-until-withdrawn
  (doseq [reading [:stored-only :also-ask]]
    (testing reading
      (let [{:keys [check! exception exact]} (cats-in-room! kb reading false)
            blocker (v/assert kb exception 'CxWell)]
        (check! 2)
        (let [observation (v/assert kb exact 'CxWell)]
          (check! 3)
          (v/retract! kb observation)
          (check! 2))
        (v/retract! kb blocker)
        (check! 3)))))

(tu/deftest-kb a-separately-named-tail-counts-apart-from-the-default
  (doseq [reading [:stored-only :also-ask]]
    (testing reading
      (let [{:keys [check! exception named tails]} (cats-in-room! kb reading false)
            observation (v/assert kb named 'CxWell)]
        (check! 4)
        (v/assert kb exception 'CxWell)
        (check! 3)
        (is (= [(last named)] (tails)))
        (v/retract! kb observation)
        (check! 2)))))

(tu/deftest-kb identifying-the-named-tail-with-the-reified-tail-changes-the-count
  (doseq [reading [:stored-only :also-ask]]
    (testing reading
      (let [{:keys [check! named tails]} (cats-in-room! kb reading true)
            [tail] (tails)]
        (is (v/reified-term? tail))
        (v/assert kb named 'CxWell)
        (check! 4)
        (let [link (v/assert kb (list 'sameAs (last named) tail) 'CxWell)]
          (check! 3)
          (v/retract! kb link)
          (check! 4))))))

(defn- counting-rule!
  "`(person ?x) & count > 2 => (large_family ?x)`, in `CxWell`."
  [kb {:keys [person childOf large_family]}]
  (v/assert kb (list 'implies
                     (list 'and (list person '?x)
                           (list 'agg/count '?n '?c (list childOf '?x '?c))
                           (list 'lessThan 2 '?n))
                     (list large_family '?x))
            'CxWell {:direction :forward}))

(tu/deftest-kb a-merge-that-collapses-two-counted-values-withdraws-the-firing
  ;; a merge moves no fact on the counted predicate, and still moves the census
  (doseq [eq '[sameAs rewriteOf equals]]
    (testing eq
      (tu/with-terms [person childOf large_family Ann Bob]
        (family! kb {:person person :childOf childOf :Ann Ann :Bob Bob})
        (counting-rule! kb {:person person :childOf childOf :large_family large_family})
        (is (= #{Ann} (holders kb large_family)) "three children clears the bar")
        (let [h (v/assert kb (list eq 'C2 'C3) 'CxWell)]
          (is (= 2 (one kb (list 'agg/count '?n '?c (list childOf Ann '?c)) '?n))
              "two of the three children are one thing now")
          (is (= #{} (holders kb large_family))
              "so the firing that rested on three is withdrawn")
          (v/retract! kb h)
          (is (= 3 (one kb (list 'agg/count '?n '?c (list childOf Ann '?c)) '?n)))
          (is (= #{Ann} (holders kb large_family))
              "and splitting the class again re-derives it"))))))

(tu/deftest-kb a-family-grouped-on-a-merged-term-stays-large-under-the-representative
  ;; both directions of which spelling wins.  The merge restates the grouping fact, so
  ;; the rule re-fires under the representative whether or not the old firing's stored
  ;; bindings are rewritten (`chain/settled-bindings`); this asserts the belief only.
  (doseq [prefix ["Aaa" "Zzz"]]
    (tu/with-terms [person childOf large_family Ann Bob]
      (family! kb {:person person :childOf childOf :Ann Ann :Bob Bob})
      (counting-rule! kb {:person person :childOf childOf :large_family large_family})
      (let [other (symbol (str prefix (name Ann)))
            h     (v/assert kb (list 'sameAs Ann other) 'CxWell)
            rep   (if (= "Aaa" prefix) other Ann)]
        (is (= #{rep} (holders kb large_family))
            (str "merged with " other ", the family is still large"))
        (v/retract! kb h)))))

(tu/deftest-kb the-merge-arriving-first-reaches-the-same-belief
  ;; the oracle for the merge test above, with no trigger involved
  (tu/with-terms [person childOf large_family Ann Bob]
    (v/assert kb '(sameAs C2 C3) 'CxWell)
    (family! kb {:person person :childOf childOf :Ann Ann :Bob Bob})
    (counting-rule! kb {:person person :childOf childOf :large_family large_family})
    (is (= #{} (holders kb large_family))
        "merged first, three children are two values and the rule never fires")))

(tu/deftest-kb an-equality-the-engine-derives-moves-a-census-the-same-way
  (tu/with-terms [person childOf large_family birthOrder Ann Bob]
    (v/assert kb (list 'functional birthOrder) 'CxWell)
    (family! kb {:person person :childOf childOf :Ann Ann :Bob Bob})
    (counting-rule! kb {:person person :childOf childOf :large_family large_family})
    (is (= #{Ann} (holders kb large_family)))
    (v/assert kb (list birthOrder Ann 'C2) 'CxWell {:strength :monotonic})
    (v/assert kb (list birthOrder Ann 'C3) 'CxWell {:strength :monotonic})
    (is (= 2 (one kb (list 'agg/count '?n '?c (list childOf Ann '?c)) '?n))
        "a functional predicate with two values makes them one thing")
    (is (= #{} (holders kb large_family))
        "and the firing that rested on three goes with it")))

(tu/deftest-kb a-float-sum-does-not-depend-on-the-order-the-facts-arrived
  ;; these six sum to three different doubles in these three orders
  (let [vals   [0.1 0.2 0.3 1e16 -1e16 7.7]
        totals (for [order [vals (reverse vals) [1e16 0.1 -1e16 7.7 0.3 0.2]]]
                 (tu/with-terms [reading Sensor]
                   (doseq [x order] (v/assert kb (list reading Sensor x) 'CxWell))
                   [(one kb (list 'agg/sum '?n '?v (list reading Sensor '?v)) '?n)
                    (one kb (list 'agg/avg '?n '?v (list reading Sensor '?v)) '?n)]))]
    (is (= 1 (count (distinct totals)))
        (str "one total, whatever the order — got " (pr-str (distinct totals))))
    (is (not= (reduce + vals) (reduce + (reverse vals)))
        "and the values really are order-sensitive, so the test is testing something")))

;; ---- a post-join literal that answers two ways answers nothing -----------
;; The built-in computations answer once or not at all, so a registered prover supplies
;; the disagreement.  It answers off stored facts, so its solution order is the index's
;; and the two runs differ only in which candidate was asserted first.

(def ^:private post-join-ctx 'CxPostJoinAmbiguous)
(def ^:private post-join-above 'CxPostJoinAbove)

(def ^:private ambiguity-marker
  "The constant that keeps the prover below off every other `evaluate` goal there is."
  977)

(defn- two-answer-prover
  "A prover for `(evaluate ?out (+ ?n 977))`, answering with one solution per stored
  `(pred ?v)` fact — in the order the index yields them.

  `completeness` 100 with `est-bindings` 0 wins `provers/sole-prover` against the
  built-in `EvaluateProver`, so this is the only prover that runs on the goal and its
  solutions are exactly the ones below."
  [pred]
  (reify prover-types/Prover
    (applicable? [_ _ goal _]
      (and (sequential? goal) (= 3 (count goal)) (= 'evaluate (first goal))
           (sequential? (nth goal 2)) (= ambiguity-marker (last (nth goal 2)))))
    (est-bindings [_ _ _ _] 0)
    (cost         [_ _ _ _] :lookup)
    (completeness [_ _ _ _] 100)
    (solve [_ kb goal _]
      (let [out (nth goal 1)]
        (mapv (fn [[_ b]] {out (get b '?v)})
              (res/matches-visible kb (list pred '?v) post-join-ctx))))))

(defn- post-join-run!
  "One aggregate rule whose `evaluate` is answered by `two-answer-prover`, over
  `candidates` — `[context value]` pairs, asserted in the order given.  Answers
  `{:tallies … :entries …}`: what the rule concluded, and the `:post-join-ambiguous`
  entries the run filed.

  Its own KB on the isolated space, since it rebuilds one per call and registers a prover
  on it: a registry is KB state, and leaving one on the shared KB would answer another
  namespace's `evaluate`."
  [candidates]
  (tu/with-cleared-kb [kb tu/isolated-fresh]
    (v/add-prover kb (two-answer-prover 'pj_candidate))
    (v/assert kb (list 'genlCx post-join-ctx post-join-above) 'CxUniverse)
    (doseq [[c val] candidates] (v/assert kb (list 'pj_candidate val) c))
    (v/assert kb '(pj_person PjAnn) post-join-ctx)
    (doseq [c '[PjC1 PjC2]] (v/assert kb (list 'pjChildOf 'PjAnn c) post-join-ctx))
    (v/clear-violations! kb)
    (v/assert kb (list 'implies
                       (list 'and '(pj_person ?x)
                             '(agg/count ?n ?c (pjChildOf ?x ?c))
                             (list 'evaluate '?d (list '+ '?n ambiguity-marker)))
                       '(pjTally ?x ?d))
              post-join-ctx {:direction :forward})
    {:tallies (into #{} (map :sentence) (v/sentexes-matching kb '(pjTally ?x ?d) '?ctx))
     :entries (into [] (filter #(= :post-join-ambiguous (:violation %))) (v/violations kb))}))

(deftest a-post-join-literal-with-one-solution-concludes-its-value
  (let [{:keys [tallies entries]} (post-join-run! [[post-join-ctx 'PjOnly]])]
    (is (= #{'(pjTally PjAnn PjOnly)} tallies)
        "one solution is not a disagreement — the firing places the fact it computed")
    (is (empty? entries) "and nothing is filed")))

(deftest post-join-solutions-that-agree-conclude-once
  ;; `pj_candidate` is stated of one term in two contexts, so the prover answers twice
  ;; with the same binding
  (let [{:keys [tallies entries]} (post-join-run! [[post-join-ctx 'PjSame]
                                                   [post-join-above 'PjSame]])]
    (is (= #{'(pjTally PjAnn PjSame)} tallies)
        "two solutions agreeing on the variable the conclusion reads are one answer")
    (is (empty? entries) "so nothing is declined")))

(deftest post-join-solutions-that-disagree-conclude-nothing-in-either-order
  (let [forward  (post-join-run! [[post-join-ctx 'PjLeft] [post-join-ctx 'PjRight]])
        backward (post-join-run! [[post-join-ctx 'PjRight] [post-join-ctx 'PjLeft]])]
    (testing "the firing is declined rather than adjudicated"
      (is (empty? (:tallies forward))
          "a literal answering two ways answers nothing — neither value is concluded")
      (is (empty? (:tallies backward))))
    (testing "and the ledger names the literal"
      (is (= 1 (count (:entries forward))))
      (let [e   (first (:entries forward))
            lit (get-in e [:detail :literal])]
        ;; the literal as the placement phase solved it — the rule is stored canonically
        ;; numbered, so its output variable reads `?varN` rather than the author's `?d`
        (is (= 'evaluate (first lit)))
        (is (= '(+ 2 977) (nth lit 2))
            "the count is substituted in: this is the literal that answered twice")
        (is (= 2 (count (get-in e [:detail :solutions])))
            "with both readings it could not choose between")))
    (testing "the same outcome, entry for entry, in both assertion orders"
      (is (= (:tallies forward) (:tallies backward)))
      (is (= (mapv #(dissoc % :run) (:entries forward))
             (mapv #(dissoc % :run) (:entries backward)))
          "belief is computed from content, so an entry ordered by solution order would
           be the arrival dependence this refusal exists to remove"))))

;; ---- the plan reports it the way the prover declares it -----------------

(tu/deftest-kb query-plan-shows-the-aggregate-running-alone
  (tu/with-terms [scoreOf Team]
    (extent! kb scoreOf Team [1 2])
    (let [plan (v/query-plan kb (list 'agg/count '?n '?v (list scoreOf Team '?v))
                             'CxWell)
          agg  (first (filter :runs? plan))]
      (is (= 1 (count (filter :runs? plan)))
          "completeness 100 means the engine runs it alone — nothing is unioned in")
      (is (= 1 (:est-bindings agg)) "one answer or none")
      (is (= :compute (:cost agg)))
      (is (= 100 (:completeness agg))))))
