;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.equational-test
  "Ground equality over structural NATs and evaluated function terms, and E-unification
  over ground rewrite rules.

  Ground congruence is already free: a `(equals a b)` over symbols rewrites every sentex
  mentioning `a`, at any nesting, via the inverted term index (`ground-congruence-is-free`).

  * **Compound equality over reifiable NATs.**  `(equals (MotherOf Alice) (MotherOf Bob))`
    is accepted when `MotherOf` is a `reifiable_function`.  It reduces to ordinary
    individual equality: each side reifies to its constant *before* wff runs
    (docs/nat.md), so `(equals K1 K2)` merges in the partition and a fact about one holds
    of the other.

  * **Ground compound equality over structural NATs and evaluated functions.**  A ground
    `(equals (QuantityFn 5 Kilogram) (QuantityFn 5000 Gram))` or `(sameAs L R)` with a
    compound side is a ground rewrite rule (`rewrite/ground-compound-equation?`); the
    stored facts it reaches normalize to justified twins.  Computed equality answers
    `equals` and `sameAs` over measures, evaluated arithmetic, and structure terms, and
    `different` reads the same equality.

  Function reasoning over variables uses `functionCorrespondingPredicate` declarations
  and rules, not open `equals` literals: an open function goal respells through the
  correspondence to predicate literals, which the rule set answers.

  Every rewrite is a JTMS-justified twin, so retracting the equation collects the
  rewrites and revives the originals — the same discipline ground migration has.

  House rules: gensym'd temporaries via `tu/with-terms`; engine vocabulary (`equals`,
  `reifiable_function`, `QuantityFn`, `Kilogram`, contexts) literal; the neutral fixture
  asserts the KB is restored.  CxUniverse is loaded for the NAT vocabulary."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.provers :as provers]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

;; ---- baseline: ground congruence is already free ------------------------

(tu/deftest-kb ground-congruence-is-free
  ;; `(equals a b)` over two symbols rewrites every sentex naming `a` to `b` at any
  ;; nesting — no congruence algorithm, just the term index + migration.
  (tu/with-terms [bornIn Obama BarackObama Honolulu]
    (v/assert kb (list bornIn Obama Honolulu) 'CxUniverse)
    (v/assert kb (list 'equals Obama BarackObama) 'CxUniverse)
    (is (= [{'?c Honolulu}] (v/ask kb (list bornIn BarackObama '?c) 'CxUniverse))
        "a fact about Obama holds of the merged BarackObama")))

;; ---- Part A: compound equality over reifiable NATs ----------------------

(tu/deftest-kb reifiable-compound-equality-merges-the-reified-nats
  ;; (equals (MotherOf Alice) (MotherOf Bob)): Alice and Bob share a mother.  Each
  ;; side reifies to a reified NAT constant before wff, so this is ordinary individual
  ;; equality — the two reified NATs merge and a fact about one holds of the other.
  (tu/with-terms [MotherOf Alice Bob livesIn NYC]
    (v/assert kb (list 'reifiable_function MotherOf) 'CxUniverse)
    (v/assert kb (list livesIn (list MotherOf Alice) NYC) 'CxUniverse)
    (testing "before the merge, nothing is known about Bob's mother"
      (is (empty? (v/ask kb (list livesIn (list MotherOf Bob) '?c) '?ctx))))
    (let [h (v/assert kb (list 'equals (list MotherOf Alice) (list MotherOf Bob))
                      'CxUniverse)]
      (testing "the assertion is accepted, its sides reified to symbols"
        (is (some? h))
        (is (every? nat-read/reified-nat-symbol? (rest (:sentence (v/sentex kb h))))))
      (testing "the reified NATs merge — a fact about Alice's mother holds of Bob's"
        (is (= [{'?c NYC}] (v/ask kb (list livesIn (list MotherOf Bob) '?c) 'CxUniverse))))
      (testing "and they resolve to one class"
        (is (v/same-class? kb
                           (nat-read/dedup-constant kb (list MotherOf Alice))
                           (nat-read/dedup-constant kb (list MotherOf Bob)))))
      (testing "retracting the equation is belief-following: Bob's mother separates,"
        (v/retract! kb h)
        (is (empty? (v/ask kb (list livesIn (list MotherOf Bob) '?c) '?ctx))))
      (testing "and Alice's own fact survives"
        (is (= [{'?c NYC}] (v/ask kb (list livesIn (list MotherOf Alice) '?c) 'CxUniverse)))))))

(tu/deftest-kb structural-nat-compound-equality-is-a-ground-rule
  ;; A structural NAT measure stays structural (never reified), so `(equals (QuantityFn …)
  (tu/with-terms [weightOf Ann]
    (v/assert kb (list weightOf Ann (list 'QuantityFn 5000 'Gram)) 'CxUniverse)
    (let [h (v/assert kb '(equals (QuantityFn 5 Kilogram) (QuantityFn 5000 Gram))
                      'CxUniverse)]
      (is (some? h) "the ground compound equality is admitted")
      (testing "the stored fact is restated under the oriented normal form"
        (is (= 1 (count (v/sentexes-matching kb (list weightOf Ann '(QuantityFn 5 Kilogram))
                                             'CxUniverse))))
        (is (= 1 (count (v/sentexes-matching kb (list weightOf Ann '(QuantityFn 5000 Gram))
                                             'CxUniverse))))
        (is (= [(list 'QuantityFn 5 'Kilogram)]
               (map #(last (:sentence %))
                    (v/sentexes-matching kb (list weightOf Ann '?q) 'CxUniverse)))
            "only the normal form is stored and believed"))
      (testing "retracting the equation restores the stated spelling"
        (v/retract! kb h)
        (is (empty? (v/sentexes-matching kb (list weightOf Ann '(QuantityFn 5 Kilogram))
                                         'CxUniverse)))
        (is (= [(list 'QuantityFn 5000 'Gram)]
               (map #(last (:sentence %))
                    (v/sentexes-matching kb (list weightOf Ann '?q) 'CxUniverse))))))))

(tu/deftest-kb equality-over-structural-nats-and-evaluated-functions-is-computed
  (testing "measures equal by sameQuantity answer equals and sameAs with no asserted equation"
    (is (true? (v/ask? kb '(equals (QuantityFn 5 Kilogram) (QuantityFn 5000 Gram)) 'CxUniverse)))
    (is (true? (v/ask? kb '(sameAs (QuantityFn 5000 Gram) (QuantityFn 5 Kilogram)) 'CxUniverse)))
    (is (false? (v/ask? kb '(equals (QuantityFn 5 Kilogram) (QuantityFn 4 Kilogram)) 'CxUniverse))))
  (testing "an evaluated arithmetic expression equals its value"
    (is (true? (v/ask? kb '(equals (+ 1 2) 3) 'CxUniverse)))
    (is (false? (v/ask? kb '(equals (+ 1 2) 4) 'CxUniverse))))
  (testing "structure terms compare as their kind's values"
    (is (true? (v/ask? kb '(equals (SetFn 1 2) (SetFn 2 1)) 'CxUniverse)))
    (is (false? (v/ask? kb '(equals (ListFn 1 2) (ListFn 2 1)) 'CxUniverse))))
  (testing "different reads the same computed equality"
    (is (false? (v/ask? kb '(different (QuantityFn 5 Kilogram) (QuantityFn 5000 Gram)) 'CxUniverse)))
    (is (true? (v/ask? kb '(different (QuantityFn 5 Kilogram) (QuantityFn 4 Kilogram)) 'CxUniverse)))))

(tu/deftest-kb structure-equality-compares-sets-and-maps-under-context-equality
  (tu/with-terms [Aa Bb]
    (v/assert kb (list 'sameAs Aa Bb) 'CxUniverse)
    (is (true? (v/ask? kb (list 'equals (list 'SetFn Aa Bb) (list 'SetFn Aa)) 'CxUniverse)))
    (is (false? (v/ask? kb (list 'equals (list 'MultisetFn Aa Bb) (list 'MultisetFn Aa))
                        'CxUniverse)))
    (is (true? (v/ask? kb (list 'equals
                                (list 'MapFn (list 'EntryFn Aa 1) (list 'EntryFn Bb 1))
                                (list 'MapFn (list 'EntryFn Aa 1)))
                       'CxUniverse)))))

(tu/deftest-kb an-except-below-a-ground-merge-reads-a-copy-of-the-stated-spelling
  ;; The ground analogue: `(gq Beta)` is superseded in `CxUp` by `(gq Alpha)`, and a
  ;; view context below that excepts the merge reads `(gq Beta)` from its copy.
  (doseq [eq '[equals sameAs rewriteOf]]
    (tu/with-terms [gq Alpha Beta CxUp CxLow]
      (v/assert kb (list 'genlCx CxUp 'CxUniverse) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list 'genlCx CxLow CxUp) 'CxUniverse {:strength :monotonic})
      (let [fh (v/assert kb (list gq Beta) CxUp {:strength :monotonic})
            eh (v/assert kb (list eq Alpha Beta) CxUp {:strength :monotonic})
            x  (v/assert kb (list 'except (list 'sentexHandle eh)) CxLow {:strength :monotonic})
            reads (fn [c] [(v/ask? kb (list gq Beta) c) (v/ask? kb (list gq Alpha) c)])]
        (is (= [true true] (reads CxUp)) eq)
        (is (false? (v/believed? kb fh)) eq)
        (is (= [true false] (reads CxLow)) eq)
        (is (= 1 (count (v/sentexes-matching kb (list gq Beta) CxLow))) eq)
        (v/retract! kb x)
        (is (= [true true] (reads CxLow)) eq)
        (v/retract! kb eh)
        (v/retract! kb fh)))))

(tu/deftest-kb e-unification-paramodulates-to-unify-a-goal
  (tu/with-terms [PpFn QqFn Aa]
    (v/assert kb (list 'equals (list PpFn Aa) (list QqFn Aa)) 'CxUniverse)
    (testing "a ground equation binds a variable through an open compound side"
      (is (= [{'?x Aa}]
             (v/ask kb (list 'equals (list QqFn '?x) (list PpFn '?x)) 'CxUniverse))))
    (testing "a :max-cost ceiling below :search drops the prover"
      (let [goal (list 'equals (list QqFn '?x) (list PpFn '?x))]
        (is (empty? (:results (v/ask-within kb goal 'CxUniverse {:max-cost :lookup}))))
        (is (empty? (:results (v/ask-within kb goal 'CxUniverse {:max-cost :compute}))))
        (is (seq (:results (v/ask-within kb goal 'CxUniverse {:max-cost :search}))))))))

(tu/deftest-kb function-reasoning-uses-corresponding-predicates-and-rules
  (tu/with-terms [FatherOfFn GrandfatherFn fatherOf grandfatherOf Tom Bob Carl]
    (v/assert kb (list 'reifiable_function FatherOfFn) 'CxUniverse)
    (v/assert kb (list 'reifiable_function GrandfatherFn) 'CxUniverse)
    (v/assert kb (list 'functionCorrespondingPredicate FatherOfFn fatherOf 2) 'CxUniverse)
    (v/assert kb (list 'functionCorrespondingPredicate GrandfatherFn grandfatherOf 2)
              'CxUniverse)
    (v/assert kb (list fatherOf Tom Bob) 'CxUniverse)
    (v/assert kb (list fatherOf Bob Carl) 'CxUniverse)
    (v/assert kb (list 'implies (list 'and (list fatherOf '?x '?y) (list fatherOf '?y '?z))
                       (list grandfatherOf '?x '?z))
              'CxUniverse)
    (testing "the rule answers the predicate goal"
      (is (= [{'?y Carl}] (v/prove kb (list grandfatherOf Tom '?y) 'CxUniverse))))
    (testing "an open function goal respells through the correspondence"
      (is (= [{'?x Tom}]
             (v/prove kb (list 'equals (list GrandfatherFn '?x) Carl) 'CxUniverse))))))

(tu/deftest-kb a-ground-equation-in-an-unwired-context-joins-the-joint-read
  (tu/with-terms [FatherOfFn GrandfatherFn Aa CxIsle]
    (v/assert kb (list 'equals (list FatherOfFn Aa) (list GrandfatherFn Aa)) CxIsle)
    (let [goal (list 'equals (list FatherOfFn '?x) (list GrandfatherFn '?x))]
      (is (contains? (provers/ingredient-contexts kb goal) CxIsle))
      (is (seq (v/ask kb goal))))))

(tu/deftest-kb a-ground-rule-normalizes-a-merged-term
  (tu/with-terms [FfFn GgFn p q Aa Bb]
    (v/assert kb (list 'rewriteOf Aa Bb) 'CxUniverse)
    (v/assert kb (list p (list FfFn Bb)) 'CxUniverse)
    (let [rh (v/assert kb (list 'equals (list FfFn Bb) (list GgFn Bb)) 'CxUniverse)]
      (is (some? rh))
      (is (seq (v/sentexes-matching kb (list p (list GgFn Aa)) 'CxUniverse))
          "the fact stored before the rule is restated under the representative")
      (is (true? (v/ask? kb (list 'equals (list FfFn Bb) (list GgFn Bb)) 'CxUniverse))))
    (v/assert kb (list q (list FfFn Bb)) 'CxUniverse)
    (is (seq (v/sentexes-matching kb (list q (list GgFn Aa)) 'CxUniverse))
        "a fact stored after the rule normalizes through the representative")))

(tu/deftest-kb a-rule-body-normalizes-under-a-ground-rule
  (tu/with-terms [FfFn GgFn p q Aa]
    (v/assert kb (list 'equals (list GgFn Aa) (list FfFn Aa)) 'CxUniverse)
    (v/assert kb (list p (list GgFn Aa)) 'CxUniverse)
    (v/assert kb (list 'implies (list p (list GgFn Aa)) (list q Aa)) 'CxUniverse)
    (is (seq (v/prove kb (list q Aa) 'CxUniverse))
        "the rule's antecedent normalized to match the stored fact")))

(tu/deftest-kb a-symbol-merge-twin-names-the-rule-that-applies-after-congruence
  (tu/with-terms [FfFn GgFn p Aa Bb]
    (v/assert kb (list 'equals (list GgFn Aa) (list FfFn Aa)) 'CxUniverse)
    (v/assert kb (list p (list GgFn Bb)) 'CxUniverse)
    (let [rh   (v/handle-of kb (list 'equals (list GgFn Aa) (list FfFn Aa)) 'CxUniverse)
          _    (v/assert kb (list 'rewriteOf Aa Bb) 'CxUniverse)
          twin (v/handle-of kb (list p (list FfFn Aa)) 'CxUniverse)]
      (is (some? twin))
      (v/retract! kb rh)
      (is (not (v/believed? kb twin))
          "the twin rested on the ground rewrite rule that applied after congruence"))))

(tu/deftest-kb an-except-below-a-ground-rewrite-reads-a-copy-of-the-stated-spelling
  (tu/with-terms [FatherOfFn GrandfatherFn parent_chain Aa CxUp CxLow]
    (v/assert kb (list 'genlCx CxUp 'CxUniverse) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'genlCx CxLow CxUp) 'CxUniverse {:strength :monotonic})
    (let [eh   (v/assert kb (list 'equals (list FatherOfFn (list FatherOfFn Aa))
                                  (list GrandfatherFn Aa)) CxUp)
          orig (v/assert kb (list parent_chain (list FatherOfFn (list FatherOfFn Aa))) CxUp)
          x    (v/assert kb (list 'except (list 'sentexHandle eh)) CxLow {:strength :monotonic})
          orig-form (list parent_chain (list FatherOfFn (list FatherOfFn Aa)))
          reads (fn [c] [(v/ask? kb orig-form c)
                         (v/ask? kb (list parent_chain (list GrandfatherFn Aa)) c)])
          copy (v/handle-of kb orig-form CxLow)]
      (is (= [true true] (reads CxUp)))
      (is (false? (v/believed? kb orig)))
      (is (= [true false] (reads CxLow)))
      (is (some? copy))
      (is (v/believed? kb copy))
      (is (some #{eh} (mapcat :because (:support (get-in (v/why kb copy) [:nodes copy]))))
          "the copy's justification names the hidden rewrite rule")
      (v/retract! kb x)
      (is (= [true true] (reads CxLow)))
      (v/retract! kb eh)
      (is (= [true false] (reads CxLow))
          "retracting the rule restores the stated spelling without a normal form"))))

(tu/deftest-kb an-open-equals-in-a-bulk-load-does-not-enter-the-equality-closure
  (tu/with-terms [FfFn Aa]
    (v/bulk-assert-facts! kb [(list 'equals (list FfFn '?x) Aa)] 'CxUniverse)
    (is (= #{Aa} (set (v/equiv-class kb Aa)))
        "the compound side is not merged into Aa's class")))

(tu/deftest-kb a-ground-rule-collapses-under-a-function-symbol-merge
  (tu/with-terms [FfFn GgFn p Aa]
    (v/assert kb (list 'equals (list FfFn Aa) (list GgFn Aa)) 'CxUniverse)
    (v/assert kb (list p (list FfFn Aa)) 'CxUniverse)
    (v/assert kb (list 'rewriteOf GgFn FfFn) 'CxUniverse)
    (is (= [(list p (list GgFn Aa))]
           (map :sentence (v/sentexes-matching kb (list p (list FfFn Aa)) 'CxUniverse)))
        "the fact is stored under the merged function symbol")))

(tu/deftest-kb a-ground-rule-and-a-symbol-merge-compose-to-a-chain
  (tu/with-terms [FfFn GgFn HhFn p Aa Bb]
    (v/assert kb (list 'rewriteOf Aa Bb) 'CxUniverse)
    (v/assert kb (list 'equals (list FfFn Aa) (list GgFn Aa)) 'CxUniverse)
    (v/assert kb (list 'equals (list GgFn Aa) (list HhFn Aa)) 'CxUniverse)
    (v/assert kb (list p (list FfFn Bb)) 'CxUniverse)
    (is (seq (v/sentexes-matching kb (list p (list HhFn Aa)) 'CxUniverse))
        "the fact reaches the chain's normal form through the representative")))

(tu/deftest-kb a-rule-body-normalizes-when-the-rule-arrives-before-the-ground-rule
  (tu/with-terms [FfFn GgFn p q Aa]
    (v/assert kb (list p (list GgFn Aa)) 'CxUniverse)
    (v/assert kb (list 'implies (list p (list GgFn Aa)) (list q Aa)) 'CxUniverse)
    (v/assert kb (list 'equals (list GgFn Aa) (list FfFn Aa)) 'CxUniverse)
    (is (seq (v/prove kb (list q Aa) 'CxUniverse))
        "the stored rule body normalizes after the ground rule arrives")))

(tu/deftest-kb a-rule-consequent-normalizes-under-a-ground-rule
  (tu/with-terms [FfFn GgFn p q Aa]
    (v/assert kb (list 'equals (list GgFn Aa) (list FfFn Aa)) 'CxUniverse)
    (v/assert kb (list p Aa) 'CxUniverse)
    (v/assert kb (list 'implies (list p Aa) (list q (list GgFn Aa))) 'CxUniverse)
    (is (seq (v/prove kb (list q (list FfFn Aa)) 'CxUniverse))
        "the rule consequent normalized to the ground rule's normal form")))

(tu/deftest-kb an-excepted-ground-rewrite-equation-leaves-its-context-the-original-spelling
  (tu/with-terms [FatherOfFn GrandfatherFn parent_chain Aa CxEq]
    (v/assert kb (list 'genlCx CxEq 'CxUniverse) 'CxUniverse {:strength :monotonic})
    (let [eh   (v/assert kb (list 'equals (list FatherOfFn (list FatherOfFn Aa))
                                  (list GrandfatherFn Aa)) CxEq)
          orig (v/assert kb (list parent_chain (list FatherOfFn (list FatherOfFn Aa))) CxEq)
          x    (v/assert kb (list 'except (list 'sentexHandle eh)) CxEq {:strength :monotonic})
          reads (fn [] [(v/ask? kb (list parent_chain (list FatherOfFn (list FatherOfFn Aa))) CxEq)
                        (v/ask? kb (list parent_chain (list GrandfatherFn Aa)) CxEq)])]
      (is (= [true false] (reads)))
      (is (true? (v/believed? kb orig)))
      (v/retract! kb x)
      (is (= [true true] (reads))))))

(tu/deftest-kb a-symbol-lhs-ground-rule-rewrites-a-fact
  (tu/with-terms [FfFn Zz p]
    (v/assert kb (list 'equals (list FfFn) Zz) 'CxUniverse)
    (v/assert kb (list p Zz) 'CxUniverse)
    (is (seq (v/sentexes-matching kb (list p (list FfFn)) 'CxUniverse))
        "the symbol-left rule rewrites the fact to the compound side")
    (is (true? (v/ask? kb (list p (list FfFn)) 'CxUniverse)))))

(tu/deftest-kb different-reads-computed-structure-and-evaluated-equality
  (tu/with-terms [Aa Bb]
    (v/assert kb (list 'sameAs Aa Bb) 'CxUniverse)
    (is (false? (v/ask? kb (list 'different (list 'SetFn Aa Bb) (list 'SetFn Aa)) 'CxUniverse)))
    (is (true? (v/ask? kb (list 'different (list 'MultisetFn Aa Bb) (list 'MultisetFn Aa))
                       'CxUniverse)))
    (is (false? (v/ask? kb (list 'different '(+ 1 2) 3) 'CxUniverse)))
    (is (true? (v/ask? kb (list 'different '(+ 1 2) 4) 'CxUniverse)))))

(tu/deftest-kb a-ground-compound-equality-over-evaluated-terms-is-a-rule
  (tu/with-terms [p]
    (v/assert kb (list 'equals '(+ 1 2) 3) 'CxUniverse)
    (v/assert kb (list p '(+ 1 2)) 'CxUniverse)
    (is (seq (v/sentexes-matching kb (list p 3) 'CxUniverse))
        "the fact normalizes under the evaluated ground rule")))

(tu/deftest-kb check-refuses-an-open-compound-equals-as-not-ground
  (tu/with-terms [FfFn Aa]
    (is (= :not-ground
           (:type (first (v/check kb (list 'equals (list FfFn '?x) Aa) 'CxUniverse)))))))

(tu/deftest-kb e-unification-answers-a-sameas-goal-over-a-ground-rule
  (tu/with-terms [PpFn QqFn Aa]
    (v/assert kb (list 'sameAs (list PpFn Aa) (list QqFn Aa)) 'CxUniverse)
    (is (= [{'?x Aa}]
           (v/ask kb (list 'sameAs (list QqFn '?x) (list PpFn '?x)) 'CxUniverse)))))

(tu/deftest-kb a-ground-rule-normalizes-under-a-scoped-symbol-merge
  (tu/with-terms [FfFn GgFn p Aa Bb CxUp CxLow]
    (v/assert kb (list 'genlCx CxUp 'CxUniverse) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'genlCx CxLow CxUp) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'equals (list FfFn Bb) (list GgFn Bb)) CxUp)
    (v/assert kb (list p (list FfFn Bb)) CxUp)
    (v/assert kb (list 'rewriteOf Aa Bb) CxLow)
    (is (true? (v/ask? kb (list p (list GgFn Aa)) CxLow))
        "the view context below sees the merge and normalizes the rule under it")
    (is (false? (v/ask? kb (list p (list GgFn Aa)) CxUp))
        "the parent sees the rule without the merge")))
