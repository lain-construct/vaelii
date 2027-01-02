;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.backward-answer-arg-test
  "A believed fact carries its argument entailment whether it is asserted or derived
  (#372). `(arg fooPred 1 type_a)`, `type_a` and `type_b` disjoint, `X` a `type_b`,
  entailing reading of `arg`: `try-assert` refuses `(fooPred X Y)`; an asserted or
  forward-derived `(fooPred X Y)` derives `(type_a X)` and the clash is reported. The
  tests ask the same of a fact a backward rule proves, asked before or after
  the fact itself, in every arrival order of the premises the derivation reads. A
  `set/lazyForwardRule` conclusion draws no type yet (`^:red`), and an inert rule's
  draws none."
  (:require [clojure.test :refer [is use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.vantage :as vantage]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

(defn- declarations!
  "Store the shared fixture in `cx`: `fooPred` takes a `type_a` first argument,
  `type_a` and `type_b` are disjoint, `X` is a `type_b`, and `(srcPred X Y)` holds."
  [kb {:keys [srcPred fooPred type_a type_b type_top X Y]} cx]
  (doseq [s [(list 'genl type_top 'thing)
             (list 'genl type_a type_top)
             (list 'genl type_b type_top)
             (list 'disjoint type_a type_b)
             (list 'binary_predicate srcPred)
             (list 'binary_predicate fooPred)
             (list 'arg fooPred 1 type_a)
             (list type_b X)
             (list srcPred X Y)]]
    (v/assert kb s cx)))

(defn- rule!
  "Store `(rule-kind (implies (srcPred ?x ?y) (fooPred ?x ?y)))` in `cx`."
  [kb rule-kind srcPred fooPred cx]
  (v/assert kb (list rule-kind (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y))) cx))

(defn- clash-sides
  "The sentences of each reported dilemma, as sets."
  [kb]
  (set (map #(into #{} (map :sentence) (:sides %)) (v/contradictions kb))))

(defn- inherited-reports
  "The inherited clashes `kb` reports."
  [kb]
  (filterv #(= :inherited (:kind %)) (v/contradictions kb)))

(defn- inherited-clash-for
  "The inherited report naming `(type_a X)` in `kb`, or nil."
  [kb type_a X]
  (some #(when (= (list type_a X) (:sentence (:inherited %))) %) (inherited-reports kb)))

(defn- refusal
  "`try-assert`'s refusal of `s` in `cx` as `[type violation]`, or `:stored`."
  [kb s cx]
  (try (v/try-assert kb s cx) :stored
       (catch clojure.lang.ExceptionInfo e [(:type (ex-data e)) (:violation (ex-data e))])))

(defn- derived-type-stored?
  "Whether `(type_a X)` is stored and believed in `cx`, read without a query."
  [kb type_a X cx]
  (boolean (some->> (v/handle-of kb (list type_a X) cx) (v/believed? kb))))

(defn- check-rule-mode
  "Store the fixture and a `rule-kind` rule in a fresh context, then check that the
  conclusion stores `(type_a X)` exactly when `entails?`, and that `prove` answers the
  conclusion exactly when `answers?`. Where it stores no type, storing the fact itself
  must then store it: the positive control, so an empty answer is the mode's and not a
  dead declaration's."
  [kb rule-kind entails? answers?]
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb rule-kind srcPred fooPred CxProbe)
      (let [clash #{(list type_a X) (list type_b X)}]
        (if entails?
          (do
            (is (derived-type-stored? kb type_a X CxProbe)
                "(type_a X) is derived before any query asks for it")
            (is (contains? (clash-sides kb) clash) "the two memberships are reported as a clash")
            (is (seq (v/prove kb (list type_a X) CxProbe)) "and a query answers (type_a X)")
            (is (= answers? (boolean (seq (v/prove kb (list fooPred X Y) CxProbe))))
                "prove answers the conclusion as the mode expects"))
          (do
            (is (not (derived-type-stored? kb type_a X CxProbe))
                "nothing derives (type_a X) from a conclusion no forward join reaches")
            (is (not (contains? (clash-sides kb) clash)) "no clash is reported")
            (is (= answers? (boolean (seq (v/prove kb (list fooPred X Y) CxProbe))))
                "prove answers the conclusion as the mode expects")
            (v/assert kb (list fooPred X Y) CxProbe)
            (is (derived-type-stored? kb type_a X CxProbe) "storing (fooPred X Y) derives (type_a X)")
            (is (contains? (clash-sides kb) clash) "and the clash is reported")))))))

(tu/deftest-kb try-assert-refuses-a-fact-whose-argument-is-of-a-disjoint-type
  "Control, the asserted side of the invariant: the refusing entry point refuses the
  wrongly typed fact as `:arg-type`."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (is (= [:definitional-clash :arg-type] (refusal kb (list fooPred X Y) CxProbe)))
      (is (nil? (v/handle-of kb (list fooPred X Y) CxProbe)) "nothing is stored"))))

(tu/deftest-kb an-asserted-fact-entails-its-argument-type-and-the-separation-is-reported
  "Control, the asserted side of the invariant: plain `assert` stores the fact, derives
  `(type_a X)` from the declaration, and reports it against `(type_b X)`."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (let [h (v/assert kb (list fooPred X Y) CxProbe)]
        (is (v/believed? kb h) "the fact is believed")
        (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows from the declaration")
        (is (contains? (clash-sides kb) #{(list type_a X) (list type_b X)})
            "the two memberships are reported as a clash")))))

(tu/deftest-kb a-forward-derived-fact-entails-its-argument-type-and-the-separation-is-reported
  "The derived side of the invariant, forward: a forward rule's conclusion behaves as
  the asserted fact does."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/forwardRule srcPred fooPred CxProbe)
      (is (some->> (v/handle-of kb (list fooPred X Y) CxProbe) (v/believed? kb))
          "the conclusion is stored and believed")
      (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows from the declaration")
      (is (contains? (clash-sides kb) #{(list type_a X) (list type_b X)})
          "the two memberships are reported as a clash"))))

(tu/deftest-kb a-backward-derived-fact-entails-its-argument-type
  "The derived side of the invariant, backward: `prove` answers the fact through a
  backward rule, so its argument declaration yields `(type_a X)` as it does for the
  asserted and forward-derived fact."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/backwardRule srcPred fooPred CxProbe)
      (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the backward rule answers the fact")
      (is (seq (v/prove kb (list type_a X) CxProbe))
          "(type_a X) follows from the declaration, as it does for the asserted fact")
      (is (true? (v/ask? kb (list type_a X) CxProbe)) "and ask? answers it"))))

(tu/deftest-kb a-backward-derivable-fact-entails-its-argument-type-before-any-query
  "The same as the backward case, but `(type_a X)` is asked first, on a KB where nothing
  has asked for the fact: the type is inferred through a backward-derivable fact with no
  earlier query."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/backwardRule srcPred fooPred CxProbe)
      (is (seq (v/prove kb (list type_a X) CxProbe))
          "(type_a X) follows from the declaration through the backward-derivable fact")
      (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the backward rule answers the fact"))))

(tu/deftest-kb a-backward-derived-clash-is-reported-as-an-inherited-claim
  "The clash `(type_a X)` against `(type_b X)` for a backward-derived fact is the inherited
  clash family's report: `:kind :inherited`, `:inherited` naming the claim `(type_a X)` at
  `CxProbe`, the rule handle as `:claim` and the declaration and fact handles as `:via`,
  with the stored supports and the stored membership as the sides and nogood members."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/backwardRule srcPred fooPred CxProbe)
      (let [rs    (inherited-reports kb)
            r     (first rs)
            rule  (list 'set/backwardRule (list 'implies (list srcPred '?x '?y)
                                                (list fooPred '?x '?y)))
            sides (set (map :sentence (:sides r)))]
        (is (= 1 (count rs)) "one inherited clash")
        (is (= (list type_a X) (:sentence (:inherited r))))
        (is (= CxProbe (:context (:inherited r))))
        (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))
            "the claim is derived from the rule's handle")
        (is (= #{(v/handle-of kb (list 'arg fooPred 1 type_a) CxProbe)
                 (v/handle-of kb (list srcPred X Y) CxProbe)}
               (set (:via (:inherited r))))
            "the handles it travelled are the declaration and the antecedent fact")
        (is (= (list 'contradicts (list type_a X) (list type_b X)) (:sentence r)))
        (is (= (set (:handles r)) (:nogood r)))
        (is (= #{(v/handle-of kb (list 'arg fooPred 1 type_a) CxProbe)
                 (v/handle-of kb rule CxProbe)
                 (v/handle-of kb (list type_b X) CxProbe)
                 (v/handle-of kb (list srcPred X Y) CxProbe)}
               (set (:handles r)))
            "the members are the stored supports and the stored membership")
        (is (contains? sides (list 'arg fooPred 1 type_a)))
        (is (contains? sides (list type_b X)))
        (is (contains? sides (list srcPred X Y)))
        (is (some #(and (seq? %) (= 'implies (first %)) (= fooPred (first (last %)))) sides)
            "the rule is a side")
        (is (every? some? (map :defeat-class (:sides r))))
        (is (= 1 (:priority r)))))))

;; ---- the rule modes ---------------------------------------------------------

;; Red until a forward join that proves a lazy-forward conclusion also draws its argument
;; entailment: https://github.com/vaelii/vaelii/issues/372
(tu/deftest-kb ^:red a-lazy-forward-rule-conclusion-entails-its-argument-type
  (check-rule-mode kb 'set/lazyForwardRule true true))

(tu/deftest-kb a-backward-rule-conclusion-stores-no-argument-type
  "A backward rule's conclusion stores no membership and `prove` answers `(type_a X)`
  through the declaration; `contradictions` reports the clash with `(type_b X)` as an
  inherited claim. Storing `(fooPred X Y)` itself stores `(type_a X)` and reports the
  two memberships as a clash."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/backwardRule srcPred fooPred CxProbe)
      (is (not (derived-type-stored? kb type_a X CxProbe))
          "nothing stores (type_a X) from a conclusion no forward join reaches")
      (is (some? (inherited-clash-for kb type_a X))
          "the clash with (type_b X) is reported as an inherited claim")
      (is (seq (v/prove kb (list type_a X) CxProbe)) "prove answers (type_a X)")
      (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe))
          "the backward rule answers the conclusion")
      (v/assert kb (list fooPred X Y) CxProbe)
      (is (derived-type-stored? kb type_a X CxProbe)
          "storing (fooPred X Y) stores (type_a X)")
      (is (contains? (clash-sides kb) #{(list type_a X) (list type_b X)})
          "and the two memberships are reported as a clash"))))

(tu/deftest-kb an-inert-rule-conclusion-draws-no-argument-type
  (check-rule-mode kb 'set/inertRule false false))

;; ---- the premises the derivation reads, in every arrival order ------------

(def ^:private all-premises
  "The reading with every premise asserted."
  {:prove true :ask true :clash true})

(defn- shape-map
  "A derivation shape: `:scaffolding` the sentences asserted before any order, `:premises`
  the named sentences whose arrival order varies, `:order` their names, `:missing` the
  reading a KB gives with each premise absent, and `:all` the reading with all present.
  `:type-a`, `:x` and `:cx` are the terms `backward-reading` asks about."
  [{:keys [scaffolding premises order type_a X CxProbe]}]
  {:scaffolding scaffolding
   :premises premises
   :order order
   :missing (into {}
                  (for [k order]
                    [k (if (contains? #{:type :sep} k)
                         {:prove true :ask true :clash false}
                         {:prove false :ask false :clash false})]))
   :all all-premises
   :type-a type_a :x X :cx CxProbe})

(defn- variable-shape
  "A backward rule binding the declared position through its consequent variable."
  [{:keys [srcPred fooPred type_a type_b type_top X Y CxProbe]}]
  (shape-map
   {:scaffolding [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                  (list 'genl type_b type_top)
                  (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)]
    :premises {:decl (list 'arg fooPred 1 type_a)
               :rule (list 'set/backwardRule
                           (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y)))
               :fact (list srcPred X Y)
               :type (list type_b X)
               :sep  (list 'disjoint type_a type_b)}
    :order [:decl :rule :fact :type :sep]
    :type_a type_a :X X :CxProbe CxProbe}))

(defn- constant-shape
  "A backward rule holding `X` itself at the declared position."
  [{:keys [srcPred fooPred type_a type_b type_top X Y CxProbe]}]
  (shape-map
   {:scaffolding [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                  (list 'genl type_b type_top)
                  (list 'unary_predicate srcPred) (list 'binary_predicate fooPred)]
    :premises {:decl (list 'arg fooPred 1 type_a)
               :rule (list 'set/backwardRule
                           (list 'implies (list srcPred '?y) (list fooPred X '?y)))
               :fact (list srcPred Y)
               :type (list type_b X)
               :sep  (list 'disjoint type_a type_b)}
    :order [:decl :rule :fact :type :sep]
    :type_a type_a :X X :CxProbe CxProbe}))

(defn- chain-shape
  "Two backward rules: `(srcPred X Y)` proves `(midPred X Y)` and that proves
  `(fooPred X Y)`, whose first position is declared `type_a`."
  [{:keys [srcPred midPred fooPred type_a type_b type_top X Y CxProbe]}]
  (shape-map
   {:scaffolding [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                  (list 'genl type_b type_top)
                  (list 'binary_predicate srcPred) (list 'binary_predicate midPred)
                  (list 'binary_predicate fooPred)]
    :premises {:decl (list 'arg fooPred 1 type_a)
               :r1 (list 'set/backwardRule
                         (list 'implies (list srcPred '?x '?y) (list midPred '?x '?y)))
               :r2 (list 'set/backwardRule
                         (list 'implies (list midPred '?x '?y) (list fooPred '?x '?y)))
               :fact (list srcPred X Y)
               :type (list type_b X)
               :sep  (list 'disjoint type_a type_b)}
    :order [:decl :r1 :r2 :fact :type :sep]
    :type_a type_a :X X :CxProbe CxProbe}))

(defn- backward-reading
  "What the KB answers for `(type_a X)`: `:prove` whether `prove` answers it, `:ask`
  whether `ask?` does, and `:clash` whether `contradictions` reports the inherited clash
  naming `(type_a X)`."
  [kb type_a X cx]
  {:prove (boolean (seq (v/prove kb (list type_a X) cx)))
   :ask   (boolean (v/ask? kb (list type_a X) cx))
   :clash (boolean (some #(and (= :inherited (:kind %))
                               (= (list type_a X) (:sentence (:inherited %))))
                         (v/contradictions kb)))})

(defn- arrival-kb
  "A fresh KB on the isolated space with `shape`'s scaffolding, then the premises `ks` of
  `order` asserted in order, and its reading."
  [shape order ks]
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-entailing
      (let [ps (:premises shape) cx (:cx shape)]
        (doseq [s (:scaffolding shape)] (v/assert kb s cx))
        (doseq [k order :when (contains? (set ks) k)] (v/assert kb (ps k) cx))
        (backward-reading kb (:type-a shape) (:x shape) cx)))))

(defn- arrival-retractions
  "Per premise of `order`: the reading after retracting it from a KB holding all of `shape`'s
  premises in that order."
  [shape order]
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-entailing
      (let [ps (:premises shape) cx (:cx shape)]
        (doseq [s (:scaffolding shape)] (v/assert kb s cx))
        (doseq [k order] (v/assert kb (ps k) cx))
        (into {}
              (for [k order]
                (let [h (v/handle-of kb (ps k) cx)]
                  (v/retract! kb h)
                  (let [r (backward-reading kb (:type-a shape) (:x shape) cx)]
                    (v/assert kb (ps k) cx)
                    [k r]))))))))

(defn- arrival-failures
  "Every order whose reading differs from `:all`, or whose retracted reading differs from
  the reading of a KB built without that premise or from `:missing`."
  [shape rows]
  (let [order   (:order shape)
        missing (:missing shape)
        want    (:all shape)
        without (into {} (for [k (keys missing)]
                           [k (arrival-kb shape order (remove #{k} order))]))]
    (vec
     (concat
      (for [{:keys [order reading]} rows :when (not= reading want)] [order :all reading])
      (for [{:keys [order retracted]} rows
            [k r] retracted
            :when (or (not= r (without k)) (not= r (missing k)))]
        [order k r (without k)])))))

(defn- arrival-rows
  "Per order of `orders`: the reading with every premise asserted and the per-premise
  retraction readings."
  [shape orders]
  (vec (for [order orders]
         {:order order
          :reading (arrival-kb shape order order)
          :retracted (arrival-retractions shape order)})))

(def ^:private five-orders
  "Every arrival order of the five premises."
  (vec (tu/permutations [:decl :rule :fact :type :sep])))

(def ^:private six-orders
  "Every arrival order of the chain's six premises."
  (vec (tu/permutations [:decl :r1 :r2 :fact :type :sep])))

(defn- premise-retraction-cycle
  "On a fresh KB, assert `shape`'s premises in `order`, then retract each premise in turn
  and assert it again: the clash stands before, is withdrawn by the retraction and returns
  on the assertion."
  [shape order]
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-entailing
      (let [ps (:premises shape) cx (:cx shape)]
        (doseq [s (:scaffolding shape)] (v/assert kb s cx))
        (doseq [k order] (v/assert kb (ps k) cx))
        (is (= 1 (count (inherited-reports kb))) "before retracting any premise")
        (doseq [k order]
          (v/retract! kb (v/handle-of kb (ps k) cx))
          (is (empty? (inherited-reports kb)) (str "after retracting " (name k)))
          (v/assert kb (ps k) cx)
          (is (= 1 (count (inherited-reports kb))) (str "after restoring " (name k))))))))

(tu/deftest-kb retracting-any-premise-withdraws-the-backward-derived-clash
  "Every premise the derivation reads — the declaration, the rule (both rules of the chain),
  the antecedent fact, `X`'s type and the separation — withdraws the clash when retracted
  and restores it when asserted again, for the variable position, the constant position
  and a chain of rules."
  (tu/with-terms [srcPred midPred fooPred type_a type_b type_top X Y CxProbe]
    (let [terms {:srcPred srcPred :midPred midPred :fooPred fooPred :type_a type_a
                 :type_b type_b :type_top type_top :X X :Y Y :CxProbe CxProbe}]
      (premise-retraction-cycle (variable-shape terms) [:decl :rule :fact :type :sep])
      (premise-retraction-cycle (constant-shape terms) [:decl :rule :fact :type :sep])
      (premise-retraction-cycle (chain-shape terms) [:decl :r1 :r2 :fact :type :sep])
      (premise-retraction-cycle (chain-shape terms) [:decl :type :sep :fact :r1 :r2])
      (premise-retraction-cycle (chain-shape terms) [:decl :type :sep :r1 :r2 :fact]))))

(tu/deftest-kb ^:slow a-backward-derived-fact-carries-its-argument-type-in-every-arrival-order
  "All 120 arrival orders of the five premises, for a rule binding the declared position
  through a variable and for a rule holding `X` there as a constant: `prove` and `ask?`
  answer `(type_a X)` and the inherited clash is reported in each, and retracting any
  premise gives the reading a KB built without it gives."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (let [terms {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                 :type_top type_top :X X :Y Y :CxProbe CxProbe}
          v     (variable-shape terms)
          c     (constant-shape terms)]
      (is (empty? (arrival-failures v (arrival-rows v five-orders))))
      (is (empty? (arrival-failures c (arrival-rows c five-orders)))))))

(tu/deftest-kb sampled-arrival-orders-carry-the-backward-argument-type-alike
  "The sampled twin of the 120-order sweep: every tenth order, for both shapes."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (let [terms {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                 :type_top type_top :X X :Y Y :CxProbe CxProbe}
          v     (variable-shape terms)
          c     (constant-shape terms)
          os    (take-nth 10 five-orders)]
      (is (empty? (arrival-failures v (arrival-rows v os))))
      (is (empty? (arrival-failures c (arrival-rows c os)))))))

(tu/deftest-kb ^:slow a-backward-derived-fact-carries-its-argument-type-through-a-chain-in-every-arrival-order
  "All 720 arrival orders of the chain's six premises: `prove` and `ask?` answer `(type_a X)`
  and the inherited clash is reported in each, and retracting any premise gives the reading
  a KB built without it gives."
  (tu/with-terms [srcPred midPred fooPred type_a type_b type_top X Y CxProbe]
    (let [terms {:srcPred srcPred :midPred midPred :fooPred fooPred :type_a type_a
                 :type_b type_b :type_top type_top :X X :Y Y :CxProbe CxProbe}
          s     (chain-shape terms)]
      (is (empty? (arrival-failures s (arrival-rows s six-orders)))))))

(tu/deftest-kb sampled-chain-arrival-orders-carry-the-backward-argument-type-alike
  "The sampled twin of the chain's 720-order sweep: every thirtieth order."
  (tu/with-terms [srcPred midPred fooPred type_a type_b type_top X Y CxProbe]
    (let [terms {:srcPred srcPred :midPred midPred :fooPred fooPred :type_a type_a
                 :type_b type_b :type_top type_top :X X :Y Y :CxProbe CxProbe}
          s     (chain-shape terms)]
      (is (empty? (arrival-failures s (arrival-rows s (take-nth 30 six-orders))))))))

;; ---- further shapes of the concluding rule --------------------------------

(tu/deftest-kb a-backward-derived-fact-carries-its-argument-type-through-a-chain-of-rules
  "Two backward rules: `(srcPred X Y)` proves `(midPred X Y)` and that proves
  `(fooPred X Y)`, whose first position is declared `type_a`, so `(type_a X)` is provable."
  (tu/with-terms [srcPred midPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (v/assert kb (list 'binary_predicate midPred) CxProbe)
      (v/assert kb (list 'set/backwardRule
                         (list 'implies (list srcPred '?x '?y) (list midPred '?x '?y)))
                CxProbe)
      (v/assert kb (list 'set/backwardRule
                         (list 'implies (list midPred '?x '?y) (list fooPred '?x '?y)))
                CxProbe)
      (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)))
      (is (seq (v/prove kb (list type_a X) CxProbe))
          "the type follows through both rules")
      (is (v/ask? kb (list type_a X) CxProbe) "and ask? answers it")
      (let [r1 (list 'set/backwardRule (list 'implies (list srcPred '?x '?y)
                                             (list midPred '?x '?y)))
            r2 (list 'set/backwardRule (list 'implies (list midPred '?x '?y)
                                             (list fooPred '?x '?y)))
            r  (first (inherited-reports kb))]
        (is (= (list type_a X) (:sentence (:inherited r))))
        (is (= (v/handle-of kb r2 CxProbe) (:claim (:inherited r)))
            "the claim is derived from the concluding rule")
        (is (= #{(v/handle-of kb (list 'arg fooPred 1 type_a) CxProbe)
                 (v/handle-of kb r1 CxProbe)
                 (v/handle-of kb (list srcPred X Y) CxProbe)}
               (set (:via (:inherited r))))
            "the handles it travelled include the intermediate rule")
        (is (contains? (set (:handles r)) (v/handle-of kb r1 CxProbe))
            "the intermediate rule is a member")))))

(tu/deftest-kb a-rule-concluding-a-variable-functor-carries-the-declared-type-of-the-bound-predicate
  "A rule whose consequent predicate is a variable binds it to `fooPred` through
  `(genl ?p fooPred)`; `fooPred`'s first position is declared `type_a`, so `(type_a X)`
  is provable and its clash with `(type_b X)` is reported, derived from the rule."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (let [rule (list 'set/backwardRule
                       (list 'implies (list 'and (list 'genl '?p fooPred)
                                            (list srcPred '?x '?y))
                             (list '?p '?x '?y)))]
        (v/assert kb rule CxProbe)
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule answers the fact")
        (is (seq (v/prove kb (list type_a X) CxProbe))
            "(type_a X) follows through the predicate the rule binds")
        (is (v/ask? kb (list type_a X) CxProbe) "and ask? answers it")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))
              "the claim is derived from the rule"))))))

(tu/deftest-kb a-rule-concluding-x-as-a-constant-carries-the-type-of-its-position
  "A rule whose consequent holds `X` itself at the declared position rather than a
  variable: `(fooPred X ?y)` is derivable from `(srcPred ?y)`, so `(type_a X)` is
  provable and its clash with `(type_b X)` is reported."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'unary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X) (list srcPred Y)]]
        (v/assert kb s CxProbe))
      (let [rule (list 'set/backwardRule
                       (list 'implies (list srcPred '?y) (list fooPred X '?y)))]
        (v/assert kb rule CxProbe)
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule answers the fact")
        (is (seq (v/prove kb (list type_a X) CxProbe))
            "(type_a X) follows through the constant position")
        (is (v/ask? kb (list type_a X) CxProbe) "and ask? answers it")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))
              "the claim is derived from the rule"))))))

(tu/deftest-kb a-rule-binding-the-position-through-equals-carries-the-type-and-its-clash
  "A rule whose antecedent binds the declared position through `(equals ?x X)` — a literal
  no stored fact mentions `X` in — still proves `(type_a X)` and reports its clash with
  `(type_b X)`."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X) (list srcPred Y X)]]
        (v/assert kb s CxProbe))
      (let [rule (list 'set/backwardRule
                       (list 'implies (list 'and (list 'equals '?x X) (list srcPred '?y '?z))
                             (list fooPred '?x '?y)))]
        (v/assert kb rule CxProbe)
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule answers the fact")
        (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows through equals")
        (is (v/ask? kb (list type_a X) CxProbe) "and ask? answers it")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r))))
          (is (= #{(v/handle-of kb (list 'arg fooPred 1 type_a) CxProbe)
                   (v/handle-of kb (list srcPred Y X) CxProbe)}
                 (set (:via (:inherited r))))))))))

(tu/deftest-kb a-rule-binding-the-position-through-a-symmetric-predicate-carries-the-type-and-its-clash
  "A rule whose antecedent is a symmetric predicate answers the stored fact at the mirrored
  position: `(spouseOf Y X)` answers `(spouseOf X ?y)`, so `(type_a X)` follows and its
  clash is reported."
  (tu/with-terms [spouseOf fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate spouseOf) (list 'binary_predicate fooPred)
                 (list 'symmetric spouseOf) (list 'arg fooPred 1 type_a)
                 (list type_b X) (list spouseOf Y X)]]
        (v/assert kb s CxProbe))
      (let [rule (list 'set/backwardRule
                       (list 'implies (list spouseOf '?x '?y) (list fooPred '?x '?y)))]
        (v/assert kb rule CxProbe)
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule answers the fact")
        (is (seq (v/prove kb (list type_a X) CxProbe))
            "(type_a X) follows through the mirrored position")
        (is (v/ask? kb (list type_a X) CxProbe) "and ask? answers it")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))))))))

(tu/deftest-kb a-rule-binding-the-position-through-an-inverse-predicate-carries-the-type-and-its-clash
  "A rule whose antecedent is a predicate inverse to the stored fact's answers it with the
  arguments swapped: `(parentOf X Y)` answers `(childOf ?y ?x)` at `?x = X`, so
  `(type_a X)` follows and its clash is reported."
  (tu/with-terms [parentOf childOf fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate parentOf) (list 'binary_predicate childOf)
                 (list 'binary_predicate fooPred) (list 'inverse parentOf childOf)
                 (list 'arg fooPred 1 type_a) (list type_b X) (list parentOf X Y)]]
        (v/assert kb s CxProbe))
      (let [rule (list 'set/backwardRule
                       (list 'implies (list childOf '?y '?x) (list fooPred '?x '?y)))]
        (v/assert kb rule CxProbe)
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule answers the fact")
        (is (seq (v/prove kb (list type_a X) CxProbe))
            "(type_a X) follows through the inverse predicate")
        (is (v/ask? kb (list type_a X) CxProbe) "and ask? answers it")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))))))))

(tu/deftest-kb a-recover-reports-the-backward-derived-clash-again
  "The discovery's whole-store pass reads the rules and declarations off the store, so a KB
  that comes up over the same records reports the backward-derived clash again after a
  recover."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (let [rule (list 'set/backwardRule
                       (list 'implies (list 'and (list 'genl '?p fooPred)
                                            (list srcPred '?x '?y))
                             (list '?p '?x '?y)))]
        (v/assert kb rule CxProbe)
        (is (= 1 (count (inherited-reports kb))) "before the recover")
        (v/recover kb)
        (is (= 1 (count (inherited-reports kb))) "the recover reports the clash again")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r))
          (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))))))))

;; ---- the readings that answer nothing -------------------------------------

(tu/deftest-kb a-backward-derived-fact-carries-no-argument-type-under-the-constraint-only-reading
  "Under the constraint-only reading the backward answer `(fooPred X Y)` is withheld,
  because `X` holds `type_b`, which is disjoint from `type_a`, so `(type_a X)` is not
  provable and `ask?` answers false."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/without-entailing
     (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                        :type_top type_top :X X :Y Y} CxProbe)
     (rule! kb 'set/backwardRule srcPred fooPred CxProbe)
     (is (empty? (v/prove kb (list fooPred X Y) CxProbe)) "the backward answer is withheld")
     (is (empty? (v/prove kb (list type_a X) CxProbe)) "(type_a X) is not provable")
     (is (not (v/ask? kb (list type_a X) CxProbe)) "and ask? answers false")
     (is (empty? (inherited-reports kb)) "and no inherited clash is reported"))))

(tu/deftest-kb a-value-argument-under-a-backward-rule-carries-no-argument-type
  "In both readings, a backward rule concluding a value at a declared position answers
  nothing and carries no argument type: `(motherOfX 5 K)` is withheld and `(female_x 5)`
  is not provable."
  (doseq [[reading run] [[:entailing #(tu/with-entailing (%))]
                         [:constraint-only #(tu/without-entailing (%))]]]
    (tu/with-terms [noteOfX motherOfX female_x male_x animal_x K CxProbe]
      (run
       (fn []
         (doseq [s [(list 'genl animal_x 'thing) (list 'genl female_x animal_x)
                    (list 'genl male_x animal_x) (list 'disjoint female_x male_x)
                    (list 'binary_predicate noteOfX) (list 'binary_predicate motherOfX)
                    (list 'arg motherOfX 1 female_x) (list noteOfX 5 K)]]
           (v/assert kb s CxProbe))
         (v/assert kb (list 'set/backwardRule
                            (list 'implies (list noteOfX '?p '?k)
                                  (list motherOfX '?p '?k)))
                   CxProbe)
         (is (empty? (v/prove kb (list motherOfX 5 K) CxProbe))
             (str reading " the value conclusion is withheld"))
         (is (empty? (v/prove kb (list female_x 5) CxProbe))
             (str reading " the value carries no argument type"))
         (is (empty? (v/prove kb (list female_x '?x) CxProbe))
             (str reading " and an open type goal binds no value")))))))

(tu/deftest-kb a-rule-whose-conclusion-is-ill-formed-carries-no-argument-type
  "A rule concluding `(genl X Y)` with `X` an individual: `(prove kb '(genl X Y))` answers
  the sentence, but the write path refuses it as not well-formed, so it carries no
  `(predicate X)` membership."
  (tu/with-terms [srcPred X Y CxProbe]
    (tu/with-entailing
      (v/assert kb (list 'binary_predicate srcPred) CxProbe)
      (v/assert kb (list srcPred X Y) CxProbe)
      (v/assert kb (list 'set/backwardRule
                         (list 'implies (list srcPred '?x '?y) (list 'genl '?x '?y)))
                CxProbe)
      (is (= [{}] (v/prove kb (list 'genl X Y) CxProbe)) "the rule answers the sentence")
      (is (empty? (v/prove kb (list 'predicate X) CxProbe))
          "the ill-formed conclusion carries no membership"))))

;; ---- further shapes of the rule and the closure ---------------------------

(tu/deftest-kb a-rule-reached-through-another-rules-slot-carries-the-type-in-either-rule-order
  "Rule A `(implies (f ?x ?y) (f ?y ?x))` puts `X` at position 2 of `f`, the slot rule B's
  antecedent `(f Z ?b)` matches: either rule order and either side of the fact gives the
  inherited clash, whose claim is derived from B."
  (doseq [order [[:a :b] [:b :a]]
          fact-first? [false true]]
    (tu/with-neutral-kb [kb tu/isolated-fresh]
      (tu/with-terms [f fooPred type_a type_b type_top X Z CxProbe]
        (tu/with-entailing
          (let [A (list 'set/backwardRule (list 'implies (list f '?x '?y) (list f '?y '?x)))
                B (list 'set/backwardRule (list 'implies (list f Z '?b) (list fooPred '?b Z)))
                ps {:a A :b B}]
            (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                       (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                       (list 'binary_predicate f) (list 'binary_predicate fooPred)
                       (list 'arg fooPred 1 type_a) (list type_b X)]]
              (v/assert kb s CxProbe))
            (when fact-first? (v/assert kb (list f X Z) CxProbe))
            (doseq [k order] (v/assert kb (ps k) CxProbe))
            (when-not fact-first? (v/assert kb (list f X Z) CxProbe))
            (let [r (inherited-clash-for kb type_a X)]
              (is (= 1 (count (inherited-reports kb))) (str order " fact-first " fact-first?))
              (is (some? r))
              (is (= (v/handle-of kb B CxProbe) (:claim (:inherited r)))))
            (is (seq (v/prove kb (list type_a X) CxProbe)))
            (is (v/ask? kb (list type_a X) CxProbe))))))))

(tu/deftest-kb a-rule-with-a-negated-antecedent-carries-the-type-and-its-clash
  "A rule whose antecedent holds `(not (blocked ?x ?y))` beside a stored negative fact
  proves its conclusion and its declared type, and the clash is reported."
  (tu/with-terms [srcPred blocked fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate blocked)
                 (list 'binary_predicate fooPred) (list 'arg fooPred 1 type_a)
                 (list type_b X) (list srcPred X Y) (list 'not (list blocked X Y))]]
        (v/assert kb s CxProbe))
      (let [rule (list 'set/backwardRule
                       (list 'implies (list 'and (list srcPred '?x '?y)
                                            (list 'not (list blocked '?x '?y)))
                             (list fooPred '?x '?y)))]
        (v/assert kb rule CxProbe)
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule answers the fact")
        (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows")
        (is (v/ask? kb (list type_a X) CxProbe) "and ask? answers it")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))))))))

(tu/deftest-kb a-rule-whose-negated-antecedent-is-reflexive-over-the-term-carries-the-type-and-its-clash
  "A rule `(implies (and (reflPred ?x ?y) (not (reflPred ?y ?x))) (fooPred ?x ?y))` over a
  reflexive `reflPred` fires with `?y = Y` from the stored `(reflPred X Y)` and
  `(not (reflPred Y X))`: the claim discovery reaches it for `X` and reports the clash."
  (tu/with-terms [reflPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate reflPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list 'reflexive reflPred)
                 (list type_b X) (list reflPred X Y) (list 'not (list reflPred Y X))]]
        (v/assert kb s CxProbe))
      (let [rule (list 'set/backwardRule
                       (list 'implies (list 'and (list reflPred '?x '?y)
                                            (list 'not (list reflPred '?y '?x)))
                             (list fooPred '?x '?y)))
            rh (v/assert kb rule CxProbe)
            x-closure (deref (ns-resolve 'vaelii.impl.provers 'x-closure))]
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule fires with ?y = Y")
        (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows")
        (is (contains? (:rules (x-closure kb X)) rh) "the claim discovery reaches the rule")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= rh (:claim (:inherited r))) "the rule is the claim"))))))

(tu/deftest-kb a-rule-whose-negated-antecedent-does-not-bind-the-positive-literal-carries-the-type-and-its-clash
  "A rule `(implies (and (p ?x ?y) (not (p ?y ?x))) (fooPred ?x ?y))` with `(p X Y)` and
  `(not (p Y X))` stored fires with `?y = Y`: the negated literal binds no variable, so
  the rule is reached for `X` and the clash is reported."
  (tu/with-terms [p fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate p) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X)
                 (list p X Y) (list 'not (list p Y X))]]
        (v/assert kb s CxProbe))
      (let [rule (list 'set/backwardRule
                       (list 'implies (list 'and (list p '?x '?y)
                                            (list 'not (list p '?y '?x)))
                             (list fooPred '?x '?y)))
            rh (v/assert kb rule CxProbe)]
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule fires with ?y = Y")
        (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= rh (:claim (:inherited r))) "the rule is the claim"))))))

(tu/deftest-kb an-arg-declaration-or-rule-move-installs-a-new-engine-rules-map
  "A move of an `arg` declaration or a rule replaces the `:engine-rules` atom's map with a
  new generation, so a view context's compare-and-set fill cannot install a snapshot taken before
  the move."
  (tu/with-terms [fooPred type_a type_top p q CxProbe]
    (let [a (reasoning/engine-rules kb)]
      (v/assert kb (list 'genl type_top 'thing) CxProbe)
      (v/assert kb (list 'genl type_a type_top) CxProbe)
      (v/assert kb (list 'binary_predicate fooPred) CxProbe)
      (v/assert kb (list 'binary_predicate p) CxProbe)
      (v/assert kb (list 'binary_predicate q) CxProbe)
      (let [m0 @a]
        (v/assert kb (list 'arg fooPred 1 type_a) CxProbe)
        (let [m1 @a]
          (is (not (identical? m0 m1)) "the declaration move installs a new map")
          (is (< (:gen m0 0) (:gen m1 0)) "and bumps the generation")))
      (let [m2 @a]
        (v/assert kb (list 'set/forwardOnlyRule (list 'implies (list p '?x) (list q '?x)))
                  CxProbe)
        (let [m3 @a]
          (is (not (identical? m2 m3)) "the rule move installs a new map")
          (is (< (:gen m2 0) (:gen m3 0)) "and bumps the generation"))))))

;; ---- round-3 shapes --------------------------------------------------------

(tu/deftest-kb a-variable-functor-bound-from-a-stored-fact-carries-the-type-and-its-clash
  "A rule `(implies (and (has_pred ?p) (srcPred ?x ?y)) (?p ?x ?y))` binds `?p` from the
  stored fact `(has_pred fooPred)`, not from a predicate its antecedent names: `fooPred`'s
  declared `type_a` is claimed of `X`, the clash is reported with the rule as `:claim` in
  either arrival order of the rule and the predicate fact, and after a recover."
  (doseq [[label order] [[:rule-last [:decl :type :fact :unary :has :rule]]
                         [:has-last [:decl :type :fact :unary :rule :has]]]]
    (tu/with-neutral-kb [kb tu/isolated-fresh]
      (tu/with-terms [srcPred fooPred type_a type_b type_top X Y has_pred CxProbe]
        (tu/with-entailing
          (let [rule (list 'set/backwardRule
                           (list 'implies (list 'and (list has_pred '?p) (list srcPred '?x '?y))
                                 (list '?p '?x '?y)))
                ps {:decl (list 'arg fooPred 1 type_a) :type (list type_b X)
                    :fact (list srcPred X Y) :unary (list 'unary_predicate has_pred)
                    :has (list has_pred fooPred) :rule rule}]
            (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                       (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                       (list 'binary_predicate srcPred) (list 'unary_predicate has_pred)]]
              (v/assert kb s CxProbe))
            (doseq [k order] (v/assert kb (ps k) CxProbe))
            (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe))
                (str label " the rule answers the fact"))
            (is (seq (v/prove kb (list type_a X) CxProbe)) (str label " (type_a X) follows"))
            (is (v/ask? kb (list type_a X) CxProbe) (str label " ask? answers it"))
            (let [r (inherited-clash-for kb type_a X)]
              (is (some? r) (str label " the clash is reported"))
              (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))))
            (v/recover kb)
            (let [r (inherited-clash-for kb type_a X)]
              (is (some? r) (str label " the recover reports the clash again"))
              (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))))))))))

(tu/deftest-kb a-reflexive-antecedent-whose-term-is-not-admitted-carries-the-type-and-its-clash
  "With the upper layer loaded, `(arg reflPred 1 other_type)` admits no `type_b` term, so
  `(reflPred X X)` is not answered reflexively in `CxProbe`: the rule
  `(implies (and (srcPred ?x ?y) (not (reflPred ?x ?x))) (fooPred ?x ?y))` stays a claim
  candidate, proves its conclusion and reports the clash."
  (tu/with-terms [srcPred reflPred fooPred type_a type_b other_type type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'genl other_type type_top)
                 (list 'disjoint type_a type_b) (list 'disjoint other_type type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate reflPred)
                 (list 'binary_predicate fooPred) (list 'arg reflPred 1 other_type)
                 (list 'arg fooPred 1 type_a) (list 'reflexive reflPred)
                 (list type_b X) (list srcPred X Y) (list 'not (list reflPred X X))]]
        (v/assert kb s CxProbe))
      (let [rule (list 'set/backwardRule
                       (list 'implies (list 'and (list srcPred '?x '?y)
                                            (list 'not (list reflPred '?x '?x)))
                             (list fooPred '?x '?y)))]
        (v/assert kb rule CxProbe)
        (is (empty? (v/prove kb (list reflPred X X) CxProbe))
            "reflexivity does not answer (reflPred X X)")
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule answers the fact")
        (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r)))))))))

(tu/deftest-kb a-reflexive-antecedent-whose-mark-is-not-visible-carries-the-type-and-its-clash
  "A `(reflexive reflPred)` mark stated in a sibling context is not visible from `CxProbe`,
  so `(reflPred X X)` is not answered reflexively there and the negated-antecedent rule
  stays a claim candidate, proves its conclusion and reports the clash."
  (tu/with-neutral-kb [kb tu/isolated-fresh]
    (tu/with-terms [srcPred reflPred fooPred type_a type_b type_top X Y CxProbe CxOther]
      (tu/with-entailing
        (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                   (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                   (list 'binary_predicate srcPred) (list 'binary_predicate reflPred)
                   (list 'binary_predicate fooPred) (list 'arg fooPred 1 type_a)
                   (list type_b X) (list srcPred X Y) (list 'not (list reflPred X X))]]
          (v/assert kb s CxProbe))
        (v/assert kb (list 'reflexive reflPred) CxOther)
        (let [rule (list 'set/backwardRule
                         (list 'implies (list 'and (list srcPred '?x '?y)
                                              (list 'not (list reflPred '?x '?x)))
                               (list fooPred '?x '?y)))]
          (v/assert kb rule CxProbe)
          (is (empty? (v/prove kb (list reflPred X X) CxProbe))
              "reflexivity does not answer (reflPred X X)")
          (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows")
          (let [r (inherited-clash-for kb type_a X)]
            (is (some? r) "the clash is reported")
            (is (= (v/handle-of kb rule CxProbe) (:claim (:inherited r))))))))))

(tu/deftest-kb a-reflexive-antecedent-whose-term-is-not-admitted-reaches-no-claim
  "A rule `(implies (reflPred ?x ?y) (fooPred ?x))` binds its declared position through a
  reflexive `reflPred`.  When an argument declaration of `reflPred` does not admit `X`,
  `(reflPred X X)` is not answered reflexively, so `x-closure` leaves the rule out and no
  clash is reported.  With no argument declaration the reflexive answer reaches the clash."
  (doseq [declared? [true false]]
    (tu/with-neutral-kb [kb tu/isolated-fresh]
      (tu/with-terms [reflPred fooPred type_a type_b other_type type_top X CxProbe]
        (tu/with-entailing
          (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                     (list 'genl type_b type_top) (list 'genl other_type type_top)
                     (list 'disjoint type_a type_b) (list 'disjoint other_type type_b)
                     (list 'binary_predicate reflPred) (list 'unary_predicate fooPred)
                     (list 'arg fooPred 1 type_a) (list 'reflexive reflPred)
                     (list type_b X)]]
            (v/assert kb s CxProbe))
          (when declared? (v/assert kb (list 'arg reflPred 1 other_type) CxProbe))
          (let [rule (list 'set/backwardRule
                           (list 'implies (list reflPred '?x '?y) (list fooPred '?x)))
                rh   (v/assert kb rule CxProbe)
                x-closure (deref (ns-resolve 'vaelii.impl.provers 'x-closure))]
            (if declared?
              (do (is (empty? (v/prove kb (list reflPred X X) CxProbe))
                      "reflexivity does not answer (reflPred X X)")
                  (is (not (contains? (:rules (x-closure kb X)) rh))
                      "the rule is not reached through the unadmitted reflexive literal")
                  (is (nil? (inherited-clash-for kb type_a X)) "no clash is reported"))
              (do (is (seq (v/prove kb (list reflPred X X) CxProbe))
                      "reflexivity answers (reflPred X X)")
                  (is (contains? (:rules (x-closure kb X)) rh)
                      "the rule is reached through the reflexive literal")
                  (let [r (inherited-clash-for kb type_a X)]
                    (is (some? r) "the clash is reported")
                    (is (= rh (:claim (:inherited r)))))))))))))

(tu/deftest-kb a-rule-whose-antecedent-another-rule-proves-carries-the-type-and-its-clash
  "A rule R1 `(implies (and (srcPred ?x ?y) (qPred ?y)) (fooPred ?x ?y))` whose
  antecedent `(qPred Y)` is proved only by R2 `(implies (rPred ?y) (qPred ?y))` fires
  and claims `(type_a X)`: the claim proof expands R2, which no slot of `X` reaches."
  (tu/with-terms [srcPred rPred qPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'unary_predicate rPred)
                 (list 'unary_predicate qPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X)
                 (list srcPred X Y) (list rPred Y)]]
        (v/assert kb s CxProbe))
      (let [r2 (list 'set/backwardRule (list 'implies (list rPred '?y) (list qPred '?y)))
            r1 (list 'set/backwardRule (list 'implies (list 'and (list srcPred '?x '?y)
                                                            (list qPred '?y))
                                             (list fooPred '?x '?y)))]
        (v/assert kb r2 CxProbe)
        (let [rh (v/assert kb r1 CxProbe)]
          (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the rule fires")
          (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows")
          (let [r (inherited-clash-for kb type_a X)]
            (is (some? r) "the clash is reported")
            (is (= rh (:claim (:inherited r))) "the claim is R1")))))))

(tu/deftest-kb a-backward-derived-type-is-answered-by-the-default-joint-read
  "The default `:post-hoc` joint read answers `(type_a X)` for a backward-derived fact at
  `CxProbe`, at `CxInference`, and at the variable context, and names the same witnesses
  the `:fan` strategy does."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/backwardRule srcPred fooPred CxProbe)
      (let [g (list type_a X)]
        (is (seq (v/ask kb g CxProbe)) "ask at CxProbe answers")
        (is (true? (v/ask? kb g CxProbe)))
        (is (seq (v/ask kb g)) "ask with no context answers")
        (is (seq (v/ask kb g 'CxInference)) "ask at CxInference answers")
        (is (true? (v/ask? kb g)) "ask? with no context answers")
        (is (seq (v/query kb g)) "query with no context answers")
        (is (= (binding [vantage/*strategy* :fan] (v/query kb g '?ctx))
               (v/query kb g '?ctx))
            "post-hoc and fan agree at the variable context")))))

(tu/deftest-kb the-default-joint-read-names-the-stored-and-the-backward-witness
  "With the stored usage of `fooPred` in `CxStored` and the backward rule and its fact in
  `CxBack`, the default `:post-hoc` read and `:fan` both name `CxStored` and `CxBack`."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y Z CxProbe CxStored CxBack]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X)
                 (list 'genlCx CxStored CxProbe) (list 'genlCx CxBack CxProbe)]]
        (v/assert kb s CxProbe))
      (v/assert kb (list fooPred X Z) CxStored)
      (v/assert kb (list srcPred X Y) CxBack)
      (v/assert kb (list 'set/backwardRule
                         (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y)))
                CxBack)
      (let [g (list type_a X)
            post (v/query kb g '?ctx)
            fan (binding [vantage/*strategy* :fan] (v/query kb g '?ctx))]
        (is (= fan post) "post-hoc and fan agree")
        (is (= #{CxStored CxBack} (set (map #(get % '?ctx) post)))
            "both witnesses are named")))))

(tu/deftest-kb a-chain-of-three-backward-rules-carries-the-type-and-its-clash
  "Four backward rules `srcPred→p1Pred→p2Pred→p3Pred→fooPred` fire with `(srcPred X Y)`:
  `(type_a X)` follows and the inherited clash names the concluding rule."
  (tu/with-terms [srcPred p1Pred p2Pred p3Pred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate p1Pred)
                 (list 'binary_predicate p2Pred) (list 'binary_predicate p3Pred)
                 (list 'binary_predicate fooPred) (list 'arg fooPred 1 type_a)
                 (list type_b X) (list srcPred X Y)]]
        (v/assert kb s CxProbe))
      (let [rules [(list 'set/backwardRule (list 'implies (list srcPred '?x '?y) (list p1Pred '?x '?y)))
                   (list 'set/backwardRule (list 'implies (list p1Pred '?x '?y) (list p2Pred '?x '?y)))
                   (list 'set/backwardRule (list 'implies (list p2Pred '?x '?y) (list p3Pred '?x '?y)))
                   (list 'set/backwardRule (list 'implies (list p3Pred '?x '?y) (list fooPred '?x '?y)))]]
        (doseq [r (butlast rules)] (v/assert kb r CxProbe))
        (let [rh (v/assert kb (last rules) CxProbe)]
          (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the chain fires")
          (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows")
          (let [r (inherited-clash-for kb type_a X)]
            (is (some? r) "the clash is reported")
            (is (= rh (:claim (:inherited r))) "the concluding rule is the claim")))))))

(tu/deftest-kb a-backward-derived-type-is-answered-by-the-view-context-that-admits-it
  "The unscoped conclusion check convicts `(fooPred X Y)` from a sibling `CxB`'s
  `(quotedArg fooPred 2 string)`, while the view context `CxA` admits it: the default joint read
  answers `(type_a X)` as `:fan` does, at the variable context and at `CxInference`."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe CxA CxB]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'genlCx CxA CxProbe) (list 'genlCx CxB CxProbe)]]
        (v/assert kb s CxProbe))
      (v/assert kb (list 'arg fooPred 1 type_a) CxProbe)
      (v/assert kb (list srcPred X Y) CxA)
      (v/assert kb (list 'set/backwardRule (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y))) CxA)
      (v/assert kb (list 'quotedArg fooPred 2 'string) CxB)
      (let [g (list type_a X)]
        (is (seq (v/ask kb g CxA)) "the view context CxA answers")
        (is (= (binding [vantage/*strategy* :fan] (v/ask kb g '?ctx)) (v/ask kb g '?ctx))
            "post-hoc and fan agree at the variable context")
        (is (= (binding [vantage/*strategy* :fan] (v/ask kb g 'CxInference))
               (v/ask kb g 'CxInference))
            "post-hoc and fan agree at CxInference")
        (is (seq (v/query kb g)) "query answers")))))

(tu/deftest-kb a-backward-derived-type-reads-the-argument-declaration-of-its-placement
  "With `(arg fooPred 1 type_a)` stated in both sibling `CxA` and `CxB` and the rule and
  fact in `CxA`, the default joint read answers `(type_a X)` with witness `CxA` as `:fan`
  does; the sibling declaration adds no view context."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe CxA CxB]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'genlCx CxA CxProbe) (list 'genlCx CxB CxProbe)]]
        (v/assert kb s CxProbe))
      (v/assert kb (list 'arg fooPred 1 type_a) CxA)
      (v/assert kb (list 'arg fooPred 1 type_a) CxB)
      (v/assert kb (list srcPred X Y) CxA)
      (v/assert kb (list 'set/backwardRule (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y))) CxA)
      (let [g (list type_a X)]
        (is (= (binding [vantage/*strategy* :fan] (v/query kb g '?ctx)) (v/query kb g '?ctx))
            "post-hoc and fan agree")
        (is (= #{CxA} (set (map #(get % '?ctx) (v/query kb g '?ctx))))
            "the witness is the view context that sees the rule and its own declaration")))))

(tu/deftest-kb a-backward-derived-type-is-answered-when-a-sibling-refuses-it
  "Under the constraint-only reading, `(type_b X)` and `(disjoint type_a type_b)` in
  sibling `CxB` refuse `(fooPred X Y)` only there: the default joint read and `prove` at
  the variable context both answer `(type_a X)` from `CxA`, as `:fan` does."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe CxA CxB]
    (tu/without-entailing
     (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                (list 'genlCx CxA CxProbe) (list 'genlCx CxB CxProbe)]]
       (v/assert kb s CxProbe))
     (v/assert kb (list 'arg fooPred 1 type_a) CxProbe)
     (v/assert kb (list srcPred X Y) CxA)
     (v/assert kb (list 'set/backwardRule (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y))) CxA)
     (v/assert kb (list type_b X) CxB)
     (v/assert kb (list 'disjoint type_a type_b) CxB)
     (let [g (list type_a X)]
       (is (= (binding [vantage/*strategy* :fan] (v/ask kb g '?ctx)) (v/ask kb g '?ctx))
           "post-hoc and fan agree")
       (is (seq (v/prove kb g '?ctx)) "prove at the variable context answers")))))

(tu/deftest-kb a-mixed-chain-through-a-closure-rule-carries-the-type-and-its-clash
  "A closure rule R1 `(srcPred ?x ?y)→(p1Pred ?x ?y)` beside R2
  `(and (p1Pred ?x ?y) (qPred ?y))→(fooPred ?x ?y)` with `(srcPred X Y)` and `(qPred Y)`
  fires: `(type_a X)` follows and the inherited clash names R2."
  (tu/with-terms [srcPred p1Pred qPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate p1Pred)
                 (list 'unary_predicate qPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X)
                 (list srcPred X Y) (list qPred Y)]]
        (v/assert kb s CxProbe))
      (v/assert kb (list 'set/backwardRule (list 'implies (list srcPred '?x '?y) (list p1Pred '?x '?y))) CxProbe)
      (let [rh (v/assert kb (list 'set/backwardRule
                                  (list 'implies (list 'and (list p1Pred '?x '?y) (list qPred '?y))
                                        (list fooPred '?x '?y)))
                         CxProbe)]
        (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the mixed chain fires")
        (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows")
        (let [r (inherited-clash-for kb type_a X)]
          (is (some? r) "the clash is reported")
          (is (= rh (:claim (:inherited r))) "R2 is the claim"))))))

(tu/deftest-kb a-backward-derived-type-is-not-answered-when-its-proof-spans-sibling-contexts
  "With the rule in `CxA` and its antecedent fact in sibling `CxB`, no view context sees the
  whole proof: the default joint read answers nothing, as `:fan` does."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe CxA CxB]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X)
                 (list 'genlCx CxA CxProbe) (list 'genlCx CxB CxProbe)]]
        (v/assert kb s CxProbe))
      (v/assert kb (list srcPred X Y) CxB)
      (v/assert kb (list 'set/backwardRule (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y))) CxA)
      (let [g (list type_a X)]
        (is (empty? (v/ask kb g '?ctx)) "the unscoped read answers nothing")
        (is (empty? (binding [vantage/*strategy* :fan] (v/ask kb g '?ctx)))
            "the fan answers nothing")
        (is (empty? (v/ask kb g CxA)) "and the scoped view context sees no fact")))))

(tu/deftest-kb a-backward-derived-type-hidden-by-an-except-answers-nothing
  "An `except` hiding the antecedent fact in `CxA` leaves no view context that sees the whole
  proof: the default joint read answers nothing, as `:fan` does."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe CxA]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X)
                 (list 'genlCx CxA CxProbe)]]
        (v/assert kb s CxProbe))
      (let [fh (v/assert kb (list srcPred X Y) CxA)]
        (v/assert kb (list 'set/backwardRule (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y))) CxA)
        (v/assert kb (list 'except (list 'sentexHandle fh)) CxA)
        (let [g (list type_a X)]
          (is (empty? (v/ask kb g '?ctx)) "the unscoped read answers nothing")
          (is (empty? (binding [vantage/*strategy* :fan] (v/ask kb g '?ctx)))
              "the fan answers nothing")
          (is (empty? (v/ask kb g CxA)) "the scoped view context hides the fact"))))))

(tu/deftest-kb a-backward-derived-clash-is-reported-in-every-quoted-arg-arrival-order
  "A sibling `(quotedArg fooPred 2 string)` convicts `(fooPred X Y)` at `'?ctx` but not
  at the view context `CxA` that sees the rule and fact: the inherited clash is reported whether
  the quoted declaration arrives first, between the fact and rule, or last."
  (doseq [order [:last :first :between]]
    (tu/with-neutral-kb [kb tu/isolated-fresh]
      (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe CxA CxB]
        (tu/with-entailing
          (let [fact (list srcPred X Y)
                rule (list 'set/backwardRule (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y)))
                quoted (list 'quotedArg fooPred 2 'string)]
            (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                       (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                       (list 'arg fooPred 1 type_a) (list type_b X)
                       (list 'disjoint type_a type_b)
                       (list 'genlCx CxA CxProbe) (list 'genlCx CxB CxProbe)]]
              (v/assert kb s CxProbe))
            (doseq [[s cx] (case order
                             :last [[fact CxA] [rule CxA] [quoted CxB]]
                             :first [[quoted CxB] [fact CxA] [rule CxA]]
                             :between [[fact CxA] [quoted CxB] [rule CxA]])]
              (v/assert kb s cx))
            (is (some? (inherited-clash-for kb type_a X)) (str order))
            (is (seq (v/ask kb (list type_a X) '?ctx)) (str order " ask"))))))))

(tu/deftest-kb a-backward-derived-type-does-not-cross-a-sibling-genl-edge
  "A rule in `CxRule` whose antecedent `(genl ?y t_top2)` is answered over two edges in
  sibling `CxEdge` has no view context that sees the whole proof: the default joint read and
  `:fan` answer nothing, as do the scoped reads and `prove` at the variable context."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe CxRule CxEdge]
    (tu/with-entailing
      (doseq [s [(list 'genl 't_top 'thing) (list 'genl type_a 't_top)
                 (list 'genl type_b 't_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 1 type_a) (list type_b X)
                 (list 'genlCx CxRule CxProbe) (list 'genlCx CxEdge CxProbe)]]
        (v/assert kb s CxProbe))
      (v/assert kb (list srcPred X 't_low) CxRule)
      (v/assert kb (list 'set/backwardRule
                         (list 'implies (list 'and (list srcPred '?x '?y) (list 'genl '?y 't_top2))
                               (list fooPred '?x '?y))) CxRule)
      (v/assert kb (list 'genl 't_low 't_mid) CxEdge)
      (v/assert kb (list 'genl 't_mid 't_top2) CxEdge)
      (let [g (list type_a X)]
        (is (empty? (v/ask kb g '?ctx)) "the unscoped read answers nothing")
        (is (empty? (binding [vantage/*strategy* :fan] (v/ask kb g '?ctx)))
            "the fan answers nothing")
        (is (empty? (v/ask kb g CxRule)) "the rule's view context sees no edge")
        (is (empty? (v/prove kb g '?ctx)) "prove at the variable context answers nothing")))))

(tu/deftest-kb a-backward-derived-clash-names-the-genl-edge-handles-and-withdraws-with-either
  "Two `genl` edges answer the rule's `(genl t_low t_top2)` leaf: the inherited report's
  `:via` names both edge handles, and retracting either withdraws the clash and the type."
  (doseq [first? [true false]]
    (tu/with-terms [srcPred fooPred type_a type_b type_top t_low t_mid t_top2 X Y CxProbe]
      (tu/with-entailing
        (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                   (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                   (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                   (list 'arg fooPred 1 type_a) (list type_b X)]]
          (v/assert kb s CxProbe))
        (let [h1 (v/assert kb (list 'genl t_low t_mid) CxProbe)
              h2 (v/assert kb (list 'genl t_mid t_top2) CxProbe)
              g  (list type_a X)]
          (v/assert kb (list srcPred X t_low) CxProbe)
          (v/assert kb (list 'set/backwardRule
                             (list 'implies (list 'and (list srcPred '?x '?y)
                                                  (list 'genl '?y t_top2))
                                   (list fooPred '?x '?y))) CxProbe)
          (let [r (inherited-clash-for kb type_a X)]
            (is (some? r) "the clash is reported")
            (is (contains? (set (:via (:inherited r))) h1) "the first edge is a support")
            (is (contains? (set (:via (:inherited r))) h2) "the second edge is a support"))
          (v/retract! kb (if first? h1 h2))
          (is (nil? (inherited-clash-for kb type_a X))
              (str "retracting the " (if first? "first" "second") " edge withdraws the clash"))
          (is (empty? (v/prove kb g CxProbe)) "and the type"))))))

(tu/deftest-kb a-registered-provers-nested-proof-keeps-the-outer-support-set
  "A registered prover whose `solve` calls `v/prove` does not append its nested proof's
  supports to the outer derivation: the sibling-context fact still drops the row."
  (tu/with-terms [srcPred fooPred my_pred subPred type_a type_b type_top X Y Z CxProbe CxRule CxEdge]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'binary_predicate srcPred) (list 'binary_predicate fooPred)
                 (list 'binary_predicate subPred) (list 'unary_predicate my_pred)
                 (list 'arg fooPred 1 type_a) (list type_b X)
                 (list 'genlCx CxRule CxProbe) (list 'genlCx CxEdge CxProbe)
                 (list subPred Y Z)]]
        (v/assert kb s CxProbe))
      (v/assert kb (list 'set/backwardRule
                         (list 'implies (list 'and (list srcPred '?x '?y) (list my_pred '?y))
                               (list fooPred '?x '?y))) CxRule)
      (v/assert kb (list srcPred X Y) CxEdge)
      (v/add-prover kb (v/prover
                        {:applicable? (fn [_ goal _] (and (seq? goal) (= 'my_pred (first goal))))
                         :solve (fn [kb goal _]
                                  (v/prove kb (list 'subPred (second goal) Z) CxProbe)
                                  [{}])
                         :cost :lookup
                         :completeness 50}))
      (let [g (list type_a X)]
        (is (empty? (v/ask kb g '?ctx)) "the unscoped read answers nothing")
        (is (empty? (binding [vantage/*strategy* :fan] (v/ask kb g '?ctx)))
            "the fan answers nothing")
        (is (empty? (v/ask kb g CxRule)) "the rule's view context sees no fact")
        (is (empty? (v/prove kb g '?ctx)) "prove at the variable context answers nothing")))))

;; ---- a head-existential rule's witness is no backward-arg claim -------------

(tu/deftest-kb a-head-existential-rule-concludes-no-fact-with-an-arbitrary-witness
  "A rule whose consequent marks a head existential, `(implies (src_kind ?x) (exists ?y
  (fooPred ?x ?y)))` (docs/skolem.md), concludes `(fooPred X K)` for the witness `K` the
  forward firing mints, not `(fooPred X x)` for an arbitrary individual `x`. With `(arg
  fooPred 2 type_a)` and `X` a `type_b`, `X` draws no `(type_a X)` claim: `prove` answers
  nothing for it and no inherited clash is reported, while the stored fact `(fooPred X K)`
  carries `(type_a K)` as any stored fact does."
  (tu/with-terms [src_kind fooPred type_a type_b type_top X CxProbe]
    (tu/with-entailing
      (doseq [s [(list 'genl type_top 'thing) (list 'genl type_a type_top)
                 (list 'genl type_b type_top) (list 'disjoint type_a type_b)
                 (list 'unary_predicate src_kind) (list 'binary_predicate fooPred)
                 (list 'arg fooPred 2 type_a) (list type_b X) (list src_kind X)
                 (list 'set/forwardRule
                       (list 'implies (list src_kind '?x)
                             (list 'exists '?y (list fooPred '?x '?y))))]]
        (v/assert kb s CxProbe))
      (let [sol (first (v/prove kb (list fooPred X '?y) CxProbe))
            k   (get sol '?y)]
        (is (some? k) "the forward firing stores the witness")
        (is (empty? (v/prove kb (list type_a X) CxProbe))
            "no (type_a X) is derived from the witness position")
        (is (not (v/ask? kb (list type_a X) CxProbe)) "ask? answers nothing for (type_a X)")
        (is (nil? (inherited-clash-for kb type_a X)) "no inherited clash names (type_a X)")
        (is (seq (v/prove kb (list type_a k) CxProbe))
            "the witness's stored fact carries (type_a K)")))))
