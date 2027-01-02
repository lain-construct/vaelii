;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.rewrite-test
  "The pure oriented-rewriting engine (`vaelii.impl.rewrite`): orientation by a
  reduction order, one-way matching, and normalization to a fixpoint.  No store, no
  belief — just term algebra, so these are ordinary unit tests with no KB."
  (:require [clojure.test :refer [deftest is testing]]
            [vaelii.impl.rewrite :as rw]))

(deftest normalization-support-traces-actual-recursive-and-second-steps
  (let [rules [{:lhs '(f (f ?x)) :rhs '(g ?x) :handle 11}
               {:lhs '(g ?x) :rhs '?x :handle 12}
               {:lhs '(unrelated ?x) :rhs '?x :handle 99}]]
    (is (= ['A #{11 12}] (rw/normalize-with-support rules '(f (f A)))))
    (is (= (rw/normalize rules '(f (f A)))
           (first (rw/normalize-with-support rules '(f (f A))))))
    (is (= ['(pair A B) #{11 12}]
           (rw/normalize-with-support rules '(pair (f (f A)) B))))
    (is (= ['(p A) #{11 12}]
           (rw/normalize-sentence-with-support rules '(p (f (f A))))))
    (is (= ['(rewriteOf T (f (f A))) #{}]
           (rw/normalize-sentence-with-support rules '(rewriteOf T (f (f A))))))
    (is (= ['A #{}] (rw/normalize-with-support rules 'A)))))

(deftest term-size-counts-leaves
  (is (= 1 (rw/term-size 'Tom)))
  (is (= 1 (rw/term-size '?x)))
  (is (= 2 (rw/term-size '(GrandfatherFn ?x))))
  (is (= 3 (rw/term-size '(FatherOfFn (FatherOfFn ?x))))))

(deftest orient-picks-the-shrinking-direction
  (testing "the bigger side rewrites to the smaller"
    (is (= '[(FatherOfFn (FatherOfFn ?x)) (GrandfatherFn ?x)]
           (rw/orient '(FatherOfFn (FatherOfFn ?x)) '(GrandfatherFn ?x))))
    (is (= '[(FatherOfFn (FatherOfFn ?x)) (GrandfatherFn ?x)]
           (rw/orient '(GrandfatherFn ?x) '(FatherOfFn (FatherOfFn ?x))))
        "orientation is content-derived, independent of the written order"))
  (testing "an equal-weight pair is oriented by the symbol precedence, either way written"
    ;; g ≻_F f by name, so both spellings orient (g …) → (f …)
    (is (= '[(g ?x) (f ?x)] (rw/orient '(f ?x) '(g ?x))))
    (is (= '[(g ?x) (f ?x)] (rw/orient '(g ?x) '(f ?x))))
    (testing "and an equal-size nesting orients too, where size-only refused"
      (is (= '[(g (f ?x)) (f (g ?x))] (rw/orient '(f (g ?x)) '(g (f ?x)))))))
  (testing "a permutative equation cannot be oriented by any term order"
    (is (nil? (rw/orient '(RelFn ?x ?y) '(RelFn ?y ?x)))))
  (testing "the bigger side shrinks even when it repeats a variable"
    ;; (g ?x ?x) -> (f ?x) is a valid terminating rewrite; the reverse would grow
    (is (= '[(g ?x ?x) (f ?x)] (rw/orient '(f ?x) '(g ?x ?x)))))
  (testing "a bigger side carrying a variable the smaller lacks is refused"
    ;; (g ?x ?x) -> (f ?y) would introduce an unbound ?y
    (is (nil? (rw/orient '(f ?y) '(g ?x ?x))))))

(deftest orient-decides-an-equal-weight-pair-differing-at-a-constant
  ;; Same root, same weight, first difference at a *constant* position: a constant is
  ;; a nullary function symbol, so the precedence on the constants decides — without
  ;; throwing, and in either written order.
  (testing "two constants"
    (is (= '[(g b ?x) (g a ?x)] (rw/orient '(g a ?x) '(g b ?x))))
    (is (= '[(g b ?x) (g a ?x)] (rw/orient '(g b ?x) '(g a ?x))))
    (is (= '[(UnitFn Metre ?n) (UnitFn Meter ?n)]
           (rw/orient '(UnitFn Meter ?n) '(UnitFn Metre ?n))))
    (is (= '[(UnitFn Metre ?n) (UnitFn Meter ?n)]
           (rw/orient '(UnitFn Metre ?n) '(UnitFn Meter ?n)))))
  (testing "a constant against a nullary compound of equal weight"
    (is (= '[(g (f) ?x) (g c ?x)] (rw/orient '(g c ?x) '(g (f) ?x))))
    (is (= '[(g (f) ?x) (g c ?x)] (rw/orient '(g (f) ?x) '(g c ?x))))
    (is (nil? (rw/orient '(g c ?x) '(g (c) ?x)))
        "the same symbol as constant and as nullary functor is incomparable"))
  (testing "leaves of different classes order without throwing, and the same either way"
    (let [one-way (rw/orient '(g 1 ?x) '(g a ?x))]
      (is (some? one-way))
      (is (= one-way (rw/orient '(g a ?x) '(g 1 ?x)))))
    (is (= '[(g 2 ?x) (g 1 ?x)] (rw/orient '(g 1 ?x) '(g 2 ?x))))))

(deftest the-precedence-is-total-over-every-term-shape
  ;; `root` returns a *term*, not always a symbol — a functor may itself be compound —
  ;; and an argument may be any encodable value.  So the precedence is asked about
  ;; things `compare` refuses: a compound, a collection, a vector whose elements are of
  ;; mixed classes.  It must answer all of them, because `orient` is reached from the
  ;; assert entry point and a comparison that throws there refuses an equation by exception
  ;; instead of by returning nil.
  (testing "a compound root"
    (is (= '[((g ?x) a) ((f ?x) a)] (rw/orient '((f ?x) a) '((g ?x) a))))
    (is (= '[((g ?x) a) ((f ?x) a)] (rw/orient '((g ?x) a) '((f ?x) a)))
        "content-derived, so the written order does not decide it")
    (is (false? (rw/kbo> '((f ?x) a) '((g ?x) a))))
    (is (true?  (rw/kbo> '((g ?x) a) '((f ?x) a)))))
  (testing "a collection in argument position"
    (doseq [[l r] [['(g #{1} ?x) '(g #{2} ?x)]
                   ['(g {:a 1} ?x) '(g {:b 2} ?x)]
                   ['(g [1 :a] ?x) '(g [1 "b"] ?x)]
                   ['(g [:a] ?x) '(g [1] ?x)]]]
      (let [one-way (rw/orient l r)]
        (is (some? one-way) (str "no orientation for " (pr-str [l r])))
        (is (= one-way (rw/orient r l))
            (str "the two written orders disagree for " (pr-str [l r])))))))

(deftest match-is-one-way
  (testing "a ground subject binds the pattern's variables"
    (is (= '{?x Tom} (rw/match '(FatherOfFn (FatherOfFn ?x)) '(FatherOfFn (FatherOfFn Tom))))))
  (testing "a variable-bearing subject binds the pattern var to the subject term"
    (is (= '{?x ?y} (rw/match '(FatherOfFn (FatherOfFn ?x)) '(FatherOfFn (FatherOfFn ?y))))))
  (testing "a repeated pattern variable demands consistency"
    (is (= '{?x Tom} (rw/match '(RelFn ?x ?x) '(RelFn Tom Tom))))
    (is (nil? (rw/match '(RelFn ?x ?x) '(RelFn Tom Sue)))))
  (testing "arity / head mismatch does not match"
    (is (nil? (rw/match '(FatherOfFn ?x) '(MotherOfFn Tom))))
    (is (nil? (rw/match '(FatherOfFn ?x) '(FatherOfFn Tom Extra))))))

(deftest normalize-reduces-to-the-normal-form
  (let [rules [{:lhs '(FatherOfFn (FatherOfFn ?x)) :rhs '(GrandfatherFn ?x)}]]
    (testing "a term is rewritten to its normal form"
      (is (= '(GrandfatherFn Tom) (rw/normalize rules '(FatherOfFn (FatherOfFn Tom))))))
    (testing "a nested application normalizes innermost-first, cascading"
      ;; FatherOfFn(FatherOfFn(FatherOfFn(FatherOfFn Tom)))) -> GrandfatherFn(GrandfatherFn Tom)
      (is (= '(GrandfatherFn (GrandfatherFn Tom))
             (rw/normalize rules '(FatherOfFn (FatherOfFn (FatherOfFn (FatherOfFn Tom))))))))
    (testing "an already-normal term is unchanged"
      (is (= '(GrandfatherFn Tom) (rw/normalize rules '(GrandfatherFn Tom)))))
    (testing "a variable-bearing term normalizes too"
      (is (= '(GrandfatherFn ?y) (rw/normalize rules '(FatherOfFn (FatherOfFn ?y))))))
    (testing "an empty list is a term with no functor, and comes back as itself"
      ;; rebuilding it as `(apply list (first term) …)` would hand back `(nil)` — a term
      ;; nobody wrote, which then keys and matches as itself
      (is (= '() (rw/normalize rules '())))
      (is (= '(parent_chain ()) (rw/normalize-sentence rules '(parent_chain ())))))))

(deftest normalize-sentence-protects-the-predication
  (let [rules [{:lhs '(FatherOfFn (FatherOfFn ?x)) :rhs '(GrandfatherFn ?x)}]]
    (testing "each argument normalizes; the sentence functor is left alone"
      (is (= '(parent_chain (GrandfatherFn Tom))
             (rw/normalize-sentence rules '(parent_chain (FatherOfFn (FatherOfFn Tom)))))))
    (testing "a bare predication matching the rule shape is NOT rewritten"
      ;; (FatherOfFn (FatherOfFn Tom)) as a top-level sentence keeps its shape
      (is (= '(FatherOfFn (FatherOfFn Tom))
             (rw/normalize-sentence rules '(FatherOfFn (FatherOfFn Tom))))))
    (testing "no rules is a no-op"
      (is (= '(parent_chain (FatherOfFn (FatherOfFn Tom)))
             (rw/normalize-sentence [] '(parent_chain (FatherOfFn (FatherOfFn Tom)))))))))

(deftest normalize-sentence-leaves-an-equality-relation-as-written
  ;; An equality relation's arguments are mentions (`rw/equality-relations`), at the top
  ;; or nested, so the rewrite restates neither the relation nor what it relates.
  ;; `rule-applies?` reads the same positions, so a rule that normalizes nothing in the
  ;; sentence justifies no twin of it.
  (let [rule  {:lhs '(FatherOfFn (FatherOfFn ?x)) :rhs '(GrandfatherFn ?x)}
        rules [rule]]
    (doseq [s '[(not (equals (FatherOfFn (FatherOfFn Tom)) (GrandfatherFn Tom)))
                (equals (FatherOfFn (FatherOfFn Tom)) Bob)
                (not (sameAs Tom Bob))]]
      (testing (pr-str s)
        (is (= s (rw/normalize-sentence rules s)))
        (is (not (rw/rule-applies? rule s)))))
    (testing "a literal beside an equality literal still normalizes"
      (is (= '(implies (and (equals (FatherOfFn (FatherOfFn ?a)) ?b) (chain (GrandfatherFn ?a)))
                       (linked ?b))
             (rw/normalize-sentence
              rules
              '(implies (and (equals (FatherOfFn (FatherOfFn ?a)) ?b) (chain (FatherOfFn (FatherOfFn ?a))))
                        (linked ?b)))))
      (is (rw/rule-applies? rule '(and (equals Tom Bob) (chain (FatherOfFn (FatherOfFn Tom)))))))))

(deftest rule-applies-tracks-contribution
  (let [rule {:lhs '(FatherOfFn (FatherOfFn ?x)) :rhs '(GrandfatherFn ?x)}]
    (is (rw/rule-applies? rule '(parent_chain (FatherOfFn (FatherOfFn Tom)))))
    (is (not (rw/rule-applies? rule '(parent_chain (MotherOfFn Tom)))))))

(deftest match-modulo-commutativity
  (let [ac {'RelFn #{:commutative}}]
    (testing "a constant pattern matches either argument order"
      (is (= '{?x Aa} (rw/match '(RelFn ?x Cc) '(RelFn Cc Aa) ac)))
      (is (= '{?x Aa} (rw/match '(RelFn Cc ?x) '(RelFn Aa Cc) ac))))
    (testing "the canonical order is content-derived"
      (is (= '(RelFn Aa Cc) (rw/ac-normalize ac '(RelFn Cc Aa))))
      (is (= '(RelFn Aa Cc) (rw/ac-normalize ac '(RelFn Aa Cc)))))
    (testing "a quoting functor's argument is held as written"
      (is (= '(Quote (RelFn Cc Aa)) (rw/ac-normalize ac '(Quote (RelFn Cc Aa)))))
      (is (nil? (rw/match '(RelFn Cc ?x) '(Quote (RelFn Aa Cc)) ac))
          "a pattern does not match modulo AC inside a quoted term"))))

(deftest normalize-modulo-ac-rewrites-a-subterm
  (testing "commutative and associative: a rule rewrites a subset of the flat arguments"
    (let [ac {'RelFn #{:commutative :associative}}
          rules [{:lhs '(RelFn ?x (InvFn ?x)) :rhs 'Zero}]]
      (is (= '(RelFn Bb Zero)
             (rw/normalize rules '(RelFn Bb (InvFn Aa) Aa) nil ac)))))
  (testing "associative only: a rule rewrites a contiguous block"
    (let [ac {'RelFn #{:associative}}
          rules [{:lhs '(RelFn ?x (InvFn ?x)) :rhs 'Zero}]]
      (is (= '(RelFn Bb Zero)
             (rw/normalize rules '(RelFn Bb Aa (InvFn Aa)) nil ac)))))
  (testing "commutative only: a rule matches a permutation of the whole application"
    (let [ac {'RelFn #{:commutative}}
          rules [{:lhs '(RelFn Aa ?x) :rhs 'Zero}]]
      (is (= 'Zero (rw/normalize rules '(RelFn Bb Aa) nil ac)))
      (is (= '(RelFn Bb Cc) (rw/normalize rules '(RelFn Bb Cc) nil ac))
          "the rule does not match when the constant is absent"))))

(deftest a-wide-ac-application-enumerates-a-bounded-candidate-set
  (let [ac   {'RelFn #{:commutative :associative}}
        args (mapv #(symbol (str "arg" %)) (range 20))]
    (testing "a small subset match is found in either written order"
      (let [rules [{:lhs '(RelFn Marker Aa) :rhs 'Zero}]
            hit   (fn [t]
                    (let [r (rw/normalize rules t nil ac)]
                      (and (not= t r) (some #(= 'Zero %) r))))]
        (is (hit (apply list 'RelFn (concat ['Marker 'Aa] (rest (rest args))))))
        (is (hit (apply list 'RelFn (concat (rest (rest args)) ['Marker 'Aa]))))
        (is (= (rw/normalize rules (apply list 'RelFn (concat ['Marker 'Aa] (rest (rest args)))) nil ac)
               (rw/normalize rules (apply list 'RelFn (concat (rest (rest args)) ['Marker 'Aa])) nil ac)))))
    (testing "a subset past the candidate bound is not rewritten"
      (let [rules [{:lhs (apply list 'RelFn (take 6 args)) :rhs 'Zero}]
            term  (apply list 'RelFn args)
            out   (rw/normalize rules term nil ac)]
        (is (= (rw/ac-normalize ac term) out))
        (is (not-any? #(= 'Zero %) out))))))

(deftest rule-applies-honors-quoting-and-mention-positions
  (let [rule {:lhs '(RelFn Aa ?x) :rhs 'Cc}
        ac   {'RelFn #{:commutative}}
        held (fn [f i] (and (= 'p f) (= 1 i)))]
    (is (rw/rule-applies? rule '(p (RelFn Bb Aa)) ac))
    (is (not (rw/rule-applies? rule '(p (Quote (RelFn Bb Aa))) ac)))
    (is (not (rw/rule-applies? rule '(p (RelFn Bb Aa)) ac held)))))

(deftest rule-applies-sees-an-ac-flattened-subterm
  (let [rule {:lhs '(RelFn Aa Bb) :rhs 'Zero}
        ac   {'RelFn #{:associative}}
        s    '(wrap (RelFn Aa (RelFn Bb Cc)))]
    (is (rw/rule-applies? rule s ac))
    (is (not= s (rw/normalize-sentence [rule] s ac)))))

(deftest normalize-sentence-and-rule-applies-consult-mention-at-on-the-containing-functor
  (let [rule    {:lhs '(RelFn Aa ?x) :rhs 'Cc}
        ac      {'RelFn #{:commutative}}
        s       '(p (and (RelFn Bb Aa) (RelFn Bb Aa) (equals X Y)))
        at-p    (fn [f i] (and (= 'p f) (= 1 i)))
        at-and1 (fn [f i] (and (= 'and f) (= 1 i)))
        at-and2 (fn [f i] (and (= 'and f) (= 2 i)))]
    (testing "a held sentence argument holds every nested position"
      (is (= s (rw/normalize-sentence [rule] s ac at-p)))
      (is (not (rw/rule-applies? rule s ac at-p))))
    (testing "a nested declaration holds its own child only"
      (is (= '(p (and (RelFn Bb Aa) Cc (equals X Y)))
             (rw/normalize-sentence [rule] s ac at-and1)))
      (is (= '(p (and Cc (RelFn Bb Aa) (equals X Y)))
             (rw/normalize-sentence [rule] s ac at-and2)))
      (is (rw/rule-applies? rule s ac at-and1))
      (is (rw/rule-applies? rule s ac at-and2)))))
