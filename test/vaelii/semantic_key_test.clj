;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.semantic-key-test
  "Semantic keys: sense identity, equality normalization, ambiguity and unresolved
  components, the indexed lookup, the key cache and equality-requirement resolution."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.io.canonical :as canonical]
            [vaelii.impl.io.theory :as theory]
            [vaelii.impl.profile :as prof]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.test-util :as tu]))

(use-fixtures :each (fn [t] (try (t) (finally (prof/stop)))))

(defn- fresh-kb
  "An empty in-RAM KB on its own space, for a test that opens more than one."
  []
  (doto (v/open-kb {:backend :memory :space [::semantic-key-test (gensym)] :recover? false})
    (v/clear!)))

(defmacro ^:private with-fresh-kb
  [[sym] & body]
  `(let [~sym (fresh-kb)]
     (try ~@body (finally (v/clear! ~sym)))))

(defn- lexeme
  "A fresh lexeme symbol in the `lex` namespace."
  [base]
  (symbol "lex" (str base "_" (gensym))))

(defn- sense-name
  "A fresh sense symbol for `base`."
  [base]
  (symbol (str base "_" (str/lower-case (str (gensym))) "-s")))

;; ---- the key across KBs and the combined equality partition ---------------

(deftest a-rewriteof-or-sameas-fact-in-with-gives-one-key-across-kbs
  (tu/with-terms [likes Zed Ann Catherine Bob CxSem]
    (let [fact (list likes Ann Bob)]
      (with-fresh-kb [k1]
        (with-fresh-kb [k2]
          (v/assert k1 (list 'rewriteOf Zed Ann) CxSem)
          (v/assert k1 fact CxSem)
          (v/assert k2 fact CxSem)
          (let [a  (v/semantic-key k1 fact CxSem)
                b0 (v/semantic-key k2 fact CxSem)
                b1 (v/semantic-key k2 fact CxSem
                                   {:with {:equality [{:kind :rewriteOf :from Zed :to Ann}]}})]
            (is (= (list likes Zed Bob) (:sentence a))
                "the rewriteOf head wins over the lexicographically smaller spelling")
            (is (= (list likes Ann Bob) (:sentence b0)))
            (is (not= a b0) "without the fact the two KBs give different keys")
            (is (= a b1) "with the fact in :with the two KBs give one key")
            (is (= (v/semantic-key-digest k1 fact CxSem)
                   (v/semantic-key-digest k2 fact CxSem
                                          {:with {:equality [{:kind :rewriteOf :from Zed :to Ann}]}}))))))
      (with-fresh-kb [k1]
        (with-fresh-kb [k2]
          (v/assert k1 (list 'sameAs Catherine Ann) CxSem)
          (v/assert k1 fact CxSem)
          (v/assert k2 (list likes Catherine Bob) CxSem)
          (let [a  (v/semantic-key k1 fact CxSem)
                b0 (v/semantic-key k2 (list likes Catherine Bob) CxSem)
                b  (v/semantic-key k2 (list likes Catherine Bob) CxSem
                                   {:with {:equality [{:kind :sameAs :from Catherine :to Ann}]}})]
            (is (= (list likes Ann Bob) (:sentence a))
                "a sameAs class elects the lexicographically smallest member")
            (is (= (list likes Catherine Bob) (:sentence b0)))
            (is (not= a b0) "without the fact the two KBs give different keys")
            (is (= a b))))))))

(deftest the-representative-follows-the-engine-election-rule
  (tu/with-terms [likes Zed Ann Bob CxSem]
    (with-fresh-kb [kb]
      (let [w {:equality [{:kind :sameAs :from 'cx/aaa :to 'zebra}]}
            k1 (v/semantic-key kb (list likes 'cx/aaa Bob) CxSem {:with w})
            k2 (v/semantic-key kb (list likes 'zebra Bob) CxSem {:with w})]
        (is (= (list likes 'zebra Bob) (:sentence k1))
            "a constant beats a reified constant")
        (is (= k1 k2))))
    (with-fresh-kb [kb]
      (v/assert kb (list 'rewriteOf Zed Ann) CxSem)
      (is (= (list likes Zed Bob)
             (:sentence (v/semantic-key kb (list likes Ann Bob) CxSem)))))))

(deftest a-symmetric-declaration-in-with-normalizes-argument-order
  (tu/with-terms [likes Zed Ann Bee Cat Bob CxSem]
    (with-fresh-kb [k1]
      (with-fresh-kb [k2]
        (v/assert k1 (list 'symmetric likes) CxSem)
        (v/assert k1 (list 'rewriteOf Zed Ann) CxSem)
        (v/assert k1 (list 'rewriteOf Bee Cat) CxSem)
        (v/assert k1 (list likes Ann Cat) CxSem)
        (v/assert k2 (list likes Zed Bee) CxSem)
        (let [w {:equality [{:kind :rewriteOf :from Zed :to Ann}
                            {:kind :rewriteOf :from Bee :to Cat}]
                 :symmetric [likes]}
              a (v/semantic-key k1 (list likes Ann Cat) CxSem)
              b (v/semantic-key k2 (list likes Zed Bee) CxSem {:with w})
              b0 (v/semantic-key k2 (list likes Zed Bee) CxSem {:with (dissoc w :symmetric)})]
          (is (= a b) "the resolved arguments sort the same in both KBs")
          (is (= (list likes Bee Zed) (:sentence a)))
          (is (not= a b0) "without the symmetric fact the order stays as written"))))
    (with-fresh-kb [kb]
      (let [w {:symmetric ['PairFn]}
            a (v/semantic-key kb (list 'holds (list 'PairFn 'Ann 'Bob)) 'CxSem {:with w})
            b (v/semantic-key kb (list 'holds (list 'PairFn 'Bob 'Ann)) 'CxSem {:with w})]
        (is (= a b) "a symmetric compound below the literal sorts too")
        (is (= (list 'holds (list 'PairFn 'Ann 'Bob)) (:sentence a)))))))

(deftest comparison-direction-and-variables-are-canonical
  (tu/with-terms [likes hates Ann Bob CxSem]
    (with-fresh-kb [kb]
      (is (= (v/semantic-key kb (list 'greaterThan Ann Bob) CxSem)
             (v/semantic-key kb (list 'lessThan Bob Ann) CxSem)))
      (is (= (v/semantic-key kb (list 'holds (list 'greaterThan Ann Bob)) CxSem)
             (v/semantic-key kb (list 'holds (list 'lessThan Bob Ann)) CxSem))
          "a comparison term below the literal folds too")
      (let [r1 (list 'implies (list likes '?x '?y) (list hates '?y '?x))
            r2 (list 'implies (list likes '?a '?b) (list hates '?b '?a))]
        (is (= (v/semantic-key kb r1 CxSem)
               (v/semantic-key kb r2 CxSem))
            "variables are canonical")
        (is (= (list 'implies (list likes '?var0 '?var1) (list hates '?var1 '?var0))
               (:sentence (v/semantic-key kb r1 CxSem)))))
      (is (= (v/semantic-key kb (list 'implies (list 'and (list likes '?x '?y) (list 'dog '?x))
                                      (list hates '?y '?x))
                             CxSem)
             (v/semantic-key kb (list 'implies (list 'and (list 'dog '?a) (list likes '?a '?b))
                                      (list hates '?b '?a))
                             CxSem))
          "antecedent order and variable names normalize together"))))

(deftest the-context-resolves-through-its-own-key
  (tu/with-terms [likes Ann Bob CxA CxB]
    (with-fresh-kb [kb]
      (let [w {:equality [{:kind :sameAs :from CxA :to CxB}]}
            a (v/semantic-key kb (list likes Ann Bob) CxA {:with w})
            b (v/semantic-key kb (list likes Ann Bob) CxB {:with w})]
        (is (= a b))
        (is (= (:context a) (:context b)))))
    (with-fresh-kb [kb]
      (v/assert kb (list 'sameAs CxA CxB) 'CxUniverse)
      (let [a (v/semantic-key kb (list likes Ann Bob) CxA)
            b (v/semantic-key kb (list likes Ann Bob) CxB)]
        (is (= a b))
        (is (= (:context a) (:context b)))))))

;; ---- sense identity and failures ------------------------------------------

(deftest a-lexeme-resolves-to-its-one-sense-and-several-senses-are-ambiguous
  (tu/with-terms [likes Ann Bob CxSem]
    (let [l-dog (lexeme "dog")
          s-dog (sense-name "dog")
          l-bank (lexeme "bank")
          s-fin (sense-name "bank_financial")
          s-river (sense-name "bank_river")
          l-mouse (lexeme "mouse")]
      (with-fresh-kb [kb]
        (v/assert kb (list 'sense l-dog s-dog) CxSem)
        (v/assert kb (list 'sense l-bank s-fin) CxSem)
        (v/assert kb (list 'sense l-bank s-river) CxSem)
        (let [k-lex   (v/semantic-key kb (list likes l-dog Ann) CxSem)
              k-sense (v/semantic-key kb (list likes s-dog Ann) CxSem)
              k-amb   (v/semantic-key kb (list likes l-bank Ann) CxSem)
              k-miss  (v/semantic-key kb (list likes l-mouse Ann) CxSem)]
          (is (= k-lex k-sense) "a lexeme with one sense link keys as its sense")
          (is (= (list likes s-dog Ann) (:sentence k-lex)))
          (is (= :ambiguous (:status k-amb)))
          (is (= [{:lexeme l-bank :senses (sort-by str [s-fin s-river])}]
                 (:ambiguous k-amb)))
          (is (= (list likes {:ambiguous {:lexeme l-bank
                                          :senses (sort-by str [s-fin s-river])}}
                       Ann)
                 (:sentence k-amb)))
          (is (not= k-amb (v/semantic-key kb (list likes s-fin Ann) CxSem)))
          (is (not= k-amb (v/semantic-key kb (list likes s-river Ann) CxSem)))
          (is (= :unresolved (:status k-miss)))
          (is (= [{:term l-mouse :reason :no-sense-link}] (:unresolved k-miss)))
          (is (= (list likes {:unresolved {:term l-mouse :reason :no-sense-link}} Ann)
                 (:sentence k-miss)))
          (is (= {:status :unresolved :terms [{:term l-mouse :reason :no-sense-link}]}
                 (v/find-by-semantic-key kb k-miss)))
          (is (= :ambiguous (:status (v/find-by-semantic-key kb k-amb))))
          (is (= (:ambiguous k-amb) (:terms (v/find-by-semantic-key kb k-amb))))
          (is (= {:status :ambiguous :matches [] :terms (:ambiguous k-amb)}
                 (v/find-by-semantic-key kb k-amb)))
          (v/assert kb (list likes l-dog Ann) CxSem)
          (is (= :found (:status (v/find-by-semantic-key kb k-sense)))
              "a stored lexeme spelling is found by its sense key"))))))

(deftest a-sentexhandle-reference-keys-by-its-target-and-a-dangling-one-is-unresolved
  (tu/with-terms [likes Ann Bob CxSem]
    (with-fresh-kb [kb]
      (v/assert kb (list 'rewriteOf 'Zed Ann) CxSem)
      (let [h (v/assert kb (list likes Ann Bob) CxSem)
            target-key (v/semantic-key kb (list likes Ann Bob) CxSem)
            ref-sentence (list 'noteOf (v/sentex-handle h) "x")
            k (v/semantic-key kb ref-sentence CxSem)
            dangling (v/semantic-key kb (list 'noteOf (v/sentex-handle 999999) "x") CxSem)]
        (is (= (list 'noteOf {:reference target-key} "x") (:sentence k)))
        (is (= :ok (:status k)))
        (is (= :unresolved (:status dangling)))
        (is (= [{:reference (v/sentex-handle 999999) :handle 999999
                 :reason :dangling-reference}]
               (:unresolved dangling)))
        (is (= :unresolved (:status (v/find-by-semantic-key kb dangling))))))))

(deftest a-cyclic-reference-terminates-with-a-back-reference
  (tu/with-terms [likes Ann Bob CxSem]
    (with-fresh-kb [kb]
      (let [h1 (v/assert kb (list likes Ann Bob) CxSem)
            h2 (v/assert kb (list 'noteOf (v/sentex-handle (inc h1)) "x") CxSem)]
        (is (= (inc h1) h2))
        (let [k (v/semantic-key kb (list 'noteOf (v/sentex-handle h2) "x") CxSem)
              [ref-comp] (rest (:sentence k))]
          (is (contains? ref-comp :reference))
          (is (some #{{:backref 0}} (tree-seq coll? seq (:sentence k))))
          (is (= :ok (:status k))))))))

;; ---- facts, digest, cache, lookup -----------------------------------------

(deftest semantic-key-facts-reports-the-facts-the-key-used
  (tu/with-terms [likes Zed Ann Bob Cee Dee CxSem]
    (with-fresh-kb [kb]
      (v/assert kb (list 'rewriteOf Zed Ann) CxSem)
      (v/assert kb (list 'symmetric likes) CxSem)
      (v/assert kb (list likes Ann Bob) CxSem)
      (is (= {:equality [{:kind :rewriteOf :from Zed :to Ann}]
              :symmetric [likes]}
             (v/semantic-key-facts kb (list likes Ann Bob) CxSem)))
      (is (= {:equality [{:kind :rewriteOf :from Zed :to Ann}]
              :symmetric [likes]}
             (v/semantic-key-facts kb (list likes Ann Bob) CxSem
                                   {:with {:equality [{:kind :sameAs :from Cee :to Dee}]
                                           :symmetric ['UnusedPred]}}))
          "an unused :with fact is not reported")
      (is (= {:equality [{:kind :rewriteOf :from Zed :to Ann}
                         {:kind :sameAs :from Cee :to Dee}]
              :symmetric [likes]}
             (v/semantic-key-facts kb (list likes Ann Cee) CxSem
                                   {:with {:equality [{:kind :sameAs :from Cee :to Dee}]}}))
          "a used :with fact is reported beside the KB's own")
      (is (= {:equality [] :symmetric []}
             (v/semantic-key-facts kb (list 'hates Bob Bob) CxSem
                                   {:with {:equality [{:kind :sameAs :from Cee :to Dee}]}})))
      (is (= {:equality [{:kind :rewriteOf :from Zed :to Ann}]
              :symmetric [likes]}
             (v/semantic-key-facts kb (list 'holds (list likes Ann Bob)) CxSem))
          "a symmetric compound below the literal is reported")
      (is (= {:equality [{:kind :rewriteOf :from Zed :to Ann}]
              :symmetric ['hates]}
             (v/semantic-key-facts kb (list 'hates Ann Bob) CxSem
                                   {:with {:symmetric ['hates]}}))
          "a used :with symmetric fact is reported")
      (is (= (v/semantic-key-facts kb (list likes Ann Bob) CxSem)
             (v/semantic-key-facts kb (list likes Ann Bob) CxSem
                                   {:with {:equality [{:kind :sameAs :from Cee :to Dee}]}}))))))

(deftest semantic-key-digest-is-the-sha256-of-the-canonical-key
  (let [kb (fresh-kb)]
    (try
      (let [k (v/semantic-key kb '(likes Ann Bob) 'CxSem)
            d (v/semantic-key-digest kb '(likes Ann Bob) 'CxSem)]
        (is (= {:format :vaelii/semantic-key :format-version 1 :context 'CxSem
                :sentence '(likes Ann Bob) :status :ok :unresolved [] :ambiguous []}
               k))
        (is (= "sha256:870b7dbe8d0b33d179ac3272d70394d1673183d2f94e290ae56294a9d5f37eb5" d)
            "the digest of the canonical encoding of this key")
        (is (= (canonical/digest k) d))
        (is (v/digest? d))
        (is (bytes? (canonical/canonical-bytes k)))
        (is (= d (v/semantic-key-digest kb '(likes Ann Bob) 'CxSem nil))))
      (finally (v/clear! kb)))))

(deftest the-key-cache-invalidates-when-the-equality-partition-changes
  (tu/with-terms [likes Zed Ann Bob CxSem]
    (with-fresh-kb [kb]
      (let [sentence (list likes Ann Bob)
            k0 (v/semantic-key kb sentence CxSem)
            g0 (:generation @(:semantic-key-cache kb))
            n0 (count (:entries @(:semantic-key-cache kb)))
            _  (v/semantic-key kb sentence CxSem)
            n1 (count (:entries @(:semantic-key-cache kb)))
            h  (v/assert kb (list 'rewriteOf Zed Ann) CxSem)
            k1 (v/semantic-key kb sentence CxSem)
            g1 (:generation @(:semantic-key-cache kb))]
        (is (= n0 n1) "a repeat call hits the cache")
        (is (= (list likes Ann Bob) (:sentence k0)))
        (is (= (list likes Zed Bob) (:sentence k1)))
        (is (not= g0 g1) "the equality write moves the cache generation")
        (v/retract! kb h)
        (let [k2 (v/semantic-key kb sentence CxSem)
              g2 (:generation @(:semantic-key-cache kb))]
          (is (= k0 k2) "retracting the equality restores the key")
          (is (not= g1 g2) "the retraction moves the generation again")))
      (let [l (lexeme "dog")
            s1 (sense-name "dog")
            s2 (sense-name "hound")
            sent (list likes l Bob)
            h1 (v/assert kb (list 'sense l s1) CxSem)
            k1 (v/semantic-key kb sent CxSem)
            g1 (:generation @(:semantic-key-cache kb))
            h2 (v/assert kb (list 'sense l s2) CxSem)
            k2 (v/semantic-key kb sent CxSem)
            g2 (:generation @(:semantic-key-cache kb))]
        (is (= :ok (:status k1)))
        (is (= :ambiguous (:status k2)))
        (is (not= g1 g2) "a sense link moves the generation")
        (v/retract! kb h2)
        (v/retract! kb h1)
        (is (= :unresolved (:status (v/semantic-key kb sent CxSem))))))))

(deftest semantic-key-facts-shares-the-key-cache
  (tu/with-terms [likes Zed Ann Bob CxSem]
    (let [sentence (list likes Ann Bob)
          w {:with {:equality [{:kind :rewriteOf :from Zed :to Ann}]}}
          facts {:equality [{:kind :rewriteOf :from Zed :to Ann}] :symmetric []}
          rebuilds (fn [f]
                     (let [calls (atom 0)
                           orig tax/equality-partition]
                       (with-redefs [tax/equality-partition
                                     (fn [& args] (swap! calls inc) (apply orig args))]
                         (f)
                         @calls)))]
      (with-fresh-kb [kb]
        (let [k  (v/semantic-key kb sentence CxSem w)
              n  (rebuilds #(do (v/semantic-key-facts kb sentence CxSem w)
                                (v/semantic-key kb sentence CxSem w)))]
          (is (= 0 n) "a cached key answers facts and key calls without rebuilding the partition")
          (is (= facts (v/semantic-key-facts kb sentence CxSem w)))
          (is (= k (v/semantic-key kb sentence CxSem w)))))
      (with-fresh-kb [kb]
        (let [n (rebuilds #(do (v/semantic-key-facts kb sentence CxSem w)
                               (v/semantic-key kb sentence CxSem w)
                               (v/semantic-key-facts kb sentence CxSem w)))]
          (is (= 1 n) "facts first builds the partition once, then the key and facts hit the cache")
          (is (= facts (v/semantic-key-facts kb sentence CxSem w))))))))

(deftest a-rule-antecedent-and-naf-order-follows-the-resolved-terms
  (tu/with-terms [likes hates Bob CxSem]
    (let [r1 (list 'implies (list 'and (list likes 'Ann '?y) (list likes Bob '?y))
                   (list hates '?y 'Ann))
          r2 (list 'implies (list 'and (list likes 'Zed '?y) (list likes Bob '?y))
                   (list hates '?y 'Zed))
          expected (list 'implies
                         (list 'and (list likes Bob '?var0) (list likes 'Zed '?var0))
                         (list hates '?var0 'Zed))
          naf1 (list 'implies
                     (list 'and (list 'dog '?y)
                           (list 'unknown (list 'and (list likes 'Ann '?y)
                                                (list likes Bob '?y))))
                     (list hates '?y 'Ann))
          naf2 (list 'implies
                     (list 'and (list 'dog '?y)
                           (list 'unknown (list 'and (list likes 'Zed '?y)
                                                (list likes Bob '?y))))
                     (list hates '?y 'Zed))]
      (with-fresh-kb [kb]
        (v/assert kb (list 'rewriteOf 'Zed 'Ann) CxSem)
        (let [h1 (v/assert kb r1 CxSem)
              h2 (v/assert kb r2 CxSem)
              k1 (v/semantic-key kb r1 CxSem)
              k2 (v/semantic-key kb r2 CxSem)
              r  (v/find-by-semantic-key kb k1)]
          (is (= k1 k2) "the antecedent order follows the resolved terms")
          (is (= expected (:sentence k1)))
          (is (= :ambiguous (:status r)))
          (is (= #{h1 h2} (set (map :handle (:matches r))))
              "both stored spellings of the rule share the one key")
          (is (= (v/semantic-key kb naf1 CxSem) (v/semantic-key kb naf2 CxSem))
              "the NAF conjunct order follows the resolved terms")))
      (with-fresh-kb [k1]
        (with-fresh-kb [k2]
          (v/assert k1 (list 'rewriteOf 'Zed 'Ann) CxSem)
          (v/assert k1 r1 CxSem)
          (v/assert k2 r2 CxSem)
          (let [w {:with {:equality [{:kind :rewriteOf :from 'Zed :to 'Ann}]}}]
            (is (= (v/semantic-key k1 r1 CxSem) (v/semantic-key k2 r2 CxSem w))
                "the cross-spelling rule matches under :with")))))))

(deftest a-quote-constant-keeps-its-variables-and-quasiquote-variables-are-canonical
  (tu/with-neutral-kb [kb tu/empty-kb]
    (is (not= (v/semantic-key kb '(holds (Quote ?x)) 'CxSem)
              (v/semantic-key kb '(holds (Quote ?y)) 'CxSem))
        "a Quote constant keeps its variables as written")
    (is (= (v/semantic-key kb '(holds (Quasiquote (likes ?x ?y))) 'CxSem)
           (v/semantic-key kb '(holds (Quasiquote (likes ?a ?b))) 'CxSem))
        "a Quasiquote template's free variables are canonical")
    (is (= (v/semantic-key kb '(implies (holds (Quote ?x)) (p ?y)) 'CxSem)
           (v/semantic-key kb '(implies (holds (Quote ?z)) (p ?w)) 'CxSem))
        "a rule numbers its variables, Quote included, by the engine's canonicalization")))

(deftest a-term-mark-applies-after-terms-resolve
  (let [kb (fresh-kb)]
    (try
      (v/assert kb '(idempotent FooFn) 'CxSem)
      (v/assert kb '(distinctInArgAndRest DistinctFn 1) 'CxSem)
      (v/assert kb '(meetFunctionOf MeetFn subintervalOf) 'CxSem)
      (v/assert kb '(rewriteOf Zed Ann) 'CxSem)
      (let [a (v/semantic-key kb '(holds (FooFn Ann Zed)) 'CxSem)
            b (v/semantic-key kb '(holds (FooFn Zed Zed)) 'CxSem)]
        (is (= a b))
        (is (= '(holds Zed) (:sentence a))))
      (let [a (v/semantic-key kb '(holds (DistinctFn Ann Zed)) 'CxSem)
            b (v/semantic-key kb '(holds (DistinctFn Zed Zed)) 'CxSem)]
        (is (= a b) "distinctInArgAndRest drops the repeat after resolution")
        (is (= '(holds (DistinctFn Zed)) (:sentence a))))
      (let [a (v/semantic-key kb
                              '(holds (MeetFn (DatetimeFn "2000") (DatetimeFn "2000-03")))
                              'CxSem)
            b (v/semantic-key kb '(holds (DatetimeFn "2000-03")) 'CxSem)]
        (is (= a b) "meetFunctionOf absorbs the argument the comparator places below")
        (is (= '(holds (DatetimeFn "2000-03")) (:sentence a))))
      (finally (v/clear! kb)))))

(deftest a-lexeme-or-merged-sense-lookup-expands-its-equivalence-class
  (tu/with-terms [likes Bob CxSem]
    (let [l (lexeme "dog")
          s (sense-name "zebra")
          s2 (sense-name "alpha")]
      (with-fresh-kb [kb]
        (v/assert kb (list 'sense l s) CxSem)
        (v/assert kb (list 'sameAs s s2) CxSem)
        (is (= s2 (v/representative kb s)))
        (let [h (v/assert kb (list likes Bob l) CxSem)]
          (doseq [t [l s s2]]
            (let [k (v/semantic-key kb (list likes Bob t) CxSem)]
              (is (= :ok (:status k)) (str "one sense link resolving to the merged sense: " t))
              (is (= (list likes Bob s2) (:sentence k)))
              (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
                     (v/find-by-semantic-key kb k))
                  (str "lookup expands to the lexeme: " t)))))))
    (let [l1 (lexeme "alpha")
          l2 (lexeme "zebra")
          s1 (sense-name "dog")]
      (with-fresh-kb [kb]
        (v/assert kb (list 'sense l1 s1) CxSem)
        (v/assert kb (list 'sameAs l1 l2) CxSem)
        (is (= l1 (v/representative kb l2)))
        (let [h (v/assert kb (list likes Bob l2) CxSem)]
          (doseq [t [l1 l2 s1]]
            (let [k (v/semantic-key kb (list likes Bob t) CxSem)]
              (is (= (list likes Bob s1) (:sentence k)))
              (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
                     (v/find-by-semantic-key kb k))
                  (str "lookup expands the lexeme's equality class: " t)))))))
    (let [l1 (lexeme "aaa")
          l2 (lexeme "bbb")
          s  (sense-name "zulu")]
      (with-fresh-kb [kb]
        (v/assert kb (list 'sense l1 s) CxSem)
        (v/assert kb (list 'sameAs l1 s) CxSem)
        (v/assert kb (list 'sense l2 s) CxSem)
        (is (= l1 (v/representative kb s)))
        (let [h (v/assert kb (list likes Bob l2) CxSem)]
          (doseq [t [l1 l2 s]]
            (let [k (v/semantic-key kb (list likes Bob t) CxSem)]
              (is (= :ok (:status k)) (str "a lexeme merged with its sense: " t))
              (is (= (list likes Bob l1) (:sentence k)))
              (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
                     (v/find-by-semantic-key kb k))
                  (str "lookup expands through the merged sense: " t)))))))
    (let [l1 (lexeme "yyy")
          l2 (lexeme "aaa")
          s1 (sense-name "zulu")
          s2 (sense-name "tango")]
      (with-fresh-kb [kb]
        (v/assert kb (list 'sense l1 s1) CxSem)
        (v/assert kb (list 'sameAs s1 l2) CxSem)
        (v/assert kb (list 'sense l2 s2) CxSem)
        (is (= l2 (v/representative kb s1)))
        (let [h (v/assert kb (list likes Bob l1) CxSem)]
          (doseq [t [l1 l2 s1 s2]]
            (let [k (v/semantic-key kb (list likes Bob t) CxSem)]
              (is (= :ok (:status k)) (str "a sense merged with a lexeme: " t))
              (is (= (list likes Bob s2) (:sentence k)))
              (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
                     (v/find-by-semantic-key kb k))
                  (str "lookup expands through the merged lexeme: " t)))))))
    ;; a sense link whose object is a lexeme: the sense is that lexeme's class
    (let [l1 (lexeme "bbb")
          l2 (lexeme "aaa")
          s  (sense-name "zulu")]
      (with-fresh-kb [kb]
        (v/assert kb (list 'sense l1 l2) CxSem)
        (v/assert kb (list 'sameAs l2 s) CxSem)
        (is (= l2 (v/representative kb s)))
        (let [h (v/assert kb (list likes Bob l1) CxSem)
              k (v/semantic-key kb (list likes Bob l1) CxSem)]
          (is (= :ok (:status k)) "a link to a lexeme resolves to its class representative")
          (is (= (list likes Bob l2) (:sentence k)))
          (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
                 (v/find-by-semantic-key kb k))))))
    ;; the IN link to the representative stands without the superseded OUT link
    (let [l1 (lexeme "aaa")
          l2 (lexeme "bbb")
          s  (sense-name "zulu")]
      (with-fresh-kb [kb]
        (let [out (v/assert kb (list 'sense l1 s) CxSem)
              _   (v/assert kb (list 'sameAs l1 s) CxSem)
              _   (v/assert kb (list 'sense l2 s) CxSem)
              _   (v/assert kb (list 'sense l2 l1) CxSem)
              h   (v/assert kb (list likes Bob l2) CxSem)]
          (is (= l1 (v/representative kb s)))
          (v/retract! kb out)
          (let [k (v/semantic-key kb (list likes Bob l2) CxSem)]
            (is (= :ok (:status k)) "the IN link resolves without the superseded OUT link")
            (is (= (list likes Bob l1) (:sentence k)))
            (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
                   (v/find-by-semantic-key kb k)))))))))

(deftest a-stored-rule-is-found-by-its-semantic-key
  (tu/with-terms [likes hates Ann Bob CxSem]
    (with-fresh-kb [kb]
      (let [h (v/assert kb (list 'implies (list 'and (list likes '?x '?y) (list 'dog '?x))
                                 (list hates '?y '?x))
                        CxSem)
            sx (v/sentex kb h)
            k (v/semantic-key kb (sx/sentence-of sx) (:context sx))
            r (v/find-by-semantic-key kb k)]
        (is (= :found (:status r)))
        (is (= [h] (mapv :handle (:matches r))))))))

(deftest a-merged-functor-resolves-to-its-representative
  (tu/with-terms [oldPred newPred Ann Bob CxSem]
    (with-fresh-kb [kb]
      (v/assert kb (list 'rewriteOf oldPred newPred) CxSem)
      (let [h (v/assert kb (list oldPred Ann Bob) CxSem)
            k-old (v/semantic-key kb (list oldPred Ann Bob) CxSem)
            k-new (v/semantic-key kb (list newPred Ann Bob) CxSem)
            r (v/find-by-semantic-key kb k-old)]
        (is (= k-old k-new))
        (is (= (list oldPred Ann Bob) (:sentence k-old)))
        (is (= :found (:status r)))
        (is (= [h] (mapv :handle (:matches r))))))))

(deftest a-stored-deprecated-spelling-is-found-through-its-equivalence-class
  (tu/with-terms [likes Zed Ann Bob CxSem]
    (with-fresh-kb [kb]
      (v/assert kb (list 'rewriteOf Zed Ann) CxSem)
      (let [h-premise (v/assert kb (list likes Ann Bob) CxSem)
            k (v/semantic-key kb (list likes Zed Bob) CxSem)
            r (v/find-by-semantic-key kb k)]
        (is (= :found (:status r)))
        (is (= [h-premise] (mapv :handle (:matches r))))
        (is (= (theory/digest-of kb h-premise) (:digest (first (:matches r))))
            "the match carries the record digest")
        (is (= {:status :none}
               (v/find-by-semantic-key kb (v/semantic-key kb (list likes Ann Zed) CxSem))))))))

(deftest two-theory-records-with-one-key-are-reported-ambiguous
  (tu/with-terms [likes Zed Ann Bob CxSem]
    (with-fresh-kb [kb]
      (v/assert kb (list 'rewriteOf Zed Ann) CxSem)
      (let [h1 (v/assert kb (list likes Ann Bob) CxSem)
            h2 (v/assert kb (list likes Zed Bob) CxSem)
            k (v/semantic-key kb (list likes Zed Bob) CxSem)
            r (v/find-by-semantic-key kb k)]
        (is (= :ambiguous (:status r)))
        (is (= #{h1 h2} (set (map :handle (:matches r)))))
        (is (= 2 (count (:matches r))))
        (is (= (:matches r) (sort-by :digest (:matches r))))))))

(deftest find-by-semantic-key-uses-the-index-and-does-not-scan-the-store
  (let [probe (fn [population]
                (let [kb (fresh-kb)]
                  (try
                    (dotimes [i population]
                      (v/assert kb (list 'likes (symbol (str "TmpKbSyncA" i)) 'Bob) 'CxSem))
                    (let [k (v/semantic-key kb (list 'likes (symbol "TmpKbSyncA5") 'Bob) 'CxSem)]
                      (prof/start)
                      (let [r (v/find-by-semantic-key kb k)
                            snap (prof/stop)]
                        {:status (:status r)
                         :matches (count (:matches r))
                         :fetches (into {} (:fetches snap))
                         :reads (into {} (:reads snap))}))
                    (finally (v/clear! kb)))))]
    (let [small (probe 10)
          big   (probe 100)]
      (is (= :found (:status small) (:status big)))
      (is (= 1 (:matches small) (:matches big)))
      (is (= {:sentex 1} (:fetches small) (:fetches big))
          "one candidate record is fetched whatever the population")
      (is (every? #(pos? (long (get (:reads small) % 0)))
                  [:predicate-extent :argument-slot :argument-root])))))

;; ---- equality requirements ------------------------------------------------

(deftest the-exact-record-digest-resolves-first-and-then-functor-and-term-keys
  (tu/with-terms [Zed Ann Qq Cee CxSem CxA CxB]
    (with-fresh-kb [kb]
      (let [h1 (v/assert kb (list 'rewriteOf Zed Ann) CxSem)
            _  (v/assert kb (list 'sameAs Ann Qq) CxSem)
            h3 (v/assert kb (list 'rewriteOf Qq Cee) CxSem)
            d1 (theory/digest-of kb h1)
            wrong "sha256:0000000000000000000000000000000000000000000000000000000000000000"
            req (fn [digest] {:kind :equality :sentence (list 'rewriteOf Zed Ann)
                              :context CxSem :digest digest})]
        (is (not= (v/semantic-key kb (list 'rewriteOf Zed Ann) CxSem)
                  (v/semantic-key kb (list 'rewriteOf Qq Cee) CxSem))
            "the rewriteOf payload is held as written, so the two facts keep two keys")
        (is (= {:status :found :matches [{:handle h1 :digest d1}]}
               (v/resolve-equality-requirement kb (req d1)))
            "the exact record digest resolves first, alone")
        (is (= {:status :found :matches [{:handle h1 :digest d1}]}
               (v/resolve-equality-requirement kb (req wrong)))
            "without the digest the requirement's key finds its own record")
        (is (= {:status :none}
               (v/resolve-equality-requirement
                kb {:kind :equality :sentence (list 'rewriteOf Qq Ann)
                    :context CxSem :digest wrong}))
            "a different equality sentence does not match the KB's facts")
        (is (not= h1 h3))))
    (with-fresh-kb [kb]
      (let [h1 (v/assert kb (list 'rewriteOf Zed Ann) CxA)
            _  (v/assert kb (list 'sameAs CxA CxB) 'CxUniverse)
            h2 (v/assert kb (list 'rewriteOf Zed Ann) CxB)
            wrong "sha256:0000000000000000000000000000000000000000000000000000000000000000"
            req (fn [digest] {:kind :equality :sentence (list 'rewriteOf Zed Ann)
                              :context CxA :digest digest})]
        (is (= :ambiguous (:status (v/resolve-equality-requirement kb (req wrong))))
            "without the digest the functor and term keys report both merged-context matches")
        (is (= #{h1 h2}
               (set (map :handle (:matches (v/resolve-equality-requirement kb (req wrong)))))))
        (is (= {:status :found :matches [{:handle h1 :digest (theory/digest-of kb h1)}]}
               (v/resolve-equality-requirement kb (req (theory/digest-of kb h1))))
            "the exact record digest resolves one merged-context record alone")))))

(deftest an-equality-requirement-keys-without-itself
  (tu/with-terms [Zed Ann Cee Qq CxSem]
    (with-fresh-kb [kb]
      (let [h (v/assert kb (list 'rewriteOf Zed Cee) CxSem)
            wrong "sha256:0000000000000000000000000000000000000000000000000000000000000000"]
        (is (= {:status :none}
               (v/resolve-equality-requirement
                kb {:kind :equality :sentence (list 'rewriteOf Zed Ann)
                    :context CxSem :digest wrong}
                {:with {:equality [{:kind :rewriteOf :from Zed :to Ann}]}}))
            "the requirement's own fact is not in the combined partition for its key")
        (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
               (v/resolve-equality-requirement
                kb {:kind :equality :sentence (list 'rewriteOf Zed Cee)
                    :context CxSem :digest wrong}
                {:with {:equality [{:kind :rewriteOf :from Zed :to Cee}]}}))
            "stripping its own fact leaves the KB's own edge to match")
        (is (= {:status :none}
               (v/resolve-equality-requirement
                kb {:kind :equality :sentence (list 'rewriteOf Zed Ann)
                    :context CxSem :digest wrong}))
            "an equality fact the KB lacks is missing")))
    (with-fresh-kb [kb]
      (let [h (v/assert kb (list 'sameAs Ann Zed) CxSem)
            wrong "sha256:0000000000000000000000000000000000000000000000000000000000000000"
            w {:with {:equality [{:kind :sameAs :from Zed :to Qq}]}}]
        (is (= {:status :none}
               (v/resolve-equality-requirement
                kb {:kind :equality :sentence (list 'sameAs Zed Qq)
                    :context CxSem :digest wrong}
                w))
            "the requirement's own sameAs fact is stripped, so its args do not merge with the stored fact")
        (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
               (v/resolve-equality-requirement
                kb {:kind :equality :sentence (list 'sameAs Ann Zed)
                    :context CxSem :digest wrong}
                w))
            "the stored sameAs fact is found by its key under the same :with")
        (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
               (v/resolve-equality-requirement
                kb {:kind :equality :sentence (list 'sameAs Ann Qq)
                    :context CxSem :digest wrong}
                {:with {:equality [{:kind :sameAs :from Qq :to Zed}]}}))
            "a requirement keys under another :with fact, so stripping removes only its own")
        (is (= {:status :none}
               (v/resolve-equality-requirement
                kb {:kind :equality :sentence (list 'sameAs Ann Qq)
                    :context CxSem :digest wrong}))
            "without that :with fact the requirement does not match the stored fact")))))

;; ---- order check and contract refusals ------------------------------------

(deftest the-key-is-the-same-in-every-arrival-order-and-after-retracting-a-read-premise
  (tu/with-terms [likes Ann Bob CxSem relPred spansPred AssocFn IdemFn MeetFn DistinctFn
                  ReifFn noteOf pairOf expression Cee]
    (let [l (lexeme "dog")
          s (sense-name "dog")
          key-in (fn [sentence ps]
                   (with-fresh-kb [kb]
                     (doseq [[sent ctx] ps] (v/assert kb sent ctx))
                     (v/semantic-key kb sentence CxSem)))
          sweep (fn [label sentence premises]
                  (let [all-orders (mapv #(key-in sentence %) (tu/permutations premises))]
                    (is (= (count (tu/permutations premises)) (count all-orders)))
                    (is (apply = all-orders) (str label ": one key in every arrival order"))
                    (doseq [i (range (count premises))]
                      (let [kept (vec (concat (take i premises) (drop (inc i) premises)))
                            retracted (with-fresh-kb [kb]
                                        (let [hs (mapv (fn [[sent ctx]] (v/assert kb sent ctx)) premises)]
                                          (v/retract! kb (nth hs i))
                                          (v/semantic-key kb sentence CxSem)))]
                        (is (= (key-in sentence kept) retracted)
                            (str label ": retracting premise " i " matches a KB built without it"))))
                    (first all-orders)))
          premises [[(list 'rewriteOf 'Zed Ann) CxSem]
                    [(list 'sense l s) CxSem]
                    [(list likes Ann Bob) CxSem]]
          k (sweep "rewriteOf, sense and fact" (list likes l Ann) premises)]
      (is (= 6 (count (tu/permutations premises))))
      (is (= (list likes s 'Zed) (:sentence k)))
      (doseq [[label sentence decl]
              [["symmetric declaration" (list relPred 'Zed Bob)
                (list 'symmetric relPred)]
               ["commuting group" (list spansPred 'Zed Bob)
                (list 'commutativeInArgs spansPred 1 2)]
               ["associative mark" (list 'holds (list AssocFn 'Zed (list AssocFn Bob Cee)))
                (list 'associative AssocFn)]
               ["idempotent mark" (list 'holds (list IdemFn 'Zed 'Zed))
                (list 'idempotent IdemFn)]
               ["meet mark" (list 'holds (list MeetFn (list 'DatetimeFn "2000")
                                               (list 'DatetimeFn "2000-03")))
                (list 'meetFunctionOf MeetFn 'subintervalOf)]
               ["distinct mark" (list 'holds (list DistinctFn 'Zed Ann))
                (list 'distinctInArgAndRest DistinctFn 1)]
               ["reifiable function" (list 'holds (list ReifFn 'Zed Ann))
                (list 'reifiable_function ReifFn)]
               ["quotedArg mention" (list noteOf (list pairOf 'Zed Ann) "n")
                (list 'quotedArg noteOf 1 expression)]
               ["quotedArgAndRest mention" (list noteOf 'Ann (list pairOf 'Zed Ann))
                (list 'quotedArgAndRest noteOf 2 expression)]]]
        (let [ps [[decl CxSem] [(list 'rewriteOf 'Zed Ann) CxSem]]
              k (sweep label sentence ps)]
          (is (not= k (key-in sentence (rest ps)))
              (str label ": the declaration changes the key")))))))

(deftest the-key-holds-mention-opaque-and-reifiable-positions-as-written
  (tu/with-terms [likes Ann Bob CxSem noteOf pairOf ReifFn]
    (with-fresh-kb [kb]
      (v/assert kb (list 'quotedArg noteOf 1 'expression) CxSem)
      (v/assert kb (list 'sameAs Ann 'Zed) CxSem)
      (let [h1 (v/assert kb (list noteOf (list pairOf Ann Bob) "n") CxSem)
            h2 (v/assert kb (list noteOf (list pairOf 'Zed Bob) "n") CxSem)
            k1 (v/semantic-key kb (list noteOf (list pairOf Ann Bob) "n") CxSem)
            k2 (v/semantic-key kb (list noteOf (list pairOf 'Zed Bob) "n") CxSem)]
        (is (not= k1 k2) "a quotedArg mention position is held as written")
        (is (= (list noteOf (list pairOf Ann Bob) "n") (:sentence k1)))
        (is (= (list noteOf (list pairOf 'Zed Bob) "n") (:sentence k2)))
        (is (= {:status :found :matches [{:handle h1 :digest (theory/digest-of kb h1)}]}
               (v/find-by-semantic-key kb k1)))
        (is (= {:status :found :matches [{:handle h2 :digest (theory/digest-of kb h2)}]}
               (v/find-by-semantic-key kb k2)))))
    (with-fresh-kb [kb]
      (v/assert kb (list 'quotedArgAndRest noteOf 2 'expression) CxSem)
      (v/assert kb (list 'rewriteOf 'Zed Ann) CxSem)
      (let [k1 (v/semantic-key kb (list noteOf Ann (list pairOf Ann Bob)) CxSem)
            k2 (v/semantic-key kb (list noteOf Ann (list pairOf 'Zed Bob)) CxSem)]
        (is (not= k1 k2) "a quotedArgAndRest mention position is held as written")
        (is (= (list noteOf 'Zed (list pairOf Ann Bob)) (:sentence k1)))
        (is (= (list noteOf 'Zed (list pairOf 'Zed Bob)) (:sentence k2)))))
    (with-fresh-kb [kb]
      (v/assert kb (list 'sameAs Ann 'Zed) CxSem)
      (let [k1 (v/semantic-key kb (list 'natFormula 'K (list pairOf Ann Bob)) CxSem)
            k2 (v/semantic-key kb (list 'natFormula 'K (list pairOf 'Zed Bob)) CxSem)
            f1 (v/semantic-key kb (list 'natFormula 'K (list 'greaterThan Ann Bob)) CxSem)
            f2 (v/semantic-key kb (list 'natFormula 'K (list 'lessThan Bob Ann)) CxSem)]
        (is (not= k1 k2) "a natFormula payload is held as written")
        (is (= (list 'natFormula 'K (list pairOf Ann Bob)) (:sentence k1)))
        (is (= (list 'natFormula 'K (list pairOf 'Zed Bob)) (:sentence k2)))
        (is (not= f1 f2) "a comparison inside a natFormula payload is not folded")))
    (with-fresh-kb [kb]
      (v/assert kb (list 'rewriteOf 'Zed Ann) CxSem)
      (is (= (list 'rewriteOf 'Zed Ann)
             (:sentence (v/semantic-key kb (list 'rewriteOf 'Zed Ann) CxSem)))
          "a rewriteOf payload is held as written"))
    (with-fresh-kb [kb]
      (v/assert kb (list 'reifiable_function ReifFn) CxSem)
      (v/assert kb (list 'rewriteOf 'Zed Ann) CxSem)
      (let [h (v/assert kb (list likes (list ReifFn Ann Bob) Bob) CxSem)
            stored (:sentence (v/sentex kb h))
            k (v/semantic-key kb (list likes (list ReifFn Ann Bob) Bob) CxSem)]
        (is (not= (list ReifFn Ann Bob) (second stored))
            "the asserted application is stored as a reified constant")
        (is (= stored (:sentence k)) "the key of the asserted sentence is its stored sentence")
        (is (= {:status :found :matches [{:handle h :digest (theory/digest-of kb h)}]}
               (v/find-by-semantic-key kb k))
            "the key of an asserted reifiable sentence finds its stored record")))
    (with-fresh-kb [kb]
      (v/assert kb (list 'quotedArg noteOf 1 'expression) CxSem)
      (v/assert kb (list 'symmetric pairOf) CxSem)
      (is (= {:equality [] :symmetric []}
             (v/semantic-key-facts kb (list noteOf (list pairOf Ann Bob) "n") CxSem))
          "a symmetric predicate inside a mention position is not reported")
      (is (not= (v/semantic-key kb (list noteOf (list pairOf Ann Bob) "n") CxSem)
                (v/semantic-key kb (list noteOf (list pairOf Bob Ann) "n") CxSem))
          "the mention position is not sorted under the symmetric mark"))
    (let [l (lexeme "note")
          s (sense-name "note")]
      (with-fresh-kb [kb]
        (v/assert kb (list 'sense l s) CxSem)
        (v/assert kb (list 'quotedArg s 1 'expression) CxSem)
        (v/assert kb (list 'sameAs Ann 'Zed) CxSem)
        (let [k1 (v/semantic-key kb (list l (list pairOf Ann Bob) "n") CxSem)
              k2 (v/semantic-key kb (list l (list pairOf 'Zed Bob) "n") CxSem)
              d1 (v/semantic-key kb (list s (list pairOf Ann Bob) "n") CxSem)
              d2 (v/semantic-key kb (list s (list pairOf 'Zed Bob) "n") CxSem)]
          (is (not= k1 k2)
              "a lexeme functor's resolved sense keeps its mention position as written")
          (is (= d1 k1) "the lexeme functor keys as its sense")
          (is (= d2 k2)))))
    (let [l (lexeme "reif")]
      (with-fresh-kb [kb]
        (v/assert kb (list 'sense l ReifFn) CxSem)
        (v/assert kb (list 'reifiable_function ReifFn) CxSem)
        (v/assert kb (list 'rewriteOf 'Zed Ann) CxSem)
        (let [k1 (v/semantic-key kb (list 'holds (list l Ann Bob)) CxSem)
              k2 (v/semantic-key kb (list 'holds (list l 'Zed Bob)) CxSem)]
          (is (not= k1 k2)
              "a lexeme functor's resolved reifiable function keeps its application as written")
          (is (= (list 'holds (list ReifFn Ann Bob)) (:sentence k1)))
          (is (= (list 'holds (list ReifFn 'Zed Bob)) (:sentence k2))))))))

(deftest a-compound-context-key-is-not-findable
  (tu/with-terms [likes Ann Bob CxSem]
    (with-fresh-kb [kb]
      (let [ctx (list 'CxTimeFn 'CxRealWorld (list 'IntervalAfterFn 'Ann))
            k (v/semantic-key kb (list likes Ann Bob) ctx)]
        (is (= :ok (:status k)))
        (is (= ctx (:context k)) "the key keeps the compound context as written")
        (is (= {:status :none} (v/find-by-semantic-key kb k)))))))

(deftest malformed-with-and-key-are-refused
  (tu/with-terms [likes Ann Bob CxSem]
    (with-fresh-kb [kb]
      (let [sentence (list likes Ann Bob)]
        (is (= :unknown-option
               (try (v/semantic-key kb sentence CxSem {:with {:bogus 1}})
                    (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
        (is (= :unknown-option
               (try (v/semantic-key kb sentence CxSem
                                    {:with {:equality [{:kind :bogus :from 'Ann :to 'Bob}]}})
                    (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
        (is (= :unknown-option
               (try (v/semantic-key kb sentence CxSem {:other 1})
                    (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
        (is (= [:unknown-option :bad-value]
               (try (v/semantic-key kb sentence CxSem {:with {:equality 42}})
                    (catch clojure.lang.ExceptionInfo e [(:type (ex-data e)) (:mismatch (ex-data e))]))))
        (is (= [:unknown-option :bad-value]
               (try (v/semantic-key kb sentence CxSem {:with {:equality :foo}})
                    (catch clojure.lang.ExceptionInfo e [(:type (ex-data e)) (:mismatch (ex-data e))]))))
        (is (= [:unknown-option :bad-value]
               (try (v/semantic-key kb sentence CxSem
                                    {:with {:equality [{:kind :equals
                                                        :from '(TmpFn TmpAnn)
                                                        :to '(TmpFn TmpBob)}]}})
                    (catch clojure.lang.ExceptionInfo e [(:type (ex-data e)) (:mismatch (ex-data e))]))))
        (is (= :shape
               (try (v/find-by-semantic-key kb {:not :a-key})
                    (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
        (is (= :shape
               (try (v/find-by-semantic-key kb "sha256:abc")
                    (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))
        (is (= :shape
               (try (v/find-by-semantic-key
                     kb (assoc (v/semantic-key kb sentence CxSem) :format-version 2))
                    (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))
            "a key of another format version is refused")
        (is (= :shape
               (try (v/find-by-semantic-key
                     kb (dissoc (v/semantic-key kb sentence CxSem) :format-version))
                    (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))
            "a key with no format version is refused")))))
