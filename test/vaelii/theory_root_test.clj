;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.theory-root-test
  "The theory root: the asserted theory's records, their per-record digests and the
  Merkle root over them."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [vaelii.core :as v]
            [vaelii.host.cli :as cli]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.disk.backend :as disk]
            [vaelii.impl.io.canonical :as canonical]
            [vaelii.impl.io.export :as export]
            [vaelii.impl.io.merkle :as merkle]
            [vaelii.impl.io.theory :as theory]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.overlay.store :as ostore]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reasoning-image :as ri]
            [vaelii.impl.sentex :as sx]
            [vaelii.test-util :as tu])
  (:import (java.io StringWriter)))

(deftest an-empty-kb-has-the-defined-empty-root
  (tu/with-cleared-kb [kb tu/empty-kb]
    (let [r (v/theory-root kb)]
      (is (= [] (v/theory-digests kb)))
      (is (= "sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
             merkle/empty-root))
      (is (= merkle/empty-root (:root r)))
      (is (= {:premises 0 :rules 0 :inert 0 :total 0} (:counts r)))
      (is (= {:revision (export/build-label)
              :source-digest (ri/source-digest)
              :flags {:prune-subsumed-mints (boolean checks/*prune-subsumed-mints?*)}}
             (:engine r)))
      (is (re-matches #"sha256:[0-9a-f]{64}" (:root r))))))

(deftest merkle-root-matches-known-answer-vectors
  (let [a (str "sha256:" (apply str (repeat 32 "00")))
        b (str "sha256:" (apply str (repeat 32 "11")))
        c (str "sha256:" (apply str (repeat 32 "22")))
        d (str "sha256:" (apply str (repeat 32 "33")))
        e (str "sha256:" (apply str (repeat 32 "44")))]
    (is (= "sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
           (merkle/root [])))
    (is (= "sha256:bef3be7ba684d64c44d6603f62ef6221f9c25f229f082c6b6f30b1464eeb4d98"
           (merkle/root [a])))
    (is (= "sha256:650f53ab519c82572db7f7e1fcfb65e1c25b3ea0de04cbe79cd6ec3037b19b1b"
           (merkle/root [a b])))
    (is (= "sha256:df046c5d3b3fd8b28e682e53f7db92a41f6367d33b5ce91d9cb0cf886d2d6773"
           (merkle/root [a b c])))
    (is (= "sha256:e5fff09f00078c326d5538618a45e70a319adc07f331cecfdf300ce860712209"
           (merkle/root [a b c d e])))))

(deftest theory-digests-lists-premises-rules-and-inert-sentexes-in-content-order
  (tu/with-terms [dog cat bird flies Muffet Rex Tom Tweety CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (v/assert kb (list dog Muffet) CxTheory)
      (v/assert kb (list dog Rex) CxTheory {:strength :monotonic})
      (v/assert kb (list 'set/forwardRule
                         (list 'implies (list 'and (list bird '?x)) (list flies '?x)))
                CxTheory)
      (v/assert kb (list bird Tweety) CxTheory)
      (v/assert-inert kb (list cat Tom) CxTheory)
      (let [ds    (v/theory-digests kb)
            root  (v/theory-root kb)
            by-h  (into {} (map (juxt :handle identity)) ds)
            fired (v/handle-of kb (list flies Tweety) CxTheory)]
        (testing "kinds, counts and content order"
          (is (= 5 (count ds)))
          (is (= {:premise 3 :rule 1 :inert 1} (frequencies (map :kind ds))))
          (is (= {:premises 3 :rules 1 :inert 1 :total 5} (:counts root)))
          (is (every? (comp v/digest? :digest) ds))
          (is (= (map :digest ds) (sort (map :digest ds)))))
        (testing "each handle names a stored sentex of its kind"
          (doseq [{:keys [handle kind]} ds]
            (let [sx (v/sentex kb handle)]
              (is (some? sx))
              (is (= (not= kind :inert) (v/premise? kb handle)))
              (is (= (= kind :rule) (some? (:antecedent sx)))))))
        (testing "the derived sentex and its justification are left out"
          (is (some? fired) "the forward rule fired")
          (is (not (contains? by-h fired)))
          (is (pos? (count (p/justification-ids (:records kb))))))
        (testing "the root is the Merkle root over the sorted digests"
          (is (= (merkle/root (map :digest ds)) (:root root)))
          (is (re-matches #"sha256:[0-9a-f]{64}" (:root root))))))))

(deftest the-same-theory-at-different-handles-and-arrival-orders-has-one-root
  (tu/with-terms [dog cat bird flies Muffet Rex Tom CxTheory]
    (let [rule (list 'set/defaultRule
                     (list 'implies (list 'and (list bird '?b)) (list flies '?b)))
          exc  (list 'exceptWhen (list cat '?b) rule)
          premises [[(list dog Muffet) CxTheory {}]
                    [(list cat Tom) CxTheory :inert]
                    [(list dog Rex) CxTheory {:strength :monotonic}]
                    [exc CxTheory {}]]
          assert! (fn [kb [s c o]]
                    (if (= :inert o)
                      (v/assert-inert kb s c)
                      (v/assert kb s c o)))
          reports (mapv (fn [order]
                          (tu/with-cleared-kb [kb tu/empty-kb]
                            (doseq [p order] (assert! kb p))
                            {:root    (v/theory-root kb)
                             :digests (v/theory-digests kb)
                             :handle  (v/handle-of kb (list dog Muffet) CxTheory)}))
                        (tu/permutations premises))]
      (is (= 24 (count reports)))
      (is (apply = (map :root reports)) "one root across every arrival order")
      (is (apply = (map #(mapv (juxt :digest :kind) (:digests %)) reports))
          "one digest and kind per record in every order")
      (is (< 1 (count (set (map :handle reports))))
          "the orders minted different handles for the same premise"))))

(deftest retracting-any-premise-or-inert-answers-the-root-of-a-kb-built-without-it
  (tu/with-terms [dog cat bird flies Muffet Tom Tweety CxTheory]
    (let [premises [{:s (list dog Muffet) :c CxTheory :o {}}
                    {:s (list bird Tweety) :c CxTheory :o {}}
                    {:s (list 'set/forwardRule
                              (list 'implies (list 'and (list bird '?x)) (list flies '?x)))
                     :c CxTheory :o {}}
                    {:s (list cat Tom) :c CxTheory :o :inert}]
          assert! (fn [kb {:keys [s c o]}]
                    (if (= :inert o) (v/assert-inert kb s c) (v/assert kb s c o)))
          root-of (fn [build!]
                    (tu/with-cleared-kb [kb tu/empty-kb]
                      (build! kb)
                      (v/theory-root kb)))]
      (doseq [i (range (count premises))]
        (let [without (root-of (fn [kb]
                                 (doseq [j (remove #{i} (range (count premises)))]
                                   (assert! kb (nth premises j)))))
              [full after] (tu/with-cleared-kb [kb tu/empty-kb]
                             (let [hs (mapv #(assert! kb %) premises)
                                   full (v/theory-root kb)]
                               (v/retract! kb (nth hs i))
                               [full (v/theory-root kb)]))]
          (is (not= (:root full) (:root without)) (str "premise " i))
          (is (= (:root without) (:root after)) (str "premise " i))
          (is (= (:counts without) (:counts after)) (str "premise " i)))))))

(deftest derived-sentexes-and-justifications-do-not-move-the-root
  (tu/with-terms [bird flies Tweety CxTheory]
    (let [rule (list 'set/forwardRule
                     (list 'implies (list 'and (list bird '?x)) (list flies '?x)))
          fact (list bird Tweety)
          [chained-root chained-d]
          (tu/with-cleared-kb [kb tu/empty-kb]
            (v/assert kb fact CxTheory)
            (v/assert kb rule CxTheory)
            (let [derived (v/handle-of kb (list flies Tweety) CxTheory)]
              (is (some? derived))
              (is (pos? (count (p/justification-ids (:records kb)))))
              [(v/theory-root kb) (v/theory-digests kb)]))
          [unchained-root unchained-d]
          (tu/with-cleared-kb [kb tu/empty-kb]
            (v/assert kb fact CxTheory {:chain? false})
            (v/assert kb rule CxTheory {:chain? false})
            (is (nil? (v/handle-of kb (list flies Tweety) CxTheory)))
            [(v/theory-root kb) (v/theory-digests kb)])]
      (is (= (:root chained-root) (:root unchained-root)))
      (is (= (:counts chained-root) (:counts unchained-root)))
      (is (= (mapv #(dissoc % :handle) chained-d)
             (mapv #(dissoc % :handle) unchained-d))))))

(deftest adding-removing-or-restating-a-premise-moves-the-root
  (tu/with-terms [dog cat Muffet Rex CxTheory CxOther]
    (let [root-of (fn [build!]
                    (tu/with-cleared-kb [kb tu/empty-kb]
                      (build! kb)
                      (v/theory-root kb)))
          base (root-of #(v/assert % (list dog Muffet) CxTheory))]
      (is (not= (:root base)
                (:root (root-of #(do (v/assert % (list dog Muffet) CxTheory)
                                     (v/assert % (list cat Rex) CxTheory))))))
      (is (not= (:root base)
                (:root (root-of #(v/assert % (list dog Muffet) CxTheory {:strength :monotonic})))))
      (is (not= (:root base)
                (:root (root-of #(v/assert % (list dog Muffet) CxOther)))))
      (is (not= (:root base)
                (:root (root-of #(v/assert % (list dog Rex) CxTheory)))))
      (testing "removing the only premise gives the empty root"
        (let [after (root-of (fn [kb]
                               (v/assert kb (list dog Muffet) CxTheory)
                               (v/retract! kb (v/handle-of kb (list dog Muffet) CxTheory))))]
          (is (= merkle/empty-root (:root after)))
          (is (= 0 (get-in after [:counts :total]))))))))

(deftest a-rules-wrapper-and-a-strength-mark-move-the-root
  (tu/with-terms [bird flies Tweety CxTheory]
    (let [body (fn [] (list 'implies (list 'and (list bird '?x)) (list flies '?x)))
          root-of (fn [form opts]
                    (tu/with-cleared-kb [kb tu/empty-kb]
                      (v/assert kb (form) CxTheory opts)
                      (:root (v/theory-root kb))))
          bare   (root-of body {:chain? false})
          wrappers {:forward      (list 'set/forwardRule (body))
                    :backward     (list 'set/backwardRule (body))
                    :forward-only (list 'set/forwardOnlyRule (body))
                    :inert-rule   (list 'set/inertRule (body))
                    :lazy-forward (list 'set/lazyForwardRule (body))
                    :default      (list 'set/defaultRule (body))
                    :solve        (list 'set/solveRule (body))
                    :assumption   (list 'set/assumptionRule (body))
                    :hard         (list 'set/hardConstraint (body))
                    :soft         (list 'set/softConstraint (body))}
          roots (into {} (map (fn [[k f]]
                                [k (root-of (constantly f) {:chain? false})]))
                      wrappers)]
      (is (= bare (:backward roots)) "a bare rule stores the same record as a backward rule")
      (is (apply distinct? bare (map roots (remove #{:backward} (keys wrappers)))))
      (is (not= bare (root-of body {:chain? false :strength :monotonic}))
          "a rule's strength mark moves the root")
      (let [fact (fn [] (list bird Tweety))]
        (is (not= (root-of fact {:chain? false})
                  (root-of fact {:chain? false :strength :monotonic})))))))

(deftest a-rules-varmap-does-not-move-the-root
  (tu/with-terms [bird flies CxTheory]
    (let [build (fn [v]
                  (tu/with-cleared-kb [kb tu/empty-kb]
                    (let [h (v/assert kb (list 'implies (list 'and (list bird v)) (list flies v))
                                      CxTheory {:chain? false})]
                      {:root (:root (v/theory-root kb))
                       :varmap (:varmap (v/sentex kb h))})))
          x (build '?x)
          y (build '?y)]
      (is (not= (:varmap x) (:varmap y)) "the two rules carry different author variable names")
      (is (= (:root x) (:root y)) "and one root"))))

(deftest engine-identity-sits-beside-the-root
  (tu/with-terms [dog Muffet CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (v/assert kb (list dog Muffet) CxTheory)
      (let [r       (v/theory-root kb)
            flipped (binding [checks/*prune-subsumed-mints?*
                              (not checks/*prune-subsumed-mints?*)]
                      (v/theory-root kb))]
        (is (string? (get-in r [:engine :revision])))
        (is (seq (get-in r [:engine :revision])))
        (is (= (ri/source-digest) (get-in r [:engine :source-digest])))
        (is (= (boolean checks/*prune-subsumed-mints?*)
               (get-in r [:engine :flags :prune-subsumed-mints])))
        (is (= (:root r) (:root flipped)) "a policy flag moves no root")
        (is (= (not (get-in r [:engine :flags :prune-subsumed-mints]))
               (get-in flipped [:engine :flags :prune-subsumed-mints])))))))

(deftest memory-and-disk-backends-agree
  (tu/with-terms [dog cat bird flies Muffet Tom Tweety CxTheory]
    (let [build! (fn [kb]
                   (v/assert kb (list dog Muffet) CxTheory)
                   (v/assert kb (list dog Tweety) CxTheory {:strength :monotonic})
                   (v/assert kb (list 'set/forwardRule
                                      (list 'implies (list 'and (list bird '?x))
                                            (list flies '?x)))
                             CxTheory)
                   (v/assert kb (list bird Tweety) CxTheory)
                   (v/assert-inert kb (list cat Tom) CxTheory))
          ;; the memory side is a plain in-RAM KB of its own: the comparison is memory
          ;; against disk-log, and the overlay arm's KB is a fork whose handles start at 2
          [mem-root mem-digests]
          (let [sp [::theory-agree (gensym)]
                kb (doto (v/open-kb {:backend :memory :space sp :recover? false})
                     (v/clear!))]
            (try
              (build! kb)
              [(v/theory-root kb) (vec (v/theory-digests kb))]
              (finally (v/clear! kb) (tu/drop-space! sp))))
          dir (tu/temp-dir "vaelii-theory-disk-")]
      (try
        (let [[disk-root disk-digests]
              (let [kb (v/open-kb {:backend :disk-log :dir (str dir)})]
                (try
                  (build! kb)
                  [(v/theory-root kb) (vec (v/theory-digests kb))]
                  (finally (v/close! kb))))]
          (is (= mem-root disk-root))
          (is (= mem-digests disk-digests)))
        (finally (tu/rm-rf! dir))))))

(deftest the-cli-prints-the-report-as-edn
  (tu/with-terms [dog Muffet CxTheory]
    (testing "dispatch runs theory-root on the KB"
      (tu/with-cleared-kb [kb tu/empty-kb]
        (v/assert kb (list dog Muffet) CxTheory)
        (is (= (v/theory-root kb) (cli/dispatch kb "theory-root" [] {})))))
    (testing "the shell command prints the EDN report"
      (let [dir (str (tu/temp-dir "vaelii-theory-cli-"))]
        (try
          (doseq [argv [["theory-root" dir] ["theory-root" "--dir" dir]]]
            (let [out (StringWriter.)
                  err (StringWriter.)
                  status (binding [*out* out *err* err] (cli/run argv))]
              (is (zero? status) (str err))
              (let [report (edn/read-string (str out))]
                (is (= {:root merkle/empty-root
                        :counts {:premises 0 :rules 0 :inert 0 :total 0}}
                       (select-keys report [:root :counts])))
                (is (= {:revision (export/build-label)
                        :source-digest (ri/source-digest)
                        :flags {:prune-subsumed-mints (boolean checks/*prune-subsumed-mints?*)}}
                       (:engine report))))))
          (finally (tu/rm-rf! dir)))))))

(deftest selection-reads-the-premise-set-and-the-inert-provenance-mark
  (tu/with-terms [dog bird flies Muffet Tweety CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (let [orphan (p/put-sentex (:records kb) (sx/sentex (list dog Muffet) CxTheory {}))
            rule   (list 'set/forwardRule
                         (list 'implies (list 'and (list bird '?x)) (list flies '?x)))
            inert  (v/assert-inert kb (list flies Tweety) CxTheory)]
        (is (some? orphan))
        (v/assert kb rule CxTheory)
        (v/assert kb (list bird Tweety) CxTheory)
        (is (some? (v/handle-of kb (list flies Tweety) CxTheory))
            "the rule concluded the inert sentence")
        (let [ds (v/theory-digests kb)
              hs (set (map :handle ds))
              kind-of (fn [h] (:kind (first (filter #(= h (:handle %)) ds))))]
          (is (not (contains? hs orphan)) "an unmarked non-premise record is not inert")
          (is (contains? hs inert) "a marked inert record is in the theory")
          (is (= :inert (kind-of inert)))
          (is (= 3 (count ds)) "the rule, the fact and the marked inert record")
          (testing "the selection reads no belief"
            (kb/note-hazards! kb {:no-belief true})
            (is (= {:premises 1 :rules 1 :inert 1 :total 3}
                   (:counts (v/theory-root kb))))))))))

(deftest a-theory-reference-is-normalized-by-the-targets-content
  (tu/with-terms [dog notedBy Ann Muffet Rex CxTheory]
    (let [fact (list dog Muffet)
          note (fn [h] (list notedBy (v/sentex-handle h) Ann))
          root-of (fn [order]
                    (tu/with-cleared-kb [kb tu/empty-kb]
                      (let [h (if (= order :fact-first)
                                (let [h (v/assert kb fact CxTheory)]
                                  (v/assert kb (list dog Rex) CxTheory)
                                  h)
                                (do (v/assert kb (list dog Rex) CxTheory)
                                    (v/assert kb fact CxTheory)))]
                        (v/assert kb (note h) CxTheory)
                        {:root    (:root (v/theory-root kb))
                         :digests (mapv #(dissoc % :handle) (v/theory-digests kb))})))
          a (root-of :fact-first)
          b (root-of :other-first)]
      (is (= (:root a) (:root b)))
      (is (= (:digests a) (:digests b))))))

(deftest a-dangling-reference-is-refused
  (tu/with-terms [dog notedBy Ann Muffet CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (let [h (v/assert kb (list dog Muffet) CxTheory)]
        (v/assert kb (list notedBy (v/sentex-handle h) Ann) CxTheory)
        (v/retract! kb h)
        (let [e (try (v/theory-root kb) nil (catch clojure.lang.ExceptionInfo e e))
              d (ex-data e)]
          (is (= :dangling-reference (:type d)))
          (is (= h (:handle d)))
          (is (= (v/sentex-handle h) (:reference d))))))))

(deftest a-theory-record-naming-a-derived-handle-has-a-handle-independent-root
  (tu/with-terms [dog cat bird flies notedBy Ann Muffet Rex Tom Tweety CxTheory]
    (let [rule (list 'set/forwardRule
                     (list 'implies (list 'and (list bird '?x)) (list flies '?x)))
          build (fn [order]
                  (tu/with-cleared-kb [kb tu/empty-kb]
                    (let [assert-fact! #(v/assert kb (list bird Tweety) CxTheory)
                          assert-rule! #(v/assert kb rule CxTheory)
                          assert-fillers! #(do (v/assert kb (list dog Muffet) CxTheory)
                                               (v/assert kb (list cat Tom) CxTheory))]
                      (case order
                        :derived-first (do (assert-rule!) (assert-fact!)
                                           (assert-fillers!))
                        :filler-first  (do (assert-fillers!) (assert-fact!)
                                           (assert-rule!)))
                      (let [d (v/handle-of kb (list flies Tweety) CxTheory)]
                        (is (some? d) "the rule derived a sentex")
                        (is (not (v/premise? kb d)))
                        (v/assert kb (list notedBy (v/sentex-handle d) Ann) CxTheory)
                        {:derived d
                         :root    (:root (v/theory-root kb))
                         :digests (mapv #(dissoc % :handle) (v/theory-digests kb))}))))
          a (build :derived-first)
          b (build :filler-first)]
      (is (not= (:derived a) (:derived b)) "the derived sentex sits at a different handle")
      (is (= (:root a) (:root b)))
      (is (= (:digests a) (:digests b))))))

(deftest the-digest-index-answers-a-content-digest-and-rebuilds-with-reindex
  (tu/with-terms [dog cat bird flies Muffet Tom Tweety CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (v/assert kb (list dog Muffet) CxTheory)
      (v/assert kb (list 'set/forwardRule
                         (list 'implies (list 'and (list bird '?x)) (list flies '?x)))
                CxTheory)
      (v/assert kb (list bird Tweety) CxTheory)
      (v/assert-inert kb (list cat Tom) CxTheory)
      (let [ds (vec (v/theory-digests kb))
            root0 (:root (v/theory-root kb))]
        (is (= 4 (count ds)))
        (doseq [{:keys [handle]} ds]
          (let [content (v/digest kb handle)]
            (is (contains? (v/digest-handles kb content) handle) content)))
        (let [fact-h (v/handle-of kb (list dog Muffet) CxTheory)
              fact-content (v/digest kb fact-h)]
          (v/retract! kb fact-h)
          (is (not (contains? (v/digest-handles kb fact-content) fact-h))
              "a retracted record's content digest resolves to nothing")
          (is (not= root0 (:root (v/theory-root kb))) "the root moved")
          (v/reindex kb)
          (let [after (vec (v/theory-digests kb))]
            (is (= 3 (count after)))
            (doseq [{:keys [handle]} after]
              (is (contains? (v/digest-handles kb (v/digest kb handle)) handle)))
            (is (not (contains? (v/digest-handles kb fact-content) fact-h)))))))))

(deftest a-strength-change-moves-the-record-digest-and-a-target-respell-moves-the-index-key
  (tu/with-terms [dog cat notedBy Ann Muffet Rex CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (let [h (v/assert kb (list dog Muffet) CxTheory)
            content (v/digest kb h)
            rd0 (theory/digest-of kb h)]
        (is (= rd0 (:digest (first (filter #(= h (:handle %)) (v/theory-digests kb))))))
        (v/assert kb (list dog Muffet) CxTheory {:strength :monotonic})
        (is (= content (v/digest kb h)) "the base content digest ignores strength")
        (is (contains? (v/digest-handles kb content) h))
        (let [rd1 (theory/digest-of kb h)]
          (is (not= rd0 rd1) "the record digest computed on lookup changes")
          (is (not (contains? (set (map :digest (v/theory-digests kb))) rd0))
              "the old record digest no longer identifies the record")))
      (let [target (v/assert kb (list dog Muffet) CxTheory)
            ref-h (v/assert kb (list notedBy (v/sentex-handle target) Ann) CxTheory)
            old-content (v/digest kb ref-h)]
        (is (contains? (v/digest-handles kb old-content) ref-h))
        (kb/respell-sentex! kb (v/sentex kb target) (list dog Rex))
        (let [new-content (v/digest kb ref-h)]
          (is (not= old-content new-content))
          (is (not (contains? (v/digest-handles kb old-content) ref-h)))
          (is (contains? (v/digest-handles kb new-content) ref-h)))))))

(deftest the-root-cache-is-invalidated-by-a-write
  (tu/with-terms [dog Muffet CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (let [calls (atom 0)
            stream theory/theory-digests]
        (with-redefs [theory/theory-digests (fn [kb] (swap! calls inc) (stream kb))]
          (let [r0 (v/theory-root kb)]
            (is (= 1 @calls))
            (is (= r0 (v/theory-root kb)) "a second read with no write answers the cache")
            (is (= 1 @calls) "the cached read does not recompute")
            (is (some? @(:theory-cache kb)) "the root is cached on the store")
            (v/assert kb (list dog Muffet) CxTheory)
            (let [r1 (v/theory-root kb)]
              (is (= 2 @calls) "a write invalidates the cache")
              (is (not= (:root r0) (:root r1)))
              (is (= r1 (v/theory-root kb {:cache? false})))
              (is (= 3 @calls) ":cache? false recomputes"))))))))

(deftest theory-digests-is-a-lazy-stream
  (tu/with-terms [dog cat Muffet Tom CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (v/assert kb (list dog Muffet) CxTheory)
      (v/assert-inert kb (list cat Tom) CxTheory)
      (let [entries-fn (var-get (ns-resolve 'vaelii.impl.io.theory 'entries))
            {:keys [digests kinds handles]} (entries-fn kb)]
        (is (= 2 (alength ^objects digests)))
        (is (every? #(string? (aget ^objects digests %)) (range 2)) "holds digest strings")
        (is (= 2 (alength ^bytes kinds)))
        (is (= 2 (alength ^longs handles))))
      (let [ds (v/theory-digests kb)]
        (is (instance? clojure.lang.LazySeq ds))
        (is (not (vector? ds)))
        (is (not (realized? ds)))
        (is (= 1 (count (take 1 ds))))
        (is (map? (first ds)))))))

(deftest a-respell-propagates-through-transitive-namers
  (tu/with-terms [dog notedBy Ann Bob Muffet Rex CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (let [h (v/assert kb (list dog Muffet) CxTheory)
            b (v/assert kb (list notedBy (v/sentex-handle h) Bob) CxTheory)
            a (v/assert kb (list notedBy (v/sentex-handle b) Ann) CxTheory)
            old-a (v/digest kb a)
            old-b (v/digest kb b)]
        (is (contains? (v/digest-handles kb old-a) a))
        (is (contains? (v/digest-handles kb old-b) b))
        (kb/respell-sentex! kb (v/sentex kb h) (list dog Rex))
        (let [new-a (v/digest kb a)
              new-b (v/digest kb b)]
          (is (not= old-a new-a))
          (is (not= old-b new-b))
          (is (not (contains? (v/digest-handles kb old-a) a)))
          (is (contains? (v/digest-handles kb new-a) a))
          (is (not (contains? (v/digest-handles kb old-b) b)))
          (is (contains? (v/digest-handles kb new-b) b)))))))

(deftest a-target-removal-updates-naming-records-digest-keys
  (tu/with-terms [dog notedBy Ann Muffet CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      (let [h (v/assert kb (list dog Muffet) CxTheory)
            r (v/assert kb (list notedBy (v/sentex-handle h) Ann) CxTheory)
            old-r (v/digest kb r)]
        (is (contains? (v/digest-handles kb old-r) r))
        (v/retract! kb h)
        (let [new-r (v/digest kb r)]
          (is (not= old-r new-r))
          (is (not (contains? (v/digest-handles kb old-r) r)))
          (is (contains? (v/digest-handles kb new-r) r)))))))

(deftest records-only-import-maintains-the-digest-index
  (tu/with-terms [dog Muffet CxTheory]
    (doseq [[label export-opts import-opts]
            [["replayed index" {:variant :records+index :belief? false} {:belief? false}]
             ["inline index" {:variant :records :belief? false} {:belief? false}]
             ["full import" {:variant :records+index :belief? true} {:belief? :stored}]]]
      (testing label
        (let [src (str (tu/temp-dir "vaelii-theory-export-"))
              dst (str (tu/temp-dir "vaelii-theory-import-"))]
          (try
            (tu/with-cleared-kb [kb tu/empty-kb]
              (v/assert kb (list dog Muffet) CxTheory)
              (v/export! kb src export-opts))
            (let [kb2 (v/open-kb {:backend :disk-log :dir dst})]
              (try
                (v/import! kb2 src import-opts)
                (is (= 1 (count (v/theory-digests kb2))))
                (let [h (v/handle-of kb2 (list dog Muffet) CxTheory)]
                  (is (contains? (v/digest-handles kb2 (v/digest kb2 h)) h)))
                (finally (v/close! kb2))))
            (finally (tu/rm-rf! src) (tu/rm-rf! dst))))))))

(deftest a-fork-merge-maintains-the-base-digest-index
  (tu/with-terms [dog notedBy Ann Muffet Rex CxTheory]
    (let [with-base (fn [build!]
                      (let [sp [::theory-merge (gensym)]
                            base (doto (v/open-kb {:backend :memory :space sp :recover? false})
                                   (v/clear!))
                            f (v/fork base)]
                        (try (build! base f)
                             (finally (v/close! f) (v/clear! base) (tu/drop-space! sp)))))]
      (testing "a moved record"
        (with-base
          (fn [base f]
            (v/assert f (list dog Muffet) CxTheory)
            (v/merge! f)
            (let [h (v/handle-of base (list dog Muffet) CxTheory)]
              (is (= 1 (count (v/theory-digests base))))
              (is (contains? (v/digest-handles base (v/digest base h)) h))))))
      (testing "an override"
        (with-base
          (fn [base f]
            (let [h (v/assert base (list dog Muffet) CxTheory)
                  old (v/digest base h)]
              (p/put-sentex (:records f)
                            (assoc (p/get-sentex (:records f) h) :sentence (list dog Rex)))
              (v/merge! f)
              (is (= (list dog Rex) (:sentence (p/get-sentex (:records base) h))))
              (is (not= old (v/digest base h)))
              (is (contains? (v/digest-handles base (v/digest base h)) h))
              (is (not (contains? (v/digest-handles base old) h)))))))
      (testing "a provenance write"
        (with-base
          (fn [base f]
            (let [h (v/assert base (list dog Muffet) CxTheory)]
              (v/add-provenance f h {:creator 'Fork})
              (v/merge! f)
              (is (= 'Fork (:creator (v/provenance base h))))
              (is (contains? (v/digest-handles base (v/digest base h)) h))))))
      (testing "a retraction"
        (with-base
          (fn [base f]
            (let [h (v/assert base (list dog Muffet) CxTheory)
                  r (v/assert base (list notedBy (v/sentex-handle h) Ann) CxTheory)
                  old-h (v/digest base h)
                  old-r (v/digest base r)]
              (v/retract! f h)
              (v/merge! f)
              (is (nil? (p/get-sentex (:records base) h)))
              (is (not (contains? (v/digest-handles base old-h) h)))
              (is (not (contains? (v/digest-handles base old-r) r)))
              (is (contains? (v/digest-handles base (v/digest base r)) r))))))
      (testing "a release"
        (with-base
          (fn [base f]
            (let [h (v/assert base (list dog Muffet) CxTheory)
                  old (v/digest base h)]
              (p/unmark-premise! (:records f) h)
              (v/merge! f)
              (is (nil? (:strength (p/get-sentex (:records base) h))))
              (is (not (contains? (v/digest-handles base old) h))))))))))

(deftest a-new-record-updates-dangling-naming-records-digest-keys
  (tu/with-terms [notedBy Ann dog Muffet cat Tom CxTheory]
    (tu/with-cleared-kb [kb tu/empty-kb]
      ;; the probe fact learns the handle the KB allocates first: 1 on the plain backends,
      ;; 2 under the overlay arm, whose fork mints from its base's counter (docs/overlay.md)
      (let [b (v/assert kb (list cat Tom) CxTheory)
            next-h (+ b 2)
            r (v/assert kb (list notedBy (v/sentex-handle next-h) Ann) CxTheory)
            d0 (v/digest kb r)]
        (is (= (inc b) r))
        (is (contains? (v/digest-handles kb d0) r))
        (let [h (v/assert kb (list dog Muffet) CxTheory)]
          (is (= next-h h))
          (let [d1 (v/digest kb r)]
            (is (not= d0 d1))
            (is (not (contains? (v/digest-handles kb d0) r)))
            (is (contains? (v/digest-handles kb d1) r))
            (is (some #(= r (:handle %)) (v/theory-digests kb)))))))))

(deftest content-literal-handle-references-update-digest-keys
  (tu/with-terms [dog notedBy Ann Muffet Rex Fido CxTheory]
    (testing "a negated fact naming a future handle"
      (tu/with-cleared-kb [kb tu/empty-kb]
        ;; the probe fact learns the handle the KB allocates first: 1 on the plain
        ;; backends, 2 under the overlay arm (docs/overlay.md)
        (let [b (v/assert kb (list notedBy Ann Ann) CxTheory)
              next-h (+ b 2)
              r (v/assert kb (list 'not (list 'sentexHandle next-h)) CxTheory)
              d0 (v/digest kb r)]
          (is (= (inc b) r))
          (is (contains? (v/digest-handles kb d0) r))
          (is (= [r] (mapv :id (v/sentexes-naming kb next-h))))
          (let [h (v/assert kb (list dog Muffet) CxTheory)]
            (is (= next-h h))
            (let [d1 (v/digest kb r)]
              (is (not= d0 d1))
              (is (not (contains? (v/digest-handles kb d0) r)))
              (is (contains? (v/digest-handles kb d1) r))
              (kb/respell-sentex! kb (v/sentex kb h) (list dog Rex))
              (let [d2 (v/digest kb r)]
                (is (not= d1 d2))
                (is (not (contains? (v/digest-handles kb d1) r)))
                (is (contains? (v/digest-handles kb d2) r))
                (v/retract! kb h)
                (let [d3 (v/digest kb r)]
                  (is (not= d2 d3))
                  (is (not (contains? (v/digest-handles kb d2) r)))
                  (is (contains? (v/digest-handles kb d3) r)))))))))
    (testing "an inert negated fact naming a future handle"
      (tu/with-cleared-kb [kb tu/empty-kb]
        (let [b (v/assert kb (list notedBy Ann Ann) CxTheory)
              next-h (+ b 2)
              r (v/assert-inert kb (list 'not (list 'sentexHandle next-h)) CxTheory)
              d0 (v/digest kb r)]
          (is (= (inc b) r))
          (is (contains? (v/digest-handles kb d0) r))
          (let [h (v/assert kb (list dog Muffet) CxTheory)]
            (is (= next-h h))
            (let [d1 (v/digest kb r)]
              (is (not= d0 d1))
              (is (not (contains? (v/digest-handles kb d0) r)))
              (is (contains? (v/digest-handles kb d1) r)))))))
    (testing "a rule antecedent naming a future handle"
      (tu/with-cleared-kb [kb tu/empty-kb]
        (let [b (v/assert kb (list notedBy Ann Ann) CxTheory)
              next-h (+ b 2)
              r (v/assert kb (list 'set/forwardRule
                                   (list 'implies (list 'and (list 'sentexHandle next-h))
                                         (list dog Rex)))
                          CxTheory {:chain? false})
              d0 (v/digest kb r)]
          (is (= (inc b) r))
          (is (contains? (v/digest-handles kb d0) r))
          (let [h (v/assert kb (list dog Muffet) CxTheory)]
            (is (= next-h h))
            (let [d1 (v/digest kb r)]
              (is (not= d0 d1))
              (is (not (contains? (v/digest-handles kb d0) r)))
              (is (contains? (v/digest-handles kb d1) r))
              (kb/respell-sentex! kb (v/sentex kb h) (list dog Fido))
              (let [d2 (v/digest kb r)]
                (is (not= d1 d2))
                (is (not (contains? (v/digest-handles kb d1) r)))
                (is (contains? (v/digest-handles kb d2) r))
                (v/retract! kb h)
                (let [d3 (v/digest kb r)]
                  (is (not= d2 d3))
                  (is (not (contains? (v/digest-handles kb d2) r)))
                  (is (contains? (v/digest-handles kb d3) r)))))))))))

(deftest edit-records-removal-updates-naming-records-digest-keys
  (tu/with-terms [dog notedBy Ann Muffet CxTheory]
    (tu/with-cleared-kb [kb tu/fresh]
      (let [h (v/assert kb (list dog Muffet) CxTheory)
            r (v/assert kb (list notedBy (v/sentex-handle h) Ann) CxTheory)
            old-r (v/digest kb r)
            ;; no `close!` of `kb2`: it shares `kb`'s directory, and `close!` ends every KB
            ;; on that directory (docs/api.md), so the fixture's clear of `kb` would meet
            ;; a closed disk store
            kb2 (tu/test-kb)]
        (v/edit-records! kb2 {:remove [h]})
        (let [new-r (v/digest kb2 r)]
          (is (not= old-r new-r))
          (is (not (contains? (v/digest-handles kb2 old-r) r)))
          (is (contains? (v/digest-handles kb2 new-r) r)))))))

(deftest a-live-follower-keeps-the-fork-digest-index-in-step
  (tu/with-terms [dog notedBy Ann Muffet Rex CxTheory]
    (let [sp [::theory-follow (gensym)]
          base (doto (v/open-kb {:backend :memory :space sp :recover? false})
                 (v/clear!))
          f (v/fork base)]
      (try
        (let [h (v/assert base (list dog Muffet) CxTheory)
              r (v/assert f (list notedBy (v/sentex-handle h) Ann) CxTheory)
              old-r (v/digest f r)
              _ (is (contains? (v/digest-handles f old-r) r))
              _ (kb/respell-sentex! base (v/sentex base h) (list dog Rex))
              new-r (v/digest f r)]
          (is (not= old-r new-r))
          (is (not (contains? (v/digest-handles f old-r) r)))
          (is (contains? (v/digest-handles f new-r) r))
          (v/retract! base h)
          (let [gone-r (v/digest f r)]
            (is (not= new-r gone-r))
            (is (not (contains? (v/digest-handles f new-r) r)))
            (is (contains? (v/digest-handles f gone-r) r))))
        (finally (v/close! f) (v/clear! base) (tu/drop-space! sp))))))

(deftest a-live-follower-adopting-a-duplicate-keeps-the-fork-digest-index
  (tu/with-terms [dog Muffet CxTheory]
    (let [sp [::theory-follow-dup (gensym)]
          base (doto (v/open-kb {:backend :memory :space sp :recover? false})
                 (v/clear!))
          f (v/fork base)]
      (try
        (let [hf (v/assert f (list dog Muffet) CxTheory)
              hb (v/assert base (list dog Muffet) CxTheory)]
          (is (= [hb] (mapv :handle (v/theory-digests f))))
          (let [d (v/digest f hb)]
            (is (contains? (v/digest-handles f d) hb))
            (is (not (contains? (v/digest-handles f d) hf)))))
        (finally (v/close! f) (v/clear! base) (tu/drop-space! sp))))))

(deftest a-fork-remap-retires-departed-named-digests
  (tu/with-terms [dog notedBy Ann Muffet Rex CxTheory]
    (doseq [inert? [false true]]
      (testing (if inert? "an inert named record" "a premise named record")
        (let [dir (tu/tmpdir "vaelii-theory-remap-")
              items (fn [h2?]
                      [(list (list dog Muffet) CxTheory {:strength :monotonic})
                       (when h2?
                         (list (list notedBy (v/sentex-handle 1) Ann) CxTheory
                               (if inert? :inert {:strength :monotonic})))])
              open-base (fn [entries]
                          (let [b (doto (v/open-kb {:backend :memory
                                                    :space [::theory-remap (gensym)]
                                                    :recover? false
                                                    :fork-dirs [dir]})
                                    (v/clear!))]
                            (doseq [[s c o] (remove nil? entries)]
                              (if (= o :inert)
                                (v/assert-inert b s c)
                                (v/assert b s c o)))
                            b))]
          (try
            (let [b1 (open-base (items true))
                  f1 (v/fork b1 {:backend :disk-log :dir dir})]
              (is (= #{1 2} (set (mapv :handle (v/theory-digests f1)))))
              (kb/respell-sentex! f1 (v/sentex f1 1) (list dog Rex))
              (let [stale (v/digest f1 2)]
                (is (contains? (v/digest-handles f1 stale) 2))
                (v/close! f1)
                (disk/close-dir! dir)
                (v/clear! b1)
                (let [b2 (open-base (items true))
                      f2 (v/fork b2 {:backend :disk-log :dir dir})]
                  (v/close! f2)
                  (disk/close-dir! dir)
                  (v/clear! b2)
                  (let [b3 (open-base (items false))
                        f3 (v/fork b3 {:backend :disk-log :dir dir})]
                    (try
                      (is (nil? (p/get-sentex (:records f3) 2)))
                      (is (= #{1} (set (mapv :handle (v/theory-digests f3)))))
                      (is (not (contains? (v/digest-handles f3 stale) 2)))
                      (finally (v/close! f3) (disk/close-dir! dir) (v/clear! b3)))))))
            (finally (tu/rm-rf! dir))))))))

(deftest a-remap-without-an-old-record-refuses
  (tu/with-terms [dog notedBy Ann Muffet Rex CxTheory]
    (let [dir (tu/tmpdir "vaelii-theory-remap-legacy-")]
      (try
        (let [open-base (fn [entries]
                          (let [b (doto (v/open-kb {:backend :memory
                                                    :space [::theory-remap-legacy (gensym)]
                                                    :recover? false
                                                    :fork-dirs [dir]})
                                    (v/clear!))]
                            (doseq [[s c o] (remove nil? entries)] (v/assert b s c o))
                            b))
              b1 (open-base [[(list dog Muffet) CxTheory {:strength :monotonic}]
                             [(list notedBy (v/sentex-handle 1) Ann) CxTheory
                              {:strength :monotonic}]])
              f1 (v/fork b1 {:backend :disk-log :dir dir})]
          (kb/respell-sentex! f1 (v/sentex f1 1) (list dog Rex))
          (v/close! f1)
          (disk/close-dir! dir)
          (v/clear! b1)
          (let [b2 (open-base [[(list dog Muffet) CxTheory {:strength :monotonic}]])]
            (try
              (with-redefs [ostore/named-record (constantly nil)]
                (let [e (try (v/fork b2 {:backend :disk-log :dir dir}) nil
                             (catch clojure.lang.ExceptionInfo e e))]
                  (is (= :missing-old-record (:type (ex-data e))))))
              (finally (disk/close-dir! dir) (v/clear! b2)))))
        (finally (tu/rm-rf! dir))))))

(deftest a-live-follower-removal-of-an-inert-target-retires-its-digest-key
  (tu/with-terms [dog notedBy Ann Muffet Rex CxTheory]
    (let [sp [::theory-follow-inert (gensym)]
          base (doto (v/open-kb {:backend :memory :space sp :recover? false})
                 (v/clear!))
          f (v/fork base)]
      (try
        (let [h1 (v/assert base (list dog Muffet) CxTheory {:strength :monotonic})
              h2 (v/assert-inert base (list notedBy (v/sentex-handle h1) Ann) CxTheory)]
          (kb/respell-sentex! f (v/sentex f h1) (list dog Rex))
          (let [stale (v/digest f h2)]
            (is (contains? (v/digest-handles f stale) h2))
            (v/retract! base h2)
            (is (nil? (v/sentex f h2)))
            (is (= #{h1} (set (mapv :handle (v/theory-digests f)))))
            (is (not (contains? (v/digest-handles f stale) h2)))))
        (finally (v/close! f) (v/clear! base) (tu/drop-space! sp))))))

(deftest a-fork-remap-retires-transitive-named-digests
  (tu/with-terms [dog notedBy Ann Muffet Rex Fido CxTheory]
    (let [dir (tu/tmpdir "vaelii-theory-remap-namer-")
          open-base (fn [items]
                      (let [b (doto (v/open-kb {:backend :memory
                                                :space [::theory-remap-namer (gensym)]
                                                :recover? false
                                                :fork-dirs [dir]})
                                (v/clear!))]
                        (doseq [[s o] items] (v/assert b s CxTheory o))
                        b))]
      (try
        (let [b1 (open-base [[(list dog Muffet) {:strength :monotonic}]
                             [(list dog Rex) {:strength :monotonic}]
                             [(list notedBy (v/sentex-handle 1) Ann) {:strength :monotonic}]])
              f1 (v/fork b1 {:backend :disk-log :dir dir})]
          (kb/respell-sentex! f1 (v/sentex f1 1) (list dog Fido))
          (let [stale (v/digest f1 3)]
            (is (contains? (v/digest-handles f1 stale) 3))
            (v/close! f1)
            (disk/close-dir! dir)
            (v/clear! b1)
            (let [b2 (open-base [[(list dog Rex) {:strength :monotonic}]
                                 [(list dog Muffet) {:strength :monotonic}]
                                 [(list notedBy (v/sentex-handle 1) Ann) {:strength :monotonic}]])
                  f2 (v/fork b2 {:backend :disk-log :dir dir})]
              (try
                (let [d2 (v/digest f2 3)]
                  (is (not= stale d2))
                  (is (contains? (v/digest-handles f2 d2) 3))
                  (is (not (contains? (v/digest-handles f2 stale) 3))))
                (finally (v/close! f2) (disk/close-dir! dir) (v/clear! b2))))))
        (finally (tu/rm-rf! dir))))))

(deftest edit-records-add-retires-dangling-reference-digest-keys
  (tu/with-terms [dog animal Muffet notedBy Ann CxTheory]
    (testing "a removed record naming the added handle"
      (tu/with-cleared-kb [kb tu/empty-kb]
        (v/assert kb (list dog Muffet) CxTheory)
        ;; open the edit's KB after the first assert gives `kb` belief.  Under the overlay
        ;; arm mounting the fork allocates one handle from its base (docs/overlay.md), so
        ;; the next handle is read from the store after the open.
        (let [kb2 (tu/test-kb)
              n (p/next-id (:records kb2))
              r (v/assert kb (list notedBy (v/sentex-handle (+ n 2)) Ann) CxTheory)
              old-r (v/digest kb r)]
          (is (= (inc n) r))
          (is (contains? (v/digest-handles kb2 old-r) r))
          (v/edit-records! kb2 {:add [[(list 'genl dog animal) CxTheory]]
                                :remove [r]})
          (is (not (contains? (v/digest-handles kb2 old-r) r))))))
    (testing "a redirected rule naming the added handle"
      (tu/with-cleared-kb [kb tu/empty-kb]
        ;; the probe fact gives `kb` belief before `kb2` opens, so `kb2` stays belief-free
        ;; for the edit; `n` is the next handle after the open, the rule takes `n + 1` and
        ;; the edit's added record `n + 2`
        (let [_ (v/assert kb (list notedBy Ann Ann) CxTheory)
              kb2 (tu/test-kb)
              n (p/next-id (:records kb2))
              rule (v/assert kb (list 'set/forwardRule
                                      (list 'implies (list 'and (list 'sentexHandle (+ n 2)))
                                            (list dog Muffet)))
                             CxTheory {:chain? false})
              old-rule (v/digest kb rule)]
          (is (= (inc n) rule))
          (is (contains? (v/digest-handles kb2 old-rule) rule))
          (v/edit-records! kb2 {:add [[(list 'genl dog animal) CxTheory]]
                                :direction {rule :inert}})
          (is (not (contains? (v/digest-handles kb2 old-rule) rule)))
          (is (contains? (v/digest-handles kb2 (v/digest kb2 rule)) rule)))))))

(deftest the-canonical-writer-is-deterministic-and-injective
  (let [m1 {:b [1 2] :a #{:x :y}}
        m2 {:a #{:y :x} :b [1 2]}
        ^bytes a (canonical/canonical-bytes m1)
        ^bytes b (canonical/canonical-bytes m2)]
    (is (java.util.Arrays/equals a b))
    (is (= (canonical/digest m1) (canonical/digest m2)))
    (is (not= (canonical/digest 1) (canonical/digest 1N)))
    (is (not= (canonical/digest "a") (canonical/digest :a)))
    (is (not= (canonical/digest [1 2]) (canonical/digest [2 1])))
    (is (not= (canonical/digest '(1 2)) (canonical/digest [1 2]))
        "a list sentence and a vector differ")
    (is (not= (canonical/digest {:a 1}) (canonical/digest {:a 2})))
    (is (not= (canonical/digest #{1}) (canonical/digest [1])))
    (doseq [v [nil true false 0 1 -1 1N (java.math.BigInteger/valueOf 1) 1.5 (float 1.5) 1/2 1.5M
               "s" :k 'sym \a '(a b) ['a 'b] {:a 1} #{1 2}]]
      (is (bytes? (canonical/canonical-bytes v)) (pr-str v)))
    (is (not= (canonical/digest 1.5) (canonical/digest 1.5M)))
    (is (not= (canonical/digest 1.5) (canonical/digest 3/2)))
    (is (not= (canonical/digest \a) (canonical/digest "a")))
    (doseq [bad [(java.util.Date.) (Object.) (atom 1)]]
      (let [e (is (thrown? clojure.lang.ExceptionInfo (canonical/digest bad)))
            d (ex-data e)]
        (is (= :not-canonicalizable (:type d)))))))

(deftest the-canonical-writer-encodes-a-delta-entry-and-a-bundle-carrying-a-sentence
  (let [sentence '(dog Muffet)
        entry {:format :vaelii/ledger-entry
               :format-version 1
               :kind :delta
               :parent merkle/empty-root
               :result merkle/empty-root
               :created "2026-12-25T00:00:00Z"
               :author "ed25519:test"
               :note "adds a fact"
               :payload {:adds [[sentence 'CxTheory {:strength :monotonic}]]}}
        reordered (into (array-map) (reverse (seq entry)))
        bundle {:format :vaelii/closure-bundle
                :format-version 1
                :engine {:revision "test" :source-digest "sha256:test"
                         :flags {:prune-subsumed-mints true}}
                :requirements [{:id 1 :kind :premise
                                :digest (canonical/digest sentence)
                                :sentence sentence
                                :context 'CxTheory}]
                :steps []
                :statuses []}]
    (is (bytes? (canonical/canonical-bytes entry)))
    (is (bytes? (canonical/canonical-bytes bundle)))
    (is (= (canonical/digest entry) (canonical/digest reordered))
        "map insertion order does not move the entry id")
    (is (not= (canonical/digest entry)
              (canonical/digest (assoc-in entry [:payload :adds 0 0] '(cat Muffet))))
        "the sentence is inside the entry digest")
    (is (not= (canonical/digest bundle)
              (canonical/digest (assoc-in bundle [:requirements 0 :sentence] '(cat Muffet))))
        "the sentence is inside the bundle digest")))
