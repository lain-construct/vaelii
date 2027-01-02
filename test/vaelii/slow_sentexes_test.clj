;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.slow-sentexes-test
  "The slow-sentex report (`vaelii.host.slow-sentexes`): it measures retract and assert
  on an in-memory fork, leaves the KB unchanged, ranks each operation, and renders the
  result through the CLI."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is use-fixtures]]
            [taoensso.trove :as trove]
            [vaelii.core :as v]
            [vaelii.host.cli :as cli]
            [vaelii.host.slow-sentexes :as slow]
            [vaelii.impl.progress :as progress]
            [vaelii.test-util :as tu]))

(defn- plain-kb
  "A plain in-RAM KB on the namespace's own space: `slow-sentexes/measure` forks the KB it
  measures, and the overlay arm's KB is itself a fork, which `v/fork` refuses
  (`:stacked-fork`)."
  []
  (doto (v/open-kb (assoc tu/plain-memory-space :space [::slow-sentexes]))
    (tu/clear-kb!)))

(use-fixtures :each (tu/neutral-fresh plain-kb))

(tu/deftest-kb measure-times-each-premise-on-a-fork-and-leaves-the-kb-unchanged
  (tu/with-terms [dog animal Muffet]
    (v/assert kb (list dog Muffet) 'CxUniverse)
    (v/assert-rule kb [(list dog '?x)] (list animal '?x) 'CxUniverse)
    (let [before-count (v/sentex-count kb)
          before-handles (set (v/handles kb))
          data (slow/measure kb {})
          report (slow/report data 2)]
      (is (= 2 (:measured data)))
      (is (= 2 (:premises data)))
      (is (= before-count (v/sentex-count kb)))
      (is (= before-handles (set (v/handles kb))))
      (is (every? #(and (pos? (:retract-ms %)) (pos? (:assert-ms %))) (:rows data)))
      (is (empty? (:errors data)))
      (is (str/starts-with? report "# KB slow sentexes"))
      (is (str/includes? report "## Slowest retract (top 2)"))
      (is (str/includes? report "## Slowest assert (top 2)")))))

(tu/deftest-kb limit-bounds-the-measured-premises
  (tu/with-terms [dog Muffet Felix]
    (v/assert kb (list dog Muffet) 'CxUniverse)
    (v/assert kb (list dog Felix) 'CxUniverse)
    (let [data (slow/measure kb {:limit 1})]
      (is (= 1 (:measured data)))
      (is (= 2 (:premises data)))
      (is (= 1 (count (:rows data)))))))

(tu/deftest-kb measure-reports-progress-through-the-progress-reporter
  (tu/with-terms [dog Muffet]
    (v/assert kb (list dog Muffet) 'CxUniverse)
    (let [calls (atom [])
          orig progress/start]
      (with-redefs [progress/start (fn
                                     ([id label total]
                                      (swap! calls conj [id label total])
                                      (orig id label total nil))
                                     ([id label total opts]
                                      (orig id label total opts)))]
        (slow/measure kb {}))
      (is (= [[::slow/measure "slow-sentexes: measure the premise round-trips" 1]]
             (filterv #(= ::slow/measure (first %)) @calls))))))

(tu/deftest-kb a-guarded-rule-and-its-meta-round-trip-without-errors
  (tu/with-terms [animal dog bark]
    (v/assert kb (list 'exceptWhen (list dog '?x)
                       (list 'implies (list animal '?x) (list bark '?x)))
              'CxUniverse)
    (let [data (slow/measure kb {})]
      (is (= 2 (:measured data)))
      (is (empty? (:errors data)))
      (is (empty? (:skipped data)))
      (is (str/includes? (slow/report data)
                         "KB-wide belief matched the base after every add-back.")))))

(deftest report-ranks-each-operation-and-renders-errors
  (let [data {:stored 3 :premises 3 :measured 2 :elapsed-ms 1500.0
              :rows [{:handle 1 :context 'CxUniverse :sentence '(a b)
                      :retract-ms 10.0 :assert-ms 30.0}
                     {:handle 2 :context 'CxUniverse :sentence '(c d)
                      :retract-ms 40.0 :assert-ms 20.0}]
              :errors [{:handle 3 :op :retract
                        :error {:type :naming :message "bad"}}]
              :skipped [{:handle 4 :op :retract
                         :error {:type :uncleared-forcing :message "stays"}}]
              :diverged [{:handle 5 :context 'CxUniverse :sentence '(e f)
                          :retract-ms 1.0 :assert-ms 1.0}]}
        report (slow/report data 1)]
    (is (str/includes? report
                       "Measured 2 of 3 retractable premise sentexes (3 stored) on an in-memory fork in 1.5 s."))
    (is (str/includes? report "KB-wide belief matched the base after every add-back."))
    (is (str/includes? report "1 add-back changed the stored sentex count with belief preserved."))
    (is (str/includes? report "Skipped 1 non-retractable premise (1 uncleared-forcing)."))
    (is (str/includes? report "- retract 40.000 ms, assert 20.000 ms — handle 2"))
    (is (str/includes? report "- assert 30.000 ms, retract 10.000 ms — handle 1"))
    (is (str/includes? report "## Errors"))
    (is (str/includes? report "- handle 3 retract: [:naming] bad"))))

(tu/deftest-kb no-belief-skips-the-belief-snapshot
  (tu/with-terms [dog Muffet]
    (v/assert kb (list dog Muffet) 'CxUniverse)
    (let [data (slow/measure kb {:belief? false})
          report (slow/report data)]
      (is (false? (:belief-checked? data)))
      (is (str/includes? report "KB-wide belief check skipped.")))))

(tu/deftest-kb cli-slow-sentexes-command-renders-the-report
  (tu/with-terms [dog Muffet]
    (v/assert kb (list dog Muffet) 'CxUniverse)
    (let [out (cli/dispatch kb "slow-sentexes" [] {:top "1" :limit "1"})]
      (is (string? out))
      (is (str/includes? out "# KB slow sentexes"))
      (is (str/includes? out "Measured 1 of 1 retractable premise sentexes")))
    (let [out (cli/dispatch kb "slow-sentexes" [] {:limit "1" :no-belief true})]
      (is (str/includes? out "KB-wide belief check skipped.")))))

(deftest report-renders-a-belief-mismatch-error
  (let [data {:stored 1 :premises 1 :measured 1 :elapsed-ms 10.0
              :rows []
              :errors [{:handle 1 :op :belief :context 'CxUniverse
                        :sentence '(quotedArg comment 1 closed_expression)
                        :error {:type :belief-mismatch
                                :message "kb-wide belief differs from the base after add-back"}}]
              :skipped []}
        report (slow/report data 1)]
    (is (str/includes? report "KB-wide belief differed after 1 of 1 add-backs."))
    (is (str/includes? report
                       "- CxUniverse — (quotedArg comment 1 closed_expression) — handle 1 belief: [:belief-mismatch]"))))

(tu/deftest-kb measure-suppresses-the-fork-open-hazard-lines
  (tu/with-terms [dog Muffet]
    (v/assert kb (list dog Muffet) 'CxUniverse)
    (let [ids (atom #{})]
      (binding [trove/*log-fn* (fn [_ _ _ id _] (swap! ids conj id))]
        (slow/measure kb {}))
      (is (not (contains? @ids :vaelii.impl.kb/unrecovered-store-writes)))
      (is (not (contains? @ids :vaelii.impl.recovery/reasoning-image-installing))))))

(tu/deftest-kb a-visible-duplicate-does-not-change-belief
  (tu/with-terms [dog Muffet CxChild]
    (v/assert kb (list 'context CxChild) 'CxUniverse)
    (v/assert kb (list 'genlCx CxChild 'CxUniverse) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list dog Muffet) 'CxUniverse)
    (let [before (#'slow/belief-snapshot kb)
          f (v/fork kb)]
      (try
        (v/assert f (list dog Muffet) CxChild)
        (is (#'slow/belief-preserved? kb f before (#'slow/belief-snapshot f)))
        (finally (v/close! f))))
    (let [before (#'slow/belief-snapshot kb)
          f (v/fork kb)]
      (try
        (v/retract! f (v/handle-of f (list dog Muffet) 'CxUniverse))
        (is (not (#'slow/belief-preserved? kb f before (#'slow/belief-snapshot f))))
        (finally (v/close! f))))
    (let [before (#'slow/belief-snapshot kb)
          f (v/fork kb)]
      (try
        (v/retract! f (v/handle-of f (list dog Muffet) 'CxUniverse))
        (v/assert f (list dog Muffet) 'CxUniverse {:strength :monotonic})
        (is (not (#'slow/belief-preserved? kb f before (#'slow/belief-snapshot f))))
        (finally (v/close! f))))))

(deftest slow-sentexes-options-are-positive-counts
  (is (nil? (cli/check-args! "slow-sentexes" [] {:top "5" :limit "2"})))
  (is (nil? (cli/check-flags! "slow-sentexes" {:top "5" :limit "2" :no-belief true})))
  (is (= [[] {:no-belief true}] (cli/parse-opts ["--no-belief"])))
  (doseq [[flag value] [["--top" "twice"] ["--top" "0"] ["--limit" "-1"]]]
    (let [d (ex-data (is (thrown? clojure.lang.ExceptionInfo
                                  (cli/check-args! "slow-sentexes" []
                                                   {(keyword (subs flag 2)) value}))))]
      (is (= :unknown-option (:type d)))
      (is (= flag (:flag d))))))
