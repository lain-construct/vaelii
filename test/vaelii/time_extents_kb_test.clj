;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.time-extents-kb-test
  "The index of literal times answers which slices contain which as the engine does over
  the edges it stores, on slices written in one pass with no other edge between them."
  (:require [clojure.test :refer [is use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.time-extents :as te]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

(defn- iso [y m d h] (format "%04d-%02d-%02dT%02d:00:00" y m d h))

(defn- random-time [^java.util.Random r]
  (let [n #(+ (long %1) (.nextInt r (int (- (long %2) (long %1)))))
        y (n 1999 2002) m (n 1 5) d (n 1 5) h (n 0 4)
        i (list 'InstantFn y m d h 0 0)]
    (case (int (n 0 9))
      0 (list 'YearFn y)
      1 (list 'MonthFn y m)
      2 (list 'DayFn y m d)
      3 i
      4 (list 'IntervalAfterFn i)
      5 (list 'IntervalBeforeFn i)
      6 (list 'DatetimeFn (format "%04d-%02d-%02dT%02d:00Z" y m d h))
      7 (list 'DatetimeFn (iso y m d h))
      (list 'DatetimeRangeFn (iso y m d h) (iso (+ y (n 1 3)) (n 1 5) (n 1 5) h)))))

(tu/deftest-kb the-index-and-the-stored-edges-agree-on-who-sees-whom
  (doseq [s '[(unreifiable_function YearFn) (unreifiable_function MonthFn) (unreifiable_function DayFn)
              (unreifiable_function DatetimeFn) (unreifiable_function DatetimeRangeFn)]]
    (v/assert kb s 'CxUniverse))
  (doseq [seed (range 6)]
    (tu/with-terms [Rain]
      (let [cxfn  (symbol (str (gensym "CxTmpExtent") "Fn"))
            _     (doseq [s [(list 'result cxfn 'context)
                             (list 'contextArgSubrelation cxfn 2 'subintervalOf)
                             (list 'contextArgSubrelation cxfn 2 'subtimeOf)]]
                    (v/assert kb s 'CxUniverse))
            r     (java.util.Random. seed)
            times (distinct (repeatedly 24 #(random-time r)))
            slice (into {} (map (fn [t] [t (:context (v/sentex kb (v/assert kb (list 'weather Rain)
                                                                            (list cxfn 'CxMonad t))))]))
                        times)
            index (reduce #(te/add %1 %2 %2) nil times)
            wrong (for [a times
                        :let [in (set (te/containing index a))]
                        b times
                        :when (and (not= a b)
                                   (not= (contains? in b) (v/sees? kb (slice a) (slice b))))]
                    {:inner a :outer b :index (contains? in b)})]
        (is (< 40 (count (for [a times, b (te/containing index a) :when (not= a b)] b)))
            "the slices nest often enough for the comparison to mean something")
        (is (empty? wrong) (str "seed " seed ": " (count wrong) " differ, " (pr-str (take 12 wrong))))))))
