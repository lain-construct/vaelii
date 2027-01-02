;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.rewrite
  "The pure term algebra of ground equational rewriting: Knuth-Bendix orientation,
  one-way matching and normalization of argument terms.  It takes the oriented rules as
  data and reads no store, taxonomy or belief, and it requires only
  `vaelii.impl.sentex`.  See docs/equational.md."
  (:require [vaelii.impl.sentex :as sx]))

;; ---- term structure ------------------------------------------------------

(defn term-size
  "The KBO unit weight of `term`: the count of symbol / variable / number leaves,
  functors included.  `(FatherOfFn (FatherOfFn ?x))` is 3, `(GrandfatherFn ?x)` is 2."
  [term]
  (if (sequential? term) (reduce + 0 (map term-size term)) 1))

(defn- var-counts
  "A map of each pattern variable in `term` to how many times it occurs."
  [term]
  (frequencies (sx/form-vars term)))

(defn- var-dominates?
  "Does every variable occur at least as often in `a` as in `b`?  The KBO variable
  condition `#(x,a) ≥ #(x,b)` for every variable x — necessary for `a ≻ b`, or a
  substitution duplicating a variable `b` has more of could make the rewrite grow."
  [a b]
  (let [ca (var-counts a)]
    (every? (fn [[v n]] (>= (get ca v 0) n)) (var-counts b))))

(defn- root
  "The root of `term`: its functor when compound, the atom itself otherwise — a
  constant is a nullary function symbol under KBO, so an equal-weight pair differing at
  a constant (`(g a ?x)` vs `(g b ?x)`) is decided by the precedence on the constants.

  A functor may itself be compound — `((f ?x) a)` is a legal term — so this returns a
  *term*, not always a symbol, and `prec-compare` is total over whatever it hands back."
  [term]
  (if (sequential? term) (first term) term))

(defn- prec-compare
  "`compare` made total over every term shape.  Two values of one class compare natively
  when that class is `Comparable` and not a collection, values of different classes order
  by class name, and everything else (a compound root, a collection, a mixed vector)
  compares by its printed form.  Content-derived, so `prec>` does not depend on which way
  round the equation was written; total, so `orient` refuses by returning nil rather than
  by throwing."
  [a b]
  (let [ca (if (nil? a) "" (.getName (class a)))
        cb (if (nil? b) "" (.getName (class b)))]
    (cond
      (not= ca cb)                                (compare ca cb)
      (and (instance? Comparable a) (not (coll? a))) (compare a b)
      :else                                       (compare (pr-str a) (pr-str b)))))

(defn- prec>
  "The symbol precedence: a fixed, **content-derived** total order on function symbols
  (their natural `compare`, `prec-compare`), so orientation never depends on which
  equation was asserted first.  Arbitrary but deterministic — it decides the
  *direction* of an equal-weight rewrite, not whether one exists.  `(prec> a b)` is
  `a ≻_F b`."
  [a b]
  (neg? (prec-compare b a)))

;; Genuine in-file cycle: a same-root equal-weight pair is decided by `kbo-lex>` over the
;; arguments, and the first differing position is decided by `kbo>` again.  The recursion
;; is the order's own definition, so no ordering of the two removes it.
(declare kbo>)

(defn- kbo-lex>
  "Lexicographic KBO on two equal-length argument lists (reached only when the roots
  are the same symbol): at the first differing position, the left argument must
  dominate under `kbo>`."
  [ss ts]
  (cond
    (empty? ss)               false
    (= (first ss) (first ts)) (recur (rest ss) (rest ts))
    :else                     (kbo> (first ss) (first ts))))

(defn kbo>
  "The **Knuth-Bendix order** with unit weights: is `s ≻ t`?  The variable condition must
  hold; then the heavier side wins; an equal-weight pair is decided by the precedence on
  the two roots (a constant's root is itself), and same-root compounds by a lexicographic
  comparison of the arguments.  A constant against a same-named nullary compound (`c` vs
  `(c)`) is incomparable."
  [s t]
  (and (var-dominates? s t)
       (let [ws (term-size s) wt (term-size t)]
         (cond
           (> ws wt)      true
           (< ws wt)      false
           (sx/variable? s) false          ; a variable is minimal
           (sx/variable? t) false          ; equal weight + t a variable ⇒ not > (var cond already decided)
           :else (let [f (root s) g (root t)]
                   (cond
                     (prec> f g) true
                     (prec> g f) false
                     (and (sequential? s) (sequential? t))
                     (kbo-lex> (rest s) (rest t))
                     :else       false))))))

(defn orient
  "Orient `(equals l r)` into a terminating rewrite `[big small]` by `kbo>`, or nil when
  the sides are KBO-incomparable: a permutative equation such as `(RelFn ?x ?y) = (RelFn ?y
  ?x)`, or one whose variable condition fails both ways."
  [l r]
  (cond
    (kbo> l r) [l r]
    (kbo> r l) [r l]
    :else nil))

(defn- ac-ops
  "The AC marks `ac` records for `f`, or nil."
  [ac f]
  (when (and ac (symbol? f)) (get ac f)))

(defn- ac-root
  "`term`'s root reshaped under the AC operators `ac`: an associative functor's arguments
  that apply the same functor are spliced in, then a commutative functor's arguments are
  sorted by `sx/cmp-term`.  A quoting functor's application is held as written.  Returns
  `term` itself when nothing moved."
  [ac term]
  (if-not (and ac (sequential? term) (seq term))
    term
    (let [f   (first term)
          ops (ac-ops ac f)]
      (if (or (nil? ops) (sx/quoting-functor? f))
        term
        (let [args (rest term)
              args (if (contains? ops :associative)
                     (into [] (mapcat #(if (and (sequential? %) (= f (first %))) (rest %) [%])) args)
                     (vec args))
              args (if (contains? ops :commutative)
                     (vec (sort sx/cmp-term args))
                     args)]
          (if (and (= (count args) (count (rest term)))
                   (every? true? (map identical? args (rest term))))
            term
            (apply list f args)))))))

(defn ac-normalize
  "`term` in AC normal form under `ac` (`{functor #{:commutative :associative}}`): each
  argument normalized first, then the root spliced and sorted by `ac-root`.  Returns
  `term` itself when nothing moved, so a KB with no AC operator pays only the nil check."
  [ac term]
  (if-not ac
    term
    (if (and (sequential? term) (seq term))
      (if (sx/quoting-functor? (first term))
        term
        (let [args  (rest term)
              args' (map #(ac-normalize ac %) args)]
          (if (every? true? (map identical? args args'))
            (ac-root ac term)
            (ac-root ac (apply list (first term) args')))))
      term)))

(defn- ac-combine
  "The term a group of flattened arguments denotes under functor `f`: the one argument
  itself, or `(f args…)` in AC normal form."
  [f ac args]
  (if (= 1 (count args))
    (first args)
    (ac-root ac (apply list f args))))

(defn- non-empty-subsets
  "Every non-empty subset of `(range n)`, as index vectors, lazily."
  [n]
  (letfn [(go [i acc]
            (lazy-seq
             (if (= i n)
               (when (seq acc) (list acc))
               (concat (go (inc i) acc)
                       (go (inc i) (conj acc i))))))]
    (go 0 [])))

(defn- k-subsets
  "Every size-`k` subset of `(range n)`, as ascending index vectors, lazily, smallest
  subsets first."
  [n k]
  (letfn [(go [start k acc]
            (lazy-seq
             (cond
               (zero? k) (list acc)
               (> (+ start k) n) nil
               :else (mapcat (fn [i] (go (inc i) (dec k) (conj acc i)))
                             (range start (- n k -1))))))]
    (go 0 k [])))

(def ^:private ac-match-limit
  "The most candidate assignments one AC match explores before it gives up; a guard for a
  pathologically wide application, never reached by the ordinary small arities."
  8192)

(defn- ac-step?
  "Count one explored assignment against the AC match guard."
  [steps]
  (<= (vswap! steps inc) ac-match-limit))

(def ^:private no-match ::no-match)

(defn- match-plain*
  "One-way syntactic match of `pattern` against `subject` under `sigma`, the shape the
  rewrite algebra had before AC matching; the fast path for a pattern naming no AC
  operator."
  [pattern subject sigma]
  (cond
    (= sigma no-match)  no-match
    (sx/variable? pattern)
    (if (contains? sigma pattern)
      (if (= (get sigma pattern) subject) sigma no-match)
      (assoc sigma pattern subject))
    (and (sequential? pattern) (sequential? subject))
    (if (= (count pattern) (count subject))
      (reduce (fn [sig [p s]] (match-plain* p s sig)) sigma (map vector pattern subject))
      no-match)
    (or (sequential? pattern) (sequential? subject)) no-match
    :else (if (= pattern subject) sigma no-match)))

(defn- match-plain
  [pattern subject]
  (let [r (match-plain* pattern subject {})]
    (when (not= r no-match) r)))

;; Genuine in-file cycle: `match-ac-args` and `match-term-all` recurse through each other.
(declare match-term-all)

(defn- match-ac-args
  "Match flattened pattern arguments `ps` against flattened subject arguments `ss` under
  the functor `f`'s AC marks `ops`, extending `sigma`.  A variable pattern argument
  consumes a non-empty subset of the subject arguments under an associative functor (a
  contiguous block when only associative), combined under `f`; every other pattern
  argument consumes exactly one.  Without associativity the arguments pair by a bijection.
  Returns every extension, in deterministic order."
  [ps ss f ops ac sigma steps]
  (let [ps     (vec ps)
        ss     (vec ss)
        comm?  (contains? ops :commutative)
        assoc? (contains? ops :associative)]
    (cond
      assoc?
      (letfn [(assoc-go [ps ss sigma]
                (cond
                  (empty? ps)
                  (if (empty? ss) [sigma] [])

                  (not (ac-step? steps))
                  []

                  :else
                  (let [p        (first ps)
                        rest-ps  (rest ps)
                        min-need (count rest-ps)
                        var?     (sx/variable? p)]
                    (cond
                      (and var? comm?)
                      (let [n (count ss)]
                        (if (< n (inc min-need))
                          []
                          (reduce
                           (fn [acc idxs]
                             (if-not (ac-step? steps)
                               (reduced acc)
                               (let [idxs     (set idxs)
                                     chosen   (mapv #(nth ss %) idxs)
                                     rest-ss  (vec (keep-indexed
                                                    (fn [i s] (when-not (contains? idxs i) s))
                                                    ss))
                                     combined (ac-combine f ac chosen)]
                                 (if (< (count rest-ss) min-need)
                                   acc
                                   (reduce (fn [acc2 sg] (into acc2 (assoc-go rest-ps rest-ss sg)))
                                           acc
                                           (match-term-all p combined ac sigma steps))))))
                           [] (non-empty-subsets n))))

                      (and var? (not comm?))
                      (let [n     (count ss)
                            max-k (- n min-need)]
                        (if (pos? max-k)
                          (reduce
                           (fn [acc k]
                             (if-not (ac-step? steps)
                               (reduced acc)
                               (let [chosen   (subvec ss 0 k)
                                     rest-ss  (subvec ss k)
                                     combined (ac-combine f ac chosen)]
                                 (reduce (fn [acc2 sg] (into acc2 (assoc-go rest-ps rest-ss sg)))
                                         acc
                                         (match-term-all p combined ac sigma steps)))))
                           [] (range 1 (inc max-k)))
                          []))

                      (and (not var?) comm?)
                      (if (empty? ss)
                        []
                        (reduce
                         (fn [acc j]
                           (if-not (ac-step? steps)
                             (reduced acc)
                             (let [rest-ss (into (subvec ss 0 j) (subvec ss (inc j)))]
                               (if (< (count rest-ss) min-need)
                                 acc
                                 (reduce (fn [acc2 sg] (into acc2 (assoc-go rest-ps rest-ss sg)))
                                         acc
                                         (match-term-all p (nth ss j) ac sigma steps))))))
                         [] (range (count ss))))

                      :else
                      (if (empty? ss)
                        []
                        (let [rest-ss (subvec ss 1)]
                          (if (< (count rest-ss) min-need)
                            []
                            (reduce (fn [acc sg] (into acc (assoc-go rest-ps rest-ss sg)))
                                    []
                                    (match-term-all p (first ss) ac sigma steps)))))))))]
        (vec (distinct (assoc-go ps ss sigma))))

      comm?
      (if (not= (count ps) (count ss))
        []
        (letfn [(comm-go [ps ss sigma]
                  (cond
                    (empty? ps) (if (empty? ss) [sigma] [])
                    (not (ac-step? steps)) []
                    :else
                    (reduce
                     (fn [acc j]
                       (if-not (ac-step? steps)
                         (reduced acc)
                         (let [rest-ss (into (subvec ss 0 j) (subvec ss (inc j)))]
                           (reduce (fn [acc2 sg] (into acc2 (comm-go (rest ps) rest-ss sg)))
                                   acc
                                   (match-term-all (first ps) (nth ss j) ac sigma steps)))))
                     [] (range (count ss)))))]
          (vec (distinct (comm-go ps ss sigma)))))

      :else [])))

(defn- match-term-all
  "Every substitution extending `sigma` under which `pattern` matches `subject` modulo the
  AC operators `ac`."
  [pattern subject ac sigma steps]
  (cond
    (not (ac-step? steps)) []
    (sx/variable? pattern)
    (if (contains? sigma pattern)
      (if (= (get sigma pattern) subject) [sigma] [])
      [(assoc sigma pattern subject)])
    (and (sequential? pattern) (sequential? subject)
         (seq pattern) (seq subject)
         (= (first pattern) (first subject))
         (sx/quoting-functor? (first pattern)))
    (if (= (count pattern) (count subject))
      (reduce (fn [sigmas [p s]]
                (if (empty? sigmas)
                  sigmas
                  (into [] (mapcat #(match-term-all p s nil % steps)) sigmas)))
              [sigma] (map vector (rest pattern) (rest subject)))
      [])
    (and (sequential? pattern) (sequential? subject)
         (seq pattern) (seq subject)
         (= (first pattern) (first subject)))
    (let [f   (first pattern)
          ops (ac-ops ac f)]
      (if ops
        (match-ac-args (rest pattern) (rest subject) f ops ac sigma steps)
        (if (= (count pattern) (count subject))
          (reduce (fn [sigmas [p s]]
                    (if (empty? sigmas)
                      sigmas
                      (into [] (mapcat #(match-term-all p s ac % steps)) sigmas)))
                  [sigma] (map vector (rest pattern) (rest subject)))
          [])))
    (or (sequential? pattern) (sequential? subject)) []
    :else (if (= pattern subject) [sigma] [])))

(defn- has-ac?
  "Does `term` apply an AC operator `ac` at any depth, outside a quoting functor?"
  [ac term]
  (boolean
   (and ac (sequential? term) (seq term)
        (not (sx/quoting-functor? (first term)))
        (or (ac-ops ac (first term))
            (some #(has-ac? ac %) (rest term))))))

(defn match
  "One-way match of `pattern` (a rule LHS, whose variables may bind) against `subject`:
  the substitution σ of the pattern's variables with `(subst pattern σ) = subject`, or
  nil.  Only the pattern's variables bind, and a variable in the subject is an opaque
  constant.  With the AC operator map `ac` (`{functor #{:commutative :associative}}`), the
  match is modulo AC: associative applications flatten, commutative arguments pair in any
  order, and a variable at an associative application matches a non-empty group of
  arguments combined under the functor."
  ([pattern subject] (match pattern subject nil))
  ([pattern subject ac]
   (let [p (ac-normalize ac pattern)
         s (ac-normalize ac subject)]
     (if (has-ac? ac pattern)
       (first (match-term-all p s ac {} (volatile! 0)))
       (match-plain pattern s)))))

(defn- subst
  "`term` with each variable replaced by its binding in `sigma` (an unbound variable
  left as-is), recursively."
  [term sigma]
  (cond
    (sx/variable? term)   (get sigma term term)
    (sequential? term)    (apply list (map #(subst % sigma) term))
    :else                 term))

;; ---- normalization -------------------------------------------------------

(def ^:private normalize-guard
  "A pure safety net.  The reduction order already guarantees termination, so this
  bound is never reached; it exists only so a would-be bug fails safe (return the
  partly-normalized term) rather than hanging.  `match` remains the arbiter of every
  rewrite, so a partly-normalized form can only *miss*, never match wrongly."
  4096)

(defn- ac-subterm-candidates
  "The subterms of an associative application `term` a rule whose LHS applies the same
  functor may rewrite at, as `{:candidate c :wrap f}` pairs, the whole term first.
  `term` is put in AC normal form first, so the candidate set does not depend on the
  written argument order.  Under a commutative functor any non-empty subset of the
  flattened arguments forms a subterm; without commutativity only a contiguous block does.
  Commutative candidates come smallest subset first in a content-determined order and are
  bounded at `ac-match-limit`.  `wrap` rebuilds the application around the rewritten
  subterm."
  [ac term ops]
  (let [term  (ac-root ac term)
        f     (first term)
        args  (vec (rest term))
        n     (count args)
        comm? (contains? ops :commutative)
        whole {:candidate term :wrap identity}
        parts (take ac-match-limit
                    (if comm?
                      (for [k    (range 1 n)
                            idxs (k-subsets n k)
                            :let [chosen   (mapv #(nth args %) idxs)
                                  idx-set  (set idxs)
                                  leftover (vec (keep-indexed
                                                 (fn [i a] (when-not (contains? idx-set i) a))
                                                 args))]
                            :when (seq leftover)]
                        {:candidate (ac-combine f ac chosen)
                         :wrap (fn [rhs] (ac-root ac (apply list f (concat leftover [rhs]))))})
                      (for [i (range n)
                            j (range i n)
                            :when (not (and (zero? i) (= j (dec n))))
                            :let  [block  (subvec args i (inc j))
                                   prefix (subvec args 0 i)
                                   suffix (subvec args (inc j))]
                            :when (or (seq prefix) (seq suffix))]
                        {:candidate (ac-combine f ac block)
                         :wrap (fn [rhs] (ac-root ac (apply list f (concat prefix [rhs] suffix))))})))]
    (cons whole
          (sort (fn [a b]
                  (let [c (sx/cmp-term (:candidate a) (:candidate b))]
                    (if (zero? c)
                      (compare (pr-str (:candidate a)) (pr-str (:candidate b)))
                      c)))
                parts))))

(defn- reduct
  "The term `rule` rewrites `term` to at its root, or nil when its LHS does not match.
  Under an associative AC functor a rule whose LHS applies the same functor also rewrites
  a subset (or contiguous block) of the flattened arguments, the rest of the application
  kept around the rewritten subterm."
  [{:keys [lhs rhs]} term ac]
  (let [ops (when (and ac (sequential? term) (seq term) (sequential? lhs) (seq lhs)
                       (= (first term) (first lhs)))
              (ac-ops ac (first term)))
        ops (when (and ops (contains? ops :associative)) ops)]
    (if ops
      (some (fn [{:keys [candidate wrap]}]
              (when-let [sigma (match lhs candidate ac)]
                (ac-normalize ac (wrap (subst rhs sigma)))))
            (ac-subterm-candidates ac term ops))
      (when-let [sigma (match lhs term ac)]
        (ac-normalize ac (subst rhs sigma))))))

(defn- rewrite-root
  "Rewrite `term` at its root with the first applicable rule, or nil when none
  applies.  `rules` is a seq of `{:lhs :rhs}` oriented pairs."
  [rules term step ac]
  (some (fn [rule]
          (when-let [red (reduct rule term ac)]
            (when step (step rule))
            red)) rules))

(defn normalize
  "The normal form of `term` under the oriented `rules`: rewrite innermost subterms to
  a fixpoint, then the root, repeating until nothing applies.  Terminates by the
  reduction order (each root rewrite moves strictly down the KBO order); the guard is a
  pure safety net. The optional internal `step` receives each actually chosen rule,
  including recursive and second-step rewrites; the value algorithm is shared.  With the
  AC operator map `ac`, each term is put in AC normal form (`ac-root`) before a rule is
  tried and after a rewrite.  `mention-at`, `(fn [functor position] -> bool)`, holds a
  position as written: no AC reshaping happens inside it."
  ([rules term] (normalize rules term nil nil nil))
  ([rules term step] (normalize rules term step nil nil))
  ([rules term step ac] (normalize rules term step ac nil))
  ([rules term step ac mention-at]
   (loop [term term, guard 0]
     ;; `(seq term)` as well as `sequential?`: an empty list has no functor to keep, and
     ;; rebuilding it as `(apply list (first term) …)` would hand back `(nil)` — a term the
     ;; caller never wrote, in a form that then keys and matches as itself.
     (let [term' (if (and (sequential? term) (seq term))
                   (let [f     (first term)
                         args  (rest term)
                         quoted? (sx/quoting-functor? f)
                         args' (map-indexed (fn [i a]
                                              (let [held? (or quoted?
                                                              (and mention-at (mention-at f (inc i))))]
                                                (normalize rules a step
                                                           (when-not held? ac)
                                                           (when-not held? mention-at))))
                                            args)]
                     (if (every? true? (map identical? args args'))
                       term
                       (apply list f args')))
                   term)
           term' (ac-root ac term')]
       (if-let [red (and (< guard normalize-guard) (rewrite-root rules term' step ac))]
         (recur red (inc guard))
         term')))))

(defn normalize-with-support
  "`[normal-form rule-handles]`, using the same reducer as `normalize`.
  Only actually chosen rules contribute, not rules merely applicable to the initial
  input or unrelated reader-visible equations. An unhandled pure rule contributes
  no stored handle."
  ([rules term] (normalize-with-support rules term nil nil))
  ([rules term ac] (normalize-with-support rules term ac nil))
  ([rules term ac mention-at]
   (let [handles (volatile! #{})
         form (normalize rules term #(when-let [h (:handle %)] (vswap! handles conj h)) ac mention-at)]
     [form @handles])))

(def equality-relations
  "The equality relations, whose argument positions are **mentions**: `(equals A B)`
  relates two names and uses neither as a term.  `normalize-sentence` and
  `rule-applies?` leave those positions as written, at any depth.  Normalizing them
  would restate what the sentence says: under the ground rule `(equals (FatherOfFn Aa)
  (GrandfatherFn Aa))`, the denial `(not (equals (FatherOfFn Aa) (GrandfatherFn Aa)))`
  would become `(not (equals (GrandfatherFn Aa) (GrandfatherFn Aa)))`, a denial of
  reflexivity.  Ground congruence reads the same set (`res/equality-mention-heads` is
  this var), and `kb/equality-predicates` mirrors it."
  '#{rewriteOf sameAs equals})

(defn- holds-equality-relation?
  "Does `term` hold an equality relation at any depth?"
  [term]
  (and (sequential? term)
       (or (contains? equality-relations (first term))
           (boolean (some holds-equality-relation? term)))))

(defn- sentence-argument?
  "Is `sentence` a predication whose arguments `normalize-sentence` reduces — a non-empty
  compound that is not itself an equality relation?"
  [sentence]
  (and (sequential? sentence) (seq sentence)
       (not (contains? equality-relations (first sentence)))))

(def ^:private payload-predicates
  "The predicates whose last argument is the expression a reified constant was minted for:
  a rule rewrites terms inside the expression and never the expression itself, so the row
  keeps an application to name."
  '#{natFormula})

(defn- map-argument-terms
  "`sentence` with `f` applied to each argument term `normalize-sentence` reduces.  `f`
  receives the containing application's functor, the term's 1-based position among that
  application's arguments, whether the position is held (`mention-at` names it or a
  containing position is held), and the term.  An argument holding no equality relation
  is one such term; an equality relation is left as written.  Any other compound holding
  one keeps its head.  It takes its arguments the same way with its own functor and child
  positions, so `(not (equals …))` and a rule's `(and (equals …) …)` keep their equality
  literals while every other literal beside them normalizes."
  [f mention-at sentence]
  (letfn [(held-at [parent i inherited]
            (or inherited (boolean (and mention-at (mention-at parent i)))))
          (arg [parent i inherited t]
            (let [held? (held-at parent i inherited)]
              (cond
                (not (holds-equality-relation? t))       (f parent i held? t)
                (contains? equality-relations (first t)) t
                :else                                    (let [tf (first t)]
                                                           (apply list tf
                                                                  (map-indexed
                                                                   (fn [j a]
                                                                     (arg tf (inc j) held? a))
                                                                   (rest t)))))))
          (payload [parent i inherited t]
            (let [held? (held-at parent i inherited)]
              (if (and (sequential? t) (seq t))
                (let [tf (first t)]
                  (apply list tf
                         (map-indexed (fn [j a] (arg tf (inc j) held? a)) (rest t))))
                (f parent i held? t))))]
    (let [sf (first sentence)]
      (if (contains? payload-predicates sf)
        (apply list sf
               (concat (map-indexed (fn [j a] (arg sf (inc j) false a)) (butlast (rest sentence)))
                       [(payload sf (count (rest sentence)) false (last sentence))]))
        (apply list sf (map-indexed (fn [j a] (arg sf (inc j) false a)) (rest sentence)))))))

(defn normalize-sentence
  "Normalize a **sentence** `(pred arg…)`: rewrite each argument as a term, leaving the
  predication's functor and shape untouched.  An equation is about denoting terms, which
  live in argument position; a predication is an assertion, not a term.
  An equality relation's arguments are not rewritten, at the top or nested
  (`equality-relations`).  `mention-at` holds its named positions as written for AC
  reshaping.  A no-op when `rules` is empty and `ac` is nil."
  ([rules sentence] (normalize-sentence rules sentence nil nil))
  ([rules sentence ac] (normalize-sentence rules sentence ac nil))
  ([rules sentence ac mention-at]
   (if (and (or (seq rules) ac) (sentence-argument? sentence))
     (map-argument-terms
      (fn [_parent _i held? term]
        (normalize rules term nil (when-not held? ac) (when-not held? mention-at)))
      mention-at sentence)
     sentence)))

(defn normalize-sentence-with-support
  "`normalize-sentence` with the handles of the actual term-rewrite steps."
  ([rules sentence] (normalize-sentence-with-support rules sentence nil nil))
  ([rules sentence ac] (normalize-sentence-with-support rules sentence ac nil))
  ([rules sentence ac mention-at]
   (let [handles (volatile! #{})
         form (if (and (or (seq rules) ac) (sentence-argument? sentence))
                (map-argument-terms
                 (fn [_parent _i held? term]
                   (let [[value hs] (normalize-with-support rules term
                                                            (when-not held? ac)
                                                            (when-not held? mention-at))]
                     (vswap! handles into hs)
                     value))
                 mention-at sentence)
                sentence)]
     [form @handles])))

;; ---- ground compound equations -------------------------------------------

(defn ground-compound-equation?
  "Is `s` a ground `(equals L R)` or `(sameAs L R)` with a compound side — an equality
  over structural NATs or evaluated function terms, which the rewrite cache handles as a
  ground rule rather than the symbol partition?"
  [s]
  (and (sequential? s)
       (contains? '#{equals sameAs} (first s))
       (= 3 (count s))
       (sx/ground-term? s)
       (or (sequential? (second s)) (sequential? (nth s 2)))))

(defn equation-rule
  "`[lhs rhs]`, the oriented rewrite the equality sentence `s` caches in the rule set, or
  nil for a symbol merge, a tautology and a NAT naming.  A ground compound equality or a
  `(rewriteOf T E)` with `E` a ground application and `T` a symbol among its arguments
  rewrites `E` to `T` (docs/equational.md)."
  [s]
  (cond
    (ground-compound-equation? s)
    (let [[_ a b] s] (when (not= a b) (orient a b)))
    (and (sequential? s) (= 'rewriteOf (first s)) (= 3 (count s)))
    (let [[_ t e] s]
      (when (and (symbol? t) (sequential? e) (seq e) (symbol? (first e)) (sx/ground-term? e)
                 (some #{t} (rest e)))
        [e t]))))

(defn- applies-in-term?
  "Does `rule` rewrite `term` or a subterm of it, with `ac` available except at positions
  `mention-at` holds and inside a quoting functor?"
  [rule term ac mention-at]
  (or (some? (reduct rule term ac))
      (when (and (sequential? term) (seq term))
        (let [f       (first term)
              quoted? (sx/quoting-functor? f)]
          (boolean
           (some (fn [[i a]]
                   (let [held? (or quoted? (and mention-at (mention-at f (inc i))))]
                     (applies-in-term? rule a (when-not held? ac) (when-not held? mention-at))))
                 (map-indexed vector (rest term))))))))

(defn- applies-in-sentence?
  "`applies-in-term?` over the sentence arguments `normalize-sentence` reduces, holding a
  mention position `mention-at` names as written."
  [rule sentence ac mention-at]
  (if-not (sentence-argument? sentence)
    false
    (let [applied? (volatile! false)]
      (map-argument-terms
       (fn [_parent _i held? term]
         (when (and (not @applied?)
                    (applies-in-term? rule term (when-not held? ac) (when-not held? mention-at)))
           (vreset! applied? true))
         term)
       mention-at sentence)
      @applied?)))

(defn rule-applies?
  "Does the oriented rule `{:lhs …}` rewrite some argument subterm of `sentence`?  Asked
  at exactly the positions `normalize` reduces at (outside the `equality-relations`
  arguments), so a rule justifies only the twins it rewrote.  `ac` is the AC operator map
  the match reads; `mention-at` holds its named positions and quoting functors as written,
  as `normalize` does."
  ([rule sentence] (rule-applies? rule sentence nil nil))
  ([rule sentence ac] (rule-applies? rule sentence ac nil))
  ([rule sentence ac mention-at]
   (applies-in-sentence? rule sentence ac mention-at)))
