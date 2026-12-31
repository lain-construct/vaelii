;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.time-extents
  "A persistent index of literal times by their bounds: which held times contain a given
  one, and which lie in it, each found without visiting the rest.

  A **literal** time carries its bounds in its own term: a calendar term, a
  `DatetimeRangeFn` range, an `InstantFn` moment, and an `open-functions` application of
  such a moment.  A named interval's bounds are facts, so `bounds` answers nil for it.

  The index is a search tree ordered by start and then end, each node holding the least and
  the greatest end below it.  A containing time starts at or before the given one and ends
  at or after it, so a walk leaves out every branch whose greatest end falls short.  The
  contained times mirror that with the least end.  A node's priority is the hash of its
  bounds, so the tree's shape is a function of what it holds and not of the arrival order."
  (:require [vaelii.impl.datetime :as dt]
            [vaelii.impl.timepoint :as tp]))

(def ^:private unbounded-start [Long/MIN_VALUE 0 0 0 0 0 0 0])
(def ^:private unbounded-end   [Long/MAX_VALUE 0 0 0 0 0 0 0])

(defn- edge
  "The seven-field moment `m` as a bound: `after` is 1 for the end of the moment itself,
  which lies past `m` and before every later moment, and 0 otherwise."
  [m after]
  (conj (vec m) after))

(defn bounds
  "`[frame start end]` of the literal time `t`, or nil when `t` is not one.  `frame` is
  `:local` for a time in no zone and `:utc` for an absolute one, which have no order
  between them.  A bound is comparable with every other of its frame."
  [t]
  (or (when-let [m (dt/instant-fields t)] [:local (edge m 0) (edge m 1)])
      (when-let [[s e] (dt/extent t)] [:local (edge s 0) (edge e 0)])
      (when-let [[s e] (dt/utc-extent t)] [:utc (edge s 0) (edge e 0)])
      (when (and (sequential? t) (= 2 (count t)))
        (when-let [[bounded _] (get tp/open-functions (first t))]
          (when-let [m (dt/instant-fields (second t))]
            (if (= :start bounded)
              [:local (edge m 0) unbounded-end]
              [:local unbounded-start (edge m 0)]))))))

(def ^:dynamic *visits*
  "nil, or a volatile count of the nodes the walks of `containing` and `contained` enter."
  nil)

(defn- at-most? [a b] (<= (compare a b) 0))

(defn- node
  [{:keys [start end] :as n} left right]
  (let [ends (fn [k] (keep k [left right]))]
    (assoc n :left left :right right
           :least    (reduce (fn [a b] (if (at-most? a b) a b)) end (ends :least))
           :greatest (reduce (fn [a b] (if (at-most? a b) b a)) end (ends :greatest)))))

(defn- before? [a b] (neg? (compare [(:start a) (:end a)] [(:start b) (:end b)])))

(defn- above?
  "Does node `a` sit above node `b` in the tree?  Two of one priority tie by bounds."
  [a b]
  (or (nil? b)
      (let [c (compare (:priority a) (:priority b))]
        (or (pos? c) (and (zero? c) (before? a b))))))

(defn- join
  "The tree of `left` and `right`, every bound of `left` before every one of `right`."
  [left right]
  (cond (nil? left)  right
        (nil? right) left
        (above? left right) (node left (:left left) (join (:right left) right))
        :else               (node right (join left (:left right)) (:right right))))

(defn- split
  "`[less more]`: the nodes of tree `t` before node `n` and those after it."
  [t n]
  (cond (nil? t)      [nil nil]
        (before? t n) (let [[l m] (split (:right t) n)] [(node t (:left t) l) m])
        :else         (let [[l m] (split (:left t) n)] [l (node t m (:right t))])))

(defn- alter-at
  "Tree `t` with the members at the bounds of `n` changed by `f`, a node with none left
  taken out."
  [t n f]
  (cond
    (and t (= (:start t) (:start n)) (= (:end t) (:end n)))
    (let [ks (f (:members t))]
      (if (seq ks) (assoc t :members ks) (join (:left t) (:right t))))

    (above? n t)
    (let [ks (f #{})]
      (if (seq ks)
        (let [[l m] (split t n)] (node (assoc n :members ks) l m))
        t))

    (before? n t) (node t (alter-at (:left t) n f) (:right t))
    :else         (node t (:left t) (alter-at (:right t) n f))))

(defn- change [index k t f]
  (if-let [[frame start end] (bounds t)]
    (let [tree (alter-at (get index frame)
                         {:start start :end end :priority (hash [start end])}
                         f)]
      (if tree (assoc index frame tree) (dissoc index frame)))
    index))

(defn add
  "`index` (nil when empty) with `k` held at the literal time `t`; `index` for any other
  time."
  [index k t]
  (change index k t #(conj % k)))

(defn remove-at
  "`index` without `k` at the literal time `t`."
  [index k t]
  (change index k t #(disj % k)))

(defn- walk
  "Every member of tree `t` whose node `hit?` accepts, entering a branch that `enter?`
  accepts, the left one and the right one each only when its test on the parent holds."
  [t enter? left? right? hit?]
  (loop [acc (transient []) todo (list t)]
    (if-let [[n & more] (seq todo)]
      (if (and n (enter? n))
        (do (when *visits* (vswap! *visits* inc))
            (recur (if (hit? n) (reduce conj! acc (:members n)) acc)
                   (cond-> more
                     (right? n) (conj (:right n))
                     (left? n)  (conj (:left n)))))
        (recur acc more))
      (persistent! acc))))

(defn containing
  "The members of `index` whose time contains the literal time `t`, those at the bounds of
  `t` among them; nil when `t` is not literal."
  [index t]
  (when-let [[frame start end] (bounds t)]
    (walk (get index frame)
          #(at-most? end (:greatest %))
          (constantly true)
          #(at-most? (:start %) start)
          #(and (at-most? (:start %) start) (at-most? end (:end %))))))

(defn contained
  "The members of `index` whose time lies in the literal time `t`, those at the bounds of
  `t` among them; nil when `t` is not literal."
  [index t]
  (when-let [[frame start end] (bounds t)]
    (walk (get index frame)
          #(at-most? (:least %) end)
          #(at-most? start (:start %))
          (constantly true)
          #(and (at-most? start (:start %)) (at-most? (:end %) end)))))
