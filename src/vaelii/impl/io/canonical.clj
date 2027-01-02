;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.io.canonical
  "The canonical byte encoding of EDN values: a deterministic, injective encoding of nil,
  booleans, integers, bignums, doubles, ratios, BigDecimals, strings, keywords, symbols,
  chars, lists and vectors (tagged distinctly), maps and sets.  A map's keys and a set's
  elements are sorted by their own canonical bytes.  Any other value refuses
  `:not-canonicalizable`.  See docs/sync.md, \"The canonical writer\"."
  (:require [vaelii.impl.io.digest :as digest])
  (:import (java.io ByteArrayOutputStream DataOutputStream)
           (java.math BigDecimal BigInteger)
           (java.security MessageDigest)
           (java.util Arrays)))

(def ^:private prefix "sha256:")

(defn- bytes-compare
  [a b]
  (Arrays/compareUnsigned ^bytes a ^bytes b))

(defn- write-len-bytes!
  [^DataOutputStream out ^bytes b]
  (.writeInt out (alength b))
  (.write out b 0 (alength b)))

(defn- write-str!
  [^DataOutputStream out ^String s]
  (write-len-bytes! out (.getBytes s "UTF-8")))

(defn- write-optstr!
  [^DataOutputStream out s]
  (if (nil? s)
    (.writeByte out 0)
    (do (.writeByte out 1) (write-str! out s))))

(defn- write-bigint!
  "Write a `BigInteger` as its length-prefixed minimal two's-complement big-endian bytes
  (`.toByteArray`), the same bignum payload the content-digest encoder writes."
  [^DataOutputStream out ^BigInteger bi]
  (write-len-bytes! out (.toByteArray bi)))

;; `bytes-of` is declared before `encode!` because the map and set branches sort by
;; canonical bytes and recurse through it.
(declare bytes-of)

(defn- encode!
  "Write the canonical bytes of `x` onto `out`: one tag byte then a self-delimiting payload.
  nil 0x00, false 0x01, true 0x02, integer 0x03 (int64 big-endian), bignum 0x04 (length and
  two's-complement bytes), double 0x05 (doubleToLongBits), ratio 0x06 (two bignums).  A
  bigdec 0x07 is a bignum unscaled value and int32 scale; a string 0x08 is length and UTF-8;
  a keyword 0x09 and symbol 0x0A are optional namespace and name.  A vector 0x0B is count
  and elements, a char 0x0C an int32 codepoint, and a non-vector sequence 0x0D count and
  elements.  A map 0x0E is count and key/value pairs sorted by key bytes; a set 0x0F is
  count and elements sorted by their bytes."
  [^DataOutputStream out x]
  (cond
    (nil? x)              (.writeByte out 0x00)
    (instance? Boolean x) (.writeByte out (if x 0x02 0x01))
    (instance? clojure.lang.Ratio x)
    (let [^clojure.lang.Ratio r x]
      (.writeByte out 0x06)
      (write-bigint! out (.numerator r))
      (write-bigint! out (.denominator r)))
    (instance? BigDecimal x)
    (let [^BigDecimal bd x]
      (.writeByte out 0x07)
      (write-bigint! out (.unscaledValue bd))
      (.writeInt out (.scale bd)))
    (float? x)            (do (.writeByte out 0x05)
                              (.writeLong out (Double/doubleToLongBits (double x))))
    (instance? clojure.lang.BigInt x)
    (do (.writeByte out 0x04)
        (write-bigint! out (.toBigInteger ^clojure.lang.BigInt x)))
    (instance? BigInteger x)
    (do (.writeByte out 0x04) (write-bigint! out ^BigInteger x))
    (integer? x)          (do (.writeByte out 0x03) (.writeLong out (long x)))
    (string? x)           (do (.writeByte out 0x08) (write-str! out x))
    (keyword? x)          (do (.writeByte out 0x09)
                              (write-optstr! out (namespace x))
                              (write-str! out (name x)))
    (symbol? x)           (do (.writeByte out 0x0A)
                              (write-optstr! out (namespace x))
                              (write-str! out (name x)))
    (vector? x)           (do (.writeByte out 0x0B)
                              (.writeInt out (count x))
                              (doseq [e x] (encode! out e)))
    (char? x)             (do (.writeByte out 0x0C) (.writeInt out (int ^Character x)))
    (sequential? x)       (do (.writeByte out 0x0D)
                              (.writeInt out (count x))
                              (doseq [e x] (encode! out e)))
    (map? x)              (let [es (sort (fn [a b] (bytes-compare (first a) (first b)))
                                         (map (fn [[k v]] [(bytes-of k) v]) x))]
                            (.writeByte out 0x0E)
                            (.writeInt out (count es))
                            (doseq [[kb v] es]
                              (write-len-bytes! out kb)
                              (encode! out v)))
    (set? x)              (let [bs (sort bytes-compare (map bytes-of x))]
                            (.writeByte out 0x0F)
                            (.writeInt out (count bs))
                            (doseq [b bs] (write-len-bytes! out b)))
    :else (throw (ex-info (str "a " (pr-str (class x)) " has no canonical encoding: the"
                               " writer takes nil, booleans, integers, bignums, doubles,"
                               " ratios, BigDecimals, strings, keywords, symbols, chars,"
                               " sequences, maps and sets")
                          {:type :not-canonicalizable :value x :class (class x)}))))

(defn- bytes-of ^bytes [x]
  (let [bos (ByteArrayOutputStream.)
        out (DataOutputStream. bos)]
    (encode! out x)
    (.flush out)
    (.toByteArray bos)))

(defn canonical-bytes
  "The canonical byte encoding of `x`; throws `:not-canonicalizable` for a value outside
  the encoding."
  ^bytes [x]
  (bytes-of x))

(defn digest
  "The digest of `x`: `\"sha256:\"` plus the lowercase hex SHA-256 of its canonical bytes."
  [x]
  (str prefix (digest/hex (.digest (MessageDigest/getInstance "SHA-256") (canonical-bytes x)))))
