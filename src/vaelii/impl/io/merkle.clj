;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.io.merkle
  "The binary SHA-256 Merkle tree over ordered digest strings.  A leaf node is
  SHA-256(0x00 || UTF-8(digest)).  An internal node is SHA-256(0x01 || left || right)
  over its two 32-byte children.  An odd node at any level is carried up unchanged,
  pairing left to right: the tree splits at the largest power of two below the count, as
  RFC 6962 does.  The empty input root is SHA-256 of no bytes.  A root is `\"sha256:\"`
  plus the lowercase hex of the top node.  The same tree hashes ordered chunk digests.
  See docs/sync.md."
  (:require [vaelii.impl.io.digest :as digest])
  (:import (java.security MessageDigest)
           (java.util Arrays)))

(def ^:private prefix "sha256:")

(def empty-root
  "The root of an empty tree: `\"sha256:\"` plus the hex of SHA-256 of no bytes."
  (str prefix (digest/hex (.digest (MessageDigest/getInstance "SHA-256")))))

(defn- pair-at!
  "Hash the two adjacent nodes at positions `2i` and `2i+1` of `buf` into position `i`."
  [^MessageDigest md ^bytes buf ^long i]
  (let [src (int (* 64 i))
        dst (int (* 32 i))]
    (.reset md)
    (.update md (byte 1))
    (.update md buf src 32)
    (.update md buf (+ src 32) 32)
    (.digest md buf dst 32)))

(defn- collapse!
  "Reduce the `n` adjacent 32-byte nodes in `buf` to one 32-byte node, in place, and
  answer a copy of that node.  An odd last node moves up to the next level unchanged."
  ^bytes [^bytes buf ^long n]
  (let [md (MessageDigest/getInstance "SHA-256")]
    (loop [n n]
      (if (= 1 n)
        (Arrays/copyOf buf 32)
        (let [pairs (quot n 2)]
          (dotimes [i pairs]
            (pair-at! md buf i))
          (when (odd? n)
            (System/arraycopy buf (* 32 (dec n)) buf (* 32 pairs) 32))
          (recur (if (odd? n) (inc pairs) pairs)))))))

(defn- grow-buffer
  "`buf`, grown to hold at least `need` bytes when it is smaller."
  ^bytes [^bytes buf ^long need]
  (if (>= (alength buf) need)
    buf
    (let [cap (loop [c (long (max 1024 (alength buf)))]
                (if (>= c need) c (recur (* 2 c))))]
      (Arrays/copyOf buf (int cap)))))

(defn root
  "The Merkle root of the ordered digest strings `digests`, as `\"sha256:\"` plus 64
  lowercase hex characters: the leaf and node scheme of this namespace, with the top node
  over the ordered leaves and `empty-root` for none.  `digests` may be any sequential, and
  this hashes its leaves in one pass without holding the strings in a vector."
  [digests]
  (let [md (MessageDigest/getInstance "SHA-256")]
    (loop [ds  (seq digests)
           buf (byte-array 0)
           n   0]
      (if-let [s (first ds)]
        (let [buf (grow-buffer buf (* 32 (inc n)))
              off (* 32 n)
              ^bytes b (.getBytes ^String s "UTF-8")]
          (.reset md)
          (.update md (byte 0))
          (.update md b)
          (.digest md buf (int off) 32)
          (recur (next ds) buf (inc n)))
        (if (zero? n)
          empty-root
          (str prefix (digest/hex (collapse! buf n))))))))
