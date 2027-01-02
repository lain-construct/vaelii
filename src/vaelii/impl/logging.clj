;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.logging
  "The log dial: how much the engine's own `trove/log!` calls print, as a value a
  *running* process can change.

  Verbosity is otherwise decided before a process starts, and the process that most
  needs a different setting is the one nobody can restart — a daemon a week into a run,
  on a durable KB that pays `recover` on the way back up.  So the level is an **atom**,
  read per call by the one backend installed here; turning the dial is a `reset!` and
  never a second install, and two dials wrapped around each other is a state this cannot
  reach.

  ## The engine installs nothing unasked

  `vaelii.core/set-log-level` and `VAELII_LOG_LEVEL` install a backend.  Nothing else
  does: opening a KB does not, and neither does loading this namespace with the variable
  unset.  A library that replaces `taoensso.trove/*log-fn*` because it was *loaded*
  takes over the logging of the application that loaded it — a worse failure than a
  quiet engine, since the host loses its own lines and has nothing left to correlate.
  The variable is read at load, which is also the ordering that keeps it true: a host
  installing its own backend does so after requiring the engine, and wins.

  ## A level check, not a backend

  The sink prints one short line per call (`line`) and the ranking below is the whole of
  what this puts in front of it.  The ranking covers Trove's seven levels rather than the five the
  dial takes, so a message at `:fatal` or `:report` sorts above `:error` and prints
  under every setting instead of falling to a rank of zero and being suppressed by all
  of them."
  (:require [clojure.string :as str]
            [taoensso.trove :as trove]
            [vaelii.impl.config :as config])
  (:import [java.time LocalTime]
           [java.time.format DateTimeFormatter]))

(def levels
  "Trove's levels, ranked.  A level this map does not name — nil, or a typo in a `log!`
  — sorts at the bottom with `:trace` and therefore *prints*: a message the dial cannot
  rank is one the operator should see, not one it silently drops."
  {:trace 0 :debug 1 :info 2 :warn 3 :error 4 :fatal 5 :report 6})

(def dial-levels
  "What the dial takes, quietest first.  Five of Trove's seven: `:fatal` and `:report`
  rank above everything the engine emits, so setting the floor there is asking for
  silence with extra steps, and the two are honoured as *message* levels either way."
  [:error :warn :info :debug :trace])

(def ^:private settable (set dial-levels))

;; The level, or nil for *the engine has installed nothing* — which is not the same as
;; `:info`, and the difference is what `current-level` reports.  A `defonce` because the
;; dial is turned from outside this namespace — an operator's `set-log-level`, the
;; `:injections` that quiet the suite — and a reload of *this* file (a REPL reload,
;; cloverage re-evaluating it form by form to instrument it) must not silently undo that
;; and hand the process back a level nobody chose.
(defonce ^:private dial (atom nil))

(defn current-level
  "The level the dial holds, or nil when the engine has installed no backend.  Nil says
  the level is whatever `taoensso.trove/*log-fn*` already was — Trove's own console
  backend at `:info`, unless the host application installed one of its own."
  []
  @dial)

(defn enabled?
  "Is a message at `level` at or above the dial?  The level check, read per call, so the
  dial is one `reset!` rather than a reinstalled backend per change.

  With the dial unset every level is enabled, which is a reading the installed backend
  never sees: nothing is installed until the dial holds a level."
  [level]
  (>= (long (get levels level 0)) (long (get levels @dial 0))))

(def ^:private clock
  "The `HH:mm:ss` local time a console line opens with."
  (DateTimeFormatter/ofPattern "HH:mm:ss"))

(defn- short-ns
  "`ns` without its `vaelii.impl.`, `vaelii.host.` or `vaelii.` prefix."
  [ns]
  (str/replace (str ns) #"^vaelii\.(?:impl\.|host\.)?" ""))

(defn- line
  "The console text of one log call, without its newline.  An `:info` line is the local
  time and the message.  A louder line adds its level and short namespace; a
  `:debug` or `:trace` line adds those and then the id and the `:data` map.  An error
  follows on a line of its own."
  [ns level id {:keys [msg data error]}]
  (let [debug? (< (long (get levels level 0)) (long (levels :info)))]
    (str (.format ^DateTimeFormatter clock (LocalTime/now))
         (when-not (= :info level)
           (str " " (str/upper-case (name level)) " " (short-ns ns) ":"))
         (when msg (str " " msg))
         (when (or debug? (nil? msg))
           (str (when id
                  (str " " (if (and (keyword? id) (= (namespace id) (str ns)))
                             (str "::" (name id))
                             id)))
                (when (seq data) (str " " (pr-str data)))))
         (when error (str "\n  " error)))))

(defn- sink
  "The console backend: `line` to `*out*`, written whole so a line from another thread
  cannot land inside it."
  [ns _coords level id payload]
  (let [s (str (line ns level id (force payload)) "\n")]
    (print s)
    (flush)))

(def ^:private log-fn
  "The one value this namespace ever installs into `*log-fn*`: the level check, then the
  console backend.  One value, installed idempotently, so turning the dial twice leaves
  one backend rather than two."
  (delay (fn vaelii-log-fn [ns coords level id payload]
           (when (enabled? level) (sink ns coords level id payload)))))

(defn installed?
  "Is `f` the backend `set-level` installs?"
  [f]
  (identical? f @log-fn))

(defn drops?
  "Does `taoensso.trove/*log-fn*` drop every message at `level`?  True when it is nil, or
  when it is the backend `set-level` installs and the dial stands above `level`.  A
  backend this namespace did not install is taken as keeping every level."
  [level]
  (let [f trove/*log-fn*]
    (or (nil? f) (and (installed? f) (not (enabled? level))))))

(defn set-level
  "Set the dial to `level` and install the console backend at the root of
  `taoensso.trove/*log-fn*`, returning the level.  `vaelii.core/set-log-level` is the
  public spelling.

  A level outside `dial-levels` is **refused by name** (`:type :unknown-option`) rather
  than defaulted: a dial that reads `:verbose` as `:info` is one an operator turns and
  believes, and the failure mode worth refusing is the one that leaves a process
  silent."
  [level]
  (when-not (settable level)
    (throw (ex-info (str "no such log level: " (pr-str level) " — want one of "
                         (str/join ", " (map pr-str dial-levels)))
                    {:type :unknown-option :mismatch :bad-value :level level :known dial-levels})))
  (reset! dial level)
  (alter-var-root #'trove/*log-fn* (constantly @log-fn))
  level)

;; The environment's one call, made at load rather than at `open-kb`: a level named in
;; the environment is the operator's explicit install, and opening a KB is not.  Unset,
;; this is the whole of what loading the engine does to `*log-fn*` — nothing.
(when-let [level (config/log-level)]
  (set-level level))
