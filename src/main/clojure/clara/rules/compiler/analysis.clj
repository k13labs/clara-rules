(ns clara.rules.compiler.analysis
  "Clause-aware DNF conversion, variable-scope analysis, topological sorting, and path-dependent
  binding validation for production LHS conditions.

  This namespace is for internal use and may change without notice."
  (:require [clara.rules.schema :as schema]
            [schema.core :as s]))

;;; ---------------------------------------------------------------------------
;;; Data contracts
;;; ---------------------------------------------------------------------------

(def ^:private OriginPath
  "Vector of 0-based child indices locating a condition in a written `:lhs` (skipping leading
  boolean operator keywords)."
  [s/Int])

#_{:clj-kondo/ignore [:unused-private-var]}
(def ^:private ErrorReason
  (s/enum :empty-boolean-condition
          :illegal-negation
          :illegal-exists
          :unknown-condition-type
          :malformed-variable-binding
          :self-fact-binding
          :self-result-binding
          :exists-fact-binding
          :unbound-variable
          :wait-cycle
          :path-dependent-variable
          :path-dependent-accumulator
          :nested-complex-negation))

(def ^:private ConditionConstraintAnalysis
  {:bound-variables #{s/Symbol}
   :unbound-variables #{s/Symbol}
   :alpha-constraints [schema/SExpr]
   :join-filter-constraints [schema/SExpr]
   :alpha-variable-keys #{s/Keyword}
   :join-filter-variable-keys #{s/Keyword}})

(def ^:private LeafKind
  (s/enum :fact :test :accumulator :exists :fact-negation :test-negation :complex-negation))

(def ^:private TaggedCondition
  {:condition schema/Condition
   :origin-path OriginPath})

(declare AnalyzedUnit)

(def ^:private AnalyzedLeaf
  {:leaf-kind LeafKind
   :condition schema/Condition
   (s/optional-key :origin-path) (s/maybe OriginPath)
   :bound #{s/Symbol}
   :unbound #{s/Symbol}
   :negation-locals #{s/Symbol}
   :is-accumulator s/Bool
   (s/optional-key :constraint-analysis) ConditionConstraintAnalysis
   (s/optional-key :inner-units) [(s/recursive #'AnalyzedUnit)]
   (s/optional-key :ancestor-bindings-at-leaf) #{s/Keyword}})

(def ^:private AnalyzedClause
  {:leaves [AnalyzedLeaf]
   :bound #{s/Symbol}
   :unbound #{s/Symbol}
   :negation-locals #{s/Symbol}
   :is-accumulator s/Bool})

(def ^:private AnalyzedUnit
  {:condition schema/Condition
   (s/optional-key :origin-path) (s/maybe OriginPath)
   (s/optional-key :origin-index) s/Int
   :clauses [AnalyzedClause]
   :bound #{s/Symbol}
   :unbound #{s/Symbol}
   :partial-bound #{s/Symbol}
   :negation-locals #{s/Symbol}
   :is-accumulator s/Bool
   (s/optional-key :ancestor-bindings-before) #{s/Keyword}
   (s/optional-key :ancestor-bindings-after) #{s/Keyword}
   (s/optional-key :rhs-bindings-after) #{s/Keyword}})

(def ^:private AnalyzeLhsOpts
  {(s/optional-key :seed-bindings) #{s/Keyword}
   (s/optional-key :allow-nested-complex-negations?) s/Bool})

(def ^:private AnalyzedLhs
  {:units [AnalyzedUnit]
   :ancestor-bindings #{s/Keyword}
   :rhs-bindings #{s/Keyword}})

;;; ---------------------------------------------------------------------------
;;; Stub helpers (to be replaced with real implementation)
;;; ---------------------------------------------------------------------------

(defn- throw-not-implemented!
  [fn-sym args-map]
  (throw (ex-info (format "%s is not yet implemented." fn-sym)
                  (assoc args-map
                         :reason :not-implemented
                         :fn fn-sym))))

;;; ---------------------------------------------------------------------------
;;; Private pipeline stages
;;; ---------------------------------------------------------------------------

#_{:clj-kondo/ignore [:unused-private-var]}
(s/defn ^:private complex-negation? :- s/Bool
  "Returns true when `condition` is a `[:not child]` whose child is not a plain `:fact` or `:test`
  leaf."
  [condition :- schema/Condition]
  (throw-not-implemented! `complex-negation? {:condition condition}))

#_{:clj-kondo/ignore [:unused-private-var]}
(s/defn ^:private flatten-top-level-and :- [TaggedCondition]
  "Recursively flattens top-level `:and` conditions into origin-tagged units."
  [lhs :- [schema/Condition]]
  (throw-not-implemented! `flatten-top-level-and {:lhs lhs}))

#_{:clj-kondo/ignore [:unused-private-var]}
(s/defn ^:private ->dnf-clauses :- [[schema/Condition]]
  "Converts `condition` to order-preserving DNF clauses, keeping complex negations opaque."
  [condition :- schema/Condition]
  (throw-not-implemented! `->dnf-clauses {:condition condition}))

#_{:clj-kondo/ignore [:unused-private-var]}
(s/defn ^:private ->dnf-clauses-with-origins :- [[TaggedCondition]]
  "Converts `condition` to order-preserving DNF clauses with `:origin-path` rooted at
  `origin-path`."
  [condition :- schema/Condition
   origin-path :- OriginPath]
  (throw-not-implemented! `->dnf-clauses-with-origins {:condition condition
                                                       :origin-path origin-path}))

#_{:clj-kondo/ignore [:unused-private-var]}
(s/defn ^:private analyze-leaf :- AnalyzedLeaf
  "Classifies a single leaf condition and validates leaf-level binding rules."
  ([leaf :- schema/Condition]
   (analyze-leaf leaf nil))
  ([leaf :- schema/Condition
    origin-path :- (s/maybe OriginPath)]
   (throw-not-implemented! `analyze-leaf {:leaf leaf
                                          :origin-path origin-path})))

#_{:clj-kondo/ignore [:unused-private-var]}
(s/defn ^:private analyze-condition :- AnalyzedUnit
  "Analyzes a unit condition into clause-aware binding and wait summaries."
  ([condition :- schema/Condition]
   (analyze-condition condition nil))
  ([condition :- schema/Condition
    origin-path :- (s/maybe OriginPath)]
   (throw-not-implemented! `analyze-condition {:condition condition
                                               :origin-path origin-path})))

#_{:clj-kondo/ignore [:unused-private-var]}
(s/defn ^:private sort-conditions :- [s/Any]
  "Topologically sorts analyzed items from `seed-bindings`, deferring accumulators and enforcing
  wait rules."
  ([items :- [s/Any]]
   (sort-conditions #{} items {}))
  ([seed-bindings :- #{s/Symbol}
    items :- [s/Any]]
   (sort-conditions seed-bindings items {}))
  ([seed-bindings :- #{s/Symbol}
    items :- [s/Any]
    opts :- {s/Keyword s/Any}]
   (throw-not-implemented! `sort-conditions {:seed-bindings seed-bindings
                                             :items items
                                             :opts opts})))

;;; ---------------------------------------------------------------------------
;;; Internal compiler entry point
;;; ---------------------------------------------------------------------------

(s/defn ^:internal analyze-lhs :- AnalyzedLhs
  "Analyzes `production` into sorted units, sorted clauses, ancestor/RHS binding sets, and
  recursive complex-negation sub-plans. Throws `ex-info` with `:reason` matching `ErrorReason` on
  invalid LHS conditions."
  ([production :- schema/Production]
   (analyze-lhs production {}))
  ([production :- schema/Production
    opts :- AnalyzeLhsOpts]
   (throw-not-implemented! `analyze-lhs {:production production
                                         :opts opts})))
