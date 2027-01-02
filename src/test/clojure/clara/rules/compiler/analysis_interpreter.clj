(ns clara.rules.compiler.analysis-interpreter
  "Basic relational token interpreter and independent conjunctive-path reference evaluator for
  verifying `clara.rules.compiler.analysis`.

  Reuses the production single-condition constraint helpers from `clara.rules.compiler` and
  `clara.rules.compiler.expr` while keeping disjunction expansion and single-path sorting
  independent of `clara.rules.compiler.analysis`."
  (:require [clara.rules :as r]
            [clara.rules.accumulators :as acc]
            [clara.rules.compiler :as com]
            [clara.rules.compiler.expr :as expr]
            [clara.rules.schema :as schema]
            [clojure.set :as set]))

(def ^:private classify-variables "Exposed for testing." #'com/classify-variables)
(def ^:private non-equality-unifications "Exposed for testing." #'com/non-equality-unifications)
(def ^:private collect-variables "Exposed for testing." #'expr/collect-variables)
(def ^:private classify-constraint "Exposed for testing." #'expr/classify-constraint)

;;; ---------------------------------------------------------------------------
;;; Micro-domain expression evaluation (closed grammar, no eval)
;;; ---------------------------------------------------------------------------

(defn- keyword->symbol
  [k]
  (some-> k name symbol))

(defn- lookup-variable
  [env variable-symbol]
  (let [variable-key (keyword variable-symbol)
        [_ v :as entry] (find env variable-key)]
    (when-not (some? entry)
      (throw (ex-info (format "Unbound variable %s read during interpretation." variable-key)
                      {:type ::unbound-read
                       :variable variable-key
                       :env env})))
    v))

(def micro-domain-fact-fields
  "Hardcoded destructured field symbols supported by the test micro-domain. Test fact maps have the
  fixed shape `{:type t :f1 v1 :f2 v2}` and every fact condition carries `:args '[{:keys [f1 f2]}]`,
  so resolving `f1` and `f2` directly against the matched fact matches `r/mk-session` without
  needing general destructuring or `eval`."
  #{'f1 'f2})

(def micro-domain-fact-destructuring-args
  "Default `:args` destructuring vector for micro-domain fact conditions, derived from
  `micro-domain-fact-fields`."
  [{:keys (vec (sort micro-domain-fact-fields))}])

(defn ->fact-condition
  "Builds a micro-domain fact condition using `micro-domain-fact-destructuring-args`."
  ([fact-type constraints]
   (->fact-condition fact-type constraints nil))
  ([fact-type constraints fact-binding]
   (cond-> {:type fact-type
            :args micro-domain-fact-destructuring-args
            :constraints (vec constraints)}
     fact-binding (assoc :fact-binding fact-binding))))

(defn ->test-condition
  "Builds a micro-domain `:test` condition."
  [constraints]
  {:constraints (vec constraints)})

(defn ->count-accumulator
  "Builds a micro-domain `acc/count` accumulator condition over `from-condition`."
  ([from-condition]
   (->count-accumulator from-condition nil))
  ([from-condition result-binding]
   (cond-> {:accumulator `(acc/count)
            :from from-condition}
     result-binding (assoc :result-binding result-binding))))

(defn ->max-accumulator
  "Builds a micro-domain `acc/max` condition over `:f1`, guarded with `(number? f1)` so nil `:f1`
  values do not throw NPE while preserving nil-initial-value semantics."
  ([from-condition]
   (->max-accumulator from-condition nil))
  ([from-condition result-binding]
   (let [guarded-from (update from-condition
                              :constraints
                              (fn [constraints] (into ['(number? f1)] constraints)))]
     (cond-> {:accumulator `(acc/max :f1)
              :from guarded-from}
       result-binding (assoc :result-binding result-binding)))))

(defn- evaluate-constraint-arg
  "Evaluates one operand inside a micro-domain constraint against `fact` and binding map `env`.
  Supports `'this`, the hardcoded micro-domain field symbols in `micro-domain-fact-fields`,
  `?`-prefixed variables in `env`, keyword-lookup forms like `(:f1 ?fact)`, and literal constants."
  [fact env form]
  (cond
    (= 'this form) fact
    (contains? micro-domain-fact-fields form) (get fact (keyword form))
    (expr/is-variable? form) (lookup-variable env form)
    (and (seq? form) (= 2 (count form)) (keyword? (first form)))
    (let [[lookup-key target-form] form
          target (evaluate-constraint-arg fact env target-form)]
      (get target lookup-key))
    :else form))

(defn- evaluate-predicate
  [fact env constraint]
  (let [[op a b] constraint]
    (case op
      =       (= (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      not=    (not= (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      <       (< (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      >       (> (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      <=      (<= (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      >=      (>= (evaluate-constraint-arg fact env a) (evaluate-constraint-arg fact env b))
      nil?    (nil? (evaluate-constraint-arg fact env a))
      some?   (some? (evaluate-constraint-arg fact env a))
      number? (number? (evaluate-constraint-arg fact env a))
      and     (every? #(evaluate-predicate fact env %) (rest constraint))
      or      (boolean (some #(evaluate-predicate fact env %) (rest constraint)))
      not     (not (evaluate-predicate fact env a))
      (throw (ex-info (format "Unsupported micro-domain operator: %s" op)
                      {:type ::unsupported-op
                       :op op
                       :constraint constraint})))))

(defn- collect-variable-symbols
  [form]
  (collect-variables identity form))

(defn- extract-alpha-binding-keys
  "Returns the keyword bindings produced by a fact condition's alpha node."
  [{:keys [constraints fact-binding]}]
  (let [[bound _] (classify-variables constraints)]
    (cond-> (into #{} (map keyword) bound)
      fact-binding (conj fact-binding))))

(defn- partition-fact-constraints
  "Partitions `constraints` into `:alpha-constraints` and `:join-filter-constraints` using
  `com/non-equality-unifications`."
  [constraints]
  (let [join-filter-set (non-equality-unifications constraints)]
    {:alpha-constraints (into [] (remove join-filter-set) constraints)
     :join-filter-constraints (filterv join-filter-set constraints)}))

(defn- evaluate-alpha-constraint
  [fact bindings constraint]
  (let [bound-symbols (into #{} (map keyword->symbol) (keys bindings))
        {:keys [kind variables value-forms]} (classify-constraint constraint bound-symbols)]
    (case kind
      :empty
      bindings

      :unification
      (let [[first-value & rest-values]
            (mapv #(evaluate-constraint-arg fact bindings %) value-forms)]
        (when (every? #(= first-value %) rest-values)
          (reduce (fn [acc-bindings variable]
                    (assoc acc-bindings (keyword variable) first-value))
                  bindings
                  variables)))

      :check
      (when (evaluate-predicate fact bindings constraint)
        bindings))))

(defn- match-alpha-facts
  "Matches facts of `(:type condition)` in `facts`, returning `[fact element-bindings]` pairs."
  [{:keys [type fact-binding]} alpha-constraints facts]
  (let [initial-bindings (fn [fact]
                           (if fact-binding
                             {fact-binding fact}
                             {}))]
    (into []
          (keep (fn [fact]
                  (when (= type (:type fact))
                    (when-let [bindings (reduce (fn [acc-bindings constraint]
                                                  (if-let [next-bindings (evaluate-alpha-constraint
                                                                          fact
                                                                          acc-bindings
                                                                          constraint)]
                                                    next-bindings
                                                    (reduced nil)))
                                                (initial-bindings fact)
                                                alpha-constraints)]
                      [fact bindings]))))
          facts)))

(defn- join-filter-matches?
  [{:keys [fact token element-bindings join-filter-constraints]}]
  (if (empty? join-filter-constraints)
    true
    (let [env (merge token element-bindings)]
      (every? #(evaluate-predicate fact env %) join-filter-constraints))))

(defn- classify-leaf-kind
  [condition]
  (let [condition-type (schema/condition-type condition)]
    (case condition-type
      (:fact :accumulator :test :exists) condition-type
      :not (case (schema/condition-type (second condition))
             :fact :fact-negation
             :test :test-negation
             :complex-negation)
      (throw (ex-info (format "Unexpected leaf condition: %s" (pr-str condition))
                      {:type ::unexpected-leaf
                       :condition condition})))))

(defn- assert-ancestor-bindings!
  [tokens ancestor-bindings leaf]
  (doseq [token tokens]
    (when-not (every? #(contains? token %) ancestor-bindings)
      (throw (ex-info "Token missing expected ancestor-bindings key."
                      {:type ::missing-ancestor-binding
                       :expected ancestor-bindings
                       :token token
                       :leaf leaf})))))

;;; ---------------------------------------------------------------------------
;;; Core relational token evaluator
;;; ---------------------------------------------------------------------------

(defn- evaluate-fact-leaf
  [{:keys [condition tokens ancestor-bindings facts]}]
  (let [{:keys [alpha-constraints join-filter-constraints]}
        (partition-fact-constraints (:constraints condition))
        matched-elements (match-alpha-facts condition alpha-constraints facts)
        element-keys (extract-alpha-binding-keys condition)
        join-keys (set/intersection element-keys ancestor-bindings)
        elements-by-join-key (group-by #(select-keys (second %) join-keys) matched-elements)]
    [(into []
           (for [token tokens
                 [fact element-bindings] (get elements-by-join-key (select-keys token join-keys))
                 :when (join-filter-matches? {:fact fact
                                              :token token
                                              :element-bindings element-bindings
                                              :join-filter-constraints join-filter-constraints})]
             (merge token element-bindings)))
     (set/union ancestor-bindings element-keys)]))

(defn- evaluate-fact-negation-leaf
  [{:keys [condition tokens ancestor-bindings facts]}]
  (let [{:keys [alpha-constraints join-filter-constraints]}
        (partition-fact-constraints (:constraints condition))
        matched-elements (match-alpha-facts condition alpha-constraints facts)
        element-keys (extract-alpha-binding-keys condition)
        join-keys (set/intersection element-keys ancestor-bindings)
        elements-by-join-key (group-by #(select-keys (second %) join-keys) matched-elements)]
    [(filterv (fn [token]
                (not-any? (fn [[fact element-bindings]]
                            (join-filter-matches?
                             {:fact fact
                              :token token
                              :element-bindings element-bindings
                              :join-filter-constraints join-filter-constraints}))
                          (get elements-by-join-key (select-keys token join-keys))))
              tokens)
     ancestor-bindings]))

(defn- reduce-accumulator-group
  [exists? accumulator-form facts]
  (cond
    exists?
    true

    (= accumulator-form `(acc/count))
    (count facts)

    (= accumulator-form `(acc/max :f1))
    (let [values (keep :f1 facts)]
      (when (seq values)
        (apply max values)))

    :else
    (throw (ex-info (format "Unsupported micro-domain accumulator: %s"
                            (pr-str accumulator-form))
                    {:type ::unsupported-accumulator
                     :accumulator accumulator-form}))))

(defn- emit-accumulator-token
  [{:keys [token group-bindings result-binding-key result-value]}]
  (let [merged (merge token group-bindings)]
    (cond
      (nil? result-binding-key) [merged]
      (contains? merged result-binding-key)
      (when (= (get merged result-binding-key) result-value)
        [merged])
      :else [(assoc merged result-binding-key result-value)])))

(defn- evaluate-accumulator-or-exists-leaf
  [{:keys [leaf-kind condition tokens ancestor-bindings facts]}]
  (let [exists? (= :exists leaf-kind)
        from-condition (if exists? (second condition) (:from condition))
        accumulator-form (when-not exists? (:accumulator condition))
        result-binding-key (when-not exists? (:result-binding condition))
        initial-value (when (= accumulator-form `(acc/count)) 0)
        {:keys [alpha-constraints join-filter-constraints]}
        (partition-fact-constraints (:constraints from-condition))
        matched-elements (match-alpha-facts from-condition alpha-constraints facts)
        from-keys (extract-alpha-binding-keys from-condition)
        join-keys (set/intersection from-keys ancestor-bindings)
        group-keys (set/difference from-keys ancestor-bindings)
        elements-by-join-key (group-by #(select-keys (second %) join-keys) matched-elements)]
    [(into []
           (for [token tokens
                 :let [matching (filter (fn [[fact element-bindings]]
                                          (join-filter-matches?
                                           {:fact fact
                                            :token token
                                            :element-bindings element-bindings
                                            :join-filter-constraints join-filter-constraints}))
                                        (get elements-by-join-key (select-keys token join-keys)))]
                 output-token (if (seq matching)
                                (for [[group-bindings group-elements]
                                      (group-by #(select-keys (second %) group-keys) matching)
                                      :let [reduced-value (reduce-accumulator-group
                                                           exists?
                                                           accumulator-form
                                                           (map first group-elements))]
                                      :when (some? reduced-value)
                                      emitted (emit-accumulator-token
                                               {:token token
                                                :group-bindings group-bindings
                                                :result-binding-key result-binding-key
                                                :result-value reduced-value})]
                                  emitted)
                                (when (and (some? initial-value) (empty? group-keys))
                                  (emit-accumulator-token
                                   {:token token
                                    :group-bindings {}
                                    :result-binding-key result-binding-key
                                    :result-value initial-value})))]
             output-token))
     (cond-> (set/union ancestor-bindings from-keys)
       result-binding-key (conj result-binding-key))]))

(defn- evaluate-leaf
  [{:keys [leaf tokens ancestor-bindings facts evaluate-complex-negation-fn]}]
  (assert-ancestor-bindings! tokens ancestor-bindings leaf)
  (let [analyzed? (and (map? leaf) (contains? leaf :leaf-kind))
        raw-condition (if analyzed? (:condition leaf) leaf)
        leaf-kind (if analyzed? (:leaf-kind leaf) (classify-leaf-kind raw-condition))]
    (case leaf-kind
      :test
      [(filterv (fn [token]
                  (every? #(evaluate-predicate nil token %) (:constraints raw-condition)))
                tokens)
       ancestor-bindings]

      :test-negation
      [(filterv (fn [token]
                  (not (every? #(evaluate-predicate nil token %)
                               (:constraints (second raw-condition)))))
                tokens)
       ancestor-bindings]

      :fact
      (evaluate-fact-leaf {:condition raw-condition
                           :tokens tokens
                           :ancestor-bindings ancestor-bindings
                           :facts facts})

      :fact-negation
      (evaluate-fact-negation-leaf {:condition (second raw-condition)
                                    :tokens tokens
                                    :ancestor-bindings ancestor-bindings
                                    :facts facts})

      (:accumulator :exists)
      (evaluate-accumulator-or-exists-leaf {:leaf-kind leaf-kind
                                            :condition raw-condition
                                            :tokens tokens
                                            :ancestor-bindings ancestor-bindings
                                            :facts facts})

      :complex-negation
      [(filterv (fn [token]
                  (empty? (evaluate-complex-negation-fn {:leaf leaf
                                                         :token token
                                                         :ancestor-bindings ancestor-bindings
                                                         :facts facts})))
                tokens)
       ancestor-bindings])))

;;; ---------------------------------------------------------------------------
;;; Analyzed-plan interpreter (consumes `clara.rules.compiler.analysis/analyze-lhs`)
;;; ---------------------------------------------------------------------------

(declare evaluate-analyzed-units)

(defn- evaluate-analyzed-clause
  [{:keys [leaves tokens ancestor-bindings facts]}]
  (reduce (fn [[current-tokens current-bindings] leaf]
            (evaluate-leaf
             {:leaf leaf
              :tokens current-tokens
              :ancestor-bindings current-bindings
              :facts facts
              :evaluate-complex-negation-fn
              (fn [{:keys [leaf token ancestor-bindings facts]}]
                (when-not (contains? leaf :inner-units)
                  (throw (ex-info "Analyzed :complex-negation leaf missing :inner-units."
                                  {:type ::missing-inner-units
                                   :leaf leaf})))
                (first (evaluate-analyzed-units {:units (:inner-units leaf)
                                                 :tokens [token]
                                                 :ancestor-bindings ancestor-bindings
                                                 :facts facts})))}))
          [tokens ancestor-bindings]
          leaves))

(defn- assert-expected-bindings!
  [{:keys [label expected actual unit]}]
  (when (and (some? expected) (not= expected actual))
    (throw (ex-info (format "%s disagrees with interpreter." label)
                    {:type ::ancestor-bindings-mismatch
                     :expected expected
                     :actual actual
                     :unit unit}))))

(defn- evaluate-analyzed-units
  [{:keys [units tokens ancestor-bindings facts]}]
  (reduce (fn [[current-tokens current-bindings] unit]
            (assert-expected-bindings! {:label "Unit :ancestor-bindings-before"
                                        :expected (:ancestor-bindings-before unit)
                                        :actual current-bindings
                                        :unit unit})
            (let [clauses (:clauses unit)
                  clause-results (mapv (fn [clause]
                                         (let [leaves (if (map? clause) (:leaves clause) clause)]
                                           (evaluate-analyzed-clause
                                            {:leaves leaves
                                             :tokens current-tokens
                                             :ancestor-bindings current-bindings
                                             :facts facts})))
                                       clauses)
                  out-tokens (into [] (mapcat first) clause-results)
                  out-bindings (->> clause-results
                                    (map second)
                                    (apply set/intersection))]
              (assert-expected-bindings! {:label "Unit :ancestor-bindings-after"
                                          :expected (:ancestor-bindings-after unit)
                                          :actual out-bindings
                                          :unit unit})
              [out-tokens out-bindings]))
          [tokens ancestor-bindings]
          units))

(defn interpret-analyzed-lhs
  "Interprets an analyzed LHS plan from `clara.rules.compiler.analysis/analyze-lhs` over `facts`."
  [{:keys [units ancestor-bindings]} facts]
  (let [[out-tokens out-bindings] (evaluate-analyzed-units {:units units
                                                            :tokens [{}]
                                                            :ancestor-bindings #{}
                                                            :facts facts})]
    (assert-expected-bindings! {:label "Top-level :ancestor-bindings"
                                :expected ancestor-bindings
                                :actual out-bindings})
    {:tokens out-tokens
     :ancestor-bindings out-bindings}))

;;; ---------------------------------------------------------------------------
;;; Independent expanded-path reference evaluator
;;; ---------------------------------------------------------------------------

(defn expand-condition-paths
  "Expands a condition into flat conjunctive leaf vectors by Cartesian product for `:and` and
  concatenation for `:or`, keeping complex negations opaque."
  [condition]
  (case (schema/condition-type condition)
    :and
    (let [children (rest condition)]
      (when (empty? children)
        (throw (ex-info "Empty :and condition."
                        {:type ::invalid-condition
                         :condition condition})))
      (reduce (fn [acc child]
                (let [child-paths (expand-condition-paths child)]
                  (->> (for [left acc
                             right child-paths]
                         (into left right))
                       vec)))
              [[]]
              children))

    :or
    (let [children (rest condition)]
      (when (empty? children)
        (throw (ex-info "Empty :or condition."
                        {:type ::invalid-condition
                         :condition condition})))
      (into [] (mapcat expand-condition-paths) children))

    [[condition]]))

(defn expand-lhs-paths
  "Expands an LHS vector into all flat conjunctive sub-rule paths."
  [lhs]
  (if (empty? lhs)
    [[]]
    (expand-condition-paths (into [:and] lhs))))

(declare summarize-conjunctive-leaf)

(defn- summarize-conjunctive-path
  [path]
  (let [leaves (mapv summarize-conjunctive-leaf path)
        path-bound (into #{} (mapcat :bound) leaves)
        path-unbound (-> #{}
                         (into (mapcat :unbound) leaves)
                         (set/difference path-bound))
        path-negation-locals (-> #{}
                                 (into (mapcat :negation-locals) leaves)
                                 (set/difference path-bound))]
    {:bound path-bound
     :unbound path-unbound
     :negation-locals path-negation-locals}))

(defn- summarize-complex-negation-paths
  "Summarizes `:unbound` and `:negation-locals` for `[:not inner-condition]`.

  `:negation-locals` are variables bound in equality positions inside a negation: they are never
  exported outside the negation and are valid without an outer binder, but if any enclosing
  positive condition binds the same variable, the negation must wait for it so the variable joins
  instead of acting as an existential local.

  Expands `inner-condition` into flat conjunctive paths (keeping nested complex negations opaque)
  and summarizes each leaf via mutual recursion with `summarize-conjunctive-leaf`, so nested
  complex negations propagate their own `:unbound` and `:negation-locals` upward."
  [inner-condition]
  (let [path-summaries (->> inner-condition
                            expand-condition-paths
                            (mapv summarize-conjunctive-path))]
    {:unbound (into #{} (mapcat :unbound) path-summaries)
     :negation-locals (-> #{}
                          (into (mapcat :bound) path-summaries)
                          (into (mapcat :negation-locals) path-summaries))}))

(defn- summarize-fact-variables
  [{:keys [constraints fact-binding]}]
  (let [[bound unbound] (classify-variables constraints)
        fact-binding-symbol (keyword->symbol fact-binding)]
    {:bound (cond-> bound fact-binding-symbol (conj fact-binding-symbol))
     :unbound unbound}))

(defn- summarize-conjunctive-leaf
  [leaf]
  (let [leaf-kind (classify-leaf-kind leaf)
        base {:condition leaf
              :leaf-kind leaf-kind
              :bound #{}
              :unbound #{}
              :negation-locals #{}
              :is-accumulator (= :accumulator leaf-kind)}]
    (case leaf-kind
      :fact
      (merge base (summarize-fact-variables leaf))

      :test
      (assoc base :unbound (-> leaf :constraints collect-variable-symbols))

      :accumulator
      (let [{:keys [bound unbound]} (-> leaf :from summarize-fact-variables)
            result-binding-symbol (-> leaf :result-binding keyword->symbol)]
        (assoc base
               :bound (cond-> bound result-binding-symbol (conj result-binding-symbol))
               :unbound unbound))

      :exists
      (let [[bound unbound] (-> leaf second :constraints classify-variables)]
        (assoc base
               :bound bound
               :unbound unbound))

      :fact-negation
      (let [{:keys [bound unbound]} (-> leaf second summarize-fact-variables)]
        (assoc base
               :unbound unbound
               :negation-locals bound))

      :test-negation
      (assoc base :unbound (-> leaf second :constraints collect-variable-symbols))

      :complex-negation
      (merge base (-> leaf second summarize-complex-negation-paths)))))

(defn sort-conjunctive-path
  "Sorts a flat conjunctive path of leaves: needs bound, negation locals wait for remaining binders,
  accumulators deferred, ties keep written order."
  [seed-symbols leaves]
  (let [summarized (mapv summarize-conjunctive-leaf leaves)]
    (loop [sorted []
           bound (set seed-symbols)
           remaining summarized]
      (if (empty? remaining)
        (mapv :condition sorted)
        (let [remaining-bound (into #{} (mapcat :bound) remaining)
              satisfied? (fn [{:keys [unbound negation-locals]}]
                           (and (set/subset? unbound bound)
                                (empty? (set/intersection negation-locals remaining-bound))))
              satisfied-non-acc (filterv #(and (not (:is-accumulator %)) (satisfied? %)) remaining)
              chosen (if (seq satisfied-non-acc)
                       satisfied-non-acc
                       (filterv satisfied? remaining))]
          (when (empty? chosen)
            (throw (ex-info "Single-path conjunctive sort stalled."
                            {:type ::single-path-sort-failed
                             :bound bound
                             :remaining remaining})))
          (let [chosen-set (set chosen)
                next-remaining (into [] (remove chosen-set) remaining)
                next-bound (into bound (mapcat :bound) chosen)]
            (recur (into sorted chosen) next-bound next-remaining)))))))

(declare interpret-expanded-paths*)

(defn- evaluate-conjunctive-path
  [{:keys [leaves tokens ancestor-bindings facts]}]
  (let [seed-symbols (into #{}
                           (map keyword->symbol)
                           ancestor-bindings)
        sorted-leaves (sort-conjunctive-path seed-symbols leaves)
        evaluate-complex-negation-fn
        (fn [{:keys [leaf token ancestor-bindings facts]}]
          (interpret-expanded-paths*
           {:lhs [(second leaf)]
            :tokens [token]
            :ancestor-bindings ancestor-bindings
            :facts facts}))]
    (reduce (fn [[current-tokens current-bindings] raw-leaf]
              (evaluate-leaf {:leaf raw-leaf
                              :tokens current-tokens
                              :ancestor-bindings current-bindings
                              :facts facts
                              :evaluate-complex-negation-fn evaluate-complex-negation-fn}))
            [tokens ancestor-bindings]
            sorted-leaves)))

(defn- interpret-expanded-paths*
  [{:keys [lhs tokens ancestor-bindings facts]}]
  (->> lhs
       expand-lhs-paths
       (into []
             (mapcat #(-> {:leaves %
                           :tokens tokens
                           :ancestor-bindings ancestor-bindings
                           :facts facts}
                          evaluate-conjunctive-path
                          first)))))

(defn interpret-expanded-paths
  "Reference interpreter: expands `lhs` into flat conjunctive paths, sorts and interprets each path
  independently, and concatenates the output token bags."
  [lhs facts]
  (interpret-expanded-paths* {:lhs lhs
                              :tokens [{}]
                              :ancestor-bindings #{}
                              :facts facts}))

;;; ---------------------------------------------------------------------------
;;; Multiset comparison & real `r/mk-session` helpers
;;; ---------------------------------------------------------------------------

(defn project-rhs-bindings
  "Projects `tokens` onto `rhs-bindings` (retaining only keys present in each token) and returns a
  `frequencies` multiset."
  [tokens rhs-bindings]
  (->> tokens
       (map #(select-keys % rhs-bindings))
       frequencies))

(defmacro mk-session
  [productions]
  `(r/mk-session ~productions
                 :fact-type-fn :type
                 :cache false
                 :compiler-cache false))

(defn query-lhs-in-session
  "Compiles `lhs` as a single query in `mk-session`, inserts `facts`, fires rules, and returns the
  resulting query binding maps as a vector."
  [lhs {:keys [params facts]
        :or {params #{}
             facts []}}]
  (let [query {:name "verification-query"
               :lhs (vec lhs)
               :params (set params)}]
    (-> (mk-session [query])
        (r/insert-all facts)
        r/fire-rules
        (r/query "verification-query")
        vec)))

(defn query-expanded-paths-in-session
  "Expands `lhs` into flat conjunctive paths via `expand-lhs-paths`, queries each path as an
  independent query via `query-lhs-in-session`, and concatenates all resulting query binding maps."
  [lhs opts]
  (->> lhs
       expand-lhs-paths
       (into []
             (mapcat #(query-lhs-in-session % opts)))))
