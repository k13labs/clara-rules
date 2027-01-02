(ns clara.rules.compiler.analysis-generative-test
  "Generative property tests for `clara.rules.compiler.analysis` and calibration of
  `clara.rules.compiler.analysis-interpreter` against `r/mk-session`."
  (:require [clara.rules :as r]
            [clara.rules.compiler.analysis :as ana]
            [clara.rules.compiler.analysis-interpreter :as int
             :refer [->count-accumulator ->fact-condition ->max-accumulator ->test-condition]]
            [clara.rules.compiler.expr :as expr]
            [clara.tools.inspect :as inspect]
            [clojure.set :as set]
            [clojure.test :refer [deftest is]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]))

(def ^:private classify-constraint "Exposed for testing." #'expr/classify-constraint)

;;; ---------------------------------------------------------------------------
;;; Configuration & assertion helper
;;; ---------------------------------------------------------------------------

(def ^:dynamic *calibration-trials* 200)
(def ^:dynamic *equivalence-trials* 10000)
(def ^:dynamic *order-invariance-trials* 5000)
(def ^:dynamic *rejection-trials* 5000)
(def ^:dynamic *query-params-trials* 2000)
(def ^:dynamic *origin-path-trials* 2000)
(def ^:dynamic *session-equivalence-trials* 200)

(def valid-error-reasons
  "Compile-error `:reason` keywords accepted from `ana/analyze-lhs`. Excludes `:not-implemented` so
  stubbed functions fail immediately."
  #{:empty-boolean-condition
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
    :nested-complex-negation})

(defn- assert-quick-check!
  [property-name num-tests property]
  (let [result (tc/quick-check num-tests property)]
    (is (true? (:pass? result))
        (format "%s failed (seed %s, after %s/%s tests).\nShrunk: %s\nResult: %s"
                property-name
                (:seed result)
                (:num-tests result)
                num-tests
                (pr-str (get-in result [:shrunk :smallest]))
                (pr-str (or (get-in result [:shrunk :result-data])
                            (:result-data result)
                            (:result result)))))))

;;; ---------------------------------------------------------------------------
;;; Micro-domain fact-bag generators
;;; ---------------------------------------------------------------------------

(def ^:private fact-types [:A :B :C :D])
(def ^:private value-domain [0 1 2 nil])
(def ^:private variable-pool ['?x '?y '?z '?w])

(defn- gen-fact-of-type
  [fact-type]
  (gen/let [v1 (gen/elements value-domain)
            v2 (gen/elements value-domain)]
    {:type fact-type
     :f1 v1
     :f2 v2}))

(defn- collect-fact-types
  [lhs]
  (let [found (into #{}
                    (keep (fn [node]
                            (when (and (map? node) (:type node))
                              (:type node))))
                    (tree-seq coll? seq lhs))]
    (if (seq found)
      (-> found sort vec)
      fact-types)))

(defn- gen-fact-bags
  "Generates `random-count` random fact bags plus an empty fact bag and a duplicate-fact bag."
  [lhs random-count]
  (let [types (collect-fact-types lhs)
        gen-one-fact (gen/bind (gen/elements types) gen-fact-of-type)
        gen-random-facts (gen/vector gen-one-fact 1 7)
        gen-duplicate-facts (gen/let [base (gen/vector gen-one-fact 1 3)]
                              (into base base))]
    (gen/let [random-fact-bags (gen/vector gen-random-facts random-count)
              duplicate-facts gen-duplicate-facts]
      (into [[] duplicate-facts] random-fact-bags))))

;;; ---------------------------------------------------------------------------
;;; Constraint & leaf generators
;;; ---------------------------------------------------------------------------

(defn- extract-equality-variables
  [constraints]
  (into #{}
        (mapcat #(:variables (classify-constraint % #{})))
        constraints))

(defn- gen-equality-constraint
  [variable-symbol]
  (gen/let [field-or-constant (gen/elements (into [0 1] (sort int/micro-domain-fact-fields)))
            flip? gen/boolean]
    (if flip?
      (list '= field-or-constant variable-symbol)
      (list '= variable-symbol field-or-constant))))

(defn- gen-join-filter-constraint
  [variable-symbol]
  (gen/elements (conj (mapv #(list 'not= % variable-symbol)
                            (sort int/micro-domain-fact-fields))
                      (list 'and
                            '(number? f1)
                            (list 'number? variable-symbol)
                            (list '< 'f1 variable-symbol)))))

(def ^:private gen-alpha-constant-constraint
  (gen/elements ['(= f1 0) '(= f2 1) '(not= f1 2) '(some? f1)]))

(defn- gen-fact-leaf
  [equality-variable-pool join-filter-variable-pool {:keys [allow-fact-binding?]}]
  (gen/let [fact-type (gen/elements fact-types)
            equality-variables (if (seq equality-variable-pool)
                                 (gen/vector-distinct (gen/elements equality-variable-pool)
                                                      {:min-elements 0
                                                       :max-elements 2})
                                 (gen/return []))
            equality-constraints (apply gen/tuple (map gen-equality-constraint equality-variables))
            add-constant? gen/boolean
            constant-constraint gen-alpha-constant-constraint
            join-filter-variables (if (seq join-filter-variable-pool)
                                    (gen/vector-distinct (gen/elements join-filter-variable-pool)
                                                         {:min-elements 0
                                                          :max-elements 1})
                                    (gen/return []))
            join-filter-constraints (apply gen/tuple
                                           (map gen-join-filter-constraint join-filter-variables))
            use-fact-binding? (if allow-fact-binding?
                                (gen/frequency [[1 (gen/return true)] [4 (gen/return false)]])
                                (gen/return false))
            fact-binding-symbol (if (and use-fact-binding? (seq equality-variable-pool))
                                  (gen/elements (or (seq (remove (set equality-variables)
                                                                 variable-pool))
                                                    variable-pool))
                                  (gen/return nil))]
    (let [constraints (cond-> (vec equality-constraints)
                        add-constant? (conj constant-constraint)
                        true (into join-filter-constraints))]
      (->fact-condition fact-type
                        constraints
                        (when (and use-fact-binding? fact-binding-symbol)
                          (keyword fact-binding-symbol))))))

(defn- gen-test-leaf
  [bound-variables]
  (gen/let [v1 (gen/elements bound-variables)
            v2 (gen/elements bound-variables)
            constraint (gen/elements [(list '= v1 0)
                                      (list 'not= v1 1)
                                      (list 'nil? v1)
                                      (list 'some? v1)
                                      (list 'not= v1 v2)])]
    (->test-condition [constraint])))

(defn- gen-accumulator-leaf
  [equality-variable-pool join-filter-variable-pool result-variable-pool]
  (gen/let [from-condition (gen-fact-leaf equality-variable-pool
                                          join-filter-variable-pool
                                          {:allow-fact-binding? false})
            accumulator-kind (gen/elements [:count :max])
            has-result-binding? (gen/frequency [[4 (gen/return true)] [1 (gen/return false)]])
            result-candidates (let [from-eq-vars (extract-equality-variables
                                                  (:constraints from-condition))]
                                (gen/return (into [] (remove from-eq-vars) result-variable-pool)))
            result-symbol (if (and has-result-binding? (seq result-candidates))
                            (gen/elements result-candidates)
                            (gen/return nil))]
    (let [result-binding (when result-symbol (keyword result-symbol))]
      (case accumulator-kind
        :count (->count-accumulator from-condition result-binding)
        :max   (->max-accumulator from-condition result-binding)))))

;;; ---------------------------------------------------------------------------
;;; Generators
;;; ---------------------------------------------------------------------------

(defn- gen-calibration-backbone
  [variable-symbol]
  (gen/let [fact-type (gen/elements fact-types)
            equality-constraint (gen-equality-constraint variable-symbol)
            use-fact-binding? (gen/frequency [[1 (gen/return true)] [5 (gen/return false)]])]
    (->fact-condition fact-type
                      [equality-constraint]
                      (when (and use-fact-binding? (= variable-symbol '?x)) :?w))))

(def gen-calibration-lhs-case
  "Single-path conjunctive rules (no `:or`) valid in `r/mk-session`, used to calibrate
  `clara.rules.compiler.analysis-interpreter` against the live engine."
  (gen/let [backbone-variables (gen/vector-distinct (gen/elements ['?x '?y])
                                                    {:min-elements 1
                                                     :max-elements 2})
            backbone-facts (apply gen/tuple (map gen-calibration-backbone backbone-variables))
            all-variables (gen/return (vec (distinct
                                            (cond-> backbone-variables
                                              (some :fact-binding backbone-facts) (conj '?w)))))
            extra-count (gen/choose 0 3)
            extras (gen/vector
                    (gen/frequency
                     [[3 (gen-fact-leaf variable-pool
                                        backbone-variables
                                        {:allow-fact-binding? false})]
                      [2 (gen-test-leaf all-variables)]
                      [1 (gen/fmap (fn [test-cond] [:not test-cond]) (gen-test-leaf all-variables))]
                      [2 (gen/fmap (fn [fact-cond] [:not fact-cond])
                                   (gen-fact-leaf backbone-variables
                                                  backbone-variables
                                                  {:allow-fact-binding? false}))]
                      [2 (gen/fmap (fn [fact-cond] [:exists fact-cond])
                                   (gen-fact-leaf (conj backbone-variables '?z)
                                                  []
                                                  {:allow-fact-binding? false}))]
                      [3 (gen-accumulator-leaf (conj backbone-variables '?z)
                                               backbone-variables
                                               variable-pool)]])
                    extra-count)
            lhs (gen/shuffle (into (vec backbone-facts) extras))
            fact-bags (gen-fact-bags lhs 3)]
    {:lhs lhs
     :fact-bags fact-bags}))

(defn- gen-simple-unit
  [backbone-variables]
  (let [local-variables (into [] (remove (set backbone-variables)) variable-pool)]
    (gen/frequency
     [[4 (gen-fact-leaf variable-pool backbone-variables {:allow-fact-binding? true})]
      [2 (gen-test-leaf backbone-variables)]
      [1 (gen/fmap (fn [test-cond] [:not test-cond]) (gen-test-leaf backbone-variables))]
      [3 (gen/fmap (fn [fact-cond] [:not fact-cond])
                   (gen-fact-leaf (into backbone-variables (take 1 local-variables))
                                  backbone-variables
                                  {:allow-fact-binding? true}))]
      [2 (gen/fmap (fn [fact-cond] [:exists fact-cond])
                   (gen-fact-leaf variable-pool backbone-variables {:allow-fact-binding? false}))]
      [3 (gen-accumulator-leaf variable-pool backbone-variables variable-pool)]])))

(defn- gen-clause-branch
  [backbone-variables]
  (gen/frequency
   [[4 (gen-simple-unit backbone-variables)]
    [3 (gen/let [branch-size (gen/choose 2 3)
                 leaves (gen/vector (gen-simple-unit backbone-variables) branch-size)
                 shuffled (gen/shuffle leaves)]
         (into [:and] shuffled))]]))

(defn- gen-disjunction-unit
  [backbone-variables]
  (gen/let [branch-count (gen/choose 2 3)
            branches (gen/vector (gen-clause-branch backbone-variables) branch-count)]
    (into [:or] branches)))

(defn- gen-distributing-conjunction-unit
  [backbone-variables]
  (gen/let [disjunction (gen-disjunction-unit backbone-variables)
            side-unit (gen-simple-unit backbone-variables)
            flip? gen/boolean]
    (if flip?
      [:and side-unit disjunction]
      [:and disjunction side-unit])))

(defn- gen-complex-negation
  [backbone-variables depth]
  (gen/frequency
   [[3 (gen/let [left-unit (gen-simple-unit backbone-variables)
                 right-unit (gen-simple-unit backbone-variables)]
         [:not [:and left-unit right-unit]])]
    [2 (gen/fmap (fn [disjunction] [:not disjunction]) (gen-disjunction-unit backbone-variables))]
    [1 (gen/fmap (fn [fact-cond] [:not [:not fact-cond]])
                 (gen-fact-leaf variable-pool backbone-variables {:allow-fact-binding? false}))]
    [1 (gen/fmap (fn [fact-cond] [:not [:exists fact-cond]])
                 (gen-fact-leaf variable-pool backbone-variables {:allow-fact-binding? false}))]
    [1 (gen/fmap (fn [accum-cond] [:not accum-cond])
                 (gen-accumulator-leaf variable-pool backbone-variables variable-pool))]
    [(if (pos? depth) 1 0)
     (gen/let [outer-leaf (gen-simple-unit backbone-variables)
               inner-negation (gen-complex-negation backbone-variables (dec depth))]
       [:not [:and outer-leaf inner-negation]])]]))

(defn- gen-structured-backbone
  [variable-symbol]
  (gen/let [fact-type (gen/elements fact-types)
            equality-constraint (gen-equality-constraint variable-symbol)
            use-exists? (gen/frequency [[1 (gen/return true)] [4 (gen/return false)]])]
    (let [fact-cond (->fact-condition fact-type [equality-constraint])]
      (if use-exists? [:exists fact-cond] fact-cond))))

(def gen-structured-lhs
  "Structured, mostly-valid LHS vectors with scrambled unit and clause order, covering `:or`,
  distributing `:and`, negation locals, `:exists`, accumulators, and top-level/nested/recursive
  complex negations."
  (gen/let [backbone-variables (gen/vector-distinct (gen/elements ['?x '?y])
                                                    {:min-elements 1
                                                     :max-elements 2})
            backbone-units (apply gen/tuple (map gen-structured-backbone backbone-variables))
            extra-count (gen/choose 1 4)
            extras (gen/vector
                    (gen/frequency
                     [[4 (gen-simple-unit backbone-variables)]
                      [4 (gen-disjunction-unit backbone-variables)]
                      [2 (gen-distributing-conjunction-unit backbone-variables)]
                      [2 (gen-complex-negation backbone-variables 1)]
                      [2 (gen/let [complex-negation (gen-complex-negation backbone-variables 0)
                                   alternative (gen-simple-unit backbone-variables)]
                           [:or complex-negation alternative])]])
                    extra-count)
            lhs (gen/shuffle (into (vec backbone-units) extras))
            fact-bags (gen-fact-bags lhs 4)]
    {:lhs lhs
     :fact-bags fact-bags}))

(def gen-adversarial-lhs
  "LHS vectors containing targeted invalid binding, ordering, or structural patterns to verify
  rejection soundness."
  (gen/one-of
   [;; Path-dependent :or variable referenced by later test
    (gen/return [[:or (->fact-condition :A ['(= ?x f1)]) (->fact-condition :B [])]
                 (->test-condition ['(some? ?x)])])
    ;; Partially-bound :or whose only other binder is an accumulator
    (gen/return [[:or (->fact-condition :A ['(= ?x f1)]) (->fact-condition :B [])]
                 (->count-accumulator (->fact-condition :C ['(= ?x f1)]) :?n)])
    ;; Two mutually-waiting :or units
    (gen/return [[:or
                  (->fact-condition :A ['(= ?x f1) '(= ?y f2)])
                  (->fact-condition :B ['(= ?y f2)])]
                 [:or
                  (->fact-condition :C ['(= ?y f1) '(= ?x f2)])
                  (->fact-condition :D ['(= ?x f2)])]])
    ;; Wait cycle between :or and outer binder needing :or's variable
    (gen/return [[:or
                  (->fact-condition :A ['(= ?x f1) '(= ?y f2)])
                  (->fact-condition :B ['(= ?y f2)])]
                 (->fact-condition :C ['(= ?x f1) '(not= f2 ?y)])])
    ;; Intra-clause cyclic dependency
    (gen/return [[:or
                  [:and
                   (->fact-condition :A ['(= ?x f1) '(not= f2 ?y)])
                   (->fact-condition :B ['(= ?y f1) '(not= f2 ?x)])]
                  (->fact-condition :C [])]])
    ;; Earlier negation referencing a path-dependent :or variable
    (gen/return [[:not (->fact-condition :C ['(= ?x f1) '(not= ?x 0)])]
                 [:or (->fact-condition :A ['(= ?x f1)]) (->fact-condition :B [])]])
    ;; Mixed-accumulator :or sharing a bound variable with another accumulator
    (gen/return [(->count-accumulator (->fact-condition :D ['(= ?x f1)]) :?m)
                 [:or
                  (->count-accumulator (->fact-condition :C ['(= ?x f1)]) :?n)
                  (->fact-condition :B ['(= ?x f1)])]])
    ;; Self-referencing :fact-binding
    (gen/return [(->fact-condition :A ['(= (:f1 ?f) 1)] :?f)])
    ;; Accumulator :result-binding referenced inside its own :from
    (gen/return [(->count-accumulator (->fact-condition :A ['(not= f1 ?n)]) :?n)])
    ;; :fact-binding on :exists
    (gen/return [[:exists (->fact-condition :A ['(= ?x f1)] :?f)]])
    ;; Negated test with unbound variable
    (gen/return [[:not (->test-condition ['(= ?z 1)])]])
    ;; Malformed variable-only equality with no value
    (gen/return [(->fact-condition :A ['(= ?x ?y)])])
    ;; Empty boolean conditions and illegal :not arity
    (gen/elements [[[:and]]
                   [[:or]]
                   [[:and (->fact-condition :A []) [:and]]]
                   [[:not]]
                   [[:not (->fact-condition :A []) (->fact-condition :B [])]]])
    ;; Structured LHS with a random invalid condition appended
    (gen/let [{:keys [lhs]} gen-structured-lhs
              hazard (gen/elements [[:or]
                                    [:and]
                                    [:exists (->fact-condition :A ['(= ?x f1)] :?f)]
                                    (->fact-condition :A ['(= (:f1 ?f) 0)] :?f)
                                    [:not (->test-condition ['(= ?unbound 1)])]])]
      (conj lhs hazard))]))

;;; ---------------------------------------------------------------------------
;;; Property helpers
;;; ---------------------------------------------------------------------------

(defn- condition-has-accumulator?
  [condition]
  (boolean (some #(and (map? %) (contains? % :accumulator))
                 (tree-seq coll? seq condition))))

(defn- permute-preserving-accumulator-order
  "Shuffles `items` while preserving the relative order of items containing accumulators, since
  accumulator ties break by written order."
  [items perm-order]
  (let [acc-items (filterv condition-has-accumulator? items)
        non-acc-items (into [] (remove condition-has-accumulator?) items)
        shuffled-non-acc (->> (map vector perm-order non-acc-items)
                              (sort-by first)
                              (mapv second))
        total (count items)
        acc-slots (->> (range total)
                       (map vector (drop (count non-acc-items) perm-order))
                       (sort-by first)
                       (into #{} (comp (take (count acc-items))
                                       (map second))))]
    (loop [idx 0
           accs acc-items
           non-accs shuffled-non-acc
           out []]
      (if (= idx total)
        out
        (if (contains? acc-slots idx)
          (recur (inc idx) (subvec accs 1) non-accs (conj out (first accs)))
          (recur (inc idx) accs (subvec non-accs 1) (conj out (first non-accs))))))))

(defn- scramble-conjunction-branches
  [condition keys-seq]
  (cond
    (map? condition) condition

    (and (sequential? condition) (= :and (first condition)))
    (let [children (mapv #(scramble-conjunction-branches % keys-seq) (rest condition))]
      (into [:and] (permute-preserving-accumulator-order children keys-seq)))

    (and (sequential? condition) (contains? #{:or :not :exists} (first condition)))
    (into [(first condition)]
          (map #(scramble-conjunction-branches % keys-seq))
          (rest condition))

    :else condition))

(defn- permute-lhs
  [lhs perm-keys]
  (-> (mapv #(scramble-conjunction-branches % perm-keys) lhs)
      (permute-preserving-accumulator-order perm-keys)))

(defn- resolve-origin-path
  "Resolves a 0-based child-index `:origin-path` vector against written `lhs`."
  [lhs path]
  (reduce (fn [node idx]
            (nth (rest node) idx))
          (nth lhs (first path))
          (rest path)))

(defn- collect-written-leaf-paths
  [lhs]
  (letfn [(walk [path node]
            (cond
              (map? node) #{path}

              (and (sequential? node) (#{:and :or} (first node)))
              (into #{}
                    (mapcat (fn [[j child]] (walk (conj path j) child)))
                    (map-indexed vector (rest node)))

              (and (sequential? node) (= :exists (first node)))
              #{path}

              (and (sequential? node) (= :not (first node)))
              (let [child (second node)]
                (if (and (map? child) (not (:accumulator child)))
                  #{path}
                  (into #{path} (walk (conj path 0) child))))

              :else #{path}))]
    (into #{}
          (mapcat (fn [[i condition]] (walk [i] condition)))
          (map-indexed vector lhs))))

(defn- collect-plan-leaves
  [units]
  (into []
        (mapcat (fn [unit]
                  (mapcat (fn [clause]
                            (let [leaves (if (map? clause) (:leaves clause) clause)]
                              (mapcat (fn [leaf]
                                        (if (= :complex-negation (:leaf-kind leaf))
                                          (into [leaf] (collect-plan-leaves (:inner-units leaf)))
                                          [leaf]))
                                      leaves)))
                          (:clauses unit))))
        units))

(defn- try-analyze-lhs
  ([production]
   (try-analyze-lhs production {}))
  ([production opts]
   (try
     {:ok (ana/analyze-lhs production opts)}
     (catch clojure.lang.ExceptionInfo e
       (let [reason (:reason (ex-data e))]
         (if (contains? valid-error-reasons reason)
           {:rejected reason
            :ex e}
           (throw e)))))))

;;; ---------------------------------------------------------------------------
;;; Generative property predicates
;;; ---------------------------------------------------------------------------

(defn- interpret-plan-projected
  [plan facts rhs-bindings]
  (-> plan
      (int/interpret-analyzed-lhs facts)
      :tokens
      (int/project-rhs-bindings rhs-bindings)))

(defn- interpreter-matches-mk-session?
  [lhs fact-bags]
  (letfn [(matches-for-facts? [facts]
            (= (-> lhs
                   (int/query-lhs-in-session {:facts facts})
                   frequencies)
               (-> lhs
                   (int/interpret-expanded-paths facts)
                   frequencies)))]
    (every? matches-for-facts? fact-bags)))

(defn- analyzed-plan-matches-expanded-paths?
  [lhs fact-bags]
  (let [result (try-analyze-lhs {:name "gen-equiv"
                                 :lhs lhs
                                 :params #{}})]
    (if (:rejected result)
      true
      (let [{:keys [ancestor-bindings rhs-bindings] :as plan} (:ok result)
            matches-for-facts?
            (fn [facts]
              (let [{analyzed-tokens :tokens} (int/interpret-analyzed-lhs plan facts)
                    ref-tokens (int/interpret-expanded-paths lhs facts)
                    proj-analyzed (int/project-rhs-bindings analyzed-tokens rhs-bindings)
                    proj-ref (int/project-rhs-bindings ref-tokens rhs-bindings)]
                (and (= proj-analyzed proj-ref)
                     (or (not= ancestor-bindings rhs-bindings)
                         (= (frequencies analyzed-tokens)
                            (frequencies ref-tokens))))))]
        (every? matches-for-facts? fact-bags)))))

(defn- analyzed-plan-is-order-invariant?
  [lhs fact-bags perm-keys]
  (let [result-original (try-analyze-lhs {:name "gen-order-orig"
                                          :lhs lhs
                                          :params #{}})]
    (if (:rejected result-original)
      true
      (let [permuted-lhs (permute-lhs lhs perm-keys)
            result-permuted (try-analyze-lhs {:name "gen-order-perm"
                                              :lhs permuted-lhs
                                              :params #{}})]
        (and (some? (:ok result-permuted))
             (let [plan-original (:ok result-original)
                   plan-permuted (:ok result-permuted)
                   rhs-bindings (:rhs-bindings plan-original)
                   matches-for-facts?
                   (fn [facts]
                     (= (interpret-plan-projected plan-original facts rhs-bindings)
                        (interpret-plan-projected plan-permuted facts rhs-bindings)))]
               (and (= rhs-bindings (:rhs-bindings plan-permuted))
                    (every? matches-for-facts? fact-bags))))))))

(defn- analysis-accepts-or-rejects-cleanly?
  [lhs]
  (let [result (try-analyze-lhs {:name "gen-reject"
                                 :lhs lhs
                                 :params #{}})]
    (or (map? (:ok result))
        (contains? valid-error-reasons (:rejected result)))))

(defn- query-params-sound?
  [lhs fact-bags params]
  (let [base-result (try-analyze-lhs {:name "gen-params-base"
                                      :lhs lhs
                                      :params #{}})
        param-result (try-analyze-lhs {:name "gen-params"
                                       :lhs lhs
                                       :params params})]
    (cond
      (:rejected base-result)
      (boolean (:rejected param-result))

      (:ok param-result)
      (let [{:keys [ancestor-bindings] :as plan} (:ok param-result)
            token-contains-params? (fn [token] (every? #(contains? token %) params))
            facts-satisfy-params?
            (fn [facts]
              (let [{:keys [tokens]} (int/interpret-analyzed-lhs plan facts)]
                (every? token-contains-params? tokens)))]
        (and (set/subset? params ancestor-bindings)
             (every? facts-satisfy-params? fact-bags)))

      :else
      (let [{:keys [ancestor-bindings rhs-bindings]} (:ok base-result)
            path-dependent (set/difference rhs-bindings ancestor-bindings)]
        (if (seq (set/intersection params path-dependent))
          (= :path-dependent-variable (:rejected param-result))
          (contains? #{:unbound-variable :path-dependent-variable}
                     (:rejected param-result)))))))

(defn- origin-paths-valid?
  [lhs]
  (let [result (try-analyze-lhs {:name "gen-origin"
                                 :lhs lhs
                                 :params #{}})]
    (if (:rejected result)
      true
      (let [plan-leaves (collect-plan-leaves (:units (:ok result)))
            written-paths (collect-written-leaf-paths lhs)
            emitted-paths (into #{} (map :origin-path) plan-leaves)
            leaf-origin-valid?
            (fn [{:keys [origin-path condition]}]
              (and (vector? origin-path)
                   (seq origin-path)
                   (= condition (resolve-origin-path lhs origin-path))))]
        (and (every? leaf-origin-valid? plan-leaves)
             (= written-paths emitted-paths))))))

(defn- compiled-session-matches-expanded-paths?
  [lhs fact-bags]
  (let [result (try-analyze-lhs {:name "gen-session"
                                 :lhs lhs
                                 :params #{}})]
    (if (:rejected result)
      true
      (let [{:keys [rhs-bindings]} (:ok result)
            query {:name "gen-session-q"
                   :lhs lhs
                   :params #{}}
            base-session (int/mk-session [query])
            matches-for-facts?
            (fn [facts]
              (let [session-merged-result (-> base-session
                                              (r/insert-all facts)
                                              r/fire-rules
                                              (r/query "gen-session-q")
                                              (int/project-rhs-bindings rhs-bindings))
                    session-expanded-result (-> lhs
                                                (int/query-expanded-paths-in-session {:facts facts})
                                                (int/project-rhs-bindings rhs-bindings))
                    interpreted-expanded-result (-> lhs
                                                    (int/interpret-expanded-paths facts)
                                                    (int/project-rhs-bindings rhs-bindings))]
                (= session-merged-result
                   session-expanded-result
                   interpreted-expanded-result)))]
        (and (map? (inspect/inspect base-session))
             (every? matches-for-facts? fact-bags))))))

;;; ---------------------------------------------------------------------------
;;; Generative properties
;;; ---------------------------------------------------------------------------

(deftest ^:generative test-interpreter-calibration-against-mk-session
  (assert-quick-check!
   "Interpreter calibration vs. real mk-session"
   *calibration-trials*
   (prop/for-all [{:keys [lhs fact-bags]} gen-calibration-lhs-case]
                 (interpreter-matches-mk-session? lhs fact-bags))))

(deftest ^:generative test-analysis-matches-expanded-paths
  (assert-quick-check!
   "Analyzed LHS equivalence against expanded conjunctive paths"
   *equivalence-trials*
   (prop/for-all [{:keys [lhs fact-bags]} gen-structured-lhs]
                 (analyzed-plan-matches-expanded-paths? lhs fact-bags))))

(deftest ^:generative test-analysis-is-order-invariant
  (assert-quick-check!
   "Order invariance across top-level unit and :and clause permutations"
   *order-invariance-trials*
   (prop/for-all [{:keys [lhs fact-bags]} gen-structured-lhs
                  perm-keys (gen/vector gen/small-integer 20)]
                 (analyzed-plan-is-order-invariant? lhs fact-bags perm-keys))))

(deftest ^:generative test-analysis-rejection-soundness
  (assert-quick-check!
   "Rejection soundness: valid plan or documented :reason error"
   *rejection-trials*
   (prop/for-all [lhs (gen/one-of [gen-adversarial-lhs
                                   (gen/fmap :lhs gen-structured-lhs)])]
                 (analysis-accepts-or-rejects-cleanly? lhs))))

(deftest ^:generative test-query-params-soundness
  (assert-quick-check!
   "Query :params must be bound on every path"
   *query-params-trials*
   (prop/for-all [{:keys [lhs fact-bags]} gen-structured-lhs
                  params (gen/set (gen/elements [:?x :?y :?z]) {:max-elements 2})]
                 (query-params-sound? lhs fact-bags params))))

(deftest ^:generative test-origin-path-integrity
  (assert-quick-check!
   "Every analyzed leaf resolves back to its written LHS leaf via :origin-path"
   *origin-path-trials*
   (prop/for-all [{:keys [lhs]} gen-structured-lhs]
                 (origin-paths-valid? lhs))))

(deftest ^:generative ^:session-seam test-compiled-session-matches-expanded-paths
  (assert-quick-check!
   "Compiled mk-session matches expanded conjunctive sub-queries and inspect"
   *session-equivalence-trials*
   (prop/for-all [{:keys [lhs fact-bags]} gen-structured-lhs]
                 (compiled-session-matches-expanded-paths? lhs fact-bags))))
