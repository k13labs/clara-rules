(ns clara.rules.compiler.analysis-test
  "Deterministic unit tests for `clara.rules.compiler.analysis` and calibration checks for
  `clara.rules.compiler.analysis-interpreter`."
  (:require [clara.rules.compiler.analysis :as ana]
            [clara.rules.compiler.analysis-interpreter :as int
             :refer [->count-accumulator ->fact-condition ->max-accumulator ->test-condition]]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [schema.test :as st]))

(use-fixtures :once st/validate-schemas)

(def ^:private complex-negation? "Exposed for testing." #'ana/complex-negation?)
(def ^:private ->dnf-clauses "Exposed for testing." #'ana/->dnf-clauses)
(def ^:private ->dnf-clauses-with-origins "Exposed for testing." #'ana/->dnf-clauses-with-origins)
(def ^:private flatten-top-level-and "Exposed for testing." #'ana/flatten-top-level-and)

;;; ---------------------------------------------------------------------------
;;; Test helpers
;;; ---------------------------------------------------------------------------

(defn- assert-error-reason
  [expected-reason thunk]
  (let [caught (try
                 (thunk)
                 ::no-throw
                 (catch clojure.lang.ExceptionInfo e
                   e))]
    (is (instance? clojure.lang.ExceptionInfo caught)
        (format "Expected ex-info with :reason %s, but nothing was thrown." expected-reason))
    (when (instance? clojure.lang.ExceptionInfo caught)
      (is (= expected-reason (:reason (ex-data caught)))
          (format "Expected :reason %s, got %s (message: %s)"
                  expected-reason
                  (pr-str (:reason (ex-data caught)))
                  (ex-message caught))))))

(defn- analyze-and-evaluate
  ([lhs facts]
   (analyze-and-evaluate lhs #{} facts))
  ([lhs params facts]
   (let [plan (ana/analyze-lhs {:name "test-prod"
                                :lhs lhs
                                :params (set params)})
         {:keys [tokens]} (int/interpret-analyzed-lhs plan facts)]
     {:plan plan
      :tokens tokens
      :projected (int/project-rhs-bindings tokens (:rhs-bindings plan))})))

;;; ---------------------------------------------------------------------------
;;; Interpreter calibration against real `clara.rules/mk-session`
;;; ---------------------------------------------------------------------------

(deftest test-interpreter-calibration
  (let [cases
        [["plain fact with duplicate bag multiplicity"
          [(->fact-condition :A ['(= ?x f1)])]
          [{:type :A :f1 1 :f2 0}
           {:type :A :f1 1 :f2 0}
           {:type :A :f1 nil :f2 2}]]

         ["equality join with non-equality join filter and nil values"
          [(->fact-condition :A ['(= ?x f1) '(= ?y f2)])
           (->fact-condition :B ['(= ?x f1) '(not= f2 ?y)])]
          [{:type :A :f1 1 :f2 0}
           {:type :A :f1 nil :f2 1}
           {:type :B :f1 1 :f2 0}
           {:type :B :f1 1 :f2 2}
           {:type :B :f1 nil :f2 2}]]

         ["positive and negated test conditions"
          [(->fact-condition :A ['(= ?x f1)])
           (->test-condition ['(some? ?x)])
           [:not (->test-condition ['(= ?x 0)])]]
          [{:type :A :f1 nil :f2 0}
           {:type :A :f1 0 :f2 0}
           {:type :A :f1 2 :f2 0}]]

         ["negation written before its binder sorts after and joins"
          [[:not (->fact-condition :B ['(= ?x f1) '(not= f2 0)])]
           (->fact-condition :A ['(= ?x f1)])]
          [{:type :A :f1 1 :f2 0}
           {:type :A :f1 2 :f2 0}
           {:type :B :f1 1 :f2 0}
           {:type :B :f1 2 :f2 1}]]

         ["exists deduplication including nil group keys"
          [[:exists (->fact-condition :A ['(= ?x f1)])]]
          [{:type :A :f1 nil :f2 0}
           {:type :A :f1 nil :f2 1}
           {:type :A :f1 1 :f2 0}
           {:type :A :f1 1 :f2 2}]]

         ["count accumulator deferred after binder emits initial value 0 for unmatched tokens"
          [(->count-accumulator (->fact-condition :B ['(= ?x f1)]) :?n)
           (->fact-condition :A ['(= ?x f1)])]
          [{:type :A :f1 1 :f2 0}
           {:type :A :f1 2 :f2 0}
           {:type :B :f1 1 :f2 0}
           {:type :B :f1 1 :f2 2}]]

         ["count accumulator unifying against an already-bound result-binding"
          [(->fact-condition :A ['(= ?n f1)])
           (->count-accumulator (->fact-condition :B []) :?n)]
          [{:type :A :f1 0 :f2 0}
           {:type :A :f1 2 :f2 0}]]

         ["max accumulator with nil-guarded :f1 across empty and non-empty groups"
          [(->fact-condition :A ['(= ?x f1)])
           (->max-accumulator (->fact-condition :B ['(= ?x f2)]) :?m)]
          [{:type :A :f1 1 :f2 0}
           {:type :A :f1 2 :f2 0}
           {:type :B :f1 nil :f2 1}
           {:type :B :f1 2 :f2 1}
           {:type :B :f1 nil :f2 2}]]

         ["fact-binding join across positive and negated facts"
          [(->fact-condition :A [] :?f)
           [:not (->fact-condition :A ['(= f1 1)] :?f)]]
          [{:type :A :f1 1 :f2 0}
           {:type :A :f1 2 :f2 0}]]]]
    (doseq [[label lhs facts] cases]
      (testing label
        (is (= (-> lhs
                   (int/query-lhs-in-session {:facts facts})
                   frequencies)
               (-> lhs
                   (int/interpret-expanded-paths facts)
                   frequencies)))))))

;;; ---------------------------------------------------------------------------
;;; DNF clauses, top-level `:and` flattening, and origin paths
;;; ---------------------------------------------------------------------------

(deftest test-dnf-clauses-and-origins
  (let [a (->fact-condition :A ['(= ?x f1)])
        b (->fact-condition :B ['(= ?x f1)])
        c (->fact-condition :C ['(= ?y f1)])
        d (->fact-condition :D ['(= ?z f1)])]
    (testing "preserves written order across AND-over-OR distribution"
      (is (= [[a b] [a c]]
             (->dnf-clauses [:and a [:or b c]])))
      (is (= [[a c] [b c]]
             (->dnf-clauses [:and [:or a b] c])))
      (is (= [[a c] [a d] [b c] [b d]]
             (->dnf-clauses [:and [:or a b] [:or c d]]))))

    (testing "keeps complex negations opaque without applying DeMorgan"
      (doseq [cn [[:not [:and a b]]
                  [:not [:or a b]]
                  [:not [:not a]]
                  [:not [:exists a]]
                  [:not (->count-accumulator a :?n)]]]
        (is (true? (complex-negation? cn)))
        (is (= [[cn]] (->dnf-clauses cn)))))

    (testing "plain fact and test negations are not complex negations"
      (is (false? (complex-negation? [:not a])))
      (is (false? (complex-negation? [:not (->test-condition ['(= ?x 1)])]))))

    (testing "origin paths stay identical across copies created by distribution"
      (is (= [[{:condition a :origin-path [1 0 0]}
               {:condition c :origin-path [1 1]}]
              [{:condition b :origin-path [1 0 1]}
               {:condition c :origin-path [1 1]}]]
             (->dnf-clauses-with-origins [:and [:or a b] c] [1]))))

    (testing "empty boolean conditions and invalid :not arities throw"
      (assert-error-reason :empty-boolean-condition #(->dnf-clauses [:and]))
      (assert-error-reason :empty-boolean-condition #(->dnf-clauses [:or]))
      (assert-error-reason :illegal-negation #(->dnf-clauses [:not]))
      (assert-error-reason :illegal-negation #(->dnf-clauses [:not a b])))

    (testing "recursive top-level :and flattening and empty top-level :and"
      (is (= [{:condition a :origin-path [0 0 0]}
              {:condition b :origin-path [0 0 1]}
              {:condition c :origin-path [0 1]}
              {:condition d :origin-path [1]}]
             (flatten-top-level-and [[:and [:and a b] c] d])))
      (assert-error-reason :empty-boolean-condition
                           #(flatten-top-level-and [[:and]]))
      (assert-error-reason :empty-boolean-condition
                           #(flatten-top-level-and [[:and a [:and]]])))))

;;; ---------------------------------------------------------------------------
;;; Disjunction multiplicity and intra-clause sorting
;;; ---------------------------------------------------------------------------

(deftest test-disjunction-bag-and-clause-sorting
  (testing "disjunction uses bag union multiplicity"
    (let [{:keys [projected]} (analyze-and-evaluate [[:or (->fact-condition :A [])
                                                      (->fact-condition :B [])]]
                                                    [{:type :A :f1 0 :f2 0}
                                                     {:type :B :f1 0 :f2 0}])]
      (is (= {{} 2} projected))))

  (testing "test written before its binder inside a branch is sorted after it"
    (let [lhs [[:or
                [:and (->test-condition ['(> ?x 100)]) (->fact-condition :A ['(= ?x f1)])]
                (->fact-condition :B [])]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 150 :f2 0}])]
      (is (= {{:?x 150} 1} projected))))

  (testing "nested :or of tests after a binder inside :and keeps the binder first"
    (let [lhs [[:or
                (->fact-condition :B [])
                [:and
                 (->fact-condition :A ['(= ?x f1)])
                 [:or (->test-condition ['(> ?x 100)]) (->test-condition ['(< ?x 0)])]]]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 150 :f2 0}])]
      (is (= {{:?x 150} 1} projected))))

  (testing "negation written before its binder inside a clause sorts after it and joins"
    (let [lhs [[:or
                [:and
                 [:not (->fact-condition :B ['(= ?t f1)])]
                 (->fact-condition :A ['(= ?t f1)])]
                (->fact-condition :C [])]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 10 :f2 0}
                                                         {:type :B :f1 20 :f2 0}])]
      (is (= {{:?t 10} 1} projected))))

  (testing "accumulator written before its binder inside a clause defers and joins"
    (let [lhs [[:or
                [:and
                 (->count-accumulator (->fact-condition :B ['(= ?t f1)]) :?n)
                 (->fact-condition :A ['(= ?t f1)])]
                (->fact-condition :C [])]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 10 :f2 0}
                                                         {:type :B :f1 20 :f2 0}])]
      (is (= {{:?t 10 :?n 0} 1} projected)))))

;;; ---------------------------------------------------------------------------
;;; Path-dependent bindings and waits
;;; ---------------------------------------------------------------------------

(deftest test-path-dependent-bindings-and-waits
  (testing "partially-bound :or variable referenced by a test is rejected"
    (assert-error-reason
     :path-dependent-variable
     #(ana/analyze-lhs
       {:name "partial-or-test"
        :params #{}
        :lhs [[:or (->fact-condition :A ['(= ?x f1)]) (->fact-condition :B [])]
              (->test-condition ['(nil? ?x)])]})))

  (testing "partially-bound :or variable referenced by a later negation is rejected"
    (assert-error-reason
     :path-dependent-variable
     #(ana/analyze-lhs
       {:name "partial-or-later-neg"
        :params #{}
        :lhs [[:or (->fact-condition :A ['(= ?x f1)]) (->fact-condition :B [])]
              [:not (->fact-condition :B ['(= ?x f1)])]]})))

  (testing "partially-bound :or variable referenced by an earlier negation is rejected"
    (assert-error-reason
     :path-dependent-variable
     #(ana/analyze-lhs
       {:name "partial-or-earlier-neg"
        :params #{}
        :lhs [[:not (->fact-condition :C ['(= ?x f1) '(> ?x 100)])]
              [:or (->fact-condition :A ['(= ?x f1)]) (->fact-condition :B [])]]})))

  (testing "partially-bound :or does not wait for an accumulator and rejects the reference"
    (assert-error-reason
     :path-dependent-variable
     #(ana/analyze-lhs
       {:name "partial-or-acc"
        :params #{}
        :lhs [[:or (->fact-condition :A ['(= ?x f1)]) (->fact-condition :B [])]
              (->count-accumulator (->fact-condition :C ['(= ?x f1)]) :?n)]})))

  (testing "query :params referencing a path-dependent variable is rejected"
    (assert-error-reason
     :path-dependent-variable
     #(ana/analyze-lhs
       {:name "partial-or-query-param"
        :params #{:?x}
        :lhs [[:or (->fact-condition :A ['(= ?x f1)]) (->fact-condition :B [])]]})))

  (testing "partially-bound :or waits for a non-accumulator every-path binder"
    (let [lhs [[:or (->fact-condition :B ['(= ?t f1)]) (->fact-condition :C [])]
               (->fact-condition :A ['(= ?t f1)])]
          {:keys [projected plan]} (analyze-and-evaluate lhs [{:type :A :f1 10 :f2 0}
                                                              {:type :C :f1 0 :f2 0}])]
      (is (= #{:?t} (:ancestor-bindings plan)))
      (is (= {{:?t 10} 1} projected))))

  (testing ":or containing a negation local waits for an outer binder"
    (let [lhs [[:or [:not (->fact-condition :B ['(= ?t f1)])] (->fact-condition :C [])]
               (->fact-condition :A ['(= ?t f1)])]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 10 :f2 0}
                                                         {:type :B :f1 20 :f2 0}])]
      (is (= {{:?t 10} 1} projected))))

  (testing ":or containing an accumulator waits for an outer binder"
    (let [lhs [[:or (->count-accumulator (->fact-condition :B ['(= ?t f1)]) :?n)
                (->fact-condition :C [])]
               (->fact-condition :A ['(= ?t f1)])]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 10 :f2 0}
                                                         {:type :B :f1 20 :f2 0}])]
      (is (= {{:?t 10 :?n 0} 1} projected))))

  (testing "path-dependent variable read only by the RHS is allowed"
    (let [lhs [[:or (->fact-condition :A [] :?c) [:not (->fact-condition :A [])]]]
          {:keys [plan projected]} (analyze-and-evaluate lhs [])]
      (is (= #{} (:ancestor-bindings plan)))
      (is (= #{:?c} (:rhs-bindings plan)))
      (is (= {{} 1} projected)))))

;;; ---------------------------------------------------------------------------
;;; Negation scope and complex negations
;;; ---------------------------------------------------------------------------

(deftest test-negation-scope-and-complex-negations
  (testing "negation-local equality variable is valid at top level and not exported"
    (let [lhs [(->fact-condition :B [])
               [:not (->fact-condition :A ['(= ?y f1) '(> ?y 100)])]]
          {:keys [projected plan]} (analyze-and-evaluate lhs [{:type :B :f1 0 :f2 0}
                                                              {:type :A :f1 50 :f2 0}])]
      (is (= #{} (:ancestor-bindings plan)))
      (is (= #{} (:rhs-bindings plan)))
      (is (= {{} 1} projected))))

  (testing "negation-local variable in one :or branch alongside binder in sibling branch"
    (let [lhs [(->fact-condition :B [])
               [:or
                (->fact-condition :A ['(= ?y f1) '(> ?y 100)])
                [:not (->fact-condition :A ['(= ?y f1) '(> ?y 100)])]]]
          {:keys [projected plan]} (analyze-and-evaluate lhs [{:type :B :f1 0 :f2 0}
                                                              {:type :A :f1 50 :f2 0}])]
      (is (= #{} (:ancestor-bindings plan)))
      (is (= #{:?y} (:rhs-bindings plan)))
      (is (= {{} 1} projected))))

  (testing "negation :fact-binding is local and not exported to later conditions"
    (assert-error-reason
     :unbound-variable
     #(ana/analyze-lhs
       {:name "negation-fact-binding-local"
        :params #{}
        :lhs [[:not (->fact-condition :A [] :?t)]
              (->fact-condition :B ['(= f1 (:f1 ?t))])]})))

  (testing "reusing a negation-local variable name across two negations does not leak"
    (let [lhs [[:or
                (->fact-condition :A ['(= ?y f1) '(= ?y -999)])
                [:and
                 [:not (->fact-condition :A ['(= ?y f1) '(> ?y 100)])]
                 [:not (->fact-condition :C ['(= ?y f1) '(> ?y 50)])]]]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 50 :f2 0}
                                                         {:type :C :f1 80 :f2 0}])]
      (is (= {} projected))))

  (testing "negated :exists and negated accumulators behave as complex negations"
    (is (= {} (:projected (analyze-and-evaluate [[:not [:exists (->fact-condition :A [])]]]
                                                [{:type :A :f1 10 :f2 0}]))))
    (is (= {{} 1} (:projected (analyze-and-evaluate [[:not [:exists (->fact-condition :A [])]]]
                                                    []))))
    (is (= {} (:projected (analyze-and-evaluate
                           [[:not (->count-accumulator (->fact-condition :A []) :?n)]]
                           [{:type :A :f1 10 :f2 0}]))))
    (is (= {} (:projected (analyze-and-evaluate
                           [[:not (->count-accumulator (->fact-condition :A []) :?n)]]
                           [])))
        "count emits initial value 0 on empty facts, blocking [:not count]")
    (is (= {{} 1} (:projected (analyze-and-evaluate
                               [[:not (->max-accumulator (->fact-condition :A []) :?m)]]
                               [])))
        "max emits nothing on empty facts, allowing [:not max]"))

  (testing "nested negated conjunction with shared local variable preserves existential scope"
    (let [lhs [[:or
                [:not [:and (->fact-condition :A ['(= ?l f1)]) (->fact-condition :B ['(= ?l f1)])]]
                (->fact-condition :B ['(= ?l f1) '(= 99 ?l)])]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 10 :f2 0}
                                                         {:type :B :f1 20 :f2 0}])]
      (is (= {{} 1} projected))))

  (testing "top-level negated conjunction with shared local variable matches"
    (let [lhs [[:not [:and (->fact-condition :A ['(= ?l f1)]) (->fact-condition :B ['(= ?l f1)])]]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 10 :f2 0}
                                                         {:type :B :f1 20 :f2 0}])]
      (is (= {{} 1} projected))))

  (testing "nested double negation under :or has existence semantics rather than join"
    (let [lhs [[:or [:not [:not (->fact-condition :A [])]] (->fact-condition :B [])]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 1 :f2 0}
                                                         {:type :A :f1 2 :f2 0}])]
      (is (= {{} 1} projected))))

  (testing "complex negation unbound needs are computed recursively per clause"
    (assert-error-reason
     :unbound-variable
     #(ana/analyze-lhs
       {:name "complex-neg-or-unbound"
        :params #{}
        :lhs [[:not [:or (->fact-condition :A ['(= ?x f1)])
                     (->fact-condition :B ['(> f2 ?x)])]]]}))
    (assert-error-reason
     :unbound-variable
     #(ana/analyze-lhs
       {:name "complex-neg-test-and-not-unbound"
        :params #{}
        :lhs [[:not [:and (->test-condition ['(> ?x 5)])
                     [:not (->fact-condition :B ['(= ?x f1)])]]]]}))
    (let [lhs [[:not [:or (->fact-condition :A ['(= ?x f1)])
                      (->fact-condition :B ['(> f2 ?x)])]]
               (->fact-condition :C ['(= ?x f1)])]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :C :f1 10 :f2 0}
                                                         {:type :B :f1 0 :f2 5}])]
      (is (= {{:?x 10} 1} projected))))

  (testing "nested complex negations can be disallowed via option"
    (assert-error-reason
     :nested-complex-negation
     #(ana/analyze-lhs
       {:name "disallow-nested-cn"
        :params #{}
        :lhs [[:or
               [:not [:and (->fact-condition :A ['(= ?l f1)])
                      (->fact-condition :B ['(= ?l f1)])]]
               (->fact-condition :C [])]]}
       {:allow-nested-complex-negations? false}))))

;;; ---------------------------------------------------------------------------
;;; Wait cycles, accumulator roles, and condition validation
;;; ---------------------------------------------------------------------------

(deftest test-wait-cycles-and-accumulator-roles
  (testing "wait cycles report :wait-cycle rather than :unbound-variable"
    (assert-error-reason
     :wait-cycle
     #(ana/analyze-lhs
       {:name "wait-cycle-with-binder"
        :params #{}
        :lhs [[:or (->fact-condition :A ['(= ?x f1) '(= ?k f2)])
               (->fact-condition :B ['(= ?k f2)])]
              (->fact-condition :C ['(= ?x f1) '(> f2 ?k)])]}))
    (assert-error-reason
     :wait-cycle
     #(ana/analyze-lhs
       {:name "wait-cycle-mutual-or"
        :params #{}
        :lhs [[:or (->fact-condition :A ['(= ?x f1) '(= ?y f2)])
               (->fact-condition :B ['(= ?y f2)])]
              [:or (->fact-condition :C ['(= ?y f1) '(= ?x f2)])
               (->fact-condition :D ['(= ?x f2)])]]})))

  (testing "mixed-accumulator :or sharing a variable with another accumulator"
    (assert-error-reason
     :path-dependent-accumulator
     #(ana/analyze-lhs
       {:name "mixed-acc-rejected"
        :params #{}
        :lhs [(->count-accumulator (->fact-condition :D ['(= ?x f1)]) :?m)
              [:or (->count-accumulator (->fact-condition :C ['(= ?x f1)]) :?n)
               (->fact-condition :B ['(= ?x f1)])]]}))

    (let [lhs [(->fact-condition :A ['(= ?x f1)])
               (->count-accumulator (->fact-condition :D ['(= ?x f1)]) :?m)
               [:or (->count-accumulator (->fact-condition :C ['(= ?x f1)]) :?n)
                (->fact-condition :B ['(= ?x f1)])]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 1 :f2 0}
                                                         {:type :B :f1 1 :f2 0}])]
      (is (= {{:?x 1 :?m 0 :?n 0} 1
              {:?x 1 :?m 0} 1}
             projected)
          "accepted when an outer non-accumulator binds ?x on every path")))

  (testing "intra-clause cyclic dependency is rejected without an outer binder and resolved with one"
    (assert-error-reason
     :unbound-variable
     #(ana/analyze-lhs
       {:name "intra-clause-cycle"
        :params #{}
        :lhs [[:or
               [:and
                (->fact-condition :A ['(= ?x f1) '(> f2 ?y)])
                (->fact-condition :B ['(= ?y f1) '(> f2 ?x)])]
               (->fact-condition :C ['(= ?x f1) '(= ?y f2)])]]}))
    (let [lhs [[:or
                [:and
                 (->fact-condition :A ['(= ?x f1) '(> f2 ?y)])
                 (->fact-condition :B ['(= ?y f1) '(> f2 ?x)])]
                (->fact-condition :C ['(= ?x f1) '(= ?y f2)])]
               (->fact-condition :D ['(= ?x f1)])]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :D :f1 1 :f2 0}
                                                         {:type :A :f1 1 :f2 5}
                                                         {:type :B :f1 2 :f2 3}])]
      (is (= {{:?x 1 :?y 2} 1} projected)))))

(deftest test-binding-and-condition-validation
  (testing ":fact-binding referenced inside its own condition constraints is rejected"
    (assert-error-reason
     :self-fact-binding
     #(ana/analyze-lhs
       {:name "self-fact-binding-fact"
        :params #{}
        :lhs [(->fact-condition :A ['(> (:f1 ?t) 100)] :?t)]}))
    (assert-error-reason
     :self-fact-binding
     #(ana/analyze-lhs
       {:name "self-fact-binding-neg"
        :params #{}
        :lhs [[:not (->fact-condition :A ['(> (:f1 ?t) 100)] :?t)]]}))
    (assert-error-reason
     :self-fact-binding
     #(ana/analyze-lhs
       {:name "self-fact-binding-acc-from"
        :params #{}
        :lhs [(->count-accumulator (->fact-condition :A ['(> (:f1 ?t) 100)] :?t) :?n)]})))

  (testing "accumulator :result-binding referenced inside its own :from is rejected"
    (assert-error-reason
     :self-result-binding
     #(ana/analyze-lhs
       {:name "self-result-binding"
        :params #{}
        :lhs [(->count-accumulator (->fact-condition :A ['(not= f1 ?n)]) :?n)]})))

  (testing ":fact-binding on :exists is rejected"
    (assert-error-reason
     :exists-fact-binding
     #(ana/analyze-lhs
       {:name "exists-fact-binding"
        :params #{}
        :lhs [[:exists (->fact-condition :A ['(= ?l f1)] :?t)]]})))

  (testing "negated test with an unbound variable is rejected"
    (assert-error-reason
     :unbound-variable
     #(ana/analyze-lhs
       {:name "not-test-unbound"
        :params #{}
        :lhs [[:not (->test-condition ['(= ?x 1)])]]})))

  (testing "malformed variable-only equality with no associated value is rejected"
    (assert-error-reason
     :malformed-variable-binding
     #(ana/analyze-lhs
       {:name "malformed-var-only-eq"
        :params #{}
        :lhs [(->fact-condition :A ['(= ?x ?y)])]})))

  (testing "empty constraint is treated as a no-op"
    (let [lhs [(->fact-condition :A ['() '(= ?x f1)])]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 1 :f2 0}])]
      (is (= {{:?x 1} 1} projected))))

  (testing ":exists exports its equality group bindings to later tests"
    (let [lhs [(->test-condition ['(= ?x 1)])
               [:exists (->fact-condition :A ['(= ?x f1)])]]
          {:keys [projected]} (analyze-and-evaluate lhs [{:type :A :f1 1 :f2 0}
                                                         {:type :A :f1 1 :f2 2}
                                                         {:type :A :f1 2 :f2 0}])]
      (is (= {{:?x 1} 1} projected)))))
