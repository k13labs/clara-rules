(ns clara.rules.compiler.expr
  "Rule expressions as data: the ?variables they bind and use, strict equivalence for node sharing,
   and the node expression forms the compiler generates from them.

   `->expr-strict-equiv-builder`, the `ExprStrictEquiv` it wraps values in, and
   `default-ignored-meta-keys` are public: they make the values the `:compile-equiv-fn` option
   of `clara.rules/mk-session` takes. Every other var is marked `^:internal`: it is for internal use
   and may change without notice."
  (:require [clara.rules.engine :as eng]
            [clojure.string :as string])
  (:import [clojure.lang IHashEq PersistentHashMap Sorted]
           [java.beans PropertyDescriptor]))

(def default-ignored-meta-keys
  "The metadata keys a comparison skips by default: the source position that the reader and
   `clara.rules/defrule` put on forms and conditions, which differs between otherwise identical
   expressions. `:end-line` and `:end-column` are from readers such as `clojure.tools.reader`. See
   `->expr-strict-equiv-builder` for how the rest of the metadata is compared."
  #{:line :column :end-line :end-column :file})

(declare strict-equiv?)

(defn- get-compared-meta
  "Returns the entries of the metadata map `m` that a comparison counts, or nil when there are
   none."
  [ignored-meta-keys m]
  (when (some? m)
    (-> (reduce dissoc m ignored-meta-keys)
        not-empty)))

(defn- same-meta?
  [ignored-meta-keys a b]
  (let [ma (meta a)
        mb (meta b)]
    ;; Most often both are nil.
    (or (identical? ma mb)
        (strict-equiv? ignored-meta-keys
                       (get-compared-meta ignored-meta-keys ma)
                       (get-compared-meta ignored-meta-keys mb)))))

(defn- same-items?
  "Returns true when the seqables `a` and `b` are equal in number and strictly equivalent pairwise."
  [ignored-meta-keys a b]
  (loop [a (seq a)
         b (seq b)]
    (cond
      (nil? a) (nil? b)
      (nil? b) false
      (strict-equiv? ignored-meta-keys (first a) (first b)) (recur (next a) (next b))
      :else false)))

(defn- find-map-candidate-entry
  "Returns the entry of the map `m` whose key is `=` to `k`, or nil. A sorted `m` holds no key that
   its comparator cannot compare with `k`: the comparator throws for one, as `=` does, e.g. for `k`
   of another type than its keys, or nil."
  [m k]
  (try
    (find m k)
    (catch ClassCastException _
      nil)
    (catch NullPointerException _
      nil)))

(def ^:private absent-set-member
  "What `get-set-candidate-member` returns for a member that a set does not hold, since nil can be
   one."
  (Object.))

(defn- get-set-candidate-member
  "Returns the member of the set `s` that is `=` to `x`, or `absent-set-member`. A sorted `s` holds
   no member that its comparator cannot compare with `x`, see `find-map-candidate-entry`."
  [s x]
  (try
    (get s x absent-set-member)
    (catch ClassCastException _
      absent-set-member)
    (catch NullPointerException _
      absent-set-member)))

(defn- same-entries?
  "Returns true when the maps `a` and `b` have strictly equivalent keys and values. A key of `a` can
   only be strictly equivalent to the one key of `b` that is `=` to it, so a lookup finds the
   candidate."
  [ignored-meta-keys a b]
  (and (= (count a) (count b))
       (every? (fn same-entry? [[k v]]
                 (when-let [b-entry (find-map-candidate-entry b k)]
                   (and (strict-equiv? ignored-meta-keys k (key b-entry))
                        (strict-equiv? ignored-meta-keys v (val b-entry)))))
               a)))

(defn- same-members?
  "Returns true when every member of the set `a` is strictly equivalent to the member of the set `b`
   that is `=` to it."
  [ignored-meta-keys a b]
  (and (= (count a) (count b))
       (every? (fn same-member? [x]
                 (let [b-member (get-set-candidate-member b x)]
                   (and (not (identical? absent-set-member b-member))
                        (strict-equiv? ignored-meta-keys x b-member))))
               a)))

(defn- same-map-kind?
  "Returns true when the maps `a` and `b` are both plain maps, or records of one class."
  [a b]
  (if (record? a)
    (identical? (class a) (class b))
    (not (record? b))))

(defn- same-sort?
  "Returns true when the maps or sets `a` and `b` are both unsorted, or both sorted by `=`
   comparators. A sorted collection orders its contents by its comparator, so it behaves unlike one
   with the same contents sorted otherwise, or unsorted, e.g. as an `:env` value that a condition
   takes the `first` of."
  [a b]
  (if (sorted? a)
    (and (sorted? b)
         ;; clojure.core has no accessor for a sorted collection's comparator.
         (= (Sorted/.comparator a) (Sorted/.comparator b)))
    (not (sorted? b))))

(defn- strict-equiv?
  "Returns true when `a` and `b` are strictly equivalent, as `->expr-strict-equiv-builder`
   describes, with the metadata keys in `ignored-meta-keys` skipped."
  [ignored-meta-keys a b]
  (or (identical? a b)
      (and (same-meta? ignored-meta-keys a b)
           (cond
             (seq? a) (and (seq? b)
                           (same-items? ignored-meta-keys a b))
             (vector? a) (and (vector? b)
                              ;; A map entry is a vector that behaves unlike one, e.g. as an `:env`
                              ;; value passed to `key`, see `same-sort?`.
                              (identical? (map-entry? a) (map-entry? b))
                              (= (count a) (count b))
                              (same-items? ignored-meta-keys a b))
             (map? a) (and (map? b)
                           (same-map-kind? a b)
                           (same-sort? a b)
                           (same-entries? ignored-meta-keys a b))
             (set? a) (and (set? b)
                           (same-sort? a b)
                           (same-members? ignored-meta-keys a b))
             ;; Any other sequential collection, e.g. a `PersistentQueue`, whose `equals` would equate
             ;; it with a vector or a list, and skip the metadata of its items.
             (sequential? a) (and (identical? (class a) (class b))
                                  (same-items? ignored-meta-keys a b))
             ;; Any other value, e.g. a number, by its own `equals`, which within one class keeps
             ;; apart what `=` equates but compiles differently, e.g. `0.0` and `-0.0`, or `1.0M`
             ;; and `1.00M`.
             :else (and (some? a)
                        (some? b)
                        (identical? (class a) (class b))
                        (Object/.equals a b))))))

(deftype ExprStrictEquiv [expr ignored-meta-keys ^int hash-code]
  Object
  (equals [this other]
    (or (identical? this other)
        (and (instance? ExprStrictEquiv other)
             ;; Strictly equivalent values hash alike, so a hash mismatch, as for most values in
             ;; one hash bucket, settles it before a walk.
             (== hash-code (.-hash-code ^ExprStrictEquiv other))
             (= ignored-meta-keys (.-ignored-meta-keys ^ExprStrictEquiv other))
             (strict-equiv? ignored-meta-keys expr (.-expr ^ExprStrictEquiv other)))))
  (hashCode [_] hash-code)
  (toString [_] (pr-str expr))

  IHashEq
  (hasheq [_] hash-code))

(defn ->expr-strict-equiv-builder
  "Returns a `:compile-equiv-fn` that keys by strict equivalence, the default. See
  `clara.rules/mk-session` for what a `:compile-equiv-fn` is called with and returns, and
  `clara.rules.compiler.eval/compile-exprs` for how the keys of expressions are used.

  Clojure's `=` equates expressions that compile differently: `1` and `1N`, `[a b]` and `(a b)`,
  `0.0` and `-0.0`, or a symbol with a type hint and one without. Keying by `=`, e.g. by `:form`
  itself, would share one compiled result between such forms. The returned fn instead wraps the
  map's `:form` in an `ExprStrictEquiv`, ignoring the map's other keys. Java `equals` and Clojure
  `=` compare such wrappers by strict equivalence of what they wrap, and they hash by its `hash`.

  Two values are strictly equivalent when, at every nested level, they are the same kind of value
  (any seq, a vector, a plain map or a record of one class, a set, any other sequential collection
  of one class, else one class), with the same metadata apart from the ignored keys, and equal
  contents. A sorted map or set is strictly equivalent only to one sorted by an `=` comparator, and
  a map entry only to a map entry: unlike the other rules, these are for how a value behaves rather
  than how it compiles, as a node description's `:env` values are passed to its fns as they are. Any
  other value compares by its own `equals`, so a number compares with its class and a regex
  `Pattern` is strictly equivalent only to itself. Strictly equivalent values always hash alike;
  values that only `=` equates may share a hash, and are told apart when compared.

  Metadata is compared as the compiler uses it, not as Clojure `=` does, which skips it entirely.
  After the ignored keys are removed, an empty metadata map counts as no metadata: the compiler
  reads keys such as `:tag` from metadata, and an empty map and nil give it the same answer. Telling
  apart forms that compile alike only loses sharing.

  Wrapping computes the hash once, and Clojure collections cache theirs, so wrapping a value again
  costs little. Wrappers from builders with different ignored keys are never equal.

  Options: * `:ignored-meta-keys` - the metadata keys a comparison skips,
  `default-ignored-meta-keys` when not given."
  ([]
   (->expr-strict-equiv-builder {}))
  ([{:keys [ignored-meta-keys]
     :or {ignored-meta-keys default-ignored-meta-keys}}]
   (let [ignored-meta-keys (set ignored-meta-keys)]
     (fn ->expr-strict-equiv [{:keys [form]}]
       (ExprStrictEquiv. form ignored-meta-keys (hash form))))))

(defn ^:internal unwrap-expr-strict-equiv
  "Returns the expression, or data holding expressions, that `expr-strict-equiv` wraps."
  [^ExprStrictEquiv expr-strict-equiv]
  (.-expr expr-strict-equiv))

(def ^:internal default-compile-equiv-fn
  "The `:compile-equiv-fn` when none is given: wraps a `:form` in an `ExprStrictEquiv` with the
   default ignored metadata keys."
  (->expr-strict-equiv-builder))

(defn ^:internal get-compile-equiv-fn
  "Returns the `:compile-equiv-fn` of `opts`, or `default-compile-equiv-fn`."
  [opts]
  (:compile-equiv-fn opts default-compile-equiv-fn))

(defn ^:internal ->sharing-key
  "Returns what `compile-equiv-fn`, a `:compile-equiv-fn`, returns for `form`: the value
   compared to decide what `form` shares with, or nil when it shares with nothing."
  [compile-equiv-fn form]
  (compile-equiv-fn {:form form}))

(defn- keys-only-destructuring?
  "Returns true when a condition's fact `destructured-fact` form is a map of `:keys`, a vector of
  symbols, and optionally `:as`, a simple symbol, and nothing else."
  [destructured-fact]
  (and (map? destructured-fact)
       (vector? (:keys destructured-fact))
       (every? #{:keys :as} (keys destructured-fact))
       (every? symbol? (:keys destructured-fact))
       (or (not (contains? destructured-fact :as))
           (simple-symbol? (:as destructured-fact)))))

(defn ^:internal ->nested-let-forms
  "Returns `body` inside nested lets that bind `bindings`, a flat vector of locals and inits, in
  order. Returns `body` alone when there are no bindings.

  Each run of pairs whose locals are simple symbols becomes one `let*`. Any other pair keeps a
  `clojure.core/let` of its own. Such a pair binds a destructuring form, such as a `:pattern` scope
  entry.

  See: `destructured-fact->locals`"
  [bindings body]
  (let [simple-target? (comp simple-symbol? first)]
    (->> bindings
         (partition 2)
         (partition-by simple-target?)
         reverse
         (reduce (fn wrap-in-let [inner pairs]
                   (list (if (simple-target? (first pairs)) 'let* `let)
                         (into [] cat pairs)
                         inner))
                 body))))

(defn ^:internal is-variable?
  "Returns true if the given expression is a variable (a symbol prefixed by ?)"
  [expr]
  (and (symbol? expr)
       (.startsWith (name expr) "?")))

(defn- get-field-accessors
  "Given a clojure.lang.IRecord subclass, returns a map of field name to a
   symbol representing the function used to access it."
  [cls]
  (into {}
        (for [field-name (clojure.lang.Reflector/invokeStaticMethod ^Class cls
                                                                    "getBasis"
                                                                    ^Object/1 (make-array Object 0))]
          ;; Do not preserve the metadata on the field names returned from
          ;; IRecord.getBasis() since it may not be safe to eval this metadata
          ;; in other contexts.  This mostly applies to :tag metadata that may
          ;; be unqualified class names symbols at this point.
          [(with-meta field-name {}) (symbol (str ".-" field-name))])))

(defn- get-bean-accessors
  "Returns a map of bean property name to a symbol representing the function used to access it."
  [cls]
  (into {}
        ;; Iterate through the bean properties, returning tuples and the corresponding methods.
        (for [^PropertyDescriptor property (seq (.. java.beans.Introspector
                                                    (getBeanInfo cls)
                                                    (getPropertyDescriptors)))
              :let [read-method (.getReadMethod property)]
              ;; In the event that there the class has an indexed property without a basic accessor we will simply skip
              ;; the accessor as we will not know how to retrieve the value. see https://github.com/cerner/clara-rules/issues/446
              :when read-method]
          [(symbol (string/replace (.getName property) #"_" "-")) ; Replace underscore with idiomatic dash.
           (symbol (str "." (.getName read-method)))])))

(defn- effective-type*
  [type]
  (if (symbol? type)
    (clojure.lang.RT/classForName ^String (name type))
    type))

(def ^:internal effective-type
  "Returns the class a fact type symbol names, else the type. Memoized."
  (memoize effective-type*))

(defn- get-fields*
  "Returns a map of field name to a symbol representing the function used to access it."
  [type]
  (let [type (effective-type type)]
    (cond
      (isa? type clojure.lang.IRecord) (get-field-accessors type)
      (class? type) (get-bean-accessors type) ; Treat unrecognized classes as beans.
      :else [])))

(def ^:private get-fields
  "Returns a map of a fact type's field names to their accessor symbols. Memoized."
  (memoize get-fields*))

(defn ^:internal equality-expression? [expression]
  (let [qualify-when-sym #(when-let [resolved (and (symbol? %)
                                                   (resolve %))]
                            (and (var? resolved)
                                 (symbol (-> resolved meta :ns ns-name name)
                                         (-> resolved meta :name name))))
        op (first expression)]
    ;; Check for unqualified = or == to support original Clara unification
    ;; syntax where clojure.core/== was supposed to be excluded explicitly.
    (boolean (or (#{'= '== 'clojure.core/= 'clojure.core/==} op)
                 (#{'clojure.core/= 'clojure.core/==} (qualify-when-sym op))))))

(defn- reduce-leaves
  "Reduces `f` over the leaves of `form`, every value at any depth within it that is not a
   collection, in the order `(tree-seq coll? seq form)` visits them. `form` itself is its only leaf
   when it is not a collection.

   The compiler walks every constraint and RHS several times per build. A walk by `tree-seq` and
   `filter` allocates a lazy seq at each step and costs several times as much."
  [f init form]
  (if (coll? form)
    (reduce (fn reduce-leaves-of-item [acc item]
              (reduce-leaves f acc item))
            init
            ;; By its seq, so the order is the one `tree-seq` takes.
            (seq form))
    (f init form)))

(defn ^:internal flatten-expression
  "Returns the leaves of `expression` as a seq, see `reduce-leaves`. Realized."
  [expression]
  (->> expression
       (reduce-leaves conj! (transient []))
       persistent!
       sequence))

(defn- collect-variables
  [transform-fn expression]
  (->> expression
       (reduce-leaves (fn add-variable [variables leaf]
                        (if (is-variable? leaf)
                          (conj! variables (transform-fn leaf))
                          variables))
                      (transient #{}))
       persistent!))

(defn ^:internal variables-as-keywords
  "Returns the set of the ?variables in `expression`, as keywords."
  [expression]
  (collect-variables keyword expression))

(defn ^:internal field-name->accessors-used
  "Returns the entries of `get-fields` for `type` whose field names `constraints` use."
  [type constraints]
  (let [field-name->accessor (get-fields type)]
    ;; A type with no fields, such as a keyword type, needs no walk.
    (if (empty? field-name->accessor)
      {}
      (let [fields-used (->> constraints
                             (reduce-leaves (fn add-field [fields-used leaf]
                                              (if (contains? field-name->accessor leaf)
                                                (conj! fields-used leaf)
                                                fields-used))
                                            (transient #{}))
                             persistent!)]
        ;; In `field-name->accessor`'s order, which sets the order of the bindings generated forms
        ;; make.
        (into {}
              (filter (comp fields-used key))
              field-name->accessor)))))

(defn- add-meta
  "Helper function to add metadata."
  [fact-symbol fact-type]
  (let [fact-type (if (symbol? fact-type)
                    (try
                      (resolve fact-type)
                      (catch Exception _e
                        ;; We shouldn't have to worry about exceptions being thrown here according
                        ;; to `resolve`s docs.
                        ;; However, due to http://dev.clojure.org/jira/browse/CLJ-1403 being open
                        ;; still, it is safer to catch any exceptions thrown.
                        fact-type))
                    fact-type)]
    (if (class? fact-type)
      (->> (Class/.getName fact-type)
           symbol
           (vary-meta fact-symbol assoc :tag))
      fact-symbol)))

(defn ^:internal mk-node-fn-name
  "Returns the name of a generated node fn: the abbreviation of `node-type` and `fn-type`, e.g.
   `AN-AE`. Throws for an unknown `node-type`."
  [node-type node-id fn-type]
  (if-let [abbreviated-node-type (get eng/node-type->abbreviated-type node-type)]
    (symbol (str abbreviated-node-type "-" fn-type))
    (throw (ex-info "Unrecognized node type"
                    {:node-type node-type
                     :node-id node-id
                     :fn-type fn-type}))))

(def ^:private fact-source
  "The source of a local bound to the fact itself: the empty path into the fact."
  {:kind :fact-path
   :fact-path []})

(defn- source->form
  "Returns the form that evaluates to the value of `source`, the source of a scope entry. It reads
  one of the params of a generated fn: `?__env__`, `?__fact__`, `?__element-bindings__`,
  `?__token__`, or the `?__token-bindings__` local.

  A `:fact-path` looks up each of its keys in turn, starting from the fact. A keyword key is looked
  up by invoking it, any other key by `clojure.core/get`.

  See: `->alpha-expr-analysis` for the kinds of sources."
  [{:keys [kind] :as source}]
  (case kind
    :env-key (list (:env-key source) '?__env__)
    :fact-path (reduce (fn add-key-lookup [form k]
                         (if (keyword? k)
                           (list k form)
                           (list `get form k)))
                       '?__fact__
                       (:fact-path source))
    :fact-field (list (:accessor source) '?__fact__)
    :element-binding-key (list (:element-binding-key source) '?__element-bindings__)
    :token-bindings (list :bindings '?__token__)
    :token-binding-key (list (:token-binding-key source) '?__token-bindings__)))

(defn- scope->let-bindings
  "Returns the `let*` bindings, a flat vector of locals and inits, that bind the entries of `scope`
  in order. A `:pattern` entry binds its destructuring form, which `->nested-let-forms` puts in a
  `clojure.core/let` of its own.

  See: `->alpha-expr-analysis` for scope entries."
  [scope]
  (into []
        (mapcat (fn [{:keys [local pattern source]}]
                  [(or local pattern) (source->form source)]))
        scope))

(defn- ->key-lookup-locals
  "Returns a scope entry for each key of `ks`. Each entry binds a local named by the key's name to
  the value under the keyword of that name. `source-kind` names the map that holds the value, such
  as `:env-key` for the env. The source holds the keyword under `source-kind` too.

  The local and the keyword take the key's name alone, as `{:keys [...]}` destructuring of
  `(symbol (name k))` did. So a key may be a keyword or a symbol. A simple keyword, the usual key, is
  its own lookup, so only other keys pay to intern a keyword."
  [source-kind ks]
  (into []
        (map (fn [k]
               (let [lookup (if (simple-keyword? k)
                              k
                              (keyword (name k)))]
                 {:local (symbol (name lookup))
                  :source {:kind source-kind
                           source-kind lookup}})))
        ks))

(defn- ->env-locals
  "Returns the scope entries that bind a local for each key of `env`, the production's env."
  [env]
  (->key-lookup-locals :env-key (keys env)))

(defn- ->token-binding-locals
  "Returns the scope entries that bind a local for each of `binding-keys` to its value in the
  `:bindings` of `?__token__`. The first entry binds those bindings to `?__token-bindings__`.
  Returns an empty vector when there are no `binding-keys`."
  [binding-keys]
  (if (seq binding-keys)
    (into [{:local '?__token-bindings__
            :source {:kind :token-bindings}}]
          (->key-lookup-locals :token-binding-key binding-keys))
    []))

(defn- destructured-fact->locals
  "Returns the scope entries that a condition's fact destructuring form `destructured-fact` binds
  from the fact.

  A `destructured-map` is unrolled if both `:unroll-fact-destructuring` (from `compile-expr-opts`)
  and `keys-only-destructuring?` are true:

  * The `:as` local comes first, bound to the fact.

  * Each key's local follows, bound to the fact's value under the key. A key `ns/k` binds the local
  `k` to the value under `:ns/k`. A key's local shadows an `:as` local of the same name, as in
  `clojure.core/destructure`.

  Each local keeps its metadata, such as a type hint. Unrolling assumes the fact is a map. Unlike
  `clojure.core/destructure`, it does not convert a fact that is a seq to a map.

  A simple symbol is a local bound to the fact. Any other `destructured-fact` is a `:pattern` entry
  bound to the fact.

  Each local's source is a `:fact-path`.

  See:

  * `->alpha-expr-analysis` for scope entries and sources.

  * `clara.rules.compiler/->compile-expr-opts` for `compile-expr-opts`."
  [destructured-fact {:keys [unroll-fact-destructuring] :as _compile-expr-opts}]
  (cond
    (and unroll-fact-destructuring
         (keys-only-destructuring? destructured-fact))
    (let [{ks :keys as-sym :as} destructured-fact]
      (into (if as-sym
              [{:local as-sym
                :source fact-source}]
              [])
            (map (fn [k]
                   {:local (if (simple-symbol? k)
                             k
                             (-> (name k)
                                 symbol
                                 (with-meta (meta k))))
                    :source {:kind :fact-path
                             :fact-path [(keyword (namespace k) (name k))]}}))
            ks))

    (simple-symbol? destructured-fact)
    [{:local destructured-fact
      :source fact-source}]

    :else
    [{:pattern destructured-fact
      :source fact-source}]))

(defn- ->fact-locals
  "Returns the scope entries that the alpha or join filter `expr-input` binds from its fact.

  With the condition's `destructured-fact` they are its `destructured-fact->locals`. Else `this` is
  bound to the fact. Each field of the fact type `type` that the constraints use is then bound by
  its accessor, a record field, or bean property accessor.

  For scope entries and sources, see: `->alpha-expr-analysis`"
  [{:keys [type destructured-fact constraints] :as _expr-input}
   compile-expr-opts]
  (if destructured-fact
    (destructured-fact->locals destructured-fact compile-expr-opts)
    (->> constraints
         (field-name->accessors-used type)
         (into [{:local 'this
                 :source fact-source}]
               (map (fn [[field-name accessor]]
                      {:local field-name
                       :source {:kind :fact-field
                                :accessor accessor}}))))))

(defn- resolve-value-source
  "Returns the source of `value`, a value that a unification binds its variables to.

  `enclosing-scope` is the scope that encloses the unification, a vector of entries, innermost last.
  It is the analysis's scope entries, then a local for each variable that the constraints before
  the unification bind.

  A symbol is looked up in `enclosing-scope` from the innermost entry out. The first entry that may bind it
  decides its source:

  * A local of its name gives the symbol that local's source.

  * A `:pattern` gives the symbol the source `{:kind :unknown}`. The pattern's locals are not known,
    so it may bind the symbol.

  Any other value has the source `{:kind :expr}`, since evaluating it runs code. That includes a
  literal, a call, and a symbol that no entry binds, such as a var."
  [enclosing-scope value]
  (or (when (symbol? value)
        (some (fn [{:keys [local pattern source]}]
                (cond
                  pattern {:kind :unknown}
                  (= value local) source))
              (rseq enclosing-scope)))
      {:kind :expr}))

(defn- classify-constraint
  "Syntactically classifies `constraint` against `bound-variables`, the set of ?variable symbols
  already bound before `constraint`:

  * `{:kind :unification :variables [...] :value-forms [...]}` - a top-level equality, see
    `equality-expression?`, binding one or more unbound ?variables to `:value-forms`.

  * `{:kind :empty}` - an empty constraint, which checks nothing.

  * `{:kind :check}` - any other constraint, including an equality whose ?variables are all already
    in `bound-variables`.

  Throws `ex-info` with `:reason :malformed-variable-binding` for a unification with no value forms,
  e.g. `(= ?a ?b)` with neither bound."
  [constraint bound-variables]
  (let [variables (when (and (seq? constraint) (equality-expression? constraint))
                    (into []
                          (comp (filter is-variable?)
                                (remove bound-variables)
                                (distinct))
                          (rest constraint)))]
    (cond
      (seq variables)
      (let [variable-set (set variables)
            value-forms (into [] (remove variable-set) (rest constraint))]
        (when (empty? value-forms)
          (throw (ex-info (format "Malformed variable binding for %s. No associated value."
                                  variables)
                          {:reason :malformed-variable-binding
                           :variables (mapv keyword variables)})))
        {:kind :unification
         :variables variables
         :value-forms value-forms})

      (empty? constraint)
      {:kind :empty}

      :else
      {:kind :check})))

(defn- ->analyzed-constraint
  "Returns the analysis of `constraint`, a map of `:form`, the constraint itself, and `:kind`,
  extending `classify-constraint` with each unification value's `:source` from `enclosing-scope`.

  See: `classify-constraint`, `resolve-value-source`."
  [{:keys [bound-variables enclosing-scope]} constraint]
  (let [{:keys [kind variables value-forms]} (classify-constraint constraint bound-variables)]
    (if (= :unification kind)
      {:form constraint
       :kind :unification
       :variables variables
       :values (mapv (fn [value]
                       {:form value
                        :source (resolve-value-source enclosing-scope value)})
                     value-forms)}
      {:form constraint
       :kind kind})))

(defn- put-output-entry
  "Returns `output` with `entry` in place of the entry of its `:variable-key`, or added last when it
  has none."
  [output {:keys [variable-key] :as entry}]
  (if-let [index (->> output
                      (keep-indexed (fn [index other-entry]
                                      (when (= variable-key (:variable-key other-entry))
                                        index)))
                      first)]
    (assoc output index entry)
    (conj output entry)))

(defn- add-analyzed-constraint
  "Returns `acc`, the state of `->constraints-analysis` as it reduces the constraints in order, with
  `constraint` analyzed, see `->analyzed-constraint`.

  A unification's variables are bound for the constraints after it:

  * They join `:bound-variables`, so a later equality only compares them.

  * Their locals join `:enclosing-scope`, innermost, with the source of the first value. So a
    local of a variable shadows an entry of its name for the constraints after it.

  * Each replaces or adds its entry in `:output`."
  [acc constraint]
  (let [{:keys [kind variables values] :as analyzed-constraint} (->analyzed-constraint acc
                                                                                       constraint)
        acc (update acc :constraints conj analyzed-constraint)]
    (if (= :unification kind)
      (let [source (:source (first values))]
        (reduce (fn bind-variable [acc variable]
                  (-> acc
                      (update :bound-variables conj variable)
                      (update :enclosing-scope conj {:local variable
                                                     :source source})
                      (update :output put-output-entry {:variable-key (keyword variable)
                                                        :form variable
                                                        :source source})))
                acc
                variables))
      acc)))

(defn- ->constraints-analysis
  "Returns the `:constraints` and `:output` of an analysis, see `->alpha-expr-analysis`, for
  `constraints` in order.

  * `scope` - the scope entries in scope for the first constraint.

  * `bound-variables` - the set of ?variables bound before the first constraint, such as a join's
    ancestor bindings. A constraint only compares them, and does not bind them again. See:
    https://github.com/cerner/clara-rules/issues/417

  * `output` - the output entries before the first constraint."
  [{:keys [scope constraints bound-variables output]}]
  (-> (reduce add-analyzed-constraint
              {:bound-variables bound-variables
               :enclosing-scope scope
               :constraints []
               :output output}
              constraints)
      (select-keys [:constraints :output])))

(defn- ->alpha-expr-analysis
  "Returns the analysis of `alpha-expr-input`, which both the alpha node's form and its expr spec
  are rendered from. Neither makes a decision of its own about scope or order. It is a map of:

  * `:scope` - a vector of the entries the fn binds before its constraints, in order. An entry is
  `{:local sym :source source}`, or `{:pattern form :source source}` for a destructuring form whose
  locals are not known. The env's keys come first, then the fact's locals, so a fact local shadows
  an env key.

  * `:constraints` - a vector of the analysis of each constraint, in order, see
  `->analyzed-constraint`.

  * `:output` - a vector of what the fn returns when the fact meets the constraints: the binding of
  each variable. An entry is `{:variable-key k :form form :source source}`, with `:form` the local
  or param that holds its value. The fact binding comes first, under `result-binding`. A variable
  that a constraint binds follows. When it is the fact binding's variable, it replaces that entry.

  A source says where a value comes from:

  * `{:kind :env-key :env-key k}` - the env's value under the keyword `k`.

  * `{:kind :fact-path :fact-path path}` - the value found by looking up each key of `path` in turn,
  starting from the fact. An empty path is the fact itself.

  * `{:kind :fact-field :accessor sym}` - a field of the fact, read by its accessor.

  * `{:kind :unknown}` and `{:kind :expr}` - only for a value, see `resolve-value-source`.

  A join filter's analysis adds sources for its other params, see `->join-filter-expr-analysis`.

  See:

  * `->alpha-node-expr` for `alpha-expr-input`.

  * `clara.rules.compiler/->compile-expr-opts` for `compile-expr-opts`."
  [{:keys [constraints result-binding env] :as alpha-expr-input}
   compile-expr-opts]
  (let [scope (into (->env-locals env)
                    (->fact-locals alpha-expr-input compile-expr-opts))]
    (into {:scope scope}
          (->constraints-analysis {:scope scope
                                   :constraints constraints
                                   :bound-variables #{}
                                   :output (if result-binding
                                             [{:variable-key result-binding
                                               :form '?__fact__
                                               :source fact-source}]
                                             [])}))))

(defn- constraints->form
  "Returns the form that runs the analyzed `constraints` in order around `body`, or nil when one
  fails. A unification binds its variables with `let*`, and an `if` checks that its values are equal
  when it has more than one. A check is an `if`. An empty constraint adds nothing.

  See: `->analyzed-constraint`"
  [constraints body]
  (reduce (fn wrap-in-constraint [inner {:keys [form kind variables values]}]
            (case kind
              :empty inner
              :check `(if ~form ~inner nil)
              :unification (let [value-forms (mapv :form values)
                                 first-value (first value-forms)]
                             ;; Each variable is bound to the first value. Any other values are then
                             ;; checked equal to it, so which value is bound does not matter.
                             `(let* [~@(mapcat (fn [variable] [variable first-value]) variables)]
                                ~(if (next value-forms)
                                   `(if ~(cons '= value-forms) ~inner nil)
                                   inner)))))
          body
          (rseq constraints)))

(defn- output->form
  "Returns the map literal of the analyzed `output`: each entry's variable key to its `:form`."
  [output]
  (into {}
        (map (juxt :variable-key :form))
        output))

(defn- alpha-expr-analysis->form
  "Returns the form of the alpha node fn rendered from `alpha-expr-analysis`. It binds the `:scope`,
  runs the `:constraints`, and returns the `:output` as a map. `alpha-expr-input` gives only the
  fact type, which hints the fact param, and the node id, which names the fn.

  See:

  * `->alpha-expr-analysis` for `alpha-expr-analysis`.

  * `->alpha-node-expr` for `alpha-expr-input`."
  [{:keys [type node-id] :as _alpha-expr-input}
   {:keys [scope constraints output] :as _alpha-expr-analysis}]
  `(fn* ~(mk-node-fn-name "AlphaNode" node-id "AE")
        [~(add-meta '?__fact__ type)
         ~'?__env__]
        ~(->nested-let-forms (scope->let-bindings scope)
                             (constraints->form constraints (output->form output)))))

(defn- binds-only?
  "Returns true when `analyzed-constraint` checks nothing: it is empty, or a unification with one
  value."
  [{:keys [kind values] :as _analyzed-constraint}]
  (case kind
    :empty true
    :unification (= 1 (count values))
    :check false))

(defn- alpha-expr-analysis->expr-spec
  "Returns the fact lookup bindings expr spec rendered from `alpha-expr-analysis`, when its fn needs
  no eval. Else nil.

  The fn needs no eval when its constraints check nothing and its whole output comes from fact
  paths. Then it only returns the `:output`. The spec's `:bindings` map each variable key of the
  `:output` to its fact path. The fn skips the `:scope` and the `:constraints`.

  For example, for these conditions:

  * `[:a]`, `[?a <- :a]`, or any other condition with no constraints, such as `[:a [[x y]]]`, get a
    spec. Nothing uses the fact destructuring's locals, so the spec skips it. That makes the spec
    slightly more permissive than the form. A fact the form would fail to destructure, e.g. a
    record for `[[x y]]`, does not throw.

  * `[:a [{:keys [v]}] (= ?v v) (= ?w ?v)]` gets one when the `:unroll-fact-destructuring` of
    `compile-expr-opts` is true. Both `?v` and `?w` are bound to the path `[:v]`. When it is false,
    the destructuring is a `:pattern`, so the source of `v` is unknown.

  * `[:a [{:keys [v]}] (= ?v v) (pos? v)]` does not, since `(pos? v)` is a check.

  * `[:a [{:keys [v]}] (= ?v limit)]` does not, when `limit` is an env key or a var.

  * `[Rec (= ?f f)]` does not, since a record field `f` is read by its accessor.

  See:

  * `->alpha-expr-analysis` for `alpha-expr-analysis`.

  * `->fact-lookup-bindings-fn` for the fn the spec describes.

  * `clara.rules.schema/expr-spec?`"
  [{:keys [constraints output] :as _alpha-expr-analysis}]
  (when (and (every? binds-only? constraints)
             (every? (comp #{:fact-path} :kind :source) output))
    ;; A symbol for the kind, so a version that predates expr specs fails to eval it, see
    ;; `clara.rules.schema/expr-spec?`.
    {:clara.rules.compiler/expr-spec 'clara.rules.compiler.expr-spec-kind/fact-lookup-bindings
     :bindings (into {}
                     (map (fn [{:keys [variable-key source]}]
                            [variable-key (:fact-path source)]))
                     output)}))

(defn ^:internal ->alpha-node-expr
  "Returns the node expression of the alpha node that `alpha-expr-input` describes. It is the
  node's expr spec when its fn needs no eval, else the form of its fn. Both are rendered from one
  analysis.

  The fn takes the fact and the env. It returns the bindings that `constraints` make, with the fact
  under `result-binding` when given. It returns nil when the fact fails a constraint.
  `alpha-expr-input` is a map of:

  * `:type` - the condition's fact type.

  * `:node-id` - the alpha node's id.

  * `:destructured-fact` - the condition's first `:args`, optional.

  * `:constraints` - the condition's constraints.

  * `:result-binding` - the variable the condition binds the fact to, optional.

  * `:env` - the production's env, whose keys are bound by name.

  See:

  * `->alpha-expr-analysis`, `alpha-expr-analysis->expr-spec`, and `alpha-expr-analysis->form`.

  * `clara.rules.compiler/->compile-expr-opts` for `compile-expr-opts`."
  [alpha-expr-input compile-expr-opts]
  (let [alpha-expr-analysis (->alpha-expr-analysis alpha-expr-input compile-expr-opts)]
    (or (alpha-expr-analysis->expr-spec alpha-expr-analysis)
        (alpha-expr-analysis->form alpha-expr-input alpha-expr-analysis))))

(defn- fact-key->lookup-fn
  "Returns the fn that looks up the key `k` in a value: the keyword itself, else by
  `clojure.core/get`."
  [k]
  (if (keyword? k)
    k
    (fn get-fact-key [x]
      (get x k))))

(defn- fact-path->lookup-fn
  "Returns the fn that looks up each key of `fact-path` in turn, starting from the fact it is
  called with. An empty path returns the fact."
  [fact-path]
  (case (count fact-path)
    0 identity
    1 (fact-key->lookup-fn (first fact-path))
    (let [lookup-fns (mapv fact-key->lookup-fn fact-path)]
      (fn lookup-fact-path [fact]
        (reduce (fn lookup-fact-key [x lookup-fn]
                  (lookup-fn x))
                fact
                lookup-fns)))))

(defn ^:internal ->fact-lookup-bindings-fn
  "Returns the alpha node fn, of a fact and the env, that the fact lookup bindings expr spec
  `expr-spec` describes. Its `:bindings` map each variable key to a fact path. The fn returns a map
  of each variable key to the value found by looking up each key of its path in turn, starting
  from the fact. An empty path binds the fact itself. A keyword key is looked up by invoking it, as
  a generated form does, and any other key by `clojure.core/get`. The fn never returns nil, since
  the condition has no check.

  Up to 8 bindings, each count gets a fn of its own that builds its map as a literal, with no loop.
  8 entries are the most that a map literal builds as an array map. More are added in a loop to a
  transient hash map, the kind of map a map literal of that many entries builds. Starting from a
  hash map skips the copy that a transient array map makes when it grows past 8 entries.

  Each fn's name starts with the `AN-AE` of the alpha node fn forms that `->alpha-node-expr`
  generates. So stack traces name the node type as they do for a generated form."
  [{:keys [bindings] :as _expr-spec}]
  (let [entries (into []
                      (map (fn [[variable-key fact-path]]
                             [variable-key (fact-path->lookup-fn fact-path)]))
                      bindings)
        [[v1 f1] [v2 f2] [v3 f3] [v4 f4] [v5 f5] [v6 f6] [v7 f7] [v8 f8]] entries]
    (case (count entries)
      0 (fn AN-AE-fact-lookup-bindings-0 [_fact _env]
          {})
      1 (fn AN-AE-fact-lookup-bindings-1 [fact _env]
          {v1 (f1 fact)})
      2 (fn AN-AE-fact-lookup-bindings-2 [fact _env]
          {v1 (f1 fact) v2 (f2 fact)})
      3 (fn AN-AE-fact-lookup-bindings-3 [fact _env]
          {v1 (f1 fact) v2 (f2 fact) v3 (f3 fact)})
      4 (fn AN-AE-fact-lookup-bindings-4 [fact _env]
          {v1 (f1 fact) v2 (f2 fact) v3 (f3 fact) v4 (f4 fact)})
      5 (fn AN-AE-fact-lookup-bindings-5 [fact _env]
          {v1 (f1 fact) v2 (f2 fact) v3 (f3 fact) v4 (f4 fact) v5 (f5 fact)})
      6 (fn AN-AE-fact-lookup-bindings-6 [fact _env]
          {v1 (f1 fact) v2 (f2 fact) v3 (f3 fact) v4 (f4 fact) v5 (f5 fact) v6 (f6 fact)})
      7 (fn AN-AE-fact-lookup-bindings-7 [fact _env]
          {v1 (f1 fact) v2 (f2 fact) v3 (f3 fact) v4 (f4 fact) v5 (f5 fact) v6 (f6 fact)
           v7 (f7 fact)})
      8 (fn AN-AE-fact-lookup-bindings-8 [fact _env]
          {v1 (f1 fact) v2 (f2 fact) v3 (f3 fact) v4 (f4 fact) v5 (f5 fact) v6 (f6 fact)
           v7 (f7 fact) v8 (f8 fact)})
      (let [variable-keys (mapv first entries)
            lookup-fns (mapv second entries)
            entry-count (count entries)]
        (fn AN-AE-fact-lookup-bindings-n [fact _env]
          (loop [i 0
                 bindings (transient PersistentHashMap/EMPTY)]
            (if (< i entry-count)
              (recur (inc i)
                     (assoc! bindings (nth variable-keys i) ((nth lookup-fns i) fact)))
              (persistent! bindings))))))))

(defn ^:internal ->test-expr-form
  "Returns the form of a test node's fn, of a token and the env. The fn returns whether every one of
  `constraints` holds. The env's keys and the token's bindings that the constraints use are bound
  by name, the bindings last. So a binding shadows an env key of the same name.
  `test-expr-input` is a map of:

  * `:node-id` - the test node's id.

  * `:constraints` - the test condition's constraints.

  * `:env` - the production's env."
  [{:keys [node-id constraints env] :as _test-expr-input}]
  (let [binding-keys (variables-as-keywords constraints)
        fn-name (mk-node-fn-name "TestNode" node-id "TE")]
    ;; exceedingly unlikely that we'd have a test node without bound variables to be tested,
    ;; however since the contract is that of arbitrary clojure there is nothing preventing users
    ;; from defining tests that look outside the Session here. In such event, those without bound variables,
    ;; we can avoid the bindings entirely.
    `(fn* ~fn-name [~'?__token__ ~'?__env__]
          ~(-> (->env-locals env)
               (into (->token-binding-locals binding-keys))
               scope->let-bindings
               (->nested-let-forms `(and ~@constraints))))))

(defn ^:internal ->action-expr-form
  "Returns the form of an RHS fn, `(fn* action-name [?__token__ ?__env__] body)`. The body runs
  `rhs`. The env's keys and the token's bindings in `binding-keys` that `rhs` uses are bound by
  name, the bindings last. So a binding shadows an env key of the same name, as in a test.

  `clara.rules/defrule` splices the params and body into an arity of the rule's var, so that shape
  is relied on. `action-expr-input` is a map of:

  * `:action-name` - the fn's name.

  * `:binding-keys` - the variables, as keywords, that the production's LHS binds.

  * `:rhs` - the production's RHS form.

  * `:env` - the production's env."
  [{:keys [action-name binding-keys rhs env] :as _action-expr-input}]
  (let [;; Avoid creating let bindings in the compile code that aren't actually used in the body.
        ;; The bindings only exist in the scope of the RHS body, not in any code called by it,
        ;; so this scanning strategy will detect all possible uses of binding variables in the RHS.
        ;; Note that some strategies with macros could introduce bindings, but these aren't something
        ;; we're trying to support.  If necessary a user could macroexpand their RHS code manually before
        ;; providing it to Clara.
        rhs-bindings-used (variables-as-keywords rhs)
        token-binding-keys (sequence
                            (filter rhs-bindings-used)
                            binding-keys)]
    ;; similar to test nodes, nothing in the contract of an RHS enforces that bound variables must be used.
    ;; similarly we will not bind anything in this event, and thus the let block would be superfluous.
    `(fn* ~action-name [~'?__token__ ~'?__env__]
          ~(-> (->env-locals env)
               (into (->token-binding-locals token-binding-keys))
               scope->let-bindings
               (->nested-let-forms rhs)))))

(defn ^:internal ->accum-expr-form
  "Returns the form of the fn that builds an accumulator node's accumulator. The fn takes the env
  and returns the value of the `accum` expression, with the env's keys bound by name.
  `accum-expr-input` is a map of:

  * `:node-id` - the accumulator node's id.

  * `:node-type` - the node's type, a key of `eng/node-type->abbreviated-type`.

  * `:accum` - the accumulator expression.

  * `:env` - the production's env."
  [{:keys [node-id node-type accum env] :as _accum-expr-input}]
  (let [;; AccE will stand for AccumExpr
        fn-name (mk-node-fn-name node-type node-id "AccE")]
    `(fn* ~fn-name [~'?__env__]
          ~(->nested-let-forms (scope->let-bindings (->env-locals env))
                               accum))))

(defn- ->join-filter-expr-analysis
  "Returns the analysis of `join-filter-expr-input`, which the join filter's form is rendered from.
  It is a map of `:scope`, `:constraints`, and `:output`, as an alpha expr analysis is. The `:scope`
  binds, in order:

  * The env's keys.

  * The fact's locals.

  * The variables of the fact's `element-bindings` from the source:

  `{:kind :element-binding-key :element-binding-key k}`

  * The token's bindings that the constraints use, but for `element-bindings`. The `:bindings` of
  the token are bound to `?__token-bindings__` first, from the source `{:kind :token-bindings}`.
  Each binding is then bound from the source:

  `{:kind :token-binding-key :token-binding-key k}`

  The constraints only compare the variables of `ancestor-bindings`. The `:output` holds only the
  variables the constraints bind.

  See:

  * `->alpha-expr-analysis` for the shape of an analysis.

  * `->join-filter-expr-form` for `join-filter-expr-input`."
  [{:keys [constraints ancestor-bindings element-bindings env] :as join-filter-expr-input}
   compile-expr-opts]
  (let [;; The bindings used in the join filter expression that are pulled from the token: the
        ;; bindings in the constraints, but for the element bindings of this condition.
        token-binding-keys (remove element-bindings (variables-as-keywords constraints))
        scope (into (->env-locals env)
                    cat
                    [(->fact-locals join-filter-expr-input compile-expr-opts)
                     (->key-lookup-locals :element-binding-key element-bindings)
                     (->token-binding-locals token-binding-keys)])]
    (into {:scope scope}
          (->constraints-analysis {:scope scope
                                   :constraints constraints
                                   :bound-variables (into #{}
                                                          (map (comp symbol name keyword))
                                                          ancestor-bindings)
                                   :output []}))))

(defn- join-filter-expr-analysis->form
  "Returns the form of the join filter fn rendered from `join-filter-expr-analysis`. It binds the
  `:scope`, runs the `:constraints`, and returns the `:output` as a map, which is truthy.
  `join-filter-expr-input` gives only the fact type, which hints the fact param, and the node id
  and type, which name the fn.

  See:

  * `->join-filter-expr-analysis` for `join-filter-expr-analysis`.

  * `->join-filter-expr-form` for `join-filter-expr-input`."
  [{:keys [type node-id node-type] :as _join-filter-expr-input}
   {:keys [scope constraints output] :as _join-filter-expr-analysis}]
  ;; JFE will stand for JoinFilterExpr
  `(fn* ~(mk-node-fn-name node-type node-id "JFE")
        [~'?__token__
         ~(add-meta '?__fact__ type)
         ~'?__element-bindings__
         ~'?__env__]
        ~(->nested-let-forms (scope->let-bindings scope)
                             (constraints->form constraints (output->form output)))))

(defn ^:internal ->join-filter-expr-form
  "Returns the form of a join filter fn, a predicate that is truthy when a fact unifies with a
  token. It returns the bindings the constraints make, or nil. The fn takes a token from the parent
  node, the fact, a map of bindings from the fact, and the env. The fact's bindings are typically
  computed on the alpha side. `join-filter-expr-input` is a map of:

  * `:type` - the joined condition's fact type.

  * `:node-id` - the node's id.

  * `:node-type` - the node's type, a key of `eng/node-type->abbreviated-type`.

  * `:destructured-fact` - the joined condition's first `:args`, optional.

  * `:constraints` - the constraints that unify the fact with the token.

  * `:ancestor-bindings` - the variables the token already binds, which the constraints only
    check for equality.

  * `:element-bindings` - the set of variables the fact's bindings hold.

  * `:env` - the production's env.

  See:

  * `->join-filter-expr-analysis`

  * `clara.rules.compiler/->compile-expr-opts` for `compile-expr-opts`."
  [join-filter-expr-input compile-expr-opts]
  (->> (->join-filter-expr-analysis join-filter-expr-input compile-expr-opts)
       (join-filter-expr-analysis->form join-filter-expr-input)))
