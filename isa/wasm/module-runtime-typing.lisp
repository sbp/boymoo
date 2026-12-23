(in-package "BOYMOO-ISA")

(include-book "module-soundness")
(include-book "exec-effects")

; Each local group gives a natural count and an integer value type.
(defun wasm-local-declarations-p (groups)
  (if (endp groups)
      (null groups)
    (and (natp (caar groups))
         (wasm-integer-valtype-p (cadar groups))
         (wasm-local-declarations-p (cdr groups)))))

; Every addressable local belongs to the parameter prefix or a declaration
; group. Parameter and local indices are unsigned 32-bit words.
(defun wasm-validation-local-bound (locals)
  (min #x100000000
       (wasm-local-group-size (caddr locals) (nfix (cadr locals)))))

; This checks the types of the first COUNT runtime locals.
(defun wasm-runtime-locals-match-p (count locals vector)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      t
    (let ((index (1- count)))
      (and (wasm-value-has-type-p (wasm-validation-local-type index locals)
                                  (wasm-local-read index vector))
           (wasm-runtime-locals-match-p index locals vector)))))

; The runtime local vector has the addresses and types of the static context.
(defun wasm-runtime-local-context-p (locals vector)
  (and (natp (cadr locals))
       (wasm-local-declarations-p (caddr locals))
       (wasm-vector-fits-p vector)
       (wasm-runtime-locals-match-p (wasm-validation-local-bound locals) locals vector)))

; The size of the grouped part does not depend on the preceding declarations.
(local
 (defthm wasm-local-group-size-of-prefix
   (equal (wasm-local-group-size groups (+ prefix extra))
          (+ (wasm-local-group-size groups prefix) extra))
   :hints (("Goal" :induct (wasm-local-group-size groups prefix)))))

; An absent declaration index past all local groups has no static type.
(local
 (defthm wasm-validation-group-type-past-end
   (implies (and (natp index) (wasm-local-declarations-p groups)
                 (<= (wasm-local-group-size groups 0) index))
            (equal (wasm-validation-group-type index groups) nil))
   :hints (("Goal" :induct (wasm-validation-group-type index groups)
            :in-theory (disable wasm-integer-valtype-p wasm-local-group-size-of-prefix))
           ("Subgoal *1/3"
            :use ((:instance wasm-local-group-size-of-prefix
                             (groups (cdr groups)) (prefix 0) (extra (caar groups))))))))

; A natural prefix remains within the full local index space.
(local
 (defthm wasm-local-group-size-covers-prefix
   (implies (natp prefix)
            (and (natp (wasm-local-group-size groups prefix))
                 (<= prefix (wasm-local-group-size groups prefix))))
   :hints (("Goal" :induct (wasm-local-group-size groups prefix)))
   :rule-classes nil))

; A nonempty local declaration selected by an encoded index lies within
; the addressable prefix of the static local context.
(defthmd wasm-validation-local-type-within-bound
  (implies (and (natp index) (< index #x100000000)
                (natp (cadr locals))
                (wasm-local-declarations-p (caddr locals))
                (wasm-validation-local-type index locals))
           (< index (wasm-validation-local-bound locals)))
  :hints (("Goal"
           :use ((:instance wasm-validation-group-type-past-end
                            (index (- index (cadr locals))) (groups (caddr locals)))
                 (:instance wasm-local-group-size-of-prefix
                            (groups (caddr locals)) (prefix 0) (extra (cadr locals)))
                 (:instance wasm-local-group-size-covers-prefix
                            (groups (caddr locals)) (prefix (cadr locals))))
           :in-theory (disable wasm-validation-group-type wasm-local-declarations-p
                               wasm-local-group-size wasm-local-group-size-of-prefix))))

; A checked vector prefix has the static type at every index within it.
(local
 (defthm wasm-runtime-locals-match-at-index
   (implies (and (natp index) (natp count) (< index count)
                 (wasm-runtime-locals-match-p count locals vector))
            (wasm-value-has-type-p (wasm-validation-local-type index locals)
                                    (wasm-local-read index vector)))
   :hints (("Goal" :induct (wasm-runtime-locals-match-p count locals vector)
            :in-theory (disable wasm-validation-local-type wasm-local-read
                                wasm-value-has-type-p)))))

; Any local reached by a well-typed encoded instruction has its static type.
(defthmd wasm-runtime-local-context-at-index
  (implies (and (wasm-runtime-local-context-p locals vector)
                (natp index) (< index #x100000000)
                (wasm-validation-local-type index locals))
           (wasm-value-has-type-p (wasm-validation-local-type index locals)
                                   (wasm-local-read index vector)))
  :hints (("Goal"
           :use ((:instance wasm-validation-local-type-within-bound)
                 (:instance wasm-runtime-locals-match-at-index
                            (count (wasm-validation-local-bound locals)))
                 (:instance wasm-local-group-size-covers-prefix
                            (groups (caddr locals)) (prefix (cadr locals))))
           :in-theory (disable wasm-validation-local-type wasm-local-read
                               wasm-value-has-type-p wasm-local-group-size
                               wasm-runtime-locals-match-p
                               wasm-runtime-locals-match-at-index
                               wasm-vector-fits-p))))

; Updating an entry leaves the dimensions of a local vector unchanged.
(local
 (defthm wasm-fitted-local-vector-after-write
   (equal (wasm-vector-fits-p (wasm-local-write index value vector))
          (wasm-vector-fits-p vector))
   :hints (("Goal" :in-theory (disable wasm-local-read wasm-value-has-type-p
                                       wasm-vector-fits-p wasm-vector-with-tree
                                       wasm-trie-put)))))

; An assignment changes at most a value, and retains every local's type.
(local
 (defthm wasm-runtime-locals-match-after-write
   (implies (and (wasm-vector-fits-p vector)
                 (wasm-runtime-locals-match-p count locals vector))
            (wasm-runtime-locals-match-p count locals (wasm-local-write index value vector)))
   :hints (("Goal" :induct (wasm-runtime-locals-match-p count locals vector)
            :in-theory (e/d (wasm-local-read-type-after-write)
                            (wasm-local-write wasm-validation-local-type wasm-local-read
                             wasm-value-has-type-p wasm-vector-fits-p))))))

; The runtime local context is invariant under assignment.
(defthmd wasm-runtime-local-context-after-write
  (implies (wasm-runtime-local-context-p locals vector)
           (wasm-runtime-local-context-p locals (wasm-local-write index value vector)))
  :hints (("Goal" :in-theory (disable wasm-runtime-locals-match-p
                                      wasm-validation-local-bound wasm-vector-fits-p
                                      wasm-local-declarations-p wasm-local-write))))

; A local declaration inside the grouped part has an integer type.
(local
 (defthm wasm-local-group-type-before-end
   (implies (and (natp index) (wasm-local-declarations-p groups)
                 (< index (wasm-local-group-size groups 0)))
            (wasm-integer-valtype-p (wasm-validation-group-type index groups)))
   :hints (("Goal" :induct (wasm-validation-group-type index groups)
            :in-theory (disable wasm-integer-valtype-p wasm-local-group-size-of-prefix))
           ("Subgoal *1/3"
            :use ((:instance wasm-local-group-size-of-prefix
                             (groups (cdr groups)) (prefix 0) (extra (caar groups))))))))

; Selecting an initialized local group entry gives the typed zero of
; that group's declaration.
(defthmd wasm-initialized-local-group-entry
  (let ((type (wasm-validation-group-type (- index start) groups)))
    (implies (and (natp start) (wasm-vector-index-p index vector)
                  (<= start index) (wasm-vector-fits-p vector)
                  (wasm-local-declarations-p groups) type)
             (equal (wasm-vector-ref index (wasm-locals-place-groups groups start vector))
                    (wasm-local-entry (cons type 0)))))
  :hints (("Goal" :induct (wasm-locals-place-groups groups start vector)
           :do-not '(generalize)
           :do-not-induct t
           :in-theory (disable wasm-vector-ref wasm-vector-with-tree wasm-trie-fill
                               wasm-local-entry wasm-vector-size wasm-vector-fits-p
                               wasm-vector-depth wasm-vector-tree wasm-integer-valtype-p))
          ("Subgoal *1/1"
           :use ((:instance wasm-local-entry-in-first-placed-group (locals vector))))))

; This induction advances equally far through parameters and arguments.
(local
 (defun wasm-local-parameter-induction (index parameters arguments)
   (if (or (zp index) (endp parameters))
       (cons parameters arguments)
     (wasm-local-parameter-induction (1- index) (cdr parameters) (cdr arguments)))))

; Every parameter has a corresponding argument of its declared type.
(local
 (defthm wasm-local-typed-argument-at-index
   (implies (and (natp index) (< index (len parameters))
                 (wasm-values-have-types-p parameters arguments))
            (wasm-value-has-type-p (nth index parameters) (nth index arguments)))
   :hints (("Goal" :induct (wasm-local-parameter-induction index parameters arguments)
            :in-theory (disable wasm-value-has-type-p)))))

; The lengths of an argument list and its matching parameters agree.
(local
 (defthm wasm-count-of-typed-arguments
   (implies (wasm-values-have-types-p parameters arguments)
            (equal (len arguments) (len parameters)))
   :hints (("Goal" :induct (wasm-values-have-types-p parameters arguments)
            :in-theory (disable wasm-value-has-type-p)))
   :rule-classes nil))

; The compact local representation recovers the typed input value.
(local
 (defthm wasm-local-compact-value-has-type
   (implies (wasm-value-has-type-p type value)
            (wasm-value-has-type-p type (wasm-local-from-entry (wasm-local-entry value))))))

; A declared integer local has a well-typed zero.
(local
 (defthm wasm-local-zero-has-type
   (implies (wasm-integer-valtype-p type)
            (wasm-value-has-type-p type (cons type 0)))))

; A frame's newly initialized locals have their declared types. Its
; arguments occupy the first slots, followed by zero-initialized groups.
(defthmd wasm-initialized-runtime-local-at-index
  (let* ((locals (list parameters (len parameters) groups))
         (value (wasm-local-read index (wasm-make-locals arguments groups))))
    (implies (and (true-listp arguments)
                  (wasm-values-have-types-p parameters arguments)
                  (wasm-local-declarations-p groups)
                  (natp index) (< index (wasm-validation-local-bound locals))
                  (<= (len parameters) #x100000000))
             (wasm-value-has-type-p (wasm-validation-local-type index locals) value)))
  :hints (("Goal"
           :use ((:instance wasm-count-of-typed-arguments)
                 (:instance wasm-local-group-size-covers-prefix (prefix (len parameters)))
                 (:instance wasm-local-group-size-of-prefix
                            (prefix 0) (extra (len parameters)))
                 (:instance wasm-local-group-type-before-end (index (- index (len parameters))))
                 (:instance wasm-local-typed-argument-at-index)
                 (:instance wasm-local-entry-of-placed-arguments
                            (values arguments) (start 0)
                            (locals (wasm-make-vector (wasm-local-group-size groups (len arguments)))))
                 (:instance wasm-initialized-local-group-entry
                            (start (len arguments))
                            (vector
                             (wasm-locals-place-arguments
                              arguments 0
                              (wasm-make-vector (wasm-local-group-size groups (len arguments)))))))
           :in-theory (e/d (wasm-local-entry-of-placed-arguments
                            wasm-local-entry-below-placed-groups)
                           (wasm-vector-ref wasm-locals-place-arguments wasm-locals-place-groups
                            wasm-local-entry wasm-local-from-entry wasm-local-declarations-p
                            wasm-validation-group-type wasm-local-group-size
                            wasm-local-group-size-of-prefix wasm-value-has-type-p
                            wasm-local-group-type-before-end wasm-local-typed-argument-at-index
                            wasm-vector-fits-p wasm-vector-size wasm-make-vector
                            wasm-values-have-types-p))
           :do-not-induct t)))

; This induction removes the last slot of a finite prefix.
(local
 (defun wasm-local-prefix-induction (count)
   (declare (xargs :measure (nfix count)))
   (if (zp count)
       0
     (wasm-local-prefix-induction (1- count)))))

; Every addressable initialized entry matches the declaration at its index.
(local
 (defthm wasm-initialized-runtime-locals-match-prefix
   (let ((locals (list parameters (len parameters) groups))
         (vector (wasm-make-locals arguments groups)))
     (implies (and (natp count) (<= count (wasm-validation-local-bound locals))
                   (true-listp arguments)
                   (wasm-values-have-types-p parameters arguments)
                   (wasm-local-declarations-p groups)
                   (<= (len parameters) #x100000000))
              (wasm-runtime-locals-match-p count locals vector)))
   :hints (("Goal"
            :induct (wasm-local-prefix-induction count)
            :in-theory (disable wasm-make-locals wasm-local-read wasm-validation-local-type
                                wasm-local-declarations-p wasm-validation-local-bound
                                wasm-values-have-types-p wasm-value-has-type-p len))
           ("Subgoal *1/2"
            :use ((:instance wasm-initialized-runtime-local-at-index (index (1- count)))))
           ("Subgoal *1/1"
            :use ((:instance wasm-initialized-runtime-local-at-index (index (1- count))))))))

; Activation construction establishes the local typing invariant.
(defthmd wasm-runtime-local-context-of-initialization
  (implies (and (wasm-values-have-types-p parameters arguments)
                (wasm-local-declarations-p groups)
                (<= (len parameters) #x100000000))
           (wasm-runtime-local-context-p (list parameters (len parameters) groups)
                                         (wasm-make-locals arguments groups)))
  :hints (("Goal"
           :use ((:instance wasm-initialized-runtime-locals-match-prefix
                            (count (wasm-validation-local-bound
                                    (list parameters (len parameters) groups))))
                 (:instance wasm-local-group-size-covers-prefix (prefix (len parameters))))
           :in-theory (disable wasm-local-declarations-p wasm-local-group-size
                               wasm-initialized-runtime-locals-match-prefix
                               wasm-runtime-locals-match-p wasm-values-have-types-p
                               wasm-locals-place-arguments wasm-locals-place-groups
                               wasm-vector-fits-p wasm-make-vector))))

; A global instance agrees with its declared value type and mutability.
(defun wasm-runtime-global-matches-p (declaration global)
  (and global
       (equal (wasm-global-mutable-p global) (cadr declaration))
       (wasm-value-has-type-p (car declaration) (wasm-global-value global))))

; Each index in the global prefix selects its declared type and mutability.
(defun wasm-runtime-globals-match-p (count declarations vector)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      t
    (let ((index (1- count)))
      (and (wasm-runtime-global-matches-p (nth index declarations)
                                         (wasm-vector-ref index vector))
           (wasm-runtime-globals-match-p index declarations vector)))))

; Every declared memory index selects a memory instance.
(defun wasm-runtime-memories-present-p (count vector)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      t
    (let ((index (1- count)))
      (and (consp (wasm-vector-ref index vector))
           (wasm-runtime-memories-present-p index vector)))))

; The store has the declared globals, memories and data indices.
(defun wasm-runtime-store-context-p (context store)
  (let ((globals (nth 4 context))
        (global-vector (nth 3 store))
        (memory-vector (nth 4 store))
        (data-vector (nth 5 store)))
    (and (wasm-vector-fits-p global-vector)
         (wasm-vector-fits-p memory-vector)
         (wasm-runtime-globals-match-p (len globals) globals global-vector)
         (<= (nfix (cadddr context)) (wasm-vector-size memory-vector))
         (wasm-runtime-memories-present-p (wasm-vector-size memory-vector) memory-vector)
         (<= (nfix (nth 5 context)) (wasm-vector-size data-vector)))))

; A matching global prefix provides agreement at any declared index.
(local
 (defthm wasm-runtime-global-matches-at-index
   (implies (and (natp index) (natp count) (< index count)
                 (wasm-runtime-globals-match-p count declarations vector))
            (wasm-runtime-global-matches-p (nth index declarations)
                                           (wasm-vector-ref index vector)))
   :hints (("Goal" :induct (wasm-runtime-globals-match-p count declarations vector)
            :in-theory (disable nth wasm-runtime-global-matches-p wasm-vector-ref)))))

; The presence predicate supplies each memory in its declared index range.
(local
 (defthm wasm-runtime-memory-present-at-index
   (implies (and (natp index) (natp count) (< index count)
                 (wasm-runtime-memories-present-p count vector))
            (consp (wasm-vector-ref index vector)))
   :hints (("Goal" :induct (wasm-runtime-memories-present-p count vector)
            :in-theory (disable wasm-vector-ref)))))

; A global lookup in the declared range has its specified type.
(defthmd wasm-runtime-store-global-context
  (let ((globals (nth 4 context)))
    (implies (and (wasm-runtime-store-context-p context (wasm-state-store machine))
                  (natp index) (< index (len globals)))
             (wasm-runtime-global-matches-p (nth index globals) (wasm-state-global index machine))))
  :hints (("Goal"
           :use ((:instance wasm-runtime-global-matches-at-index
                            (count (len (nth 4 context))) (declarations (nth 4 context))
                            (vector (nth 3 (wasm-state-store machine)))))
           :in-theory (disable wasm-runtime-global-matches-at-index
                               wasm-runtime-globals-match-p wasm-runtime-global-matches-p
                               wasm-state-store wasm-vector-ref wasm-vector-fits-p))))

; An initialized memory or data access resolves its declared index.
(defthmd wasm-runtime-store-memory-context
  (implies (and (wasm-runtime-store-context-p context (wasm-state-store machine))
                (wasm-index-in-range-p index (cadddr context)))
           (consp (wasm-state-memory index machine)))
  :hints (("Goal"
           :use ((:instance wasm-runtime-memory-present-at-index
                            (count (wasm-vector-size (nth 4 (wasm-state-store machine))))
                            (vector (nth 4 (wasm-state-store machine)))))
           :in-theory (disable wasm-runtime-memory-present-at-index
                               wasm-runtime-memories-present-p wasm-state-store
                               wasm-vector-ref wasm-vector-fits-p wasm-vector-size))))

; The declared data indices remain available when their byte lists are empty.
(defthmd wasm-runtime-store-data-context
  (implies (and (wasm-runtime-store-context-p context (wasm-state-store machine))
                (wasm-index-in-range-p index (nth 5 context)))
           (wasm-state-data-index-p index machine))
  :hints (("Goal"
           :in-theory (disable wasm-runtime-memories-present-p wasm-runtime-globals-match-p
                               wasm-state-store wasm-vector-size wasm-vector-fits-p))))

; A vector write keeps the slots allocated and the capacity unchanged.
(local
 (defthm wasm-runtime-vector-put-shape
   (let ((next (wasm-vector-put index value vector)))
     (and (equal (wasm-vector-fits-p next) (wasm-vector-fits-p vector))
          (equal (wasm-vector-size next) (wasm-vector-size vector))))
   :hints (("Goal"
            :in-theory (disable wasm-vector-with-tree wasm-vector-size wasm-vector-fits-p
                                wasm-trie-put)))))

; Reading a present vector value requires that its index exist.
(local
 (defthm wasm-runtime-vector-ref-requires-index
   (implies (wasm-vector-ref index vector) (wasm-vector-index-p index vector))
   :hints (("Goal" :in-theory (disable wasm-trie-ref wasm-vector-index-p)))))

; Every memory present in a matching store has the memory instance shape.
(local
 (defthm wasm-runtime-read-memory-is-present
   (implies (and (wasm-runtime-store-context-p context (wasm-state-store machine))
                 (wasm-state-memory index machine))
            (consp (wasm-state-memory index machine)))
   :hints (("Goal"
            :use ((:instance wasm-runtime-memory-present-at-index
                             (count (wasm-vector-size (nth 4 (wasm-state-store machine))))
                             (vector (nth 4 (wasm-state-store machine))))
                  (:instance wasm-runtime-vector-ref-requires-index
                             (vector (nth 4 (wasm-state-store machine)))))
            :in-theory (disable wasm-runtime-memory-present-at-index
                                wasm-runtime-vector-ref-requires-index
                                wasm-runtime-memories-present-p wasm-runtime-globals-match-p
                                wasm-vector-ref wasm-vector-size wasm-state-store
                                wasm-vector-fits-p)))
   :rule-classes nil))

; A matching global is present in the vector.
(local
 (defthm wasm-runtime-matching-global-index
   (implies (wasm-runtime-global-matches-p declaration (wasm-vector-ref index vector))
            (wasm-vector-index-p index vector))
   :hints (("Goal" :in-theory (disable wasm-vector-index-p wasm-vector-ref
                                       wasm-value-has-type-p)))))

; A typed global assignment preserves the declaration selected for its slot.
(local
 (defthm wasm-runtime-global-matches-after-value-update
   (implies (and (wasm-runtime-global-matches-p declaration global)
                 (wasm-value-has-type-p (wasm-value-type (wasm-global-value global)) value))
            (wasm-runtime-global-matches-p declaration (wasm-global-with-value value global)))
   :hints (("Goal"
            :in-theory (disable wasm-value-has-type-p wasm-value-type)))))

; A write with the old global's value type preserves the whole prefix.
(local
 (defthm wasm-runtime-globals-match-after-put
   (let* ((old (wasm-vector-ref written vector))
          (global (wasm-global-with-value value old)))
     (implies (and (wasm-vector-fits-p vector)
                   (wasm-runtime-globals-match-p count declarations vector)
                   (wasm-value-has-type-p (wasm-value-type (wasm-global-value old)) value))
              (wasm-runtime-globals-match-p
               count declarations (wasm-vector-put written global vector))))
   :hints (("Goal" :induct (wasm-runtime-globals-match-p count declarations vector)
            :in-theory (disable wasm-runtime-global-matches-p wasm-global-value
                                wasm-global-with-value wasm-vector-fits-p
                                wasm-vector-ref wasm-vector-put wasm-vector-index-p wasm-value-has-type-p
                                wasm-value-type nth))
           ("Subgoal *1/2"
            :cases ((equal written (1- count)))
            :use ((:instance wasm-runtime-matching-global-index
                             (declaration (nth (1- count) declarations)) (index (1- count)))))
           ("Subgoal *1/1" :cases ((equal written (1- count)))))))

; Replacing one memory with another preserves all existing memories.
(local
 (defthm wasm-runtime-memories-present-after-put
   (implies (and (wasm-vector-fits-p vector)
                 (wasm-runtime-memories-present-p count vector)
                 (consp memory))
            (wasm-runtime-memories-present-p
             count (wasm-vector-put written memory vector)))
   :hints (("Goal" :induct (wasm-runtime-memories-present-p count vector)
            :in-theory (disable wasm-vector-ref wasm-vector-put wasm-vector-fits-p))
           ("Subgoal *1/2" :cases ((equal written (1- count))))
           ("Subgoal *1/1" :cases ((equal written (1- count)))))))

; Replacing any later list entry leaves the first one fixed.
(local
 (defthm wasm-runtime-head-after-later-update
   (implies (posp index)
            (equal (car (update-nth index value items)) (car items)))
   :hints (("Goal" :expand ((update-nth index value items))))))

; A typed global assignment keeps the static store agreement.
(defthmd wasm-runtime-store-context-after-global-write
  (let* ((old (wasm-state-global index machine))
         (after (wasm-state-with-global index (wasm-global-with-value value old) machine)))
    (implies (and (wasm-runtime-store-context-p context (wasm-state-store machine))
                  (wasm-value-has-type-p (wasm-value-type (wasm-global-value old)) value))
             (and (wasm-runtime-store-context-p context (wasm-state-store after))
                  (equal (car (wasm-state-store after)) (car (wasm-state-store machine))))))
  :hints (("Goal"
           :use ((:instance wasm-runtime-globals-match-after-put
                            (count (len (nth 4 context))) (declarations (nth 4 context))
                            (vector (nth 3 (wasm-state-store machine))) (written index)))
           :in-theory (disable wasm-runtime-globals-match-after-put
                               wasm-runtime-globals-match-p wasm-runtime-memories-present-p
                               wasm-value-has-type-p wasm-value-type wasm-global-value
                               wasm-global-with-value wasm-vector-fits-p
                               wasm-vector-size wasm-vector-ref wasm-vector-put))))

; Replacing a memory preserves the allocated memory and other index spaces.
(defthmd wasm-runtime-store-context-after-memory-write
  (let ((after (wasm-state-with-memory index memory machine)))
    (implies (and (wasm-runtime-store-context-p context (wasm-state-store machine))
                  (consp memory))
             (and (wasm-runtime-store-context-p context (wasm-state-store after))
                  (equal (car (wasm-state-store after)) (car (wasm-state-store machine))))))
  :hints (("Goal"
           :use ((:instance wasm-runtime-memories-present-after-put
                            (count (wasm-vector-size (nth 4 (wasm-state-store machine))))
                            (vector (nth 4 (wasm-state-store machine))) (written index)))
           :in-theory (disable wasm-runtime-memories-present-after-put
                               wasm-runtime-globals-match-p wasm-runtime-memories-present-p
                               wasm-vector-fits-p wasm-vector-size wasm-vector-put))))

; Dropping data leaves the data index allocated and preserves other spaces.
(defthmd wasm-runtime-store-context-after-data-drop
  (let ((after (wasm-state-drop-data index machine)))
    (implies (wasm-runtime-store-context-p context (wasm-state-store machine))
             (and (wasm-runtime-store-context-p context (wasm-state-store after))
                  (equal (car (wasm-state-store after)) (car (wasm-state-store machine))))))
  :hints (("Goal"
           :in-theory (disable wasm-runtime-globals-match-p wasm-runtime-memories-present-p
                               wasm-vector-fits-p wasm-vector-size wasm-vector-put))))

; This checks decoded immediates needed by the runtime's index readers.
(defun wasm-straight-immediates-p (instruction)
  (let ((op (car instruction))
        (index (cadr instruction)))
    (case op
      ((:local.get :local.set :local.tee) (and (natp index) (< index #x100000000)))
      ((:global.get :global.set) (natp index))
      (otherwise
       (or (not (wasm-find-memory-mnemonic op *wasm-memory-opcodes*))
           (natp (caddr instruction)))))))

; An index outside the declaration list selects no declaration.
(local
 (defthm wasm-runtime-declaration-lookup-past-end
   (implies (and (natp index) (<= (len declarations) index))
            (equal (nth index declarations) nil))
   :hints (("Goal" :induct (nth index declarations)))))

; The memory opcode registry is disjoint from the numeric opcode registry.
(local
 (defthm wasm-runtime-memory-opcode-is-not-numeric
   (implies (wasm-find-memory-mnemonic op *wasm-memory-opcodes*)
            (not (wasm-find-integer-signature op *wasm-integer-opcode-groups*)))))

; A checked local instruction uses its declared and initialized type.
(local
 (defthm wasm-runtime-agreement-for-checked-local
   (implies (and (member-eq (car instruction) '(:local.get :local.set :local.tee))
                 (wasm-straight-immediates-p instruction)
                 (wasm-runtime-local-context-p locals (wasm-frame-locals frame))
                 (not (eq (wasm-validation-instruction instruction types labels
                                                       context locals results) :invalid)))
            (wasm-straight-context-agrees-p instruction context locals frame machine))
   :hints (("Goal"
            :use ((:instance wasm-runtime-local-context-at-index
                             (index (cadr instruction)) (vector (wasm-frame-locals frame))))
            :in-theory (disable wasm-runtime-local-context-p wasm-frame-locals
                                wasm-validation-local-type wasm-local-read
                                wasm-validation-effect wasm-validation-pop
                                wasm-value-has-type-p wasm-value-determined-type
                                wasm-find-integer-signature wasm-find-memory-mnemonic)))
   :rule-classes nil))

; A checked global instruction uses the declaration at its existing index.
(local
 (defthm wasm-runtime-agreement-for-checked-global
   (implies (and (member-eq (car instruction) '(:global.get :global.set))
                 (wasm-straight-immediates-p instruction)
                 (wasm-runtime-store-context-p context (wasm-state-store machine))
                 (not (eq (wasm-validation-instruction instruction types labels
                                                       context locals results) :invalid)))
            (wasm-straight-context-agrees-p instruction context locals frame machine))
   :hints (("Goal"
            :use ((:instance wasm-runtime-store-global-context (index (cadr instruction)))
                  (:instance wasm-runtime-declaration-lookup-past-end
                             (index (cadr instruction)) (declarations (nth 4 context))))
            :in-theory (disable wasm-runtime-store-context-p wasm-state-store
                                wasm-state-global wasm-global-mutable-p wasm-global-value
                                wasm-validation-effect wasm-validation-pop
                                wasm-value-has-type-p wasm-value-determined-type
                                wasm-find-integer-signature wasm-find-memory-mnemonic)))
   :rule-classes nil))

; The static memory index and data checks give well-defined runtime accesses.
(local
 (defthm wasm-runtime-agreement-for-checked-memory
   (let ((op (car instruction)))
     (implies (and (wasm-straight-line-instruction-p instruction)
                   (not (member-eq op '(:local.get :local.set :local.tee :global.get :global.set)))
                   (wasm-straight-immediates-p instruction)
                   (wasm-runtime-store-context-p context (wasm-state-store machine))
                   (not (eq (wasm-validation-instruction instruction types labels
                                                         context locals results) :invalid)))
              (wasm-straight-context-agrees-p instruction context locals frame machine)))
   :hints (("Goal"
            :use ((:instance wasm-runtime-store-memory-context (index (cadr instruction)))
                  (:instance wasm-runtime-store-memory-context (index (caddr instruction)))
                  (:instance wasm-runtime-store-memory-context (index (cadddr instruction)))
                  (:instance wasm-runtime-store-data-context (index (cadr instruction))))
            :in-theory (disable wasm-runtime-store-context-p wasm-state-store
                                wasm-state-data-index-p wasm-state-memory
                                wasm-validation-effect wasm-validation-pop
                                wasm-validation-select wasm-validation-typed-select
                                wasm-validation-call wasm-validation-branch
                                wasm-validation-branch-table
                                wasm-find-integer-signature wasm-find-memory-mnemonic)
            :do-not-induct t))
   :rule-classes nil))

; Validation and agreement with the initialized declarations together
; justify every access of a checked straight-line instruction.
(defthmd wasm-checked-straight-context-from-runtime-context
  (let ((next-types (wasm-validation-instruction instruction types labels context locals results)))
    (implies (and (wasm-straight-line-instruction-p instruction)
                  (wasm-straight-immediates-p instruction)
                  (wasm-runtime-store-context-p context (wasm-state-store machine))
                  (wasm-runtime-local-context-p locals (wasm-frame-locals frame))
                  (not (eq next-types :invalid)))
             (wasm-straight-context-agrees-p instruction context locals frame machine)))
  :hints (("Goal"
           :use ((:instance wasm-runtime-agreement-for-checked-local)
                 (:instance wasm-runtime-agreement-for-checked-global)
                 (:instance wasm-runtime-agreement-for-checked-memory))
           :in-theory (disable wasm-straight-context-agrees-p wasm-validation-instruction
                               wasm-runtime-store-context-p wasm-runtime-local-context-p
                               wasm-state-store wasm-frame-locals wasm-straight-immediates-p
                               wasm-straight-line-instruction-p))))

; A continuing transition keeps its type vector and preserves any agreement
; the store had with the module's declarations.
(defun wasm-runtime-store-retained-p (context machine after)
  (or (wasm-state-stop after)
      (let ((before-store (wasm-state-store machine))
            (after-store (wasm-state-store after)))
        (and (equal (car after-store) (car before-store))
             (implies (wasm-runtime-store-context-p context before-store)
                      (wasm-runtime-store-context-p context after-store))))))

; Replacing a non-type entry in the store preserves the type vector.
(local
 (defthm wasm-runtime-type-vector-after-store-update
   (implies (posp space)
            (equal (car (wasm-state-store (wasm-state-with-store-value space index value machine)))
                   (car (wasm-state-store machine))))
   :hints (("Goal" :in-theory (disable wasm-vector-put)))))

; An allocation decision leaves all store entries unchanged.
(local
 (defthm wasm-runtime-store-after-growth-choice
   (equal (wasm-state-store (wasm-state-with-growth choice machine))
          (wasm-state-store machine))))

; Replacing memory leaves the type vector and invocation status fixed.
(local
 (defthm wasm-runtime-type-vector-and-stop-after-memory-update
   (let ((next (wasm-state-with-memory index memory machine)))
     (and (equal (car (wasm-state-store next)) (car (wasm-state-store machine)))
          (equal (wasm-state-stop next) (wasm-state-stop machine))))
   :hints (("Goal" :in-theory (disable wasm-state-with-store-value
                                       wasm-state-store wasm-state-stop)))))

; An executed global write replaces a mutable value with its own type.
(local
 (defthm wasm-runtime-global-execution-retains-store
   (wasm-runtime-store-retained-p context machine (wasm-execute-global op index frame machine))
   :hints (("Goal"
            :use ((:instance wasm-runtime-store-context-after-global-write
                             (value (car (wasm-frame-stack frame)))))
            :in-theory (disable wasm-runtime-store-context-p wasm-state-store wasm-state-stop
                                wasm-continue-with-stack wasm-state-global wasm-global-value
                                wasm-global-mutable-p wasm-global-with-value
                                wasm-state-with-store-value wasm-value-has-type-p
                                wasm-value-type wasm-state-with-stop)))
   :rule-classes nil))

; Dropping data preserves the type vector and every declared index.
(local
 (defthm wasm-runtime-data-execution-retains-store
   (wasm-runtime-store-retained-p context machine (wasm-execute-data-drop index frame machine))
   :hints (("Goal"
            :use ((:instance wasm-runtime-store-context-after-data-drop))
            :in-theory (disable wasm-runtime-store-context-p wasm-state-store wasm-state-stop
                                wasm-state-data-index-p wasm-state-with-store-value
                                wasm-state-with-stop wasm-state-with-frames wasm-state-frames)))
   :rule-classes nil))

; A memory write keeps the memory instance present.
(local
 (defthm wasm-runtime-memory-write-is-instance
   (implies (consp memory)
            (consp (wasm-memory-write address size value memory)))
   :hints (("Goal"
            :in-theory (disable wasm-memory-in-bounds-p wasm-memory-write-loop)))))

; A memory growth decision leaves a memory instance in its slot.
(local
 (defthm wasm-runtime-memory-grow-is-instance
   (implies (consp memory)
            (consp (mv-nth 1 (wasm-memory-grow delta allowedp memory))))
   :hints (("Goal" :in-theory (disable wasm-memory-may-grow-p)))))

; A successful bulk operation returns a memory instance.
(local
 (defthm wasm-runtime-bulk-write-is-instance
   (let ((result (wasm-bulk-write op first second destination source count memory machine)))
     (implies (and (consp memory) (null (mv-nth 0 result)))
              (consp (mv-nth 1 result))))
   :hints (("Goal"
            :in-theory (disable wasm-state-memory wasm-state-data wasm-state-data-index-p
                                wasm-memory-in-bounds-p wasm-indexed-tail
                                wasm-memory-copy-tree wasm-initialize-tree wasm-trie-fill)))))

; An integer load or store retains the initialized index spaces.
(local
 (defthm wasm-runtime-memory-access-retains-store
   (wasm-runtime-store-retained-p
    context machine (wasm-execute-memory-access instruction row frame machine))
   :hints (("Goal"
            :use ((:instance wasm-runtime-read-memory-is-present (index (cadddr instruction))))
            :in-theory (e/d (wasm-runtime-store-context-after-memory-write)
                            (wasm-runtime-store-context-p wasm-state-store wasm-state-stop
                             wasm-state-memory wasm-continue-with-stack wasm-state-with-memory
                             wasm-state-with-store-value
                             wasm-memory-in-bounds-p wasm-state-with-stop
                             wasm-memory-read wasm-memory-write wasm-make-value
                             wasm-value-has-type-p wasm-value-bits wasm-signed-load-p ash))))
   :rule-classes nil))

; Observing or growing memory preserves the declared index spaces.
(local
 (defthm wasm-runtime-memory-size-retains-store
   (wasm-runtime-store-retained-p
    context machine (wasm-execute-memory-size op index frame machine))
   :hints (("Goal"
            :use ((:instance wasm-runtime-read-memory-is-present))
            :in-theory (e/d (wasm-runtime-store-context-after-memory-write)
                            (wasm-runtime-store-context-p wasm-state-store wasm-state-stop
                             wasm-state-memory wasm-continue-with-stack wasm-state-with-memory
                             wasm-state-with-store-value
                             wasm-state-with-growth wasm-memory-grow wasm-memory-may-grow-p
                             wasm-memory-pages wasm-state-with-stop wasm-make-value
                             wasm-value-has-type-p wasm-value-bits))))
   :rule-classes nil))

; A bulk write or its bounds check preserves the static store agreement.
(local
 (defthm wasm-runtime-bulk-execution-retains-store
   (wasm-runtime-store-retained-p
    context machine (wasm-execute-bulk-memory instruction frame machine))
   :hints (("Goal"
            :use ((:instance wasm-runtime-read-memory-is-present (index (cadr instruction)))
                  (:instance wasm-runtime-read-memory-is-present (index (caddr instruction))))
            :in-theory (e/d (wasm-runtime-store-context-after-memory-write)
                            (wasm-runtime-store-context-p wasm-state-store wasm-state-stop
                             wasm-state-memory wasm-continue-with-stack wasm-state-with-memory
                             wasm-state-with-store-value
                             wasm-bulk-write wasm-pop-values wasm-state-with-stop wasm-value-bits))))
   :rule-classes nil))

; A registered ordinary instruction retains matching runtime declarations
; and the type vector, including across updates within the store.
(defthmd wasm-runtime-ordinary-instruction-retains-store
  (implies (wasm-instruction-stack-prefix instruction)
           (wasm-runtime-store-retained-p
            context machine (wasm-execute-instruction instruction frame machine)))
  :hints (("Goal"
           :use ((:instance wasm-execute-preserving-instruction-store)
                 (:instance wasm-runtime-global-execution-retains-store
                            (op (car instruction)) (index (cadr instruction)))
                 (:instance wasm-runtime-data-execution-retains-store (index (cadr instruction)))
                 (:instance wasm-runtime-memory-access-retains-store
                            (row (wasm-find-memory-mnemonic (car instruction) *wasm-memory-opcodes*)))
                 (:instance wasm-runtime-memory-size-retains-store
                            (op (car instruction)) (index (cadr instruction)))
                 (:instance wasm-runtime-bulk-execution-retains-store))
           :in-theory (disable wasm-execute-local wasm-execute-global wasm-execute-memory-access
                               wasm-execute-memory-size wasm-execute-bulk-memory
                               wasm-execute-data-drop wasm-execute-integer wasm-execute-parametric
                               wasm-execute-control wasm-make-value wasm-continue-with-stack
                               wasm-find-integer-signature wasm-find-memory-mnemonic
                               wasm-runtime-store-context-p wasm-state-store wasm-state-stop)
           :do-not-induct t)))

; The frame and store effects of an ordinary instruction retain the local
; and module declarations needed by subsequent validation checks.
(defthmd wasm-runtime-ordinary-instruction-retains-declarations
  (let* ((after (wasm-execute-instruction instruction frame machine))
         (frames (wasm-state-frames after))
         (active (car frames)))
    (implies (and (wasm-instruction-stack-prefix instruction)
                  (not (wasm-state-stop after)))
             (and (wasm-runtime-store-retained-p context machine after)
                  (equal (cdr frames) (cdr (wasm-state-frames machine)))
                  (equal (wasm-frame-code active) (wasm-frame-code frame))
                  (equal (wasm-frame-labels active) (wasm-frame-labels frame))
                  (implies (wasm-runtime-local-context-p locals (wasm-frame-locals frame))
                           (wasm-runtime-local-context-p locals (wasm-frame-locals active))))))
  :hints (("Goal"
           :use ((:instance wasm-execute-ordinary-frame-effect)
                 (:instance wasm-runtime-ordinary-instruction-retains-store)
                 (:instance wasm-runtime-local-context-after-write
                            (vector (wasm-frame-locals frame)) (index (cadr instruction))
                            (value (car (wasm-frame-stack frame)))))
           :in-theory (disable wasm-runtime-store-retained-p wasm-runtime-local-context-p
                               wasm-instruction-stack-prefix wasm-execute-instruction
                               wasm-frame-code wasm-frame-stack wasm-frame-labels wasm-frame-locals
                               wasm-local-write wasm-state-store wasm-state-stop wasm-state-frames))))
