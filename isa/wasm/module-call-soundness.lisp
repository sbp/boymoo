(in-package "BOYMOO-ISA")

(include-book "module-soundness")

; A successful call check pops the declared parameters and places the
; declared results over the untouched suffix of the static stack.
(defthmd wasm-validated-call-operands
  (let* ((parameters (car signature))
         (results (cadr signature))
         (rest-types (wasm-validation-pop-types (revappend parameters nil) types))
         (popped (wasm-pop-values parameters stack))
         (call-types (wasm-validation-call signature nil types)))
    (implies (and (true-listp types) (wasm-values-have-types-p types stack)
                  (wasm-integer-types-p parameters)
                  (not (eq call-types :invalid)))
             (and (consp signature) (true-listp rest-types)
                  (mv-nth 0 popped)
                  (wasm-values-have-types-p parameters (mv-nth 1 popped))
                  (wasm-values-have-types-p rest-types (mv-nth 2 popped))
                  (equal call-types (revappend results rest-types)))))
  :hints (("Goal"
           :use ((:instance wasm-validation-pop-values (parameters (car signature))))
           :in-theory (disable wasm-validation-pop-values wasm-pop-values wasm-validation-pop-types
                               wasm-values-have-types-p wasm-integer-types-p
                               acl2::revappend-removal))))

; The saved caller receives exactly the static call result stack when the
; callee supplies values of its declared result types.
(defthmd wasm-call-resume-with-checked-results
  (let* ((popped (wasm-pop-values (car signature) stack))
         (next-types (wasm-validation-call signature nil types)))
    (implies (and (true-listp types) (wasm-values-have-types-p types stack)
                  (wasm-integer-types-p (car signature))
                  (not (eq next-types :invalid))
                  (wasm-values-have-types-p (cadr signature) values))
             (wasm-values-have-types-p next-types (revappend values (mv-nth 2 popped)))))
  :hints (("Goal"
           :use ((:instance wasm-validated-call-operands)
                 (:instance wasm-values-have-types-p-of-revappend
                            (types (cadr signature))
                            (suffix-types (wasm-validation-pop-types
                                           (revappend (car signature) nil) types))
                            (suffix (mv-nth 2 (wasm-pop-values (car signature) stack)))))
           :in-theory (disable wasm-validation-call wasm-validation-pop-types
                               wasm-values-have-types-p-of-revappend
                               wasm-values-have-types-p wasm-pop-values
                               acl2::revappend-removal))))

; An accepted direct call to a defined function saves the typed caller
; operands and enters the callee. A full activation stack is a resource
; stop. The store is preserved in either case.
(defthmd wasm-execute-checked-defined-call
  (let* ((function (wasm-state-function index machine))
         (parameters (car signature))
         (types (wasm-stack-value-types (wasm-frame-stack frame)))
         (popped (wasm-pop-values parameters (wasm-frame-stack frame)))
         (rest-types (wasm-validation-pop-types (revappend parameters nil) types))
         (after (wasm-execute-call index frame machine)))
    (implies (and (null (wasm-state-stop machine))
                  (equal (wasm-runtime-function-signature function) signature)
                  (not (wasm-runtime-function-host-name function))
                  (wasm-integer-types-p parameters)
                  (wasm-values-have-types-p types (wasm-frame-stack frame))
                  (not (eq (wasm-validation-call signature nil types) :invalid)))
             (and (equal (wasm-state-store after) (wasm-state-store machine))
                  (if (wasm-call-frame-available-p machine)
                      (and (null (wasm-state-stop after))
                           (wasm-values-have-types-p parameters (mv-nth 1 popped))
                           (wasm-values-have-types-p rest-types (mv-nth 2 popped))
                           (equal (wasm-state-frames after)
                                  (list*
                                   (wasm-frame-with-depth
                                    (1+ (wasm-state-call-depth machine))
                                    (wasm-activation index function (mv-nth 1 popped)))
                                   (wasm-frame-with-stack (mv-nth 2 popped) frame)
                                   (cdr (wasm-state-frames machine)))))
                    (equal (wasm-state-stop after) '(:exhaustion :call-stack))))))
  :hints (("Goal"
           :use ((:instance wasm-validated-call-operands
                            (types (wasm-stack-value-types (wasm-frame-stack frame)))
                            (stack (wasm-frame-stack frame))))
           :in-theory (disable wasm-state-function wasm-state-stop wasm-state-frames
                               wasm-state-store wasm-state-with-stop wasm-state-with-frames
                               wasm-activation wasm-frame-with-stack wasm-frame-with-depth
                               wasm-state-call-depth wasm-call-frame-available-p
                               wasm-execute-host-call wasm-validation-call wasm-validation-pop-types
                               wasm-values-have-types-p wasm-pop-values wasm-frame-stack
                               wasm-stack-value-types wasm-integer-types-p
                               acl2::revappend-removal))))

; Parsing the host's input vector returns either success or the
; explicit guest-buffer boundary stop.
(local
 (defthm wasm-call-wasi-vector-stop
   (let ((stop (mv-nth 0 (wasm-wasi-vectors table count memory byte-limit reversed total))))
     (not (eq (car stop) :invalid-state)))
   :hints (("Goal" :induct (wasm-wasi-vectors table count memory byte-limit reversed total)
            :in-theory (disable wasm-memory-read wasm-wasi-span-p)))))

; WASI's contract failures and exit are distinct from guest operand
; and control typing failures.
(local
 (defthm wasm-call-wasi-stop-kind
   (not (eq (car (mv-nth 0 (wasm-wasi-call name arguments memory byte-limit env)))
            :invalid-state))
   :hints (("Goal"
            :use ((:instance wasm-call-wasi-vector-stop
                             (table (cadr arguments)) (count (caddr arguments))
                             (byte-limit (wasm-memory-byte-limit memory))
                             (reversed nil) (total 0)))
            :in-theory (disable wasm-wasi-vectors wasm-wasi-fd-error
                                wasm-wasi-transfer-overflow-p wasm-memory-write
                                wasm-wasi-read-vectors wasm-wasi-write-vectors
                                wasm-wasi-span-p wasm-memory-byte-limit)))))

; The runtime's value tags recover the type of a returning WASI errno.
(local
 (defthm wasm-call-wasi-return-value-types
   (let ((call (wasm-wasi-call name arguments memory byte-limit env)))
     (implies (null (mv-nth 0 call))
              (and (not (eq name :proc-exit))
                   (wasm-values-have-types-p
                    '(:i32) (wasm-host-result-values (mv-nth 1 call) nil)))))
   :hints (("Goal"
            :use ((:instance wasm-wasi-call-return-shape (args arguments)))
            :in-theory (disable wasm-wasi-call wasm-wasi-call-return-shape)))
   :rule-classes nil))

; An external environment update leaves the current stop as it was.
(local
 (defthm wasm-call-stop-after-environment-update
   (equal (wasm-state-stop (wasm-state-with-env env machine)) (wasm-state-stop machine))))

; A linked WASI call either reports the host stop or pushes the declared
; errno over the typed caller operands.
(defthmd wasm-execute-checked-wasi-call
  (let* ((env (wasm-state-env machine))
         (memory (wasm-state-memory (wasm-wasi-env-memory-index env) machine))
         (call (wasm-wasi-call name (wasm-host-argument-bits arguments nil)
                              memory (wasm-memory-byte-limit memory) env))
         (stop (mv-nth 0 call))
         (after (wasm-execute-host-call name arguments results frame machine)))
    (implies (and (null (wasm-state-stop machine))
                  (wasm-values-have-types-p rest-types (wasm-frame-stack frame))
                  (or (equal results '(:i32)) (eq name :proc-exit)))
             (and (not (eq (car (wasm-state-stop after)) :invalid-state))
                  (equal (wasm-state-stop after) stop)
                  (or stop
                      (wasm-values-have-types-p
                       (revappend results rest-types)
                       (wasm-frame-stack (car (wasm-state-frames after))))))))
  :hints (("Goal"
           :use ((:instance wasm-call-wasi-return-value-types
                            (arguments (wasm-host-argument-bits arguments nil))
                            (memory (wasm-state-memory
                                     (wasm-wasi-env-memory-index (wasm-state-env machine)) machine))
                            (byte-limit (wasm-memory-byte-limit
                                         (wasm-state-memory
                                          (wasm-wasi-env-memory-index (wasm-state-env machine))
                                          machine)))
                            (env (wasm-state-env machine)))
                 (:instance wasm-call-wasi-stop-kind
                            (arguments (wasm-host-argument-bits arguments nil))
                            (memory (wasm-state-memory
                                     (wasm-wasi-env-memory-index (wasm-state-env machine)) machine))
                            (byte-limit (wasm-memory-byte-limit
                                         (wasm-state-memory
                                          (wasm-wasi-env-memory-index (wasm-state-env machine))
                                          machine)))
                            (env (wasm-state-env machine)))
                 (:instance wasm-values-have-types-p-of-revappend
                            (types results)
                            (values (wasm-host-result-values
                                     (mv-nth 1 (wasm-wasi-call
                                                name (wasm-host-argument-bits arguments nil)
                                                (wasm-state-memory
                                                 (wasm-wasi-env-memory-index (wasm-state-env machine))
                                                 machine)
                                                (wasm-memory-byte-limit
                                                 (wasm-state-memory
                                                  (wasm-wasi-env-memory-index (wasm-state-env machine))
                                                  machine))
                                                (wasm-state-env machine))) nil))
                            (suffix-types rest-types) (suffix (wasm-frame-stack frame))))
           :in-theory (disable wasm-wasi-call wasm-wasi-env-memory-index
                               wasm-call-wasi-stop-kind
                               wasm-state-env wasm-state-memory wasm-memory-byte-limit
                               wasm-state-with-stop wasm-state-with-env wasm-state-stop
                               wasm-state-with-store-value wasm-continue-with-stack
                               wasm-state-frames wasm-frame-stack wasm-invalid-state
                               wasm-host-argument-bits wasm-host-result-values
                               wasm-values-have-types-p wasm-values-have-types-p-of-revappend
                               acl2::revappend-removal))))

; A call at a matching runtime declaration has typed operands. A
; returning host call installs the type stack specified by validation.
(defthmd wasm-execute-checked-call
  (let* ((function (wasm-state-function index machine))
         (name (wasm-runtime-function-host-name function))
         (parameters (car signature))
         (results (cadr signature))
         (stack (wasm-frame-stack frame))
         (types (wasm-stack-value-types stack))
         (next-types (wasm-validation-call signature nil types))
         (after (wasm-execute-call index frame machine)))
    (implies (and (null (wasm-state-stop machine))
                  (equal (wasm-runtime-function-signature function) signature)
                  (or (not name) (equal results '(:i32)) (eq name :proc-exit))
                  (wasm-integer-types-p parameters)
                  (wasm-values-have-types-p types stack)
                  (not (eq next-types :invalid)))
             (and (not (eq (car (wasm-state-stop after)) :invalid-state))
                  (or (not name) (wasm-state-stop after)
                      (wasm-values-have-types-p
                       next-types (wasm-frame-stack (car (wasm-state-frames after))))))))
  :hints (("Goal"
           :use ((:instance wasm-execute-checked-defined-call)
                 (:instance wasm-validated-call-operands
                            (types (wasm-stack-value-types (wasm-frame-stack frame)))
                            (stack (wasm-frame-stack frame)))
                 (:instance wasm-execute-checked-wasi-call
                            (name (wasm-runtime-function-host-name (wasm-state-function index machine)))
                            (results (cadr signature))
                            (arguments (mv-nth 1 (wasm-pop-values
                                                  (car signature) (wasm-frame-stack frame))))
                            (frame (wasm-frame-with-stack
                                    (mv-nth 2 (wasm-pop-values
                                               (car signature) (wasm-frame-stack frame))) frame))
                            (rest-types
                             (wasm-validation-pop-types (revappend (car signature) nil)
                                                        (wasm-stack-value-types
                                                         (wasm-frame-stack frame))))))
           :in-theory (disable wasm-state-function wasm-state-stop wasm-state-frames
                               wasm-runtime-function-host-name wasm-state-store
                               wasm-validation-pop-types wasm-validation-call
                               wasm-integer-types-p wasm-values-have-types-p
                               wasm-pop-values wasm-execute-host-call wasm-state-with-stop
                               wasm-activation wasm-call-frame-available-p
                               wasm-stack-value-types acl2::revappend-removal))))

; A checked indirect call finds its i32 selector above the operands
; checked by the corresponding direct call.
(local
 (defthm wasm-validated-indirect-call-operands
   (let ((types (wasm-stack-value-types stack)))
     (implies (and (wasm-values-have-types-p types stack)
                   (not (eq (wasm-validation-call signature t types) :invalid)))
              (and (consp signature)
                   (wasm-value-has-type-p :i32 (car stack))
                   (wasm-values-have-types-p (wasm-stack-value-types (cdr stack)) (cdr stack))
                   (equal (wasm-validation-call signature nil (wasm-stack-value-types (cdr stack)))
                          (wasm-validation-call signature t types))
                   (not (eq (wasm-validation-call signature nil (wasm-stack-value-types (cdr stack)))
                            :invalid)))))
   :hints (("Goal"
            :expand ((wasm-stack-value-types stack)
                     (:free (types) (wasm-values-have-types-p types stack)))
            :in-theory (disable wasm-stack-value-types (:definition wasm-values-have-types-p)
                                wasm-value-has-type-p wasm-validation-effect)))
   :rule-classes nil))

; An indirect call with a matching table and type context either takes
; an architectural lookup trap or transfers the checked arguments.
; A nonnull table entry in the selected slot denotes a present function.
(defthmd wasm-execute-checked-indirect-call
  (let* ((table (wasm-state-table table-index machine))
         (signature (wasm-state-type type-index machine))
         (stack (wasm-frame-stack frame))
         (types (wasm-stack-value-types stack))
         (slot (wasm-value-bits (car stack)))
         (index (wasm-table-function slot table))
         (function (wasm-state-function index machine))
         (name (wasm-runtime-function-host-name function))
         (next-types (wasm-validation-call signature t types))
         (after (wasm-execute-call-indirect type-index table-index frame machine)))
    (implies (and (null (wasm-state-stop machine))
                  table (or (>= slot (wasm-table-size table)) (not index) function)
                  (or (not name) (equal (cadr signature) '(:i32)) (eq name :proc-exit)
                      (not (equal (wasm-runtime-function-signature function) signature)))
                  (wasm-integer-types-p (car signature))
                  (wasm-values-have-types-p types stack)
                  (not (eq next-types :invalid)))
             (and (not (eq (car (wasm-state-stop after)) :invalid-state))
                  (or (not name) (wasm-state-stop after)
                      (wasm-values-have-types-p
                       next-types (wasm-frame-stack (car (wasm-state-frames after))))))))
  :hints (("Goal"
           :use ((:instance wasm-validated-indirect-call-operands
                            (stack (wasm-frame-stack frame))
                            (signature (wasm-state-type type-index machine)))
                 (:instance wasm-execute-checked-call
                            (index
                             (wasm-table-function (wasm-value-bits (car (wasm-frame-stack frame)))
                                                  (wasm-state-table table-index machine)))
                            (signature (wasm-state-type type-index machine))
                            (frame (wasm-frame-with-stack (cdr (wasm-frame-stack frame)) frame))))
           :in-theory (disable wasm-state-table wasm-state-type wasm-state-function
                               wasm-state-stop wasm-state-frames wasm-state-with-stop
                               wasm-runtime-function-host-name wasm-runtime-function-signature
                               wasm-table-function wasm-table-size wasm-integer-types-p
                               wasm-value-has-type-p wasm-value-bits wasm-validation-call
                               wasm-execute-call wasm-values-have-types-p wasm-stack-value-types))))

; A checked call instruction resolves its static signature at the same
; index used by execution.
(defthmd wasm-execute-validated-direct-call
  (let* ((instruction (list :call index))
         (signature (nth index (cadr context)))
         (function (wasm-state-function index machine))
         (name (wasm-runtime-function-host-name function))
         (stack (wasm-frame-stack frame))
         (types (wasm-stack-value-types stack)))
    (implies (and (null (wasm-state-stop machine))
                  (equal (wasm-runtime-function-signature function) signature)
                  (wasm-integer-types-p (car signature))
                  (or (not name) (equal (cadr signature) '(:i32)) (eq name :proc-exit))
                  (wasm-values-have-types-p types stack)
                  (not (eq (wasm-validation-instruction instruction types labels
                                                        context locals results) :invalid)))
             (not (eq (car (wasm-state-stop
                            (wasm-execute-instruction instruction frame machine)))
                      :invalid-state))))
  :hints (("Goal"
           :use ((:instance wasm-execute-checked-call (signature (nth index (cadr context)))))
           :in-theory (disable wasm-execute-call wasm-validation-call wasm-state-function
                               wasm-state-stop wasm-state-frames wasm-frame-stack
                               wasm-runtime-function-signature wasm-runtime-function-host-name
                               wasm-stack-value-types wasm-integer-types-p
                               wasm-values-have-types-p))))

; A checked indirect call instruction uses the declared signature and an
; instantiated table. Lookup failures in that table are architectural traps.
(defthmd wasm-execute-validated-indirect-call
  (let* ((instruction (list :call_indirect type-index table-index))
         (signature (nth type-index (car context)))
         (stack (wasm-frame-stack frame))
         (types (wasm-stack-value-types stack))
         (table (wasm-state-table table-index machine))
         (slot (wasm-value-bits (car stack)))
         (index (wasm-table-function slot table))
         (function (wasm-state-function index machine))
         (name (wasm-runtime-function-host-name function)))
    (implies (and (null (wasm-state-stop machine))
                  (equal (wasm-state-type type-index machine) signature)
                  table (or (>= slot (wasm-table-size table)) (not index) function)
                  (wasm-integer-types-p (car signature))
                  (or (not name) (equal (cadr signature) '(:i32)) (eq name :proc-exit)
                      (not (equal (wasm-runtime-function-signature function) signature)))
                  (wasm-values-have-types-p types stack)
                  (not (eq (wasm-validation-instruction instruction types labels
                                                        context locals results) :invalid)))
             (not (eq (car (wasm-state-stop
                            (wasm-execute-instruction instruction frame machine)))
                      :invalid-state))))
  :hints (("Goal"
           :use ((:instance wasm-execute-checked-indirect-call))
           :in-theory (disable wasm-execute-call-indirect wasm-validation-call
                               wasm-state-function wasm-state-type wasm-state-table
                               wasm-state-stop wasm-state-frames wasm-frame-stack
                               wasm-runtime-function-signature wasm-runtime-function-host-name
                               wasm-stack-value-types wasm-integer-types-p wasm-value-bits
                               wasm-table-function wasm-table-size wasm-values-have-types-p))))

; On normal completion the interpreter puts the callee's results over the
; caller's saved operands before any further administrative closure.
(defthmd wasm-close-frames-transfers-callee-results
  (let* ((closed (wasm-close-labels (wasm-frame-code callee) (wasm-frame-stack callee)
                                    (wasm-frame-labels callee)))
         (values (revappend (mv-nth 2 closed) nil))
         (operands (revappend values (wasm-frame-stack caller))))
    (implies (and (null (mv-nth 0 closed))
                  (endp (mv-nth 1 closed))
                  (true-listp results)
                  (wasm-values-have-types-p (revappend results nil) (mv-nth 2 closed))
                  (wasm-values-have-types-p rest-types (wasm-frame-stack caller)))
             (and (equal (wasm-close-frames (list* callee caller frames))
                         (wasm-close-frames
                          (cons (wasm-frame-with-stack operands caller) frames)))
                  (wasm-values-have-types-p (revappend results rest-types) operands))))
  :hints (("Goal"
           :expand ((wasm-close-frames (list* callee caller frames)))
           :use ((:instance wasm-reversed-results-have-signature
                            (stack (mv-nth 2
                                           (wasm-close-labels
                                            (wasm-frame-code callee)
                                            (wasm-frame-stack callee)
                                            (wasm-frame-labels callee)))))
                 (:instance wasm-values-have-types-p-of-revappend
                            (types results)
                            (values (revappend
                                     (mv-nth 2 (wasm-close-labels
                                                (wasm-frame-code callee)
                                                (wasm-frame-stack callee)
                                                (wasm-frame-labels callee))) nil))
                            (suffix (wasm-frame-stack caller)) (suffix-types rest-types)))
           :in-theory (disable wasm-close-frames wasm-close-labels wasm-frame-with-stack
                               wasm-reversed-results-have-signature
                               wasm-values-have-types-p-of-revappend
                               wasm-values-have-types-p acl2::revappend-removal))))
