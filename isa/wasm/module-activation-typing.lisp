(in-package "BOYMOO-ISA")

(include-book "module-control-soundness")
(include-book "module-call-soundness")

; This supplies a representative value for each declared result type.
(defun wasm-control-result-values (types)
  (if (endp types)
      nil
    (cons (wasm-make-value (car types) 0)
          (wasm-control-result-values (cdr types)))))

; A suspended frame's continuation checks with its expected result
; values placed over the saved operands. The expected values may be
; replaced by any values of the same types when the callee finishes.
(defun wasm-suspended-frame-typed-p (frame awaited context locals results storagep)
  (let ((stack (wasm-frame-stack frame)))
    (and (wasm-integer-types-p awaited)
         (wasm-values-have-types-p (wasm-stack-value-types stack) stack)
         (or (not storagep)
             (wasm-runtime-local-context-p locals (wasm-frame-locals frame)))
         (wasm-control-frame-p
          (wasm-frame-with-stack (revappend (wasm-control-result-values awaited) stack) frame)
          context locals results storagep))))

; Each declaration contains a local context and the function result types.
; The active function's result types are the first caller's awaited types.
(defun wasm-suspended-activations-typed-p (frames declarations awaited context outer-results storagep)
  (if (endp frames)
      (and (null frames) (null declarations) (equal awaited outer-results))
    (let* ((declaration (car declarations))
           (locals (car declaration))
           (results (cadr declaration)))
      (and (consp declarations)
           (wasm-suspended-frame-typed-p (car frames) awaited context locals results storagep)
           (wasm-suspended-activations-typed-p
            (cdr frames) (cdr declarations) results context outer-results storagep)))))

; The active frame has its operands, and each suspended frame has its own
; continuation typed at the eventual results of the preceding activation.
(defun wasm-activations-typed-p (frames declarations context outer-results storagep)
  (let* ((declaration (car declarations))
         (locals (car declaration))
         (results (cadr declaration)))
    (and (consp frames) (consp declarations)
         (or (not storagep)
             (wasm-runtime-local-context-p locals (wasm-frame-locals (car frames))))
         (wasm-control-frame-p (car frames) context locals results storagep)
         (wasm-suspended-activations-typed-p
          (cdr frames) (cdr declarations) results context outer-results storagep))))

; A typed activation stack has an active frame.
(local
 (defthm wasm-typed-activations-present
   (implies (wasm-activations-typed-p frames declarations context outer-results storagep)
            (consp frames))
   :rule-classes :forward-chaining))

; Closing frames discards a prefix of their local and result declarations.
(defun wasm-activations-typed-with-declaration-suffix-p
    (frames declarations context outer-results storagep)
  (and (consp declarations)
       (or (wasm-activations-typed-p frames declarations context outer-results storagep)
           (wasm-activations-typed-with-declaration-suffix-p
            frames (cdr declarations) context outer-results storagep))))

; The representative values have the specified result types.
(local
 (defthm wasm-control-result-values-have-types
   (implies (wasm-integer-types-p types)
            (wasm-values-have-types-p types (wasm-control-result-values types)))
   :hints (("Goal" :induct (wasm-control-result-values types)
            :in-theory (disable wasm-make-value wasm-value-has-type-p)))))

; The typing of a continuation depends on the operand types.
(local
 (defthm wasm-control-continuation-with-replacement-operands
   (let ((types (wasm-stack-value-types stack)))
     (implies (and (wasm-control-continuation-p code stack labels context locals results storagep)
                   (wasm-values-have-types-p types replacement))
              (wasm-control-continuation-p code replacement labels context locals results storagep)))
   :hints (("Goal"
            :use ((:instance wasm-stack-value-types-of-typed-values
                             (types (wasm-stack-value-types stack)) (stack replacement)))
            :in-theory (disable wasm-control-code-p wasm-control-labels-p
                                wasm-validation-region-p wasm-static-label-types
                                wasm-stack-control-result-types wasm-stack-value-types
                                wasm-stack-value-types-of-typed-values
                                wasm-values-have-types-p wasm-integer-types-p)))
   :rule-classes nil))

; Returning with well-typed values makes a suspended caller a typed
; active frame at the same code and control label boundary.
(defthmd wasm-activate-checked-suspended-frame
  (implies (and (wasm-suspended-frame-typed-p frame awaited context locals results storagep)
                (wasm-values-have-types-p awaited values))
           (let ((next (wasm-frame-with-stack (revappend values (wasm-frame-stack frame)) frame)))
             (and (wasm-control-frame-p next context locals results storagep)
                  (or (not storagep)
                      (wasm-runtime-local-context-p locals (wasm-frame-locals next))))))
  :hints (("Goal"
           :use ((:instance wasm-control-continuation-with-replacement-operands
                            (code (wasm-frame-code frame)) (labels (wasm-frame-labels frame))
                            (stack (revappend (wasm-control-result-values awaited)
                                              (wasm-frame-stack frame)))
                            (replacement (revappend values (wasm-frame-stack frame))))
                 (:instance wasm-values-have-types-p-of-revappend
                            (types awaited)
                            (suffix-types (wasm-stack-value-types (wasm-frame-stack frame)))
                            (suffix (wasm-frame-stack frame)))
                 (:instance wasm-values-have-types-p-of-revappend
                            (types awaited) (values (wasm-control-result-values awaited))
                            (suffix-types (wasm-stack-value-types (wasm-frame-stack frame)))
                            (suffix (wasm-frame-stack frame)))
                 (:instance wasm-stack-value-types-of-typed-values
                            (types (revappend awaited (wasm-stack-value-types (wasm-frame-stack frame))))
                            (stack (revappend (wasm-control-result-values awaited)
                                              (wasm-frame-stack frame)))))
           :in-theory (disable wasm-control-continuation-p wasm-control-result-values
                               wasm-runtime-local-context-p
                               wasm-values-have-types-p wasm-values-have-types-p-of-revappend
                               wasm-stack-value-types wasm-stack-value-types-of-typed-values
                               acl2::revappend-removal))))

; Closing labels of a checked frame gives valid pending code or the typed
; function results. Local variables stay in the same activation.
(defthmd wasm-close-typed-active-frame
  (let* ((code (wasm-frame-code frame))
         (stack (wasm-frame-stack frame))
         (labels (wasm-frame-labels frame))
         (closed (wasm-close-labels code stack labels))
         (next-code (mv-nth 1 closed))
         (next-stack (mv-nth 2 closed))
         (next-labels (mv-nth 3 closed)))
    (implies (wasm-control-frame-p frame context locals results storagep)
             (and (null (mv-nth 0 closed))
                  (if (consp next-code)
                      (let ((next (wasm-frame-with-control next-code next-stack next-labels frame)))
                        (and (wasm-control-frame-p next context locals results storagep)
                             (equal (wasm-frame-locals next) (wasm-frame-locals frame))))
                    (and (wasm-values-have-types-p (revappend results nil) next-stack)
                         (wasm-values-have-types-p results (revappend next-stack nil)))))))
  :hints (("Goal"
           :use ((:instance wasm-close-labels-preserves-checked-continuation
                            (code (wasm-frame-code frame)) (stack (wasm-frame-stack frame))
                            (labels (wasm-frame-labels frame)))
                 (:instance wasm-stack-control-completed-region
                            (code (mv-nth 1 (wasm-close-labels
                                             (wasm-frame-code frame) (wasm-frame-stack frame)
                                             (wasm-frame-labels frame))))
                            (stack (mv-nth 2 (wasm-close-labels
                                              (wasm-frame-code frame) (wasm-frame-stack frame)
                                              (wasm-frame-labels frame))))
                            (labels nil))
                 (:instance wasm-reversed-results-have-signature
                            (stack (mv-nth 2 (wasm-close-labels
                                              (wasm-frame-code frame) (wasm-frame-stack frame)
                                              (wasm-frame-labels frame))))))
           :in-theory (disable wasm-close-labels wasm-control-code-p wasm-control-labels-p
                               wasm-validation-region-p wasm-values-have-types-p
                               wasm-reversed-results-have-signature acl2::revappend-removal))))

; Returning values to the first suspended frame preserves the typing of
; the remaining activation stack with its corresponding type declarations.
(defthmd wasm-typed-activations-after-result-transfer
  (let* ((awaited (cadar declarations))
         (caller (cadr frames))
         (stack (revappend values (wasm-frame-stack caller)))
         (resumed (cons (wasm-frame-with-stack stack caller) (cddr frames))))
    (implies (and (wasm-activations-typed-p frames declarations context outer-results storagep)
                  (consp (cdr frames))
                  (wasm-values-have-types-p awaited values))
             (wasm-activations-typed-p resumed (cdr declarations) context outer-results storagep)))
  :hints (("Goal"
           :use ((:instance wasm-activate-checked-suspended-frame
                            (frame (cadr frames)) (awaited (cadar declarations))
                            (locals (caadr declarations)) (results (cadadr declarations))))
           :in-theory (disable wasm-suspended-frame-typed-p
                               wasm-control-frame-p wasm-frame-with-stack
                               wasm-runtime-local-context-p wasm-values-have-types-p))))

; This induction advances both the runtime frames and their corresponding
; declaration list when administrative completion returns to a caller.
(local
 (defun wasm-activation-closure-induction (frames declarations)
   (declare (xargs :measure (len frames)
                   :hints (("Goal" :in-theory (disable wasm-close-labels wasm-frame-with-stack)))))
   (if (and (consp frames) (consp (cdr frames)))
       (let ((frame (car frames))
             (caller (cadr frames)))
         (mv-let (stop code stack remaining-labels)
             (wasm-close-labels (wasm-frame-code frame) (wasm-frame-stack frame)
                                (wasm-frame-labels frame))
           (declare (ignore remaining-labels))
           (if (or stop (consp code))
               declarations
             (let ((operands (revappend (revappend stack nil) (wasm-frame-stack caller))))
               (wasm-activation-closure-induction
                (cons (wasm-frame-with-stack operands caller) (cddr frames))
                (cdr declarations))))))
     declarations)))

; Closing the innermost checked frame either leaves it ready, resumes the
; next checked caller, or finishes the invocation with the outer results.
(local
 (defthm wasm-close-one-typed-activation
   (let* ((frame (car frames))
          (closed (wasm-close-labels (wasm-frame-code frame) (wasm-frame-stack frame)
                                     (wasm-frame-labels frame)))
          (code (mv-nth 1 closed))
          (stack (mv-nth 2 closed))
          (labels (mv-nth 3 closed))
          (values (revappend stack nil))
          (caller (cadr frames))
          (resumed (cons (wasm-frame-with-stack (revappend values (wasm-frame-stack caller)) caller)
                         (cddr frames)))
          (ready (cons (wasm-frame-with-control code stack labels frame) (cdr frames))))
     (implies
      (wasm-activations-typed-p frames declarations context outer-results storagep)
      (and (consp frames) (consp declarations) (null (mv-nth 0 closed))
           (cond
            ((consp code)
             (and (equal (wasm-close-frames frames) (mv nil nil ready))
                  (wasm-activations-typed-p ready declarations context outer-results storagep)))
            ((consp (cdr frames))
             (and (equal (wasm-close-frames frames) (wasm-close-frames resumed))
                  (wasm-activations-typed-p resumed (cdr declarations)
                                            context outer-results storagep)))
            (t
             (and (equal (wasm-close-frames frames) (mv '(:returned) values nil))
                  (wasm-values-have-types-p outer-results values)))))))
   :hints (("Goal"
            :use ((:instance wasm-close-typed-active-frame
                             (frame (car frames)) (locals (caar declarations))
                             (results (cadar declarations)))
                  (:instance wasm-typed-activations-after-result-transfer
                             (values
                              (revappend
                               (mv-nth 2
                                       (wasm-close-labels
                                        (wasm-frame-code (car frames))
                                        (wasm-frame-stack (car frames))
                                        (wasm-frame-labels (car frames)))) nil))))
            :expand ((wasm-close-frames frames))
            :in-theory (disable wasm-close-frames wasm-close-labels wasm-frame-with-stack
                                wasm-control-frame-p wasm-runtime-local-context-p
                                wasm-values-have-types-p acl2::revappend-removal)))
   :rule-classes nil))

; The administrative engine preserves checked caller continuations through
; any number of normal completions and returns the outer signature's values.
(defthmd wasm-close-typed-activations
  (let ((closed (wasm-close-frames frames)))
    (implies (wasm-activations-typed-p frames declarations context outer-results storagep)
             (if (equal (mv-nth 0 closed) '(:returned))
                 (and (null (mv-nth 2 closed))
                      (wasm-values-have-types-p outer-results (mv-nth 1 closed)))
               (and (null (mv-nth 0 closed))
                    (wasm-activations-typed-with-declaration-suffix-p
                     (mv-nth 2 closed) declarations context outer-results storagep)))))
  :hints (("Goal"
           :induct (wasm-activation-closure-induction frames declarations)
           :in-theory (disable wasm-close-frames wasm-close-labels wasm-frame-with-stack
                               wasm-activations-typed-p wasm-control-frame-p
                               wasm-suspended-activations-typed-p wasm-frame-stack
                               wasm-frame-labels wasm-frame-code wasm-frame-with-control
                               wasm-runtime-local-context-p wasm-values-have-types-p
                               acl2::revappend-removal))
          ("Subgoal *1/3" :use ((:instance wasm-close-one-typed-activation)))
          ("Subgoal *1/2" :use ((:instance wasm-close-one-typed-activation)))
          ("Subgoal *1/1" :use ((:instance wasm-close-one-typed-activation)))))

; The local context of an installed definition uses its signature and groups.
(defun wasm-installed-local-context (function)
  (let ((parameters (car (wasm-runtime-function-signature function))))
    (list parameters (len parameters) (wasm-runtime-function-locals function))))

; A typed installed definition has a checked body, integer signature and
; encoded local groups. Its body may include checked call instructions.
(defun wasm-installed-definition-typed-p (function context storagep)
  (let* ((signature (wasm-runtime-function-signature function))
         (parameters (car signature))
         (results (cadr signature))
         (locals (wasm-installed-local-context function))
         (body (wasm-runtime-function-body function)))
    (and function
         (null (wasm-runtime-function-host-name function))
         (wasm-integer-types-p parameters)
         (wasm-integer-types-p results)
         (<= (len parameters) #x100000000)
         (wasm-local-declarations-p (wasm-runtime-function-locals function))
         (wasm-control-code-p body storagep)
         (wasm-validation-region-p body nil (list (list results)) context locals results results))))

; Entering a checked installed definition establishes its body and locals
; at the requested activation depth.
(defthmd wasm-checked-installed-activation
  (let* ((locals (wasm-installed-local-context function))
         (signature (wasm-runtime-function-signature function))
         (results (cadr signature))
         (callee (wasm-frame-with-depth depth (wasm-activation index function arguments))))
    (implies (and (wasm-installed-definition-typed-p function context storagep)
                  (wasm-values-have-types-p (car signature) arguments))
             (and (wasm-control-frame-p callee context locals results storagep)
                  (wasm-runtime-local-context-p locals (wasm-frame-locals callee)))))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-defined-activation
                            (locals (wasm-installed-local-context function)))
                 (:instance wasm-defined-activation-fields)
                 (:instance wasm-runtime-local-context-of-initialization
                            (parameters (car (wasm-runtime-function-signature function)))
                            (groups (wasm-runtime-function-locals function))))
           :in-theory (disable wasm-activation wasm-frame-with-depth wasm-frame-locals
                               wasm-frame-code wasm-frame-stack wasm-frame-labels
                               wasm-runtime-function-signature wasm-runtime-function-locals
                               wasm-runtime-function-body wasm-runtime-function-host-name
                               wasm-control-continuation-p wasm-control-code-p
                               wasm-validation-region-p wasm-make-locals
                               wasm-runtime-local-context-p wasm-local-declarations-p
                               wasm-values-have-types-p wasm-integer-types-p))))

; A validated direct call leaves the caller ready to accept the declared
; result types above the part of its operand stack below the arguments.
(defthmd wasm-checked-call-suspends-typed-caller
  (let* ((signature (nth index (cadr context)))
         (parameters (car signature))
         (awaited (cadr signature))
         (code (cons (list :call index) (wasm-frame-code caller)))
         (stack (wasm-frame-stack caller))
         (labels (wasm-frame-labels caller))
         (popped (wasm-pop-values parameters stack))
         (suspended (wasm-frame-with-stack (mv-nth 2 popped) caller)))
    (implies (and (wasm-integer-types-p parameters) (wasm-integer-types-p awaited)
                  (wasm-runtime-local-context-p locals (wasm-frame-locals caller))
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (and (mv-nth 0 popped)
                  (wasm-values-have-types-p parameters (mv-nth 1 popped))
                  (wasm-suspended-frame-typed-p suspended awaited context locals results storagep))))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-unstructured-head
                            (code (cons (list :call index) (wasm-frame-code caller)))
                            (stack (wasm-frame-stack caller)) (labels (wasm-frame-labels caller)))
                 (:instance wasm-stack-control-fall-through
                            (code (cons (list :call index) (wasm-frame-code caller)))
                            (stack (wasm-frame-stack caller)) (labels (wasm-frame-labels caller))
                            (new-stack
                             (revappend
                              (wasm-control-result-values (cadr (nth index (cadr context))))
                              (mv-nth 2 (wasm-pop-values (car (nth index (cadr context)))
                                                         (wasm-frame-stack caller))))))
                 (:instance wasm-validated-call-operands
                            (signature (nth index (cadr context)))
                            (stack (wasm-frame-stack caller))
                            (types (wasm-stack-value-types (wasm-frame-stack caller))))
                 (:instance wasm-call-resume-with-checked-results
                            (signature (nth index (cadr context)))
                            (stack (wasm-frame-stack caller))
                            (types (wasm-stack-value-types (wasm-frame-stack caller)))
                            (values (wasm-control-result-values (cadr (nth index (cadr context))))))
                 (:instance wasm-stack-value-types-of-typed-values
                            (types (wasm-validation-pop-types
                                     (revappend (car (nth index (cadr context))) nil)
                                     (wasm-stack-value-types (wasm-frame-stack caller))))
                            (stack (mv-nth 2 (wasm-pop-values (car (nth index (cadr context)))
                                                              (wasm-frame-stack caller))))))
           :in-theory (disable wasm-control-code-p wasm-control-labels-p wasm-validation-region-p
                               wasm-runtime-local-context-p wasm-integer-types-p len
                               wasm-stack-value-types wasm-stack-value-types-of-typed-values
                               wasm-control-result-values wasm-values-have-types-p
                               wasm-validation-pop-types wasm-validation-call wasm-pop-values
                               wasm-validation-effect wasm-validation-pop
                               acl2::revappend-removal))))

; A pending typed frame exposes its active region and local declarations.
(local
 (defthm wasm-active-region-from-typed-activations
   (let* ((frame (car frames))
          (locals (caar declarations))
          (results (cadar declarations)))
     (implies (wasm-activations-typed-p frames declarations context outer-results storagep)
              (and (consp frames) (consp declarations)
                   (or (not storagep)
                       (wasm-runtime-local-context-p locals (wasm-frame-locals frame)))
                   (wasm-values-have-types-p (wasm-stack-value-types (wasm-frame-stack frame))
                                             (wasm-frame-stack frame))
                   (wasm-control-continuation-p
                    (wasm-frame-code frame) (wasm-frame-stack frame) (wasm-frame-labels frame)
                    context locals results storagep))))
   :hints (("Goal" :in-theory (disable wasm-validation-region-p wasm-control-code-p
                                       wasm-control-labels-p wasm-values-have-types-p
                                       wasm-runtime-local-context-p wasm-stack-value-types
                                       wasm-suspended-activations-typed-p)))
   :rule-classes nil))

; A typed callee above a correctly suspended caller extends the checked
; activation stack with the callee's declarations.
(local
 (defthm wasm-typed-activations-after-call-push
   (implies (and (wasm-activations-typed-p frames declarations context outer-results storagep)
                 (wasm-control-frame-p callee context callee-locals callee-results storagep)
                 (or (not storagep)
                     (wasm-runtime-local-context-p callee-locals (wasm-frame-locals callee)))
                 (wasm-suspended-frame-typed-p
                  caller callee-results context (caar declarations) (cadar declarations) storagep))
            (wasm-activations-typed-p
             (list* callee caller (cdr frames))
             (cons (list callee-locals callee-results) declarations) context outer-results storagep))
   :hints (("Goal" :in-theory (disable wasm-control-frame-p wasm-suspended-frame-typed-p
                                       wasm-runtime-local-context-p)))
   :rule-classes nil))

; The static effect of a direct call is the effect of its declared signature.
(local
 (defthm wasm-activation-declared-direct-call-effect
   (equal (wasm-validation-instruction (list :call index) types labels context locals results)
          (wasm-validation-call (nth index (cadr context)) nil types))
   :hints (("Goal" :in-theory (disable wasm-validation-call)))))

; The direct call head checks its operands against the declared signature.
(local
 (defthm wasm-direct-head-uses-declared-signature
   (let* ((code (wasm-frame-code frame))
          (stack (wasm-frame-stack frame))
          (labels (wasm-frame-labels frame)))
     (implies (and (consp code) (equal (car code) (list :call index))
                   (wasm-control-continuation-p code stack labels context locals results storagep))
              (not (eq (wasm-validation-call (nth index (cadr context)) nil
                                             (wasm-stack-value-types stack))
                       :invalid))))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-unstructured-head
                             (code (wasm-frame-code frame))
                             (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame)))
                  (:instance wasm-activation-declared-direct-call-effect
                             (types (wasm-stack-value-types (wasm-frame-stack frame)))
                             (labels (wasm-static-label-types (wasm-frame-labels frame)))))
            :in-theory (disable wasm-control-continuation-p wasm-validation-region-p
                                wasm-validation-instruction wasm-validation-call
                                wasm-activation-declared-direct-call-effect wasm-find-integer-signature
                                wasm-find-memory-mnemonic wasm-frame-code wasm-frame-stack
                                wasm-frame-labels wasm-stack-value-types)
            :do-not-induct t))
   :rule-classes nil))

; Preparing a control continuation changes its code, stack and labels.
(local
 (defthm wasm-activation-fields-of-with-control
   (let ((next (wasm-frame-with-control code stack labels frame)))
     (and (equal (wasm-frame-code next) code)
          (equal (wasm-frame-stack next) stack)
          (equal (wasm-frame-labels next) labels)
          (equal (wasm-frame-locals next) (wasm-frame-locals frame))))))

; A nonempty sequence is its pending instruction followed by its continuation.
(local
 (defthm wasm-activation-cons-of-pending-instruction
   (implies (and (consp code) (equal (car code) instruction))
            (equal (cons instruction (cdr code)) code))
   :rule-classes nil))

; Executing a validated direct call to a checked definition retains a
; checked caller and enters a checked callee. The configured activation
; limit may stop the call before the new frame is entered.
(defthmd wasm-direct-call-pushes-typed-activations
  (let* ((frames (wasm-state-frames machine))
         (current (car frames))
         (code (wasm-frame-code current))
         (stack (wasm-frame-stack current))
         (labels (wasm-frame-labels current))
         (instruction (list :call index))
         (frame (wasm-frame-with-control (cdr code) stack labels current))
         (function (wasm-state-function index machine))
         (signature (nth index (cadr context)))
         (callee-locals (wasm-installed-local-context function))
         (after (wasm-execute-instruction instruction frame machine))
         (new-declarations (cons (list callee-locals (cadr signature)) declarations)))
    (implies (and storagep
                  (null (wasm-state-stop machine))
                  (wasm-activations-typed-p frames declarations context outer-results storagep)
                  (consp code) (equal (car code) instruction)
                  (wasm-installed-definition-typed-p function context storagep)
                  (equal (wasm-runtime-function-signature function) signature))
             (and (equal (wasm-state-store after) (wasm-state-store machine))
                  (mv-nth 0 (wasm-pop-values (car signature) stack))
                  (if (wasm-call-frame-available-p machine)
                      (and (null (wasm-state-stop after))
                           (wasm-activations-typed-p (wasm-state-frames after) new-declarations
                                                     context outer-results storagep))
                    (equal (wasm-state-stop after) '(:exhaustion :call-stack))))))
  :hints (("Goal"
           :use ((:instance wasm-active-region-from-typed-activations
                            (frames (wasm-state-frames machine)))
                 (:instance wasm-activation-cons-of-pending-instruction
                            (code (wasm-frame-code (car (wasm-state-frames machine))))
                            (instruction (list :call index)))
                 (:instance wasm-direct-head-uses-declared-signature
                            (frame (car (wasm-state-frames machine)))
                            (locals (caar declarations)) (results (cadar declarations)))
                 (:instance wasm-checked-call-suspends-typed-caller
                            (caller (wasm-frame-with-control
                                     (cdr (wasm-frame-code (car (wasm-state-frames machine))))
                                     (wasm-frame-stack (car (wasm-state-frames machine)))
                                     (wasm-frame-labels (car (wasm-state-frames machine)))
                                     (car (wasm-state-frames machine))))
                            (locals (caar declarations)) (results (cadar declarations)))
                 (:instance wasm-execute-checked-defined-call
                            (signature (nth index (cadr context)))
                            (frame (wasm-frame-with-control
                                    (cdr (wasm-frame-code (car (wasm-state-frames machine))))
                                    (wasm-frame-stack (car (wasm-state-frames machine)))
                                    (wasm-frame-labels (car (wasm-state-frames machine)))
                                    (car (wasm-state-frames machine)))))
                 (:instance wasm-checked-installed-activation
                            (function (wasm-state-function index machine))
                            (depth (1+ (wasm-state-call-depth machine)))
                            (arguments
                             (mv-nth 1 (wasm-pop-values
                                        (car (nth index (cadr context)))
                                        (wasm-frame-stack (car (wasm-state-frames machine)))))))
                 (:instance wasm-typed-activations-after-call-push
                            (frames (wasm-state-frames machine))
                            (callee-locals (wasm-installed-local-context
                                            (wasm-state-function index machine)))
                            (callee-results (cadr (nth index (cadr context))))
                            (caller
                             (wasm-frame-with-stack
                              (mv-nth 2 (wasm-pop-values
                                         (car (nth index (cadr context)))
                                         (wasm-frame-stack (car (wasm-state-frames machine)))))
                              (wasm-frame-with-control
                               (cdr (wasm-frame-code (car (wasm-state-frames machine))))
                               (wasm-frame-stack (car (wasm-state-frames machine)))
                               (wasm-frame-labels (car (wasm-state-frames machine)))
                               (car (wasm-state-frames machine)))))
                            (callee
                             (wasm-frame-with-depth
                              (1+ (wasm-state-call-depth machine))
                              (wasm-activation
                               index (wasm-state-function index machine)
                               (mv-nth 1 (wasm-pop-values
                                          (car (nth index (cadr context)))
                                          (wasm-frame-stack (car (wasm-state-frames machine))))))))))
           :in-theory (disable wasm-execute-call wasm-state-stop wasm-state-frames wasm-state-store
                               wasm-state-function wasm-runtime-function-signature
                               wasm-runtime-function-host-name wasm-runtime-function-locals
                               wasm-runtime-function-body wasm-suspended-frame-typed-p
                               wasm-control-code-p wasm-validation-region-p
                               wasm-control-continuation-p wasm-control-frame-p
                               wasm-activations-typed-p wasm-runtime-local-context-p
                               wasm-local-declarations-p wasm-integer-types-p
                               wasm-frame-code wasm-frame-stack wasm-frame-labels wasm-frame-locals
                               wasm-frame-with-control wasm-frame-with-stack
                               wasm-frame-with-depth wasm-activation
                               wasm-call-frame-available-p wasm-state-call-depth
                               wasm-pop-values wasm-validation-call wasm-values-have-types-p
                               wasm-stack-value-types wasm-validation-instruction
                               wasm-find-integer-signature wasm-find-memory-mnemonic))))

; An activation's declarations come from its installed function.
(defun wasm-activation-declarations (frames functions)
  (if (endp frames)
      nil
    (let* ((index (wasm-frame-function (car frames)))
           (function (wasm-vector-ref index functions))
           (results (cadr (wasm-runtime-function-signature function))))
      (cons (list (wasm-installed-local-context function) results)
            (wasm-activation-declarations (cdr frames) functions)))))

; Updating a later field keeps the first frame field intact.
(local
 (defthm wasm-activation-first-field-of-update
   (implies (posp index)
            (equal (car (update-nth index value frame)) (car frame)))
   :hints (("Goal" :expand ((update-nth index value frame))))))

; Updating an activation's operands or control keeps its function identity.
(local
 (defthm wasm-activation-function-of-frame-updates
   (and (equal (wasm-frame-function (wasm-frame-with-stack stack frame))
               (wasm-frame-function frame))
        (equal (wasm-frame-function (wasm-frame-with-control code stack labels frame))
               (wasm-frame-function frame))
        (equal (wasm-frame-function (wasm-frame-with-locals vector frame))
               (wasm-frame-function frame))
        (equal (wasm-frame-function (wasm-frame-with-depth depth frame))
               (wasm-frame-function frame)))
   :hints (("Goal" :in-theory (disable update-nth)))))

; Closing a frame's labels does not change its declaration lookup.
(local
 (defthm wasm-activation-declarations-with-outer-code
   (equal (wasm-activation-declarations
           (cons (wasm-frame-with-control code stack labels frame) frames) functions)
          (wasm-activation-declarations (cons frame frames) functions))
   :hints (("Goal" :in-theory (disable wasm-vector-ref wasm-installed-local-context
                                       wasm-runtime-function-signature wasm-frame-function
                                       wasm-frame-with-control)))))

; Restoring a suspended caller's operands keeps the caller's declarations.
(local
 (defthm wasm-activation-declarations-with-returned-values
   (equal (wasm-activation-declarations
           (cons (wasm-frame-with-stack stack frame) frames) functions)
          (wasm-activation-declarations (cons frame frames) functions))
   :hints (("Goal" :in-theory (disable wasm-vector-ref wasm-installed-local-context
                                       wasm-runtime-function-signature wasm-frame-function
                                       wasm-frame-with-stack)))))

; Administrative closure preserves the types projected from the surviving
; functions, or returns the outer function's result types.
(defthmd wasm-close-activations-by-installed-declarations
  (let* ((declarations (wasm-activation-declarations frames functions))
         (closed (wasm-close-frames frames))
         (remaining (mv-nth 2 closed)))
    (implies (wasm-activations-typed-p frames declarations context outer-results storagep)
             (if (equal (mv-nth 0 closed) '(:returned))
                 (and (null remaining)
                      (wasm-values-have-types-p outer-results (mv-nth 1 closed)))
               (and (null (mv-nth 0 closed))
                    (wasm-activations-typed-p
                     remaining (wasm-activation-declarations remaining functions)
                     context outer-results storagep)))))
  :hints (("Goal"
           :induct (wasm-close-frames frames)
           :in-theory (disable (:definition wasm-close-frames) wasm-close-labels
                               wasm-activations-typed-p wasm-control-frame-p
                               wasm-frame-with-control wasm-frame-with-stack
                               wasm-frame-code wasm-frame-stack wasm-frame-labels
                               wasm-frame-function wasm-vector-ref
                               wasm-values-have-types-p acl2::revappend-removal))
          ("Subgoal *1/5"
           :use ((:instance wasm-close-one-typed-activation
                            (declarations (wasm-activation-declarations frames functions)))))
          ("Subgoal *1/4"
           :use ((:instance wasm-close-one-typed-activation
                            (declarations (wasm-activation-declarations frames functions)))))
          ("Subgoal *1/3"
           :use ((:instance wasm-close-one-typed-activation
                            (declarations (wasm-activation-declarations frames functions)))))
          ("Subgoal *1/2"
           :use ((:instance wasm-close-one-typed-activation
                            (declarations (wasm-activation-declarations frames functions)))))
          ("Subgoal *1/1"
           :use ((:instance wasm-close-one-typed-activation
                            (declarations (wasm-activation-declarations frames functions)))))))

; The installed defined functions agree with the first COUNT declarations.
(defun wasm-installed-definitions-match-p (count context functions)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      t
    (let* ((index (1- count))
           (function (wasm-vector-ref index functions))
           (signature (nth index (cadr context))))
      (and (equal (wasm-runtime-function-signature function) signature)
           (wasm-installed-definition-typed-p function context :direct)
           (wasm-installed-definitions-match-p index context functions)))))

; A validated direct-call index resolves the matching installed function.
(local
 (defthm wasm-installed-definition-match-at-vector-index
   (let ((function (wasm-vector-ref index functions)))
     (implies (and (natp index) (natp count) (< index count)
                   (wasm-installed-definitions-match-p count context functions))
              (and (equal (wasm-runtime-function-signature function) (nth index (cadr context)))
                   (wasm-installed-definition-typed-p function context :direct))))
   :hints (("Goal" :induct (wasm-installed-definitions-match-p count context functions)
            :in-theory (disable wasm-vector-ref wasm-installed-definition-typed-p
                                wasm-runtime-function-signature nth)))
   :rule-classes nil))

; A validated direct-call index resolves the matching installed function.
(defthmd wasm-installed-definition-matches-at-index
  (let* ((functions (cadr (wasm-state-store machine)))
         (function (wasm-state-function index machine))
         (signature (nth index (cadr context))))
    (implies (and (natp index) (natp count) (< index count)
                  (wasm-installed-definitions-match-p count context functions))
             (and (equal (wasm-runtime-function-signature function) signature)
                  (wasm-installed-definition-typed-p function context :direct))))
  :hints (("Goal"
           :use ((:instance wasm-installed-definition-match-at-vector-index
                            (functions (cadr (wasm-state-store machine)))))
           :in-theory (disable wasm-state-store wasm-vector-ref wasm-installed-definitions-match-p
                               wasm-installed-definition-typed-p wasm-runtime-function-signature
                               nth))))

; A declared signature is present only at an index within the declaration list.
(local
 (defthm wasm-activation-nth-beyond-declarations
   (implies (and (natp index) (<= (len declarations) index))
            (equal (nth index declarations) nil))
   :hints (("Goal" :induct (nth index declarations)))))

; The direct-call domain gives the encoded form of each direct call.
(local
 (defthm wasm-direct-code-head-shape
   (let ((instruction (car code)))
     (implies (and (consp code) (wasm-control-code-p code :direct))
              (and (not (eq (car instruction) :call_indirect))
                   (implies (eq (car instruction) :call)
                            (and (natp (cadr instruction))
                                 (equal instruction (list :call (cadr instruction))))))))
   :hints (("Goal"
            :expand ((wasm-control-code-p code :direct))
            :in-theory (disable wasm-control-code-p wasm-straight-immediates-p
                                wasm-instruction-stack-prefix wasm-stack-only-instruction-p)))
   :rule-classes nil))

; These runtime declarations are stable for ordinary instructions and
; control transfers, including recursive calls to defined functions.
(defun wasm-defined-execution-context-p (context machine)
  (and (wasm-stack-control-type-context-p context machine)
       (wasm-runtime-store-context-p context (wasm-state-store machine))
       (wasm-installed-definitions-match-p (len (cadr context)) context
                                           (cadr (wasm-state-store machine)))))

; A live invocation has typed active and suspended frames under the
; installed declarations.
(defun wasm-defined-invocation-live-p (machine context outer-results)
  (let ((frames (wasm-state-frames machine)))
    (and (null (wasm-state-stop machine))
         (consp frames)
         (wasm-defined-execution-context-p context machine)
         (wasm-activations-typed-p
          frames (wasm-activation-declarations frames (cadr (wasm-state-store machine)))
          context outer-results :direct))))

; A bounded invocation can stay live, return its typed results, trap,
; or exhaust the configured activation limit.
(defun wasm-defined-invocation-safe-p (machine context outer-results)
  (let ((stop (wasm-state-stop machine)))
    (or (eq (car stop) :trap)
        (equal stop '(:exhaustion :call-stack))
        (if (equal stop '(:returned))
            (wasm-values-have-types-p outer-results (wasm-state-results machine))
          (wasm-defined-invocation-live-p machine context outer-results)))))

; The control replacement installs the given stop, frames and return values.
(local
 (defthm wasm-invocation-state-control-fields
   (let ((next (wasm-state-with-control frames stop values machine)))
     (and (equal (wasm-state-stop next) stop)
          (equal (wasm-state-frames next) frames)
          (equal (wasm-state-results next) values)))))

; Changing control leaves the installed declaration context available.
(local
 (defthm wasm-defined-execution-context-of-same-store
   (implies (and (wasm-defined-execution-context-p context before)
                 (equal (wasm-state-store after) (wasm-state-store before)))
            (wasm-defined-execution-context-p context after))
   :hints (("Goal"
            :in-theory (disable wasm-state-store wasm-stack-control-signatures-p
                                wasm-installed-definitions-match-p wasm-runtime-store-context-p
                                wasm-vector-of-list)))
   :rule-classes nil))

; Administrative closure preserves the declaration context and resulting
; activation types of an invocation using defined functions.
(defthmd wasm-ready-preserves-defined-invocation-safety
  (implies (wasm-defined-invocation-safe-p machine context outer-results)
           (wasm-defined-invocation-safe-p (wasm-ready machine) context outer-results))
  :hints (("Goal"
           :use ((:instance wasm-close-activations-by-installed-declarations
                            (frames (wasm-state-frames machine)) (storagep :direct)
                            (functions (cadr (wasm-state-store machine))))
                 (:instance wasm-defined-execution-context-of-same-store
                            (before machine) (after (wasm-ready machine))))
           :expand ((wasm-ready machine))
           :in-theory (disable wasm-ready wasm-close-frames wasm-close-labels
                               wasm-state-with-control
                               wasm-state-store wasm-state-frames wasm-state-stop
                               wasm-state-results wasm-frame-code
                               wasm-defined-execution-context-p wasm-control-frame-p
                               wasm-activations-typed-p wasm-activation-declarations
                               wasm-values-have-types-p))))

; Replacing a frame has the requested function index.
(local
 (defthm wasm-activation-function-after-replace
   (equal (wasm-frame-function (car (wasm-state-frames (wasm-replace-frame frame machine))))
          (wasm-frame-function frame))
   :hints (("Goal" :in-theory (disable wasm-state-frames wasm-frame-function
                                       wasm-state-with-frames)))))

; A continuing operand update preserves the function index.
(local
 (defthm wasm-activation-function-after-continue
   (equal (wasm-frame-function
           (car (wasm-state-frames (wasm-continue-with-stack stack frame machine))))
          (wasm-frame-function frame))
   :hints (("Goal" :in-theory (disable wasm-state-frames wasm-frame-function
                                       wasm-frame-with-stack wasm-replace-frame)))))

; A non-call instruction keeps the active function identity if it continues.
(defthmd wasm-execute-noncall-preserves-active-function-index
  (let ((after (wasm-execute-instruction instruction frame machine)))
    (implies (and (not (member-eq (car instruction) '(:call :call_indirect)))
                  (null (wasm-state-stop after)))
             (equal (wasm-frame-function (car (wasm-state-frames after)))
                    (wasm-frame-function frame))))
  :hints (("Goal"
           :in-theory (disable wasm-execute-call wasm-execute-call-indirect
                               wasm-find-integer-signature wasm-find-memory-mnemonic
                               wasm-integer-unary wasm-integer-binary
                               wasm-value-has-type-p wasm-value-type wasm-value-bits wasm-make-value
                               wasm-continue-with-stack wasm-replace-frame
                               wasm-frame-with-control wasm-frame-with-stack wasm-frame-with-locals
                               wasm-frame-function wasm-frame-locals wasm-frame-stack
                               wasm-state-frames wasm-state-stop wasm-state-with-stop
                               wasm-state-function wasm-state-memory wasm-state-data-index-p
                               wasm-state-global wasm-state-with-store-value wasm-local-write
                               wasm-memory-in-bounds-p wasm-memory-read wasm-memory-write
                               wasm-memory-grow wasm-memory-may-grow-p wasm-bulk-write
                               wasm-pop-values wasm-runtime-block-signature wasm-indexed-tail
                               wasm-function-label-suffix ash))))

; Replacing a non-function entry in the store preserves the function vector.
(local
 (defthm wasm-activation-functions-after-store-update
   (implies (not (equal (nfix space) 1))
            (equal (cadr (wasm-state-store
                          (wasm-state-with-store-value space index value machine)))
                   (cadr (wasm-state-store machine))))
   :hints (("Goal"
            :use ((:instance wasm-state-store-space-of-update (query 1)))
            :expand ((:free (items) (nth 1 items)) (:free (items) (nth 0 items)))
            :in-theory (disable wasm-state-store wasm-state-with-store-value wasm-vector-put)))))

; Consuming a growth decision preserves the function vector.
(local
 (defthm wasm-activation-functions-after-growth-choice
   (equal (cadr (wasm-state-store (wasm-state-with-growth choice machine)))
          (cadr (wasm-state-store machine)))))

; The non-call execution families preserve all installed function instances.
(local
 (defthm wasm-activation-store-after-frame-replacement
   (equal (wasm-state-store (wasm-replace-frame frame machine))
          (wasm-state-store machine))
   :hints (("Goal" :in-theory (disable wasm-state-with-frames wasm-state-store)))))

; The non-call execution families preserve all installed function instances.
(defthmd wasm-execute-noncall-preserves-function-vector
  (implies (not (member-eq (car instruction) '(:call :call_indirect)))
           (equal (cadr (wasm-state-store (wasm-execute-instruction instruction frame machine)))
                  (cadr (wasm-state-store machine))))
  :hints (("Goal"
           :use ((:instance wasm-execute-preserving-instruction-store))
           :in-theory (disable wasm-execute-call wasm-execute-call-indirect
                               wasm-enter-label wasm-branch-to wasm-indexed-tail
                               wasm-continue-with-stack wasm-replace-frame wasm-state-with-stop
                               wasm-find-integer-signature wasm-find-memory-mnemonic
                               wasm-integer-unary wasm-integer-binary
                               wasm-value-has-type-p wasm-value-type wasm-value-bits wasm-make-value
                               wasm-frame-locals wasm-frame-stack wasm-frame-labels
                               wasm-state-store wasm-state-with-store-value wasm-state-with-growth
                               wasm-state-memory wasm-state-data-index-p wasm-state-global
                               wasm-local-write wasm-local-read wasm-memory-pages
                               wasm-memory-in-bounds-p wasm-memory-read wasm-memory-write
                               wasm-memory-grow wasm-memory-may-grow-p wasm-bulk-write
                               wasm-pop-values wasm-runtime-block-signature
                               wasm-function-label-suffix ash))))

; Retaining the type and function vectors and store agreement retains the
; installed declarations needed for subsequent direct calls.
(local
 (defthm wasm-defined-execution-context-after-retaining
   (implies (and (wasm-defined-execution-context-p context before)
                 (null (wasm-state-stop after))
                 (wasm-runtime-store-retained-p context before after)
                 (equal (cadr (wasm-state-store after)) (cadr (wasm-state-store before))))
            (wasm-defined-execution-context-p context after))
   :hints (("Goal"
            :in-theory (disable wasm-state-store wasm-state-stop
                                wasm-installed-definitions-match-p
                                wasm-stack-control-signatures-p wasm-vector-of-list
                                wasm-runtime-store-context-p)))
   :rule-classes nil))

; The frame declarations stay the same when the retained activation
; still belongs to the same function and has its original callers.
(local
 (defthm wasm-activation-declarations-retained
   (implies (and (consp frames) (consp next)
                 (equal (wasm-frame-function (car next)) (wasm-frame-function (car frames)))
                 (equal (cdr next) (cdr frames)))
            (equal (wasm-activation-declarations next functions)
                   (wasm-activation-declarations frames functions)))
   :hints (("Goal"
            :in-theory (disable wasm-vector-ref wasm-frame-function
                                wasm-installed-local-context wasm-runtime-function-signature)))
   :rule-classes nil))

; Replacing the checked active frame under its existing declaration leaves
; the validity of each suspended caller in place.
(local
 (defthm wasm-activations-typed-after-replacing-active-frame
   (let ((locals (caar declarations))
         (results (cadar declarations)))
     (implies (and (wasm-activations-typed-p frames declarations context outer-results storagep)
                   (consp next) (equal (cdr next) (cdr frames))
                   (wasm-control-frame-p (car next) context locals results storagep)
                   (or (not storagep)
                       (wasm-runtime-local-context-p locals (wasm-frame-locals (car next)))))
              (wasm-activations-typed-p next declarations context outer-results storagep)))
   :hints (("Goal"
            :in-theory (disable wasm-control-frame-p wasm-suspended-activations-typed-p
                                wasm-runtime-local-context-p)))
   :rule-classes nil))

; This is the supplied continuation after the ready machine's next fetch.
(local
 (defun wasm-invocation-post-fetch (frame)
   (wasm-frame-with-control (cdr (wasm-frame-code frame)) (wasm-frame-stack frame)
                            (wasm-frame-labels frame) frame)))

; This executes the next instruction of a machine whose active region
; has already been made ready.
(local
 (defun wasm-invocation-raw-step (machine)
   (let ((frame (car (wasm-state-frames machine))))
     (wasm-execute-instruction (car (wasm-frame-code frame))
                               (wasm-invocation-post-fetch frame) machine))))

; The next non-call instruction retains the typing of the full activation stack.
(local
 (defthm wasm-typed-noncall-invocation-raw-step
   (let* ((frames (wasm-state-frames machine))
          (frame (car frames))
          (code (wasm-frame-code frame))
          (instruction (car code))
          (after (wasm-invocation-raw-step machine)))
     (implies (and (wasm-defined-invocation-live-p machine context outer-results)
                   (consp code)
                   (not (member-eq (car instruction) '(:call :call_indirect))))
              (wasm-defined-invocation-safe-p after context outer-results)))
   :hints (("Goal"
            :use ((:instance wasm-active-region-from-typed-activations
                             (frames (wasm-state-frames machine)) (storagep :direct)
                             (declarations (wasm-activation-declarations
                                            (wasm-state-frames machine)
                                            (cadr (wasm-state-store machine)))))
                  (:instance wasm-stack-control-execute-head
                             (code (wasm-frame-code (car (wasm-state-frames machine))))
                             (frame (wasm-invocation-post-fetch (car (wasm-state-frames machine))))
                             (storagep :direct)
                             (locals (caar (wasm-activation-declarations
                                            (wasm-state-frames machine)
                                            (cadr (wasm-state-store machine)))))
                             (results (cadar (wasm-activation-declarations
                                              (wasm-state-frames machine)
                                              (cadr (wasm-state-store machine))))))
                  (:instance wasm-execute-noncall-preserves-active-function-index
                             (instruction (car (wasm-frame-code (car (wasm-state-frames machine)))))
                             (frame (wasm-invocation-post-fetch (car (wasm-state-frames machine)))))
                  (:instance wasm-execute-noncall-preserves-function-vector
                             (instruction (car (wasm-frame-code (car (wasm-state-frames machine)))))
                             (frame (wasm-invocation-post-fetch (car (wasm-state-frames machine)))))
                  (:instance wasm-defined-execution-context-after-retaining
                             (before machine) (after (wasm-invocation-raw-step machine)))
                  (:instance wasm-activation-declarations-retained
                             (frames (wasm-state-frames machine))
                             (next (wasm-state-frames (wasm-invocation-raw-step machine)))
                             (functions (cadr (wasm-state-store machine))))
                  (:instance wasm-activations-typed-after-replacing-active-frame
                             (frames (wasm-state-frames machine)) (storagep :direct)
                             (declarations (wasm-activation-declarations
                                            (wasm-state-frames machine)
                                            (cadr (wasm-state-store machine))))
                             (next (wasm-state-frames (wasm-invocation-raw-step machine)))))
            :in-theory (disable wasm-activation-declarations wasm-activations-typed-p
                                wasm-runtime-store-context-p wasm-runtime-local-context-p
                                wasm-runtime-store-retained-p wasm-execute-instruction
                                wasm-control-frame-p wasm-control-continuation-p
                                wasm-state-stop wasm-state-frames wasm-state-store wasm-state-results
                                wasm-stack-control-type-context-p wasm-installed-definitions-match-p
                                wasm-frame-function wasm-frame-locals wasm-frame-code wasm-frame-stack
                                wasm-frame-labels wasm-frame-with-control
                                wasm-values-have-types-p)))
   :rule-classes nil))

; An activation created at an index belongs to that installed function.
(local
 (defthm wasm-created-activation-function
   (equal (wasm-frame-function (wasm-activation index function arguments)) index)
   :hints (("Goal" :in-theory (disable wasm-make-locals)))))

; The new activation adds the called function's declarations to the
; declarations for the retained caller and its callers.
(defthmd wasm-defined-call-activation-declarations
  (let* ((frames (wasm-state-frames machine))
         (functions (cadr (wasm-state-store machine)))
         (function (wasm-state-function index machine))
         (signature (wasm-runtime-function-signature function))
         (popped (wasm-pop-values (car signature) (wasm-frame-stack frame)))
         (after (wasm-execute-instruction (list :call index) frame machine))
         (callee-declaration (list (wasm-installed-local-context function) (cadr signature))))
    (implies (and (consp frames)
                  (equal (wasm-frame-function frame) (wasm-frame-function (car frames)))
                  function (not (wasm-runtime-function-host-name function))
                  (wasm-call-frame-available-p machine) (mv-nth 0 popped))
             (equal (wasm-activation-declarations (wasm-state-frames after) functions)
                    (cons callee-declaration (wasm-activation-declarations frames functions)))))
  :hints (("Goal"
           :use ((:instance wasm-defined-call-frames)
                 (:instance wasm-activation-declarations-retained
                            (frames (wasm-state-frames machine))
                            (next (cons frame (cdr (wasm-state-frames machine))))
                            (functions (cadr (wasm-state-store machine)))))
           :in-theory (disable wasm-execute-instruction wasm-frame-with-depth
                               wasm-frame-with-stack wasm-activation
                               wasm-runtime-function-signature wasm-runtime-function-host-name
                               wasm-installed-local-context wasm-state-frames wasm-state-store
                               wasm-pop-values wasm-frame-function wasm-frame-stack
                               wasm-call-frame-available-p wasm-state-call-depth wasm-vector-ref))))

; Checking a call requires a present function signature.
(local
 (defthm wasm-missing-function-signature-is-invalid
   (equal (wasm-validation-call nil indirectp types) :invalid)))

; The active region of a direct-call invocation excludes indirect calls.
(local
 (defthm wasm-direct-invocation-excludes-indirect-head
   (let* ((frames (wasm-state-frames machine))
          (code (wasm-frame-code (car frames))))
     (implies (and (wasm-defined-invocation-live-p machine context outer-results) (consp code))
              (not (eq (caar code) :call_indirect))))
   :hints (("Goal"
            :use ((:instance wasm-direct-code-head-shape
                             (code (wasm-frame-code (car (wasm-state-frames machine))))))
            :in-theory (disable wasm-activation-declarations
                                wasm-defined-execution-context-p wasm-state-frames wasm-state-store
                                wasm-control-code-p wasm-control-labels-p wasm-validation-region-p
                                wasm-suspended-activations-typed-p wasm-runtime-local-context-p
                                wasm-values-have-types-p)))
   :rule-classes nil))

; Validation of a direct call supplies a declared index and a matching
; installed definition from the invocation's function context.
(local
 (defthm wasm-direct-invocation-matching-callee
   (let* ((code (wasm-frame-code (car (wasm-state-frames machine))))
          (index (cadar code))
          (function (wasm-state-function index machine)))
     (implies (and (wasm-defined-invocation-live-p machine context outer-results)
                   (consp code) (eq (caar code) :call))
              (and (equal (car code) (list :call index))
                   (wasm-installed-definition-typed-p function context :direct)
                   (equal (wasm-runtime-function-signature function) (nth index (cadr context))))))
   :hints (("Goal"
            :use ((:instance wasm-direct-code-head-shape
                             (code (wasm-frame-code (car (wasm-state-frames machine)))))
                  (:instance wasm-direct-head-uses-declared-signature
                             (frame (car (wasm-state-frames machine))) (storagep :direct)
                             (index (cadar (wasm-frame-code (car (wasm-state-frames machine)))))
                             (locals (caar (wasm-activation-declarations
                                            (wasm-state-frames machine)
                                            (cadr (wasm-state-store machine)))))
                             (results (cadar (wasm-activation-declarations
                                              (wasm-state-frames machine)
                                              (cadr (wasm-state-store machine))))))
                  (:instance wasm-installed-definition-matches-at-index
                             (index (cadar (wasm-frame-code (car (wasm-state-frames machine)))))
                             (count (len (cadr context))))
                  (:instance wasm-activation-nth-beyond-declarations
                             (index (cadar (wasm-frame-code (car (wasm-state-frames machine)))))
                             (declarations (cadr context))))
            :in-theory (disable wasm-activation-declarations wasm-stack-control-type-context-p
                                wasm-installed-definitions-match-p wasm-installed-definition-typed-p
                                wasm-runtime-store-context-p wasm-runtime-function-signature
                                wasm-control-code-p wasm-control-labels-p wasm-validation-region-p
                                wasm-suspended-activations-typed-p wasm-runtime-local-context-p
                                wasm-state-function wasm-state-frames wasm-state-store
                                wasm-frame-code wasm-frame-stack wasm-frame-labels
                                wasm-validation-call wasm-values-have-types-p wasm-stack-value-types)))
   :rule-classes nil))

; An installed guest definition is present and has no host name.
(local
 (defthm wasm-installed-definition-is-guest
   (implies (wasm-installed-definition-typed-p function context storagep)
            (and function (null (wasm-runtime-function-host-name function))))
   :hints (("Goal" :in-theory (disable wasm-integer-types-p wasm-control-code-p
                                       wasm-validation-region-p wasm-runtime-function-signature)))
   :rule-classes nil))

; A direct call preserves the invocation invariant, including the new
; checked activation when the embedding permits it.
(local
 (defthm wasm-typed-direct-invocation-raw-step
   (let ((code (wasm-frame-code (car (wasm-state-frames machine)))))
     (implies (and (wasm-defined-invocation-live-p machine context outer-results)
                   (consp code) (eq (caar code) :call))
              (wasm-defined-invocation-safe-p
               (wasm-invocation-raw-step machine) context outer-results)))
   :hints (("Goal"
            :use ((:instance wasm-direct-invocation-matching-callee)
                  (:instance wasm-installed-definition-is-guest
                             (storagep :direct)
                             (function
                              (wasm-state-function
                               (cadar (wasm-frame-code (car (wasm-state-frames machine))))
                               machine)))
                  (:instance wasm-defined-execution-context-of-same-store
                             (before machine) (after (wasm-invocation-raw-step machine)))
                  (:instance wasm-direct-call-pushes-typed-activations
                             (index (cadar (wasm-frame-code (car (wasm-state-frames machine)))))
                             (storagep :direct)
                             (declarations (wasm-activation-declarations
                                            (wasm-state-frames machine)
                                            (cadr (wasm-state-store machine)))))
                  (:instance wasm-defined-call-activation-declarations
                             (index (cadar (wasm-frame-code (car (wasm-state-frames machine)))))
                             (frame (wasm-invocation-post-fetch (car (wasm-state-frames machine))))))
            :in-theory (disable wasm-execute-instruction wasm-state-function
                                wasm-activation-declarations wasm-activations-typed-p
                                wasm-runtime-function-signature wasm-runtime-function-host-name
                                wasm-control-frame-p wasm-control-continuation-p
                                wasm-defined-execution-context-p wasm-installed-definition-typed-p
                                wasm-state-stop wasm-state-frames wasm-state-store wasm-state-results
                                wasm-state-call-depth wasm-call-frame-available-p wasm-pop-values
                                wasm-values-have-types-p wasm-frame-function wasm-frame-locals
                                wasm-frame-code wasm-frame-stack wasm-frame-labels wasm-frame-with-control)))
   :rule-classes nil))

; A ready activation at a pending instruction has a checked raw successor.
(local
 (defthm wasm-ready-defined-invocation-steps-safely
   (implies (and (wasm-defined-invocation-safe-p machine context outer-results)
                 (consp (wasm-frame-code (car (wasm-state-frames machine)))))
            (wasm-defined-invocation-safe-p (wasm-step machine) context outer-results))
   :hints (("Goal"
            :use ((:instance wasm-direct-invocation-excludes-indirect-head)
                  (:instance wasm-typed-noncall-invocation-raw-step)
                  (:instance wasm-typed-direct-invocation-raw-step)
                  (:instance wasm-step-with-code)
                  (:instance wasm-step-when-stopped)
                  (:instance wasm-ready-preserves-defined-invocation-safety
                             (machine (wasm-invocation-raw-step machine))))
            :in-theory (disable wasm-step wasm-ready wasm-execute-instruction
                                wasm-defined-invocation-live-p wasm-activations-typed-p
                                wasm-state-frames wasm-state-stop wasm-state-results
                                wasm-frame-code wasm-frame-stack wasm-frame-labels
                                wasm-frame-with-control wasm-values-have-types-p)))
   :rule-classes nil))

; Administrative readiness may be established before calling the stepper.
(local
 (defthm wasm-defined-invocation-step-after-ready
   (equal (wasm-step (wasm-ready machine)) (wasm-step machine))
   :hints (("Goal"
            :in-theory (e/d (wasm-ready-idempotent)
                            (wasm-ready wasm-execute-instruction wasm-state-frames
                             wasm-state-stop wasm-frame-code wasm-frame-stack wasm-frame-labels))))
   :rule-classes nil))

; The actual stepper preserves typing through direct calls, returns, and
; administrative closure of any properly checked activation stack.
(defthm wasm-step-preserves-defined-invocation-safety
  (implies (wasm-defined-invocation-safe-p machine context outer-results)
           (wasm-defined-invocation-safe-p (wasm-step machine) context outer-results))
  :hints (("Goal"
           :use ((:instance wasm-ready-preserves-defined-invocation-safety)
                 (:instance wasm-ready-live-code)
                 (:instance wasm-defined-invocation-step-after-ready)
                 (:instance wasm-step-when-stopped (machine (wasm-ready machine)))
                 (:instance wasm-ready-defined-invocation-steps-safely
                            (machine (wasm-ready machine))))
           :in-theory (disable wasm-step wasm-ready wasm-state-frames wasm-state-stop
                               wasm-state-results wasm-step-when-stopped wasm-frame-code
                               wasm-defined-execution-context-p wasm-activation-declarations
                               wasm-activations-typed-p wasm-values-have-types-p))))

; The invocation invariant excludes an internal typing failure.
(local
 (defthm wasm-defined-invocation-safety-excludes-invalid-state
   (implies (wasm-defined-invocation-safe-p machine context outer-results)
            (not (eq (car (wasm-state-stop machine)) :invalid-state)))
   :hints (("Goal"
            :in-theory (disable wasm-state-stop wasm-activations-typed-p
                                wasm-defined-execution-context-p wasm-activation-declarations
                                wasm-state-results wasm-values-have-types-p)))))

; Every fuel budget is safe for a checked invocation using direct guest calls.
(defthm wasm-run-preserves-defined-invocation-safety
  (implies (wasm-defined-invocation-safe-p machine context outer-results)
           (and (wasm-defined-invocation-safe-p
                 (mv-nth 1 (wasm-run steps machine)) context outer-results)
                (not (eq (car (mv-nth 0 (wasm-run steps machine))) :invalid-state))))
  :hints (("Goal" :induct (wasm-run steps machine)
           :in-theory (disable wasm-defined-invocation-safe-p wasm-step
                               wasm-state-stop wasm-state-frames))
          ("Subgoal *1/1"
           :use ((:instance wasm-defined-invocation-safety-excludes-invalid-state)))))

; The activation constructor records the initial guest frame depth.
(local
 (defthm wasm-created-activation-at-root-depth
   (equal (wasm-frame-with-depth 1 (wasm-activation index function arguments))
          (wasm-activation index function arguments))
   :hints (("Goal" :in-theory (disable wasm-make-locals)))))

; The initial frame has the checked function body and all its declarations.
(local
 (defthm wasm-defined-invocation-initial-control
   (let* ((function (wasm-state-function index machine))
          (signature (wasm-runtime-function-signature function))
          (frame (wasm-activation index function arguments))
          (entered (wasm-state-with-control (list frame) nil nil machine)))
     (implies (and (wasm-defined-execution-context-p context machine)
                   (wasm-installed-definition-typed-p function context :direct)
                   (wasm-values-have-types-p (car signature) arguments))
              (wasm-defined-invocation-safe-p entered context (cadr signature))))
   :hints (("Goal"
            :use ((:instance wasm-checked-installed-activation
                             (depth 1) (storagep :direct)
                             (function (wasm-state-function index machine)))
                  (:instance wasm-defined-execution-context-of-same-store
                             (before machine)
                             (after (wasm-state-with-control
                                     (list (wasm-activation
                                            index (wasm-state-function index machine) arguments))
                                     nil nil machine))))
            :in-theory (disable wasm-defined-execution-context-p wasm-installed-definition-typed-p
                                wasm-vector-ref wasm-state-with-control wasm-state-store
                                wasm-state-frames wasm-state-stop wasm-state-results
                                wasm-activation wasm-frame-with-depth
                                wasm-control-frame-p wasm-runtime-local-context-p
                                wasm-installed-local-context wasm-runtime-function-signature
                                wasm-values-have-types-p)))
   :rule-classes nil))

; Starting a checked invocation establishes its typed declaration stack or
; reports the configured activation limit.
(defthmd wasm-start-checked-defined-invocation
  (let* ((signature (nth index (cadr context)))
         (started (wasm-start-invocation index arguments machine)))
    (implies (and (wasm-defined-execution-context-p context machine)
                  (wasm-index-in-range-p index (len (cadr context)))
                  (wasm-values-have-types-p (car signature) arguments)
                  (null (wasm-state-frames machine))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned))))
             (wasm-defined-invocation-safe-p started context (cadr signature))))
  :hints (("Goal"
           :use ((:instance wasm-installed-definition-matches-at-index (count (len (cadr context))))
                 (:instance wasm-installed-definition-is-guest
                            (storagep :direct) (function (wasm-state-function index machine)))
                 (:instance wasm-defined-invocation-initial-control))
           :in-theory (e/d (wasm-ready-preserves-defined-invocation-safety)
                           (wasm-activation wasm-ready
                            wasm-installed-definitions-match-p wasm-stack-control-type-context-p
                            wasm-runtime-store-context-p wasm-state-store
                            wasm-state-with-control wasm-state-with-stop
                            wasm-state-function wasm-state-stop wasm-state-frames wasm-state-results
                            wasm-runtime-function-signature wasm-runtime-function-host-name
                            wasm-control-frame-p wasm-activation-declarations
                            wasm-installed-definition-typed-p wasm-call-frame-available-p
                            wasm-values-have-types-p))
           :do-not-induct t)))

; Every fuel budget preserves typing when the installed definitions and
; their store agree with the validation context. Direct calls can be recursive.
(defthm wasm-invoke-checked-defined-functions
  (let* ((signature (nth index (cadr context)))
         (observation (wasm-invoke index arguments steps machine)))
    (implies (and (wasm-defined-execution-context-p context machine)
                  (wasm-index-in-range-p index (len (cadr context)))
                  (wasm-values-have-types-p (car signature) arguments)
                  (null (wasm-state-frames machine))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned))))
             (and (not (eq (car (mv-nth 0 observation)) :invalid-state))
                  (wasm-defined-invocation-safe-p (mv-nth 1 observation) context (cadr signature)))))
  :hints (("Goal"
           :use ((:instance wasm-start-checked-defined-invocation)
                 (:instance wasm-run-preserves-defined-invocation-safety
                            (machine (wasm-start-invocation index arguments machine))
                            (outer-results (cadr (nth index (cadr context))))))
           :in-theory (disable wasm-start-invocation wasm-run wasm-defined-invocation-safe-p
                               wasm-defined-execution-context-p wasm-index-in-range-p
                               wasm-state-stop wasm-state-frames wasm-values-have-types-p)))
  :rule-classes nil)

; Each installed function in the prefix is the corresponding abstract
; definition, with encoded locals and code in the direct-call domain.
(defun wasm-module-direct-definitions-installed-p (count module context functions)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      t
    (let* ((index (1- count))
           (definition (nth index (wasm-module-functions module)))
           (immediate (wasm-function-type-index definition))
           (signature (nth immediate (car context)))
           (groups (wasm-function-locals definition))
           (body (wasm-function-body definition)))
      (and (natp immediate)
           (equal (wasm-vector-ref index functions)
                  (wasm-make-function (car signature) (cadr signature) groups body))
           (equal (wasm-runtime-function-signature (wasm-vector-ref index functions))
                  (nth index (cadr context)))
           (<= (len (car signature)) #x100000000)
           (wasm-local-declarations-p groups)
           (wasm-control-code-p body :direct)
           (wasm-module-direct-definitions-installed-p index module context functions)))))

; A validated module definition checks its body from the entry stack to its
; declared result types under the implicit function label.
(local
 (defthm wasm-valid-definition-region-at-module-index
   (let* ((definition (nth index (wasm-module-functions module)))
          (context (mv-nth 0 (wasm-validation-context-for-module module)))
          (signature (nth (wasm-function-type-index definition) (car context)))
          (results (cadr signature))
          (locals (wasm-validation-local-context definition signature)))
     (implies (and (eq (wasm-validate-module module) :ok)
                   (wasm-index-in-range-p index (len (wasm-module-functions module))))
              (wasm-validation-region-p (wasm-function-body definition) nil
                                        (list (list results)) context locals results results)))
   :hints (("Goal"
            :use ((:instance wasm-validated-module-function-at-index))
            :in-theory (e/d (wasm-validation-body-by-regions)
                            (wasm-validation-context-for-module wasm-validate-module
                             wasm-module-functions wasm-function-type-index
                             wasm-function-body wasm-validation-local-context
                             wasm-validation-region-p wasm-validation-body-p))))
   :rule-classes nil))

; A guest definition constructor records the signature, locals, and body.
(local
 (defthm wasm-matching-installed-definition-fields
   (implies (equal function (wasm-make-function parameters results groups body))
            (and function
                 (equal (wasm-runtime-function-signature function) (list parameters results))
                 (equal (wasm-runtime-function-locals function) groups)
                 (equal (wasm-runtime-function-body function) body)
                 (null (wasm-runtime-function-host-name function))))
   :rule-classes nil))

; A corresponding installed definition inherits the module's validation
; judgement and the integer parameter and result types in its context.
(local
 (defthm wasm-validated-installed-definition-at-index
   (let* ((definition (nth index (wasm-module-functions module)))
          (context (mv-nth 0 (wasm-validation-context-for-module module)))
          (immediate (wasm-function-type-index definition))
          (signature (nth immediate (car context)))
          (groups (wasm-function-locals definition))
          (body (wasm-function-body definition))
          (function (wasm-state-function index machine)))
     (implies (and (eq (wasm-validate-module module) :ok)
                   (wasm-stack-control-type-context-p context machine)
                   (wasm-index-in-range-p index (len (wasm-module-functions module)))
                   (natp immediate)
                   (equal function (wasm-make-function (car signature) (cadr signature) groups body))
                   (<= (len (car signature)) #x100000000)
                   (wasm-local-declarations-p groups)
                   (wasm-control-code-p body :direct))
              (wasm-installed-definition-typed-p function context :direct)))
   :hints (("Goal"
            :use ((:instance wasm-valid-definition-region-at-module-index)
                  (:instance wasm-stack-control-block-signature
                             (immediate (wasm-function-type-index
                                         (nth index (wasm-module-functions module))))
                             (context (mv-nth 0 (wasm-validation-context-for-module module))))
                  (:instance wasm-matching-installed-definition-fields
                             (function (wasm-state-function index machine))
                             (parameters
                              (car (nth (wasm-function-type-index
                                         (nth index (wasm-module-functions module)))
                                        (car (mv-nth 0 (wasm-validation-context-for-module module))))))
                             (results
                              (cadr (nth (wasm-function-type-index
                                          (nth index (wasm-module-functions module)))
                                         (car (mv-nth 0 (wasm-validation-context-for-module module))))))
                             (groups (wasm-function-locals (nth index (wasm-module-functions module))))
                             (body (wasm-function-body (nth index (wasm-module-functions module))))))
            :in-theory (disable wasm-validate-module wasm-index-in-range-p
                                wasm-validation-context-for-module wasm-module-functions
                                wasm-function-type-index wasm-function-locals wasm-function-body
                                wasm-state-function wasm-stack-control-type-context-p
                                wasm-runtime-block-signature wasm-make-function
                                wasm-runtime-function-signature wasm-runtime-function-locals
                                wasm-runtime-function-body wasm-runtime-function-host-name
                                wasm-control-code-p wasm-local-declarations-p
                                wasm-validation-region-p wasm-integer-types-p)
            :do-not-induct t))
   :rule-classes nil))

; This induction checks successively shorter declaration prefixes.
(local
 (defun wasm-direct-module-prefix-induction (count)
   (declare (xargs :measure (nfix count)))
   (if (zp count) nil (wasm-direct-module-prefix-induction (1- count)))))

; Installing the checked definitions in index order establishes the
; function part of the runtime's validation context.
(defthmd wasm-validated-module-establishes-installed-definition-types
  (let* ((context (mv-nth 0 (wasm-validation-context-for-module module)))
         (functions (cadr (wasm-state-store machine))))
    (implies (and (eq (wasm-validate-module module) :ok)
                  (wasm-stack-control-type-context-p context machine)
                  (natp count) (<= count (len (wasm-module-functions module)))
                  (wasm-module-direct-definitions-installed-p count module context functions))
             (wasm-installed-definitions-match-p count context functions)))
  :hints (("Goal" :induct (wasm-direct-module-prefix-induction count)
           :in-theory (disable wasm-validate-module wasm-validation-context-for-module
                               wasm-module-functions wasm-function-type-index
                               wasm-function-locals wasm-function-body
                               wasm-state-store wasm-vector-ref wasm-stack-control-type-context-p
                               wasm-control-code-p wasm-local-declarations-p
                               wasm-installed-definition-typed-p nth len))
          ("Subgoal *1/2"
           :use ((:instance wasm-validated-installed-definition-at-index (index (1- count)))))
          ("Subgoal *1/1"
           :use ((:instance wasm-validated-installed-definition-at-index (index (1- count)))))))

; Validation is sound for every fuel budget of the direct-call integer
; subset when the invocation's type and store declarations agree and
; each installed function is the corresponding module definition.
(defthm wasm-invoke-validated-direct-module
  (let* ((context (mv-nth 0 (wasm-validation-context-for-module module)))
         (count (len (cadr context)))
         (signature (nth index (cadr context)))
         (observation (wasm-invoke index arguments steps machine)))
    (implies (and (eq (wasm-validate-module module) :ok)
                  (equal count (len (wasm-module-functions module)))
                  (wasm-module-direct-definitions-installed-p count module context
                                                              (cadr (wasm-state-store machine)))
                  (wasm-stack-control-type-context-p context machine)
                  (wasm-runtime-store-context-p context (wasm-state-store machine))
                  (wasm-index-in-range-p index count)
                  (wasm-values-have-types-p (car signature) arguments)
                  (null (wasm-state-frames machine))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned))))
             (and (not (eq (car (mv-nth 0 observation)) :invalid-state))
                  (wasm-defined-invocation-safe-p (mv-nth 1 observation) context (cadr signature)))))
  :hints (("Goal"
           :use ((:instance wasm-validated-module-establishes-installed-definition-types
                            (count (len (cadr (mv-nth 0 (wasm-validation-context-for-module module))))))
                 (:instance wasm-invoke-checked-defined-functions
                            (context (mv-nth 0 (wasm-validation-context-for-module module)))))
           :in-theory (disable wasm-validate-module wasm-validation-context-for-module
                               wasm-module-functions wasm-module-direct-definitions-installed-p
                               wasm-installed-definitions-match-p wasm-runtime-store-context-p
                               wasm-stack-control-type-context-p wasm-invoke wasm-defined-invocation-safe-p
                               wasm-state-frames wasm-state-stop wasm-state-store
                               wasm-index-in-range-p wasm-values-have-types-p)))
  :rule-classes nil)
