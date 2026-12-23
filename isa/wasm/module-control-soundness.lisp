(in-package "BOYMOO-ISA")

(include-book "module-validation-regions")
(include-book "module-runtime-typing")

; This recognizes instruction sequences within one activation. A nonnil
; domain admits ordinary indexed instructions. The :calls domain also
; admits direct and indirect calls with encoded indices. The :direct
; domain includes the direct form.
(defun wasm-control-code-p (code storagep)
  (declare (xargs :measure (acl2-count code)
                  :hints (("Goal" :in-theory (disable wasm-stack-only-instruction-p
                                                      wasm-instruction-stack-prefix
                                                      wasm-straight-immediates-p)))))
  (if (endp code)
      (null code)
    (let* ((instruction (car code))
           (op (car instruction)))
      (and (cond
            ((member-eq op '(:block :loop :if))
             (and (wasm-control-code-p (caddr instruction) storagep)
                  (or (not (eq op :if))
                      (wasm-control-code-p (cadddr instruction) storagep))))
            ((member-eq op '(:unreachable :br :br_if :br_table :return)) t)
            ((eq op :call)
             (and (member-eq storagep '(:direct :calls))
                  (natp (cadr instruction))
                  (equal instruction (list :call (cadr instruction)))))
            ((eq op :call_indirect)
             (and (eq storagep :calls)
                  (natp (cadr instruction)) (natp (caddr instruction))
                  (equal instruction (list :call_indirect (cadr instruction) (caddr instruction)))))
            (storagep (and (wasm-instruction-stack-prefix instruction)
                           (wasm-straight-immediates-p instruction)))
            (t (wasm-stack-only-instruction-p instruction)))
           (wasm-control-code-p (cdr code) storagep)))))

; An empty sequence belongs to every instruction domain.
(local
 (defthm wasm-control-empty-code
   (wasm-control-code-p nil storagep)))

; A sequence's tail belongs to the same instruction domain.
(local
 (defthm wasm-control-code-tail
   (implies (and (consp code) (wasm-control-code-p code storagep))
            (wasm-control-code-p (cdr code) storagep))
   :hints (("Goal"
            :expand ((wasm-control-code-p code storagep))
            :in-theory (disable wasm-control-code-p wasm-instruction-stack-prefix
                                wasm-stack-only-instruction-p wasm-straight-immediates-p)))
   :rule-classes nil))

; This checks the integer parameter and result sequences of all module types.
(defun wasm-stack-control-signatures-p (signatures)
  (if (endp signatures)
      (null signatures)
    (let ((signature (car signatures)))
      (and (consp signature)
           (wasm-integer-types-p (car signature))
           (wasm-integer-types-p (cadr signature))
           (wasm-stack-control-signatures-p (cdr signatures))))))

; This equates the runtime type vector with the types used for validation.
(defun wasm-stack-control-type-context-p (context machine)
  (let ((signatures (car context)))
    (and (wasm-stack-control-signatures-p signatures)
         (<= (len signatures) #x100000000)
         (equal (car (wasm-state-store machine)) (wasm-vector-of-list signatures)))))

; A sequence of integer signatures is a proper list.
(local
 (defthm wasm-stack-control-signatures-are-a-list
   (implies (wasm-stack-control-signatures-p signatures) (true-listp signatures))))

; Every signature selected from the type context has integer operands.
(local
 (defthm wasm-stack-control-type-at-index
   (implies (wasm-stack-control-signatures-p signatures)
            (and (wasm-integer-types-p (car (nth index signatures)))
                 (wasm-integer-types-p (cadr (nth index signatures)))))
   :hints (("Goal" :induct (nth index signatures)
            :in-theory (disable wasm-integer-types-p)))))

; Looking up a type beyond the type list returns nil.
(local
 (defthm wasm-stack-control-type-index-past-end
   (implies (and (natp index) (<= (len signatures) index))
            (equal (nth index signatures) nil))
   :hints (("Goal" :induct (nth index signatures)))))

; A block has the same signature in the validator and the running instance.
(defthmd wasm-stack-control-block-signature
  (let ((signature (wasm-block-signature immediate (car context))))
    (implies (wasm-stack-control-type-context-p context machine)
             (and (equal (wasm-runtime-block-signature immediate machine) signature)
                  (wasm-integer-types-p (car signature))
                  (wasm-integer-types-p (cadr signature)))))
  :hints (("Goal"
           :use ((:instance wasm-vector-ref-of-vector-of-list
                            (index immediate) (values (car context)))
                 (:instance wasm-stack-control-signatures-are-a-list
                            (signatures (car context))))
           :in-theory (disable wasm-integer-types-p wasm-state-store
                               wasm-stack-control-signatures-p wasm-vector-of-list
                               wasm-vector-ref wasm-stack-control-signatures-are-a-list))))

; This gives the result types required at the current control boundary.
; With no labels, an activation has completed with its function results.
(defun wasm-stack-control-result-types (labels results)
  (if (consp labels) (wasm-label-result-types (car labels)) results))

; This checks a saved control stack. Each inner label saves a well-typed
; continuation at the label's result types and, for a loop, a well-typed
; entry region at the branch types. The function label is the outermost.
(defun wasm-control-labels-p (labels context locals results storagep)
  (if (endp labels)
      (null labels)
    (let* ((label (car labels))
           (kind (wasm-label-kind label))
           (outer-labels (cdr labels))
           (branch-types (wasm-label-branch-types label))
           (block-results (wasm-label-result-types label))
           (outer-stack (wasm-label-outer-stack label))
           (outer-types (wasm-stack-value-types outer-stack))
           (after (wasm-label-after label))
           (body (wasm-label-body label)))
      (if (eq kind :function)
          (and (null outer-labels)
               (equal label (wasm-make-label :function nil results nil nil nil)))
        (and (member-eq kind '(:block :loop :if))
             (consp outer-labels)
             (wasm-integer-types-p branch-types)
             (wasm-integer-types-p block-results)
             (or (eq kind :loop) (equal branch-types block-results))
             (wasm-values-have-types-p outer-types outer-stack)
             (wasm-control-code-p after storagep)
             (wasm-validation-region-p
              after (revappend block-results outer-types)
              (wasm-static-label-types outer-labels) context locals results
              (wasm-stack-control-result-types outer-labels results))
             (or (not (eq kind :loop))
                 (and (wasm-control-code-p body storagep)
                      (wasm-validation-region-p
                       body (revappend branch-types nil) (wasm-static-label-types labels)
                       context locals results block-results)))
             (wasm-control-labels-p outer-labels context locals results storagep))))))

; This checks the active region and its saved control labels. An empty
; label stack belongs to an activation that has already finished its code.
(defun wasm-control-continuation-p (code stack labels context locals results storagep)
  (let ((types (wasm-stack-value-types stack)))
    (and (wasm-integer-types-p results)
         (or (consp labels) (null code))
         (wasm-control-code-p code storagep)
         (wasm-values-have-types-p types stack)
         (wasm-control-labels-p labels context locals results storagep)
         (wasm-validation-region-p code types (wasm-static-label-types labels)
                                   context locals results
                                   (wasm-stack-control-result-types labels results)))))

; The runtime operand projection returns a proper list of type tags.
(local
 (defthm wasm-stack-control-projected-types-are-a-list
   (true-listp (wasm-stack-value-types stack))))

; Each checked label can finish with a concrete result sequence.
(local
 (defthm wasm-stack-control-label-result-types
   (implies (and (wasm-integer-types-p results)
                 (wasm-control-labels-p labels context locals results storagep))
            (wasm-integer-types-p (wasm-stack-control-result-types labels results)))
   :hints (("Goal" :expand ((wasm-control-labels-p labels context locals results storagep))
            :in-theory (disable wasm-control-labels-p wasm-integer-types-p
                                wasm-validation-region-p wasm-control-code-p)))))

; Ending an active region supplies exactly the required result types.
(defthmd wasm-stack-control-completed-region
  (implies (and (endp code)
                (wasm-control-continuation-p code stack labels context locals results storagep))
           (wasm-values-have-types-p
            (revappend (wasm-stack-control-result-types labels results) nil) stack))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-label-result-types)
                 (:instance wasm-typed-values-have-integer-types
                            (types (wasm-stack-value-types stack)))
                 (:instance wasm-concrete-validation-results-p
                            (results (wasm-stack-control-result-types labels results))
                            (types (wasm-stack-value-types stack))))
           :in-theory (disable wasm-control-labels-p wasm-validation-instruction
                               wasm-stack-control-label-result-types
                               wasm-typed-values-have-integer-types
                               wasm-validation-results-p wasm-stack-control-result-types
                               wasm-values-have-types-p wasm-stack-value-types
                               wasm-integer-types-p acl2::revappend-removal))))

; An activation that has closed its function label has no saved labels.
(local
 (defthm wasm-stack-control-empty-labels
   (wasm-control-labels-p nil context locals results storagep)))

; An empty region checks the required results.
(local
 (defthm wasm-stack-control-empty-region
   (equal (wasm-validation-region-p nil types labels context locals results region-results)
          (wasm-validation-results-p region-results types))))

; Leaving a checked label resumes its saved continuation with result values
; above its outer stack. Leaving the function supplies its final results.
(defthmd wasm-stack-control-resume-label
  (let* ((label (car labels))
         (after (wasm-label-after label))
         (outer-stack (wasm-label-outer-stack label))
         (new-stack (revappend values outer-stack)))
    (implies (and (consp labels)
                  (wasm-integer-types-p results)
                  (wasm-control-labels-p labels context locals results storagep)
                  (wasm-values-have-types-p (wasm-label-result-types label) values))
             (wasm-control-continuation-p after new-stack (cdr labels)
                                                context locals results storagep)))
  :hints (("Goal"
           :expand ((wasm-control-labels-p labels context locals results storagep))
           :use ((:instance wasm-values-have-types-p-of-revappend
                            (types (wasm-label-result-types (car labels)))
                            (suffix (wasm-label-outer-stack (car labels)))
                            (suffix-types
                             (wasm-stack-value-types (wasm-label-outer-stack (car labels)))))
                 (:instance wasm-stack-value-types-of-typed-values
                            (types (revappend (wasm-label-result-types (car labels))
                                              (wasm-stack-value-types
                                               (wasm-label-outer-stack (car labels)))))
                            (stack (revappend values (wasm-label-outer-stack (car labels))))))
           :in-theory (disable wasm-control-labels-p wasm-validation-region-p
                               wasm-control-code-p wasm-stack-value-types
                               wasm-stack-value-types-of-typed-values
                               wasm-values-have-types-p-of-revappend
                               wasm-values-have-types-p wasm-integer-types-p
                               acl2::revappend-removal))))

; Closing labels with pending code, or with no remaining label, is an
; administrative identity.
(local
 (defthm wasm-close-labels-at-boundary
   (implies (or (consp code) (endp labels))
            (equal (wasm-close-labels code stack labels)
                   (mv nil code stack labels)))
   :hints (("Goal" :expand ((wasm-close-labels code stack labels))
            :in-theory (disable wasm-close-labels wasm-pop-values)))))

; A checked continuation has a saved control stack and integer function results.
(local
 (defthm wasm-stack-control-continuation-has-checked-labels
   (implies (wasm-control-continuation-p code stack labels context locals results storagep)
            (and (wasm-integer-types-p results)
                 (wasm-control-labels-p labels context locals results storagep)))
   :hints (("Goal" :in-theory (disable wasm-control-labels-p
                                       wasm-validation-region-p
                                       wasm-values-have-types-p
                                       wasm-integer-types-p)))
   :rule-classes nil))

; An exhausted checked region resumes the outer label with its results.
(local
 (defthm wasm-stack-control-close-one-label
   (let* ((label (car labels))
          (popped (wasm-pop-values (wasm-label-result-types label) stack)))
     (implies (and (endp code) (consp labels)
                   (wasm-control-continuation-p code stack labels context locals results storagep))
              (and (mv-nth 0 popped)
                   (null (mv-nth 2 popped))
                   (wasm-control-continuation-p
                    (wasm-label-after label)
                    (revappend (mv-nth 1 popped) (wasm-label-outer-stack label))
                    (cdr labels) context locals results storagep))))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-completed-region)
                  (:instance wasm-stack-control-continuation-has-checked-labels)
                  (:instance wasm-stack-control-label-result-types)
                  (:instance wasm-pop-values-on-exact-stack
                             (types (wasm-label-result-types (car labels))))
                  (:instance wasm-reversed-results-have-signature
                             (results (wasm-label-result-types (car labels))))
                  (:instance wasm-stack-control-resume-label (values (revappend stack nil))))
            :in-theory (disable wasm-control-continuation-p
                                wasm-control-labels-p wasm-pop-values
                                wasm-label-after wasm-label-result-types wasm-label-outer-stack
                                wasm-values-have-types-p wasm-reversed-results-have-signature
                                wasm-stack-control-label-result-types wasm-integer-types-p
                                acl2::revappend-removal)))
   :rule-classes nil))

; Closing checked regions either reaches valid pending code or finishes the
; activation, without a failed result-type check.
(local
 (defthm wasm-stack-control-labels-at-end
   (implies (and (endp labels)
                 (wasm-control-continuation-p code stack labels context locals results storagep))
            (equal labels nil))
   :hints (("Goal"
            :in-theory (disable wasm-validation-region-p wasm-control-code-p
                                wasm-values-have-types-p wasm-integer-types-p)))
   :rule-classes nil))

; Closing checked regions either reaches valid pending code or finishes the
; activation, without a failed result-type check.
(defthmd wasm-close-labels-preserves-checked-continuation
  (let ((closed (wasm-close-labels code stack labels)))
    (implies (wasm-control-continuation-p code stack labels context locals results storagep)
             (and (null (mv-nth 0 closed))
                  (or (consp (mv-nth 1 closed)) (null (mv-nth 3 closed)))
                  (wasm-control-continuation-p (mv-nth 1 closed) (mv-nth 2 closed)
                                                     (mv-nth 3 closed) context locals results storagep))))
  :hints (("Goal" :induct (wasm-close-labels code stack labels)
           :in-theory (disable (:definition wasm-close-labels)
                               wasm-pop-values wasm-control-continuation-p))
          ("Subgoal *1/3"
           :use ((:instance wasm-stack-control-close-one-label))
           :expand ((wasm-close-labels code stack labels)))
          ("Subgoal *1/2"
           :use ((:instance wasm-stack-control-close-one-label))
           :expand ((wasm-close-labels code stack labels)))
          ("Subgoal *1/1"
           :use ((:instance wasm-stack-control-labels-at-end))
           :expand ((wasm-close-labels code stack labels)))))

; A frame is checked at its current operand stack and label boundaries.
(defun wasm-control-frame-p (frame context locals results storagep)
  (wasm-control-continuation-p
   (wasm-frame-code frame) (wasm-frame-stack frame) (wasm-frame-labels frame)
   context locals results storagep))

; A call-free instruction can trap or continue with a checked active
; frame and with matching runtime declarations retained.
(defun wasm-control-effect-p (before after context locals results storagep previous-locals)
  (let ((stop (wasm-state-stop after))
        (frames (wasm-state-frames after)))
    (or (eq (car stop) :trap)
        (and (null stop) (consp frames)
             (equal (cdr frames) (cdr (wasm-state-frames before)))
             (wasm-runtime-store-retained-p context before after)
             (implies (wasm-runtime-local-context-p locals previous-locals)
                      (wasm-runtime-local-context-p locals (wasm-frame-locals (car frames))))
             (wasm-control-frame-p (car frames) context locals results storagep)))))

; Replacing operands leaves the activation's locals in place.
(local
 (defthm wasm-control-locals-after-stack-replacement
   (equal (wasm-frame-locals (wasm-frame-with-stack stack frame))
          (wasm-frame-locals frame))))

; Installing a checked continuation preserves the rest of the machine.
(local
 (defthm wasm-stack-control-install-checked-frame
   (implies (and (not (wasm-state-stop machine))
                 (equal (wasm-frame-locals frame) previous-locals)
                 (wasm-control-continuation-p code stack labels context locals results storagep))
            (wasm-control-effect-p
             machine
             (wasm-replace-frame (wasm-frame-with-control code stack labels frame) machine)
             context locals results storagep previous-locals))
   :hints (("Goal"
            :in-theory (disable wasm-control-continuation-p wasm-state-store
                                wasm-runtime-store-context-p wasm-runtime-local-context-p
                                wasm-state-frames wasm-state-stop wasm-state-with-frames)))))

; Every suffix selected by a relative depth has checked labels.
(local
 (defthm wasm-stack-control-labels-at-depth
   (implies (wasm-control-labels-p labels context locals results storagep)
            (wasm-control-labels-p (wasm-indexed-tail depth labels)
                                         context locals results storagep))
   :hints (("Goal" :induct (wasm-indexed-tail depth labels)
            :in-theory (disable wasm-validation-region-p wasm-control-code-p
                                wasm-values-have-types-p wasm-integer-types-p
                                wasm-make-label)))))

; The function-label suffix contains its implicit outermost label.
(local
 (defthm wasm-stack-control-function-label-suffix
   (let ((suffix (wasm-function-label-suffix labels)))
     (implies (and (consp labels) (wasm-control-labels-p labels context locals results storagep))
              (and (consp suffix)
                   (equal (wasm-label-branch-types (car suffix)) results)
                   (wasm-control-labels-p suffix context locals results storagep))))
   :hints (("Goal" :induct (wasm-function-label-suffix labels)
            :in-theory (disable wasm-validation-region-p wasm-control-code-p
                                wasm-values-have-types-p wasm-integer-types-p)))
   :rule-classes nil))

; The chosen target determines the types accepted by the branch.
(local
 (defthm wasm-stack-control-target-branch-types
   (implies (and (consp labels) (wasm-integer-types-p results)
                 (wasm-control-labels-p labels context locals results storagep))
            (and (wasm-integer-types-p (wasm-label-branch-types (car labels)))
                 (or (eq (wasm-label-kind (car labels)) :loop)
                     (equal (wasm-label-branch-types (car labels))
                            (wasm-label-result-types (car labels))))))
   :hints (("Goal" :expand ((wasm-control-labels-p labels context locals results storagep))
            :in-theory (disable wasm-control-labels-p wasm-validation-region-p
                                wasm-control-code-p wasm-values-have-types-p
                                wasm-integer-types-p)))
   :rule-classes nil))

; A loop branch starts the checked loop body at its parameter values.
(local
 (defthm wasm-stack-control-restart-loop
   (let ((label (car labels)))
     (implies (and (consp labels) (eq (wasm-label-kind label) :loop)
                   (wasm-integer-types-p results)
                   (wasm-control-labels-p labels context locals results storagep)
                   (wasm-values-have-types-p (wasm-label-branch-types label) values))
              (wasm-control-continuation-p
               (wasm-label-body label) (revappend values nil) labels context locals results storagep)))
   :hints (("Goal"
            :expand ((wasm-control-labels-p labels context locals results storagep))
            :use ((:instance wasm-values-have-types-p-of-revappend
                             (types (wasm-label-branch-types (car labels)))
                             (suffix-types nil) (suffix nil))
                  (:instance wasm-stack-value-types-of-typed-values
                             (types (revappend (wasm-label-branch-types (car labels)) nil))
                             (stack (revappend values nil))))
            :in-theory (disable wasm-control-labels-p wasm-validation-region-p
                                wasm-control-code-p wasm-values-have-types-p
                                wasm-integer-types-p wasm-stack-value-types
                                wasm-values-have-types-p-of-revappend
                                wasm-stack-value-types-of-typed-values
                                acl2::revappend-removal)))
   :rule-classes nil))

; A branch to checked labels either restarts the loop at its input
; signature or resumes after its target at the result signature.
(local
 (defthm wasm-stack-control-branch-to-checked-labels
   (let* ((label (car targets))
          (stack (wasm-frame-stack frame))
          (types (wasm-stack-value-types stack))
          (parameters (wasm-label-branch-types label)))
     (implies (and (consp targets) (wasm-integer-types-p results)
                   (not (wasm-state-stop machine))
                   (wasm-control-labels-p targets context locals results storagep)
                   (wasm-values-have-types-p types stack)
                   (not (eq (wasm-validation-branch (list parameters) nil types) :invalid)))
              (wasm-control-effect-p machine (wasm-branch-to targets frame machine)
                                            context locals results storagep (wasm-frame-locals frame))))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-target-branch-types (labels targets))
                  (:instance wasm-validation-pop-values
                             (parameters (wasm-label-branch-types (car targets)))
                             (types (wasm-stack-value-types (wasm-frame-stack frame)))
                             (stack (wasm-frame-stack frame)))
                  (:instance wasm-stack-control-install-checked-frame
                             (previous-locals (wasm-frame-locals frame))
                             (code (wasm-label-body (car targets)))
                             (stack (revappend
                                     (mv-nth 1 (wasm-pop-values
                                                (wasm-label-branch-types (car targets))
                                                (wasm-frame-stack frame))) nil))
                             (labels targets))
                  (:instance wasm-stack-control-install-checked-frame
                             (previous-locals (wasm-frame-locals frame))
                             (code (wasm-label-after (car targets)))
                             (stack (revappend
                                     (mv-nth 1 (wasm-pop-values
                                                (wasm-label-branch-types (car targets))
                                                (wasm-frame-stack frame)))
                                     (wasm-label-outer-stack (car targets))))
                             (labels (cdr targets)))
                  (:instance wasm-stack-control-restart-loop
                             (labels targets)
                             (values (mv-nth 1 (wasm-pop-values
                                                (wasm-label-branch-types (car targets))
                                                (wasm-frame-stack frame)))))
                  (:instance wasm-stack-control-resume-label
                             (labels targets)
                             (values (mv-nth 1 (wasm-pop-values
                                                (wasm-label-branch-types (car targets))
                                                (wasm-frame-stack frame))))))
            :expand ((wasm-branch-to targets frame machine))
            :in-theory (disable wasm-branch-to wasm-control-effect-p
                                wasm-control-labels-p wasm-control-continuation-p
                                wasm-pop-values wasm-validation-pop-types wasm-stack-value-types
                                wasm-values-have-types-p wasm-integer-types-p
                                wasm-label-kind wasm-label-branch-types wasm-label-result-types
                                wasm-label-body wasm-label-after wasm-label-outer-stack
                                wasm-frame-stack wasm-frame-with-control wasm-replace-frame
                                wasm-state-stop wasm-validation-pop-values
                                acl2::revappend-removal)))
   :rule-classes nil))

; A static depth check selects an existing checked runtime label.
(local
 (defthm wasm-stack-control-checked-depth
   (let* ((labels (wasm-frame-labels frame))
          (types (wasm-stack-value-types (wasm-frame-stack frame)))
          (target (nth depth (wasm-static-label-types labels))))
     (implies (and (wasm-integer-types-p results)
                   (not (wasm-state-stop machine))
                   (wasm-control-labels-p labels context locals results storagep)
                   (wasm-values-have-types-p types (wasm-frame-stack frame))
                   (not (eq (wasm-validation-branch target nil types) :invalid)))
              (wasm-control-effect-p machine (wasm-branch depth frame machine)
                                            context locals results storagep (wasm-frame-locals frame))))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-branch-to-checked-labels
                             (targets (wasm-indexed-tail depth (wasm-frame-labels frame))))
                  (:instance wasm-stack-control-labels-at-depth (labels (wasm-frame-labels frame))))
            :in-theory (disable wasm-control-effect-p wasm-control-labels-p
                                wasm-indexed-tail wasm-branch-to wasm-label-branch-types
                                wasm-static-label-types wasm-stack-control-labels-at-depth
                                wasm-validation-pop-types wasm-values-have-types-p
                                wasm-frame-stack wasm-frame-labels wasm-stack-value-types
                                wasm-state-stop wasm-integer-types-p)))
   :rule-classes nil))

; A concrete i32 pop identifies the runtime condition and the typed suffix.
(local
 (defthm wasm-stack-control-pop-condition
   (let* ((types (wasm-stack-value-types stack))
          (effect (wasm-validation-pop :i32 types)))
     (implies (and (wasm-values-have-types-p types stack)
                   (not (eq effect :invalid)))
              (and (consp stack)
                   (wasm-value-has-type-p :i32 (car stack))
                   (equal effect (wasm-stack-value-types (cdr stack)))
                   (wasm-values-have-types-p (wasm-stack-value-types (cdr stack)) (cdr stack)))))
   :hints (("Goal"
            :expand ((wasm-stack-value-types stack)
                     (:free (types) (wasm-values-have-types-p types stack)))
            :in-theory (disable wasm-stack-value-types wasm-value-has-type-p
                                (:definition wasm-values-have-types-p))))
   :rule-classes nil))

; The typing of an unstructured instruction supplies its concrete stack
; effect and the validity of the rest of its region.
(defthm wasm-stack-control-unstructured-head
  (let* ((types (wasm-stack-value-types stack))
         (abstract-labels (wasm-static-label-types labels))
         (next (wasm-validation-instruction (car code) types abstract-labels
                                            context locals results)))
    (implies (and (consp code) (not (member-eq (caar code) '(:block :loop :if)))
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (and (not (eq next :invalid))
                  (wasm-validation-region-p
                   (cdr code) next abstract-labels context locals results
                   (wasm-stack-control-result-types labels results)))))
  :hints (("Goal"
           :expand ((wasm-validation-region-p
                     code (wasm-stack-value-types stack) (wasm-static-label-types labels)
                     context locals results (wasm-stack-control-result-types labels results)))
           :in-theory (disable wasm-validation-region-p wasm-stack-control-result-types
                               wasm-control-labels-p wasm-control-code-p
                               wasm-validation-instruction wasm-stack-value-types
                               wasm-values-have-types-p wasm-integer-types-p)))
  :rule-classes nil)

; A falling-through instruction reaches a checked continuation after
; installing exactly the types predicted by the validator.
(defthm wasm-stack-control-fall-through
  (let* ((types (wasm-stack-value-types stack))
         (abstract-labels (wasm-static-label-types labels))
         (next (wasm-validation-instruction (car code) types abstract-labels
                                            context locals results)))
    (implies (and (consp code) (not (member-eq (caar code) '(:block :loop :if)))
                  (wasm-control-continuation-p code stack labels context locals results storagep)
                  (true-listp next) (wasm-values-have-types-p next new-stack))
             (wasm-control-continuation-p (cdr code) new-stack labels
                                                context locals results storagep)))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-unstructured-head)
                 (:instance wasm-control-code-tail)
                 (:instance wasm-stack-value-types-of-typed-values
                            (types (wasm-validation-instruction
                                    (car code) (wasm-stack-value-types stack)
                                    (wasm-static-label-types labels) context locals results))
                            (stack new-stack)))
           :in-theory (disable wasm-validation-region-p wasm-stack-control-result-types
                               wasm-control-labels-p wasm-control-code-p
                               wasm-stack-value-types-of-typed-values
                               wasm-validation-instruction wasm-stack-value-types
                               wasm-values-have-types-p wasm-integer-types-p)))
  :rule-classes nil)

; Replacing the operands with a checked stack preserves the runtime effect.
(local
 (defthm wasm-stack-control-continue-checked
   (implies (and (not (wasm-state-stop machine))
                 (wasm-control-continuation-p
                  (wasm-frame-code frame) stack (wasm-frame-labels frame) context locals results storagep))
            (wasm-control-effect-p machine (wasm-continue-with-stack stack frame machine)
                                          context locals results storagep (wasm-frame-locals frame)))
   :hints (("Goal"
            :in-theory (disable wasm-control-continuation-p
                                wasm-state-store wasm-state-frames wasm-state-stop
                                wasm-runtime-store-context-p wasm-runtime-local-context-p
                                wasm-state-with-frames)))
   :rule-classes nil))

; An unconditional checked branch transfers to an existing typed label.
(defthmd wasm-stack-control-execute-br
  (let* ((instruction (car code))
         (labels (wasm-frame-labels frame))
         (stack (wasm-frame-stack frame)))
    (implies (and (consp code) (eq (car instruction) :br)
                  (not (wasm-state-stop machine))
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (wasm-control-effect-p
              machine (wasm-execute-instruction instruction frame machine) context locals results storagep (wasm-frame-locals frame))))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-unstructured-head
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame)))
                 (:instance wasm-stack-control-checked-depth (depth (cadar code))))
           :in-theory (disable wasm-control-effect-p wasm-control-labels-p
                               wasm-control-code-p wasm-branch wasm-validation-region-p
                               wasm-validation-branch wasm-values-have-types-p
                               wasm-execute-number-or-access wasm-stack-value-types
                               wasm-integer-types-p wasm-frame-stack wasm-frame-labels
                               wasm-state-stop))))

; The implicit function label constitutes a checked initial control stack.
(local
 (defthm wasm-stack-control-initial-labels
   (wasm-control-labels-p (list (wasm-make-label :function nil results nil nil nil))
                                context locals results storagep)))

; A return reaches the checked function label with the declared results.
(defthmd wasm-stack-control-execute-return
  (let* ((instruction (car code))
         (labels (wasm-frame-labels frame))
         (stack (wasm-frame-stack frame)))
    (implies (and (consp code) (eq (car instruction) :return)
                  (not (wasm-state-stop machine))
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (wasm-control-effect-p
              machine (wasm-execute-instruction instruction frame machine) context locals results storagep (wasm-frame-locals frame))))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-unstructured-head
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame)))
                 (:instance wasm-stack-control-function-label-suffix
                            (labels (wasm-frame-labels frame)))
                 (:instance wasm-stack-control-branch-to-checked-labels
                            (targets (wasm-function-label-suffix (wasm-frame-labels frame)))))
           :in-theory (disable wasm-control-effect-p wasm-control-labels-p
                               wasm-control-code-p wasm-branch-to wasm-validation-region-p
                               wasm-validation-branch wasm-values-have-types-p
                               wasm-execute-number-or-access wasm-stack-value-types
                               wasm-integer-types-p wasm-frame-stack wasm-frame-labels
                               wasm-function-label-suffix wasm-state-stop))))

; The static signature at any depth of a checked stack has integer types.
(local
 (defthm wasm-stack-control-branch-types-at-depth
   (implies (and (wasm-integer-types-p results)
                 (wasm-control-labels-p labels context locals results storagep))
            (wasm-integer-types-p (car (nth depth (wasm-static-label-types labels)))))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-labels-at-depth)
                  (:instance wasm-stack-control-target-branch-types
                             (labels (wasm-indexed-tail depth labels))))
            :in-theory (disable wasm-control-labels-p wasm-static-label-types
                                wasm-indexed-tail wasm-integer-types-p
                                wasm-stack-control-labels-at-depth)))
   :rule-classes nil))

; A checked conditional branch can consume its condition and either use
; the fall-through type stack or take the corresponding direct branch.
(local
 (defthm wasm-stack-control-br-if-operands
   (let* ((types (wasm-stack-value-types stack))
          (target (nth depth (wasm-static-label-types labels)))
          (next-types (wasm-validation-branch target t types)))
     (implies (and (wasm-integer-types-p results)
                   (wasm-control-labels-p labels context locals results storagep)
                   (wasm-values-have-types-p types stack)
                   (not (eq next-types :invalid)))
              (and (wasm-value-has-type-p :i32 (car stack))
                   (equal next-types (wasm-stack-value-types (cdr stack)))
                   (wasm-values-have-types-p next-types (cdr stack))
                   (not (eq (wasm-validation-branch target nil next-types) :invalid)))))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-branch-types-at-depth)
                  (:instance wasm-typed-values-have-integer-types (types (wasm-stack-value-types stack)))
                  (:instance wasm-checked-conditional-label-use
                             (types (wasm-stack-value-types stack))
                             (label (nth depth (wasm-static-label-types labels))))
                  (:instance wasm-stack-control-pop-condition))
            :in-theory (disable wasm-control-labels-p wasm-static-label-types
                                wasm-static-label-type-at-depth wasm-indexed-tail
                                wasm-validation-branch wasm-integer-types-p
                                wasm-typed-values-have-integer-types wasm-value-has-type-p
                                wasm-values-have-types-p wasm-stack-value-types))
           ("Subgoal 3" :expand ((wasm-validation-pop :i32 (wasm-stack-value-types stack)))))
   :rule-classes nil))

; A conditional branch with a checked continuation takes either a checked
; target or the continuation with its condition removed.
(defthmd wasm-stack-control-execute-br-if
  (let* ((instruction (car code))
         (labels (wasm-frame-labels frame))
         (stack (wasm-frame-stack frame)))
    (implies (and (consp code) (eq (car instruction) :br_if)
                  (equal (cdr code) (wasm-frame-code frame))
                  (not (wasm-state-stop machine))
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (wasm-control-effect-p
              machine (wasm-execute-instruction instruction frame machine) context locals results storagep (wasm-frame-locals frame))))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-unstructured-head
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame)))
                 (:instance wasm-stack-control-br-if-operands
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame))
                            (depth (cadar code)))
                 (:instance wasm-stack-control-checked-depth
                            (frame (wasm-frame-with-stack (cdr (wasm-frame-stack frame)) frame))
                            (depth (cadar code)))
                 (:instance wasm-stack-control-fall-through
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame))
                            (new-stack (cdr (wasm-frame-stack frame))))
                 (:instance wasm-stack-control-continue-checked
                            (stack (cdr (wasm-frame-stack frame)))))
           :in-theory (disable wasm-control-effect-p wasm-control-labels-p
                               wasm-control-code-p wasm-branch wasm-validation-region-p
                               wasm-validation-branch wasm-values-have-types-p
                               wasm-static-label-types wasm-static-label-type-at-depth
                               wasm-execute-number-or-access wasm-stack-value-types
                               wasm-integer-types-p wasm-value-has-type-p wasm-value-bits
                               wasm-continue-with-stack wasm-state-stop))))

; A successful branch check could not have started with a failed pop.
(local
 (defthm wasm-stack-control-branch-requires-valid-pop
   (equal (wasm-validation-branch label nil :invalid) :invalid)))

; A checked branch table's selector is i32 and its chosen target accepts
; the type stack below the selector.
(local
 (defthm wasm-stack-control-br-table-operands
   (let* ((types (wasm-stack-value-types stack))
          (abstract-labels (wasm-static-label-types labels))
          (entry (wasm-indexed-tail (wasm-value-bits (car stack)) depths))
          (depth (if (consp entry) (car entry) default))
          (target (nth depth abstract-labels))
          (tail-types (wasm-stack-value-types (cdr stack))))
     (implies (and (wasm-values-have-types-p types stack)
                   (not (eq (wasm-validation-branch-table depths default abstract-labels types)
                            :invalid)))
              (and (wasm-value-has-type-p :i32 (car stack))
                   (wasm-values-have-types-p tail-types (cdr stack))
                   (not (eq (wasm-validation-branch target nil tail-types) :invalid)))))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-pop-condition)
                  (:instance wasm-branch-table-selected-label-type
                             (labels (wasm-static-label-types labels))
                             (default-label (nth default (wasm-static-label-types labels)))
                             (selector (wasm-value-bits (car stack)))))
            :in-theory (disable wasm-static-label-types wasm-static-label-type-at-depth
                                wasm-indexed-tail wasm-validation-branch wasm-validation-pop
                                wasm-branch-label-types-agree-p wasm-value-has-type-p
                                wasm-values-have-types-p wasm-stack-value-types wasm-value-bits)))
   :rule-classes nil))

; The chosen branch-table target receives the checked values.
(defthmd wasm-stack-control-execute-br-table
  (let* ((instruction (car code))
         (labels (wasm-frame-labels frame))
         (stack (wasm-frame-stack frame)))
    (implies (and (consp code) (eq (car instruction) :br_table)
                  (not (wasm-state-stop machine))
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (wasm-control-effect-p
              machine (wasm-execute-instruction instruction frame machine) context locals results storagep (wasm-frame-locals frame))))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-unstructured-head
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame)))
                 (:instance wasm-stack-control-br-table-operands
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame))
                            (depths (cadar code)) (default (caddar code)))
                 (:instance wasm-stack-control-checked-depth
                            (frame (wasm-frame-with-stack (cdr (wasm-frame-stack frame)) frame))
                            (depth
                             (let ((entry (wasm-indexed-tail
                                           (wasm-value-bits (car (wasm-frame-stack frame)))
                                           (cadar code))))
                               (if (consp entry) (car entry) (caddar code))))))
           :in-theory (disable wasm-control-effect-p wasm-control-labels-p
                               wasm-control-code-p wasm-branch wasm-validation-region-p
                               wasm-validation-branch wasm-validation-branch-table
                               wasm-values-have-types-p wasm-indexed-tail
                               wasm-static-label-types wasm-static-label-type-at-depth
                               wasm-execute-number-or-access wasm-stack-value-types
                               wasm-integer-types-p wasm-value-has-type-p wasm-value-bits
                               wasm-state-stop))))

; A checked structured instruction supplies both the entered region and
; the saved continuation, with the appropriate label and result types.
(local
 (defthm wasm-stack-control-structured-regions
   (let* ((instruction (car code))
          (kind (car instruction))
          (ifp (eq kind :if))
          (signature (wasm-block-signature (cadr instruction) (car context)))
          (parameters (car signature))
          (block-results (cadr signature))
          (types (wasm-stack-value-types stack))
          (after-condition (if ifp (wasm-validation-pop :i32 types) types))
          (outer-types (wasm-validation-effect parameters nil after-condition))
          (body (if (and ifp elsep) (cadddr instruction) (caddr instruction)))
          (outer-labels (wasm-static-label-types labels))
          (inner-labels (cons (list (if (eq kind :loop) parameters block-results)) outer-labels)))
     (implies (and (consp code) (member-eq kind '(:block :loop :if))
                   (wasm-control-continuation-p code stack labels context locals results storagep))
              (and signature (consp labels)
                   (not (eq outer-types :invalid))
                   (wasm-control-code-p body storagep)
                   (wasm-control-code-p (cdr code) storagep)
                   (wasm-validation-region-p body (revappend parameters nil) inner-labels
                                             context locals results block-results)
                   (wasm-validation-region-p
                    (cdr code) (revappend block-results outer-types) outer-labels
                    context locals results (wasm-stack-control-result-types labels results)))))
   :hints (("Goal"
            :expand ((wasm-validation-region-p
                      code (wasm-stack-value-types stack) (wasm-static-label-types labels)
                      context locals results (wasm-stack-control-result-types labels results))
                     (wasm-control-code-p code storagep))
            :in-theory (disable wasm-control-labels-p wasm-validation-region-p
                                wasm-control-code-p wasm-validation-instruction
                                wasm-validation-effect wasm-validation-pop wasm-block-signature
                                wasm-integer-types-p wasm-stack-control-result-types
                                wasm-values-have-types-p wasm-stack-value-types
                                acl2::revappend-removal)))
   :rule-classes nil))

; Installing the checked block parameters and saved outer operands
; produces a typed runtime label and active instruction region.
(local
 (defthm wasm-stack-control-typed-label-entry
   (let* ((instruction (car code))
          (kind (car instruction))
          (ifp (eq kind :if))
          (signature (wasm-block-signature (cadr instruction) (car context)))
          (parameters (car signature))
          (block-results (cadr signature))
          (types (wasm-stack-value-types stack))
          (after-condition (if ifp (wasm-validation-pop :i32 types) types))
          (outer-types (wasm-validation-effect parameters nil after-condition))
          (body (if (and ifp elsep) (cadddr instruction) (caddr instruction)))
          (label (wasm-make-label kind parameters block-results body (cdr code) outer-stack)))
     (implies (and (consp code) (member-eq kind '(:block :loop :if))
                   (wasm-control-continuation-p code stack labels context locals results storagep)
                   (wasm-integer-types-p parameters)
                   (wasm-integer-types-p block-results)
                   (wasm-values-have-types-p parameters values)
                   (true-listp outer-types)
                   (wasm-values-have-types-p outer-types outer-stack))
              (wasm-control-continuation-p body (revappend values nil) (cons label labels)
                                                 context locals results storagep)))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-structured-regions)
                  (:instance wasm-stack-value-types-of-typed-values
                             (types (wasm-validation-effect
                                     (car (wasm-block-signature (cadar code) (car context))) nil
                                     (if (eq (caar code) :if)
                                         (wasm-validation-pop :i32 (wasm-stack-value-types stack))
                                       (wasm-stack-value-types stack))))
                             (stack outer-stack))
                  (:instance wasm-values-have-types-p-of-revappend
                             (types (car (wasm-block-signature (cadar code) (car context))))
                             (suffix nil) (suffix-types nil))
                  (:instance wasm-stack-value-types-of-typed-values
                             (types (revappend (car (wasm-block-signature
                                                     (cadar code) (car context))) nil))
                             (stack (revappend values nil))))
            :expand ((:free (label)
                       (wasm-control-labels-p (cons label labels) context locals results storagep)))
            :in-theory (disable wasm-control-labels-p wasm-validation-region-p
                                wasm-control-code-p wasm-validation-instruction
                                wasm-validation-effect wasm-validation-pop wasm-block-signature
                                wasm-integer-types-p wasm-values-have-types-p
                                wasm-stack-value-types wasm-stack-value-types-of-typed-values
                                wasm-values-have-types-p-of-revappend acl2::revappend-removal)))
   :rule-classes nil))

; A sequence of pops propagates an earlier validation failure.
(local
 (defthm wasm-stack-control-pops-after-failure
   (equal (wasm-validation-pop-types types :invalid) :invalid)
   :hints (("Goal" :expand ((wasm-validation-pop-types types :invalid))))))

; A checked structured head supplies runtime arguments and outer operands
; of exactly the types used to check its two regions.
(local
 (defthm wasm-stack-control-block-operands
   (let* ((instruction (car code))
          (kind (car instruction))
          (ifp (eq kind :if))
          (parameters (car (wasm-block-signature (cadr instruction) (car context))))
          (types (wasm-stack-value-types stack))
          (after-condition (if ifp (wasm-validation-pop :i32 types) types))
          (outer-types (wasm-validation-effect parameters nil after-condition))
          (popped (wasm-pop-values parameters (if ifp (cdr stack) stack))))
     (implies (and (consp code) (member-eq kind '(:block :loop :if))
                   (wasm-control-continuation-p code stack labels context locals results storagep)
                   (wasm-integer-types-p parameters))
              (and (or (not ifp) (wasm-value-has-type-p :i32 (car stack)))
                   (true-listp outer-types)
                   (mv-nth 0 popped)
                   (wasm-values-have-types-p parameters (mv-nth 1 popped))
                   (wasm-values-have-types-p outer-types (mv-nth 2 popped)))))
   :hints (("Goal"
            :use ((:instance wasm-stack-control-structured-regions (elsep nil))
                  (:instance wasm-stack-control-pop-condition)
                  (:instance wasm-validation-pop-values
                             (parameters (car (wasm-block-signature (cadar code) (car context))))
                             (types (wasm-stack-value-types
                                     (if (eq (caar code) :if) (cdr stack) stack)))
                             (stack (if (eq (caar code) :if) (cdr stack) stack))))
            :in-theory (disable wasm-control-labels-p wasm-validation-region-p
                                wasm-control-code-p wasm-validation-pop-types
                                wasm-validation-pop-values wasm-validation-pop wasm-block-signature
                                wasm-integer-types-p wasm-value-has-type-p
                                wasm-values-have-types-p wasm-stack-value-types wasm-pop-values
                                acl2::revappend-removal)))
   :rule-classes nil))

; A block, loop, or selected conditional arm enters a checked region
; with its typed saved continuation and operands installed.
(defthmd wasm-stack-control-execute-structured
  (let* ((instruction (car code))
         (kind (car instruction))
         (ifp (eq kind :if))
         (immediate (cadr instruction))
         (stack (wasm-frame-stack frame))
         (labels (wasm-frame-labels frame))
         (signature (wasm-block-signature immediate (car context)))
         (parameters (car signature))
         (block-results (cadr signature))
         (elsep (equal (wasm-value-bits (car stack)) 0))
         (body (if (and ifp elsep) (cadddr instruction) (caddr instruction)))
         (input-frame (if ifp (wasm-frame-with-stack (cdr stack) frame) frame))
         (popped (wasm-pop-values parameters (wasm-frame-stack input-frame)))
         (label (wasm-make-label kind parameters block-results body (cdr code) (mv-nth 2 popped)))
         (operands (revappend (mv-nth 1 popped) nil)))
    (implies (and (consp code) (member-eq kind '(:block :loop :if))
                  (equal (cdr code) (wasm-frame-code frame))
                  (not (wasm-state-stop machine))
                  (wasm-stack-control-type-context-p context machine)
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (and (equal (wasm-execute-instruction instruction frame machine)
                         (wasm-replace-frame
                          (wasm-frame-with-control body operands (cons label labels) input-frame)
                          machine))
                  (wasm-control-effect-p
                   machine (wasm-execute-instruction instruction frame machine)
                   context locals results storagep (wasm-frame-locals frame)))))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-block-signature (immediate (cadar code)))
                 (:instance wasm-stack-control-structured-regions
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame))
                            (elsep (equal (wasm-value-bits (car (wasm-frame-stack frame))) 0)))
                 (:instance wasm-stack-control-block-operands
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame)))
                 (:instance wasm-stack-control-typed-label-entry
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame))
                            (elsep (equal (wasm-value-bits (car (wasm-frame-stack frame))) 0))
                            (outer-stack
                             (mv-nth 2 (wasm-pop-values
                                        (car (wasm-block-signature (cadar code) (car context)))
                                        (if (eq (caar code) :if)
                                            (cdr (wasm-frame-stack frame))
                                          (wasm-frame-stack frame)))))
                            (values
                             (mv-nth 1 (wasm-pop-values
                                        (car (wasm-block-signature (cadar code) (car context)))
                                        (if (eq (caar code) :if)
                                            (cdr (wasm-frame-stack frame))
                                          (wasm-frame-stack frame)))))))
           :in-theory (e/d (wasm-enter-label-with-inputs)
                           (wasm-control-effect-p wasm-control-continuation-p
                            wasm-stack-control-type-context-p wasm-control-labels-p
                            wasm-control-code-p wasm-validation-region-p wasm-integer-types-p
                            wasm-validation-effect wasm-validation-pop wasm-block-signature
                            wasm-runtime-block-signature wasm-enter-label
                            wasm-execute-number-or-access wasm-value-has-type-p wasm-value-bits
                            wasm-pop-values wasm-make-label wasm-values-have-types-p
                            wasm-state-stop wasm-replace-frame wasm-frame-with-control
                            acl2::revappend-removal)))))

; The extended instruction domain checks the initialized local and store
; contexts. The stack-local domain never accesses these spaces.
(defun wasm-control-runtime-instances-p (context locals frame machine storagep)
  (or (not storagep)
      (and (wasm-runtime-local-context-p locals (wasm-frame-locals frame))
           (wasm-runtime-store-context-p context (wasm-state-store machine)))))

; Every stack-local instruction has the runtime's ordinary stack prefix.
(local
 (defthm wasm-control-stack-local-instruction-prefix
   (implies (wasm-stack-only-instruction-p instruction)
            (wasm-instruction-stack-prefix instruction))
   :hints (("Goal" :in-theory (disable wasm-find-integer-signature wasm-find-memory-mnemonic)))))

; The admitted ordinary families do not change the control label stack.
(local
 (defthm wasm-control-ordinary-instruction-p-is-straight
   (implies (wasm-instruction-stack-prefix instruction)
            (wasm-straight-line-instruction-p instruction))
   :hints (("Goal" :in-theory (disable wasm-validation-instruction)))))

; Removing a well-typed operand from a proper stack leaves a proper stack.
(local
 (defthm wasm-control-pop-preserves-proper-types
   (let ((after (wasm-validation-pop type stack)))
     (implies (and (true-listp stack) (not (eq after :invalid)))
              (true-listp after)))))

; Prepending a reversed sequence to a proper list keeps a proper list.
(local
 (defthm wasm-control-reversed-prefix-proper
   (implies (true-listp suffix)
            (true-listp (revappend prefix suffix)))
   :hints (("Goal" :induct (revappend prefix suffix)
            :in-theory (disable acl2::revappend-removal)))))

; A successful signature effect preserves the proper type stack.
(local
 (defthm wasm-control-effect-preserves-proper-types
   (let ((after (wasm-validation-effect operands values stack)))
     (implies (and (true-listp stack) (not (eq after :invalid)))
              (true-listp after)))
   :hints (("Goal"
            :use ((:instance wasm-validation-pop-types-returns-proper-list
                             (types stack) (needed (revappend operands nil))))
            :in-theory (disable wasm-validation-pop-types
                                wasm-validation-pop-types-returns-proper-list
                                acl2::revappend-removal)
            :do-not-induct t))))

; Checked ordinary instructions transform a concrete type list into a
; concrete type list. The polymorphic base is used at control transfers.
(local
 (defthm wasm-control-select-preserves-proper-types
   (let ((after (wasm-validation-select types)))
     (implies (and (true-listp types) (not (eq after :invalid)))
              (true-listp after)))))

; Checked ordinary instructions transform a concrete type list into a
; concrete type list. The polymorphic base is used at control transfers.
(local
 (defthm wasm-control-ordinary-output-types-are-proper
   (let ((after (wasm-validation-instruction instruction types labels context locals results)))
     (implies (and (wasm-straight-line-instruction-p instruction)
                   (true-listp types) (not (eq after :invalid)))
              (true-listp after)))
   :hints (("Goal"
            :in-theory (disable wasm-validation-pop-types
                                wasm-validation-effect wasm-validation-pop wasm-validation-select
                                wasm-find-integer-signature wasm-find-memory-mnemonic
                                wasm-validation-local-type wasm-validation-call
                                wasm-validation-branch wasm-validation-branch-table)))
   :rule-classes nil))

; A checked ordinary instruction traps or establishes the validator's
; output stack, retained declarations, current labels and continuation.
(defthmd wasm-control-execute-ordinary-instruction
  (let* ((instruction (car code))
         (labels (wasm-frame-labels frame))
         (stack (wasm-frame-stack frame))
         (after (wasm-execute-instruction instruction frame machine)))
    (implies (and (consp code)
                  (wasm-straight-line-instruction-p instruction)
                  (wasm-instruction-stack-prefix instruction)
                  (if storagep
                      (wasm-straight-immediates-p instruction)
                    (wasm-stack-only-instruction-p instruction))
                  (wasm-control-runtime-instances-p context locals frame machine storagep)
                  (equal (cdr code) (wasm-frame-code frame))
                  (not (wasm-state-stop machine))
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (wasm-control-effect-p machine after context locals results storagep
                                    (wasm-frame-locals frame))))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-unstructured-head
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame)))
                 (:instance wasm-stack-only-instruction-is-straight (instruction (car code)))
                 (:instance wasm-checked-straight-context-from-runtime-context
                            (instruction (car code))
                            (types (wasm-stack-value-types (wasm-frame-stack frame)))
                            (labels (wasm-static-label-types (wasm-frame-labels frame))))
                 (:instance wasm-control-ordinary-output-types-are-proper
                            (instruction (car code))
                            (types (wasm-stack-value-types (wasm-frame-stack frame)))
                            (labels (wasm-static-label-types (wasm-frame-labels frame))))
                 (:instance wasm-execute-checked-straight-line-instruction
                            (instruction (car code))
                            (types (wasm-stack-value-types (wasm-frame-stack frame)))
                            (labels (wasm-static-label-types (wasm-frame-labels frame))))
                 (:instance wasm-runtime-ordinary-instruction-retains-declarations
                            (instruction (car code)))
                 (:instance wasm-stack-control-fall-through
                            (stack (wasm-frame-stack frame)) (labels (wasm-frame-labels frame))
                            (new-stack
                             (wasm-frame-stack
                              (car (wasm-state-frames
                                    (wasm-execute-instruction (car code) frame machine)))))))
           :in-theory (disable wasm-stack-only-instruction-p wasm-execute-instruction
                               wasm-stack-only-instruction-is-straight
                               wasm-runtime-store-context-p wasm-runtime-local-context-p
                               wasm-runtime-store-retained-p wasm-instruction-stack-prefix
                               wasm-straight-immediates-p
                               wasm-state-frames wasm-state-stop wasm-state-store
                               wasm-straight-context-agrees-p
                               wasm-frame-code wasm-frame-stack wasm-frame-labels wasm-frame-locals
                               wasm-validation-instruction wasm-values-have-types-p
                               wasm-control-labels-p wasm-control-code-p
                               wasm-stack-control-result-types wasm-validation-region-p
                               wasm-stack-value-types wasm-integer-types-p))))

; The unreachable instruction raises its architectural trap immediately.
(local
 (defthm wasm-stack-control-execute-unreachable
   (implies (eq (car instruction) :unreachable)
            (wasm-control-effect-p
             machine (wasm-execute-instruction instruction frame machine) context locals results storagep (wasm-frame-locals frame)))
   :hints (("Goal" :in-theory (disable wasm-execute-number-or-access)))
   :rule-classes nil))

; A permitted head is a structured control or a registered ordinary instruction.
(local
 (defthm wasm-control-permitted-head
   (let ((instruction (car code)))
     (implies (and (consp code) (wasm-control-code-p code storagep))
              (or (and (member-eq storagep '(:direct :calls))
                       (member-eq (car instruction) '(:call :call_indirect)))
                  (member-eq (car instruction)
                             '(:block :loop :if :unreachable :br :br_if :br_table :return))
                  (and (wasm-instruction-stack-prefix instruction)
                       (if storagep
                           (wasm-straight-immediates-p instruction)
                         (wasm-stack-only-instruction-p instruction))))))
   :hints (("Goal"
            :expand ((wasm-control-code-p code storagep))
            :in-theory (disable wasm-control-code-p wasm-instruction-stack-prefix
                                wasm-stack-only-instruction-p wasm-straight-immediates-p)))
   :rule-classes nil))

; At the post-fetch boundary, executing any checked ordinary or control
; head either traps or retains a checked continuation.
(defthmd wasm-stack-control-execute-head
  (let ((stack (wasm-frame-stack frame))
        (labels (wasm-frame-labels frame)))
    (implies (and (consp code)
                  (not (member-eq (caar code) '(:call :call_indirect)))
                  (equal (cdr code) (wasm-frame-code frame))
                  (not (wasm-state-stop machine))
                  (wasm-stack-control-type-context-p context machine)
                  (wasm-control-runtime-instances-p context locals frame machine storagep)
                  (wasm-control-continuation-p code stack labels context locals results storagep))
             (wasm-control-effect-p
              machine (wasm-execute-instruction (car code) frame machine) context locals results storagep (wasm-frame-locals frame))))
  :hints (("Goal"
           :use ((:instance wasm-control-permitted-head)
                 (:instance wasm-stack-control-execute-structured)
                 (:instance wasm-control-execute-ordinary-instruction)
                 (:instance wasm-stack-control-execute-unreachable (instruction (car code)))
                 (:instance wasm-stack-control-execute-br)
                 (:instance wasm-stack-control-execute-br-if)
                 (:instance wasm-stack-control-execute-br-table)
                 (:instance wasm-stack-control-execute-return))
           :in-theory (disable wasm-execute-instruction wasm-control-effect-p
                               wasm-control-runtime-instances-p wasm-instruction-stack-prefix
                               wasm-straight-line-instruction-p wasm-straight-immediates-p
                               wasm-stack-control-type-context-p wasm-control-labels-p
                               wasm-control-code-p wasm-stack-only-instruction-p
                               wasm-validation-region-p wasm-integer-types-p
                               wasm-values-have-types-p wasm-stack-value-types
                               wasm-block-signature wasm-pop-values wasm-replace-frame
                               wasm-frame-code wasm-frame-stack wasm-frame-labels wasm-frame-locals
                               wasm-state-stop wasm-state-store))))

; A live invocation has one checked activation and matching type indices.
(defun wasm-control-live-p (machine context locals results storagep)
  (let ((frames (wasm-state-frames machine)))
    (and (not (member-eq storagep '(:direct :calls)))
         (null (wasm-state-stop machine))
         (consp frames) (null (cdr frames))
         (wasm-stack-control-type-context-p context machine)
         (wasm-control-runtime-instances-p context locals (car frames) machine storagep)
         (wasm-control-frame-p (car frames) context locals results storagep))))

; A safe invocation is live, traps, exhausts the configured activation
; limit, or returns the values declared by its signature.
(defun wasm-control-safe-p (machine context locals results storagep)
  (let ((stop (wasm-state-stop machine)))
    (or (eq (car stop) :trap)
        (equal stop '(:exhaustion :call-stack))
        (if (equal stop '(:returned))
            (wasm-values-have-types-p results (wasm-state-results machine))
          (wasm-control-live-p machine context locals results storagep)))))

; Closing one checked activation gives its results or a checked live frame.
(local
 (defthm wasm-close-checked-single-activation
   (let ((closed (wasm-close-frames (list frame))))
     (implies (wasm-control-frame-p frame context locals results storagep)
              (if (equal (mv-nth 0 closed) '(:returned))
                  (wasm-values-have-types-p results (mv-nth 1 closed))
                (let ((frames (mv-nth 2 closed)))
                  (and (null (mv-nth 0 closed))
                       (consp frames) (null (cdr frames))
                       (equal (wasm-frame-locals (car frames)) (wasm-frame-locals frame))
                       (wasm-control-frame-p (car frames) context locals results storagep))))))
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
                                               (wasm-frame-labels frame)))))
                  (:instance wasm-stack-control-continuation-has-checked-labels
                             (code (wasm-frame-code frame)) (stack (wasm-frame-stack frame))
                             (labels (wasm-frame-labels frame))))
            :expand ((wasm-close-frames (list frame)))
            :in-theory (disable wasm-close-frames wasm-close-labels
                                wasm-control-continuation-p wasm-values-have-types-p
                                wasm-integer-types-p wasm-control-labels-p
                                wasm-reversed-results-have-signature acl2::revappend-removal)))
   :rule-classes nil))

; The control update installs just the supplied control fields.
(local
 (defthm wasm-stack-control-update-fields
   (let ((after (wasm-state-with-control frames stop values machine)))
     (and (equal (wasm-state-frames after) frames)
          (equal (wasm-state-stop after) stop)
          (equal (wasm-state-results after) values)))))

; Closing exhausted labels and the final activation preserves safety.
(local
 (defthm wasm-stack-control-singleton-frames
   (implies (and (consp frames) (not (cdr frames)))
            (equal (list (car frames)) frames))))

; Closing exhausted labels and the final activation preserves safety.
(defthmd wasm-ready-preserves-stack-control-safety
  (implies (wasm-control-safe-p machine context locals results storagep)
           (wasm-control-safe-p (wasm-ready machine) context locals results storagep))
  :hints (("Goal"
           :use ((:instance wasm-close-checked-single-activation
                            (frame (car (wasm-state-frames machine)))))
           :expand ((wasm-ready machine))
           :in-theory (disable wasm-ready wasm-close-frames wasm-close-labels
                               wasm-state-with-control wasm-frame-code
                               wasm-state-frames wasm-state-stop wasm-state-results wasm-state-store
                               wasm-control-frame-p wasm-control-continuation-p
                               wasm-control-labels-p wasm-stack-control-signatures-p
                               wasm-runtime-store-context-p wasm-runtime-local-context-p
                               wasm-values-have-types-p wasm-integer-types-p
                               wasm-vector-of-list))))

; A checked raw instruction effect preserves safety before label closure.
(local
 (defthm wasm-stack-control-safe-after-effect
   (implies (and (wasm-control-live-p before context locals results storagep)
                 (wasm-control-effect-p
                  before after context locals results storagep
                  (wasm-frame-locals (car (wasm-state-frames before)))))
            (wasm-control-safe-p after context locals results storagep))
   :hints (("Goal"
            :in-theory (disable wasm-control-frame-p wasm-state-store
                                wasm-state-stop wasm-state-frames wasm-state-results
                                wasm-runtime-store-context-p wasm-runtime-local-context-p
                                wasm-stack-control-signatures-p wasm-vector-of-list)))
   :rule-classes nil))

; Fetching a pending checked instruction and closing its exhausted
; continuations preserves the invocation safety invariant.
(local
 (defthm wasm-control-single-activation-head-is-call-free
   (implies (and (wasm-control-frame-p frame context locals results storagep)
                 (not (member-eq storagep '(:direct :calls)))
                 (consp (wasm-frame-code frame)))
            (not (member-eq (car (car (wasm-frame-code frame))) '(:call :call_indirect))))
   :hints (("Goal"
            :use ((:instance wasm-control-permitted-head (code (wasm-frame-code frame))))
            :in-theory (disable wasm-control-code-p wasm-control-labels-p
                                wasm-validation-region-p wasm-values-have-types-p
                                wasm-stack-value-types wasm-integer-types-p)))))

; Fetching a pending checked instruction and closing its exhausted
; continuations preserves the invocation safety invariant.
(local
 (defthm wasm-stack-control-step-with-live-code
   (let* ((frame (car (wasm-state-frames machine)))
          (code (wasm-frame-code frame)))
     (implies (and (wasm-control-live-p machine context locals results storagep)
                   (consp code))
              (wasm-control-safe-p (wasm-step machine) context locals results storagep)))
   :hints (("Goal"
            :use ((:instance wasm-step-with-code)
                  (:instance wasm-control-single-activation-head-is-call-free
                             (frame (car (wasm-state-frames machine))))
                  (:instance wasm-stack-control-execute-head
                             (code (wasm-frame-code (car (wasm-state-frames machine))))
                             (frame
                              (wasm-frame-with-control
                               (cdr (wasm-frame-code (car (wasm-state-frames machine))))
                               (wasm-frame-stack (car (wasm-state-frames machine)))
                               (wasm-frame-labels (car (wasm-state-frames machine)))
                               (car (wasm-state-frames machine)))))
                  (:instance wasm-stack-control-safe-after-effect
                             (before machine)
                             (after
                              (wasm-execute-instruction
                               (car (wasm-frame-code (car (wasm-state-frames machine))))
                               (wasm-frame-with-control
                                (cdr (wasm-frame-code (car (wasm-state-frames machine))))
                                (wasm-frame-stack (car (wasm-state-frames machine)))
                                (wasm-frame-labels (car (wasm-state-frames machine)))
                                (car (wasm-state-frames machine)))
                               machine))))
            :in-theory (e/d (wasm-ready-preserves-stack-control-safety)
                            (wasm-ready wasm-step wasm-execute-instruction
                             wasm-control-safe-p wasm-control-effect-p
                             wasm-stack-control-type-context-p wasm-control-continuation-p
                             wasm-runtime-store-context-p wasm-runtime-local-context-p
                             wasm-state-stop wasm-state-frames wasm-state-store))))
   :rule-classes nil))

; A step performs administrative closure before fetching an instruction.
(local
 (defthm wasm-stack-control-step-after-ready
   (equal (wasm-step (wasm-ready machine)) (wasm-step machine))
   :hints (("Goal"
            :in-theory (e/d (wasm-ready-idempotent)
                            (wasm-ready wasm-execute-instruction wasm-state-frames
                             wasm-state-stop wasm-frame-code wasm-frame-stack wasm-frame-labels))))
   :rule-classes nil))

; Each step of the actual interpreter preserves the checked invocation.
(defthm wasm-step-preserves-stack-control-safety
  (implies (wasm-control-safe-p machine context locals results storagep)
           (wasm-control-safe-p (wasm-step machine) context locals results storagep))
  :hints (("Goal"
           :use ((:instance wasm-ready-preserves-stack-control-safety)
                 (:instance wasm-ready-live-code)
                 (:instance wasm-stack-control-step-after-ready)
                 (:instance wasm-step-when-stopped (machine (wasm-ready machine)))
                 (:instance wasm-stack-control-step-with-live-code (machine (wasm-ready machine))))
           :in-theory (disable wasm-step wasm-ready wasm-state-frames wasm-state-stop
                               wasm-state-results wasm-step-when-stopped wasm-frame-code
                               wasm-control-runtime-instances-p
                               wasm-stack-control-type-context-p wasm-control-frame-p
                               wasm-values-have-types-p))))

; A safe invocation does not stop for a failed internal typing check.
(local
 (defthm wasm-stack-control-safe-excludes-invalid-state
   (implies (wasm-control-safe-p machine context locals results storagep)
            (not (eq (car (wasm-state-stop machine)) :invalid-state)))
   :hints (("Goal"
            :in-theory (disable wasm-state-stop wasm-state-frames
                                wasm-control-runtime-instances-p
                                wasm-stack-control-type-context-p wasm-control-frame-p
                                wasm-values-have-types-p)))))

; Every finite instruction budget preserves safety, including budgets
; that end with a live continuation inside a loop or block.
(defthm wasm-run-preserves-stack-control-safety
  (implies (wasm-control-safe-p machine context locals results storagep)
           (and (wasm-control-safe-p (mv-nth 1 (wasm-run steps machine))
                                            context locals results storagep)
                (not (eq (car (mv-nth 0 (wasm-run steps machine))) :invalid-state))))
  :hints (("Goal" :induct (wasm-run steps machine)
           :in-theory (disable wasm-control-safe-p wasm-step
                               wasm-state-stop wasm-state-frames))
          ("Subgoal *1/1" :use ((:instance wasm-stack-control-safe-excludes-invalid-state)))))

; A defined function begins with an empty stack and its checked implicit
; function label.
(defthm wasm-stack-control-defined-activation
  (let* ((results (cadr (wasm-runtime-function-signature function)))
         (body (wasm-runtime-function-body function)))
    (implies (and (not (wasm-runtime-function-host-name function))
                  (wasm-integer-types-p results)
                  (wasm-control-code-p body storagep)
                  (wasm-validation-region-p body nil (list (list results))
                                            context locals results results))
             (wasm-control-frame-p (wasm-activation index function arguments)
                                         context locals results storagep)))
  :hints (("Goal"
           :in-theory (disable wasm-runtime-function-signature wasm-runtime-function-body
                               wasm-control-code-p wasm-validation-region-p
                               wasm-control-labels-p wasm-stack-control-initial-labels
                               wasm-integer-types-p wasm-make-locals)
           :use ((:instance wasm-stack-control-initial-labels
                            (results (cadr (wasm-runtime-function-signature function)))))))
  :rule-classes nil)

; Starting a checked defined invocation supplies a safe configuration,
; including a stop if the embedding has no available activation.
(defthmd wasm-start-checked-control-function
  (let* ((function (wasm-state-function index machine))
         (signature (wasm-runtime-function-signature function))
         (parameters (car signature))
         (groups (wasm-runtime-function-locals function))
         (results (cadr signature))
         (body (wasm-runtime-function-body function)))
    (implies (and (null (wasm-state-frames machine))
                  (not (member-eq storagep '(:direct :calls)))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned)))
                  function (not (wasm-runtime-function-host-name function))
                  (wasm-values-have-types-p parameters arguments)
                  (wasm-stack-control-type-context-p context machine)
                  (or (not storagep)
                      (and (equal locals (list parameters (len parameters) groups))
                           (<= (len parameters) #x100000000)
                           (wasm-local-declarations-p groups)
                           (wasm-runtime-store-context-p context (wasm-state-store machine))))
                  (wasm-integer-types-p results)
                  (wasm-control-code-p body storagep)
                  (wasm-validation-region-p body nil (list (list results))
                                            context locals results results))
             (wasm-control-safe-p
              (wasm-start-invocation index arguments machine) context locals results storagep)))
  :hints (("Goal"
           :use ((:instance wasm-stack-control-defined-activation
                            (function (wasm-state-function index machine)))
                 (:instance wasm-defined-activation-fields
                            (function (wasm-state-function index machine)))
                 (:instance wasm-runtime-local-context-of-initialization
                            (parameters (car (wasm-runtime-function-signature
                                              (wasm-state-function index machine))))
                            (groups (wasm-runtime-function-locals
                                     (wasm-state-function index machine)))))
           :in-theory (e/d (wasm-ready-preserves-stack-control-safety)
                           (wasm-state-function wasm-state-with-control wasm-ready
                            wasm-state-with-stop
                            wasm-state-store wasm-state-frames wasm-state-stop
                            wasm-call-frame-available-p wasm-activation
                            wasm-control-frame-p wasm-control-code-p
                            wasm-frame-locals wasm-make-locals wasm-local-declarations-p
                            wasm-runtime-store-context-p wasm-runtime-local-context-p
                            wasm-runtime-function-signature wasm-runtime-function-host-name
                            wasm-runtime-function-body wasm-runtime-function-locals wasm-integer-types-p
                            wasm-stack-control-signatures-p wasm-vector-of-list
                            wasm-validation-region-p wasm-values-have-types-p)))))

; The body of a validated definition checks at its implicit result boundary.
(local
 (defthm wasm-valid-function-body-as-region
   (equal (wasm-validation-body-p code nil (list (list results)) nil context locals results)
          (wasm-validation-region-p code nil (list (list results)) context locals results results))
   :hints (("Goal" :in-theory (e/d (wasm-validation-body-by-regions)
                                   (wasm-validation-body-p wasm-validation-region-p))))))

; Invoking a checked stack and control function cannot fail a runtime
; typing check. A return gives its declared results, and an instruction
; budget may leave a well-typed live continuation.
(defthm wasm-invoke-validated-control-domain
  (let* ((definition (nth definition-index (wasm-module-functions module)))
         (context (mv-nth 0 (wasm-validation-context-for-module module)))
         (signature (nth (wasm-function-type-index definition) (car context)))
         (parameters (car signature))
         (results (cadr signature))
         (locals (wasm-validation-local-context definition signature))
         (body (wasm-function-body definition)))
    (implies (and (eq (wasm-validate-module module) :ok)
                  (not (member-eq storagep '(:direct :calls)))
                  (wasm-index-in-range-p definition-index (len (wasm-module-functions module)))
                  (equal (wasm-state-function index machine)
                         (wasm-make-function parameters results
                                            (wasm-function-locals definition) body))
                  (null (wasm-state-frames machine))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned)))
                  (wasm-values-have-types-p parameters arguments)
                  (wasm-stack-control-type-context-p context machine)
                  (or (not storagep)
                      (and (true-listp parameters) (<= (len parameters) #x100000000)
                           (wasm-local-declarations-p (wasm-function-locals definition))
                           (wasm-runtime-store-context-p context (wasm-state-store machine))))
                  (wasm-integer-types-p results)
                  (wasm-control-code-p body storagep))
             (and (not (eq (car (mv-nth 0 (wasm-invoke index arguments steps machine)))
                           :invalid-state))
                  (wasm-control-safe-p
                   (mv-nth 1 (wasm-invoke index arguments steps machine))
                   context locals results storagep))))
  :hints (("Goal"
           :use ((:instance wasm-validated-module-function-at-index (index definition-index))
                 (:instance wasm-start-checked-control-function
                            (context (mv-nth 0 (wasm-validation-context-for-module module)))
                            (locals
                             (wasm-validation-local-context
                              (nth definition-index (wasm-module-functions module))
                              (nth (wasm-function-type-index
                                    (nth definition-index (wasm-module-functions module)))
                                   (car (mv-nth 0 (wasm-validation-context-for-module module)))))))
                 (:instance wasm-run-preserves-stack-control-safety
                            (machine (wasm-start-invocation index arguments machine))
                            (context (mv-nth 0 (wasm-validation-context-for-module module)))
                            (locals
                             (wasm-validation-local-context
                              (nth definition-index (wasm-module-functions module))
                              (nth (wasm-function-type-index
                                    (nth definition-index (wasm-module-functions module)))
                                   (car (mv-nth 0 (wasm-validation-context-for-module module))))))
                            (results
                             (cadr (nth (wasm-function-type-index
                                         (nth definition-index (wasm-module-functions module)))
                                        (car (mv-nth 0
                                                     (wasm-validation-context-for-module module))))))))
           :in-theory (disable wasm-validate-module wasm-validation-context-for-module
                               wasm-module-functions wasm-function-type-index
                               wasm-function-body wasm-function-locals
                               wasm-runtime-store-context-p wasm-local-declarations-p
                               wasm-state-store wasm-state-function
                               wasm-state-frames wasm-state-stop wasm-start-invocation
                               wasm-run wasm-control-safe-p wasm-stack-control-type-context-p
                               wasm-control-code-p wasm-validation-body-p
                               wasm-validation-region-p wasm-values-have-types-p
                               wasm-integer-types-p)))
  :rule-classes nil)

; This admits stack-local ordinary instructions and call-free control.
(defun wasm-stack-control-code-p (code)
  (wasm-control-code-p code nil))

; This admits ordinary indexed instructions and call-free control.
(defun wasm-call-free-code-p (code)
  (wasm-control-code-p code t))

; This is the checked invocation invariant for the stack-local subset.
(defun wasm-stack-control-safe-p (machine context locals results)
  (wasm-control-safe-p machine context locals results nil))

; The invocation check for the stack-local subset needs only the instance's
; type vector and definition. It places no conditions on unused spaces.
(defthm wasm-invoke-validated-stack-control-function
  (let* ((definition (nth definition-index (wasm-module-functions module)))
         (context (mv-nth 0 (wasm-validation-context-for-module module)))
         (signature (nth (wasm-function-type-index definition) (car context)))
         (parameters (car signature))
         (results (cadr signature))
         (locals (wasm-validation-local-context definition signature))
         (body (wasm-function-body definition)))
    (implies (and (eq (wasm-validate-module module) :ok)
                  (wasm-index-in-range-p definition-index (len (wasm-module-functions module)))
                  (equal (wasm-state-function index machine)
                         (wasm-make-function parameters results
                                            (wasm-function-locals definition) body))
                  (null (wasm-state-frames machine))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned)))
                  (wasm-values-have-types-p parameters arguments)
                  (wasm-stack-control-type-context-p context machine)
                  (wasm-integer-types-p results)
                  (wasm-stack-control-code-p body))
             (and (not (eq (car (mv-nth 0 (wasm-invoke index arguments steps machine)))
                           :invalid-state))
                  (wasm-stack-control-safe-p
                   (mv-nth 1 (wasm-invoke index arguments steps machine))
                   context locals results))))
  :hints (("Goal"
           :use ((:instance wasm-invoke-validated-control-domain (storagep nil)))
           :in-theory (disable wasm-validate-module wasm-validation-context-for-module
                               wasm-module-functions wasm-function-type-index
                               wasm-function-body wasm-function-locals
                               wasm-validation-local-context wasm-state-function
                               wasm-state-frames wasm-state-stop wasm-start-invocation
                               wasm-run wasm-control-safe-p wasm-stack-control-type-context-p
                               wasm-control-code-p wasm-validation-body-p
                               wasm-validation-region-p wasm-values-have-types-p
                               wasm-runtime-store-context-p wasm-local-declarations-p
                               wasm-integer-types-p)))
  :rule-classes nil)

; A validated call-free function with matching type and store declarations
; preserves typing for every fuel budget, including across variable writes,
; memory operations, branches and loop reentry.
(defthm wasm-invoke-validated-call-free-function
  (let* ((definition (nth definition-index (wasm-module-functions module)))
         (context (mv-nth 0 (wasm-validation-context-for-module module)))
         (signature (nth (wasm-function-type-index definition) (car context)))
         (parameters (car signature))
         (results (cadr signature))
         (locals (wasm-validation-local-context definition signature))
         (body (wasm-function-body definition)))
    (implies (and (eq (wasm-validate-module module) :ok)
                  (wasm-index-in-range-p definition-index (len (wasm-module-functions module)))
                  (equal (wasm-state-function index machine)
                         (wasm-make-function parameters results
                                            (wasm-function-locals definition) body))
                  (null (wasm-state-frames machine))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned)))
                  (wasm-values-have-types-p parameters arguments)
                  (wasm-stack-control-type-context-p context machine)
                  (true-listp parameters) (<= (len parameters) #x100000000)
                  (wasm-local-declarations-p (wasm-function-locals definition))
                  (wasm-runtime-store-context-p context (wasm-state-store machine))
                  (wasm-integer-types-p results)
                  (wasm-call-free-code-p body))
             (and (not (eq (car (mv-nth 0 (wasm-invoke index arguments steps machine)))
                           :invalid-state))
                  (wasm-control-safe-p
                   (mv-nth 1 (wasm-invoke index arguments steps machine))
                   context locals results t))))
  :hints (("Goal"
           :use ((:instance wasm-invoke-validated-control-domain (storagep t)))
           :in-theory (disable wasm-validate-module wasm-validation-context-for-module
                               wasm-module-functions wasm-function-type-index
                               wasm-function-body wasm-function-locals
                               wasm-validation-local-context wasm-state-function wasm-state-store
                               wasm-state-frames wasm-state-stop wasm-start-invocation
                               wasm-run wasm-control-safe-p wasm-stack-control-type-context-p
                               wasm-control-code-p wasm-validation-body-p
                               wasm-validation-region-p wasm-values-have-types-p
                               wasm-runtime-store-context-p wasm-local-declarations-p
                               wasm-integer-types-p)))
  :rule-classes nil)
