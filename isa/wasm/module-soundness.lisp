(in-package "BOYMOO-ISA")

(include-book "module-validate")
(include-book "exec")

(local (include-book "std/lists/revappend" :dir :system))
(local (include-book "std/lists/rev" :dir :system))

; Validation of reachable code uses concrete integer types. The runtime
; represents the corresponding operands by tagged, width-bounded values.
; Operand stacks are top first. Function signatures list parameters and
; results in the opposite order.

; This recognizes a proper list of concrete integer value types.
(defun wasm-integer-types-p (types)
  (if (consp types)
      (and (wasm-integer-valtype-p (car types))
           (wasm-integer-types-p (cdr types)))
    (null types)))

; A typed value is a pair whose tag determines its concrete integer type.
(defthm wasm-value-determined-type
  (implies (wasm-value-has-type-p type value)
           (and (consp value) (eq (wasm-value-type value) type)
                (wasm-integer-valtype-p type)))
  :hints (("Goal" :in-theory (disable ash))))

; The unknown type is used in validation after an unconditional transfer.
(defthm wasm-value-has-no-unknown-type
  (not (wasm-value-has-type-p :unknown value)))

; This induction removes one expected operand and advances both stacks.
(local
 (defun wasm-pop-types-induction (needed types stack prefix-types prefix)
   (if (endp needed)
       (list types stack prefix-types prefix)
     (wasm-pop-types-induction
      (cdr needed) (cdr types) (cdr stack)
      (cons (car needed) prefix-types) (cons (car stack) prefix)))))

; A successful static pop of concrete types guarantees a successful runtime
; pop. The removed values and the remaining values have the predicted types.
(defthm wasm-validation-pop-values-loop
  (let* ((tail-types (wasm-validation-pop-types needed types))
         (effect (wasm-pop-values-loop needed stack prefix)))
    (implies (and (true-listp types)
                  (wasm-integer-types-p needed)
                  (wasm-values-have-types-p types stack)
                  (wasm-values-have-types-p prefix-types prefix)
                  (not (eq tail-types :invalid)))
             (and (mv-nth 0 effect)
                  (wasm-values-have-types-p tail-types (mv-nth 2 effect))
                  (wasm-values-have-types-p (revappend needed prefix-types)
                                            (mv-nth 1 effect)))))
  :hints (("Goal" :induct (wasm-pop-types-induction needed types stack prefix-types prefix)
           :in-theory (disable wasm-value-has-type-p acl2::revappend-removal))))

; This induction moves one type and its value onto the corresponding suffixes.
(local
 (defun wasm-reverse-types-induction (types values suffix-types suffix)
   (if (endp types)
       (list values suffix-types suffix)
     (wasm-reverse-types-induction
      (cdr types) (cdr values) (cons (car types) suffix-types)
      (cons (car values) suffix)))))

; Reversing values and their types onto matching suffixes preserves typing.
(defthm wasm-values-have-types-p-of-revappend
  (implies (and (wasm-values-have-types-p types values)
                (wasm-values-have-types-p suffix-types suffix))
           (wasm-values-have-types-p (revappend types suffix-types)
                                     (revappend values suffix)))
  :hints (("Goal"
           :induct (wasm-reverse-types-induction types values suffix-types suffix)
           :in-theory (disable wasm-value-has-type-p acl2::revappend-removal))))

; Combining concrete type lists in reverse order gives a concrete type list.
(defthm wasm-integer-types-p-of-revappend
  (implies (and (wasm-integer-types-p types) (wasm-integer-types-p suffix))
           (wasm-integer-types-p (revappend types suffix)))
  :hints (("Goal" :induct (revappend types suffix)
           :in-theory (disable acl2::revappend-removal))))

; A concrete type list is proper.
(defthm wasm-integer-types-p-implies-true-listp
  (implies (wasm-integer-types-p types) (true-listp types))
  :rule-classes :forward-chaining)

; Reversing a proper list twice recovers the list.
(local
 (defthm wasm-reverse-reverse
   (implies (true-listp types)
            (equal (revappend (revappend types nil) nil) types))))

; A pop checked in signature order collects runtime arguments of the signature.
(defthm wasm-validation-pop-values
  (let* ((tail-types (wasm-validation-pop-types (revappend parameters nil) types))
         (effect (wasm-pop-values parameters stack)))
    (implies (and (true-listp types)
                  (wasm-integer-types-p parameters)
                  (wasm-values-have-types-p types stack)
                  (not (eq tail-types :invalid)))
             (and (mv-nth 0 effect)
                  (wasm-values-have-types-p parameters (mv-nth 1 effect))
                  (wasm-values-have-types-p tail-types (mv-nth 2 effect)))))
  :hints (("Goal" :use ((:instance wasm-validation-pop-values-loop
                                   (needed (revappend parameters nil))
                                   (prefix-types nil) (prefix nil)))
           :in-theory (disable wasm-pop-values-loop wasm-validation-pop-types
                               acl2::revappend-removal wasm-integer-types-p))))

; Constructing an integer value normalizes its bits to its tag's width.
(defthm wasm-value-has-type-p-of-make-value
  (implies (wasm-integer-valtype-p type)
           (wasm-value-has-type-p type (wasm-make-value type bits)))
  :hints (("Goal" :in-theory (disable bits-u ash))))

(local (include-book "arithmetic-5/top" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

; A concatenation of bounded low bits and high bits is a shift and a sum.
(local
 (defthmd wasm-logapp-of-width-parts
   (implies (and (unsigned-byte-p width low) (integerp high))
            (equal (acl2::logapp width low high)
                   (+ low (ash high width))))
   :hints (("Goal" :in-theory (enable acl2::logapp ash unsigned-byte-p)))))

; A left shift appends zero-valued low bits.
(local
 (defthmd wasm-numeric-ash-as-logapp
   (implies (and (natp width) (integerp value))
            (equal (ash value width) (acl2::logapp width 0 value)))
   :hints (("Goal" :in-theory (enable acl2::logapp ash)))))

; A right shift drops the given number of low bits.
(local
 (defthmd wasm-ash-right-as-logtail
   (implies (natp shift)
            (equal (ash value (- shift)) (logtail shift value)))
   :hints (("Goal" :in-theory (enable ash logtail)))))

; The part shifted left in a rotation begins with the remaining low bits.
(local
 (defthm wasm-numeric-shl-for-rotation
   (implies (and (natp width) (natp shift) (< shift width) (integerp value))
            (equal (bits-shl width value shift)
                   (ash (loghead (- width shift) value) shift)))
   :hints (("Goal"
            :use ((:instance acl2::loghead-logapp-loghead-logtail
                             (acl2::size shift) (acl2::size1 (- width shift))
                             (acl2::i (acl2::logapp shift 0 value))))
            :in-theory
            (e/d (bits-shl-is-loghead-of-ash wasm-numeric-ash-as-logapp)
                 (ash acl2::ash-to-floor loghead logtail acl2::logapp
                      acl2::logapp-0))))))

; The part moved to the right fits in the vacant low bits.
(local
 (defthm wasm-numeric-lshr-for-rotation
   (implies (and (natp width) (natp shift) (<= shift width) (integerp value))
            (unsigned-byte-p shift (bits-lshr width value (- width shift))))
   :hints (("Goal" :use ((:instance acl2::logtail-unsigned-byte-p
                                     (acl2::size1 shift) (acl2::size (- width shift))
                                     (acl2::i (loghead width value)))
                  (:instance wasm-ash-right-as-logtail
                             (shift (- width shift)) (value (loghead width value))))
            :in-theory
            (e/d (bits-lshr-is-ash-of-loghead wasm-ash-right-as-logtail)
                 (ash acl2::ash-to-floor loghead logtail unsigned-byte-p
                      acl2::logtail-unsigned-byte-p))))))

; The two shifted parts occupy disjoint fields of the same word.
(local
 (defthm wasm-numeric-rotation-integer-width
   (implies (and (natp width) (natp shift) (< shift width) (integerp bits))
            (unsigned-byte-p width
                             (+ (bits-shl width bits shift)
                                (bits-lshr width bits (- width shift)))))
   :hints (("Goal"
            :use ((:instance wasm-numeric-lshr-for-rotation (value bits))
                  (:instance wasm-logapp-of-width-parts
                             (width shift) (low (bits-lshr width bits (- width shift)))
                             (high (loghead (- width shift) bits)))
                  (:instance acl2::unsigned-byte-p-logapp
                             (acl2::size width) (acl2::size1 shift)
                             (acl2::i (bits-lshr width bits (- width shift)))
                             (acl2::j (loghead (- width shift) bits))))
            :in-theory (disable ash acl2::ash-to-floor loghead logtail
                                acl2::logapp unsigned-byte-p acl2::unsigned-byte-p-logapp)))))

; A left rotation of a bounded distance gives a word of the same width.
(defthm wasm-rotate-left-result-width
  (implies (and (natp width) (natp shift) (< shift width) (integerp bits))
           (unsigned-byte-p width (wasm-rotate-left width bits shift)))
  :hints (("Goal" :use ((:instance wasm-numeric-rotation-integer-width))
           :in-theory (disable wasm-numeric-shl-for-rotation unsigned-byte-p))))

; A right rotation of a bounded distance gives a word of the same width.
(defthm wasm-rotate-right-result-width
  (implies (and (natp width) (natp shift) (< shift width) (integerp bits))
           (unsigned-byte-p width (wasm-rotate-right width bits shift)))
  :hints (("Goal"
           :use ((:instance wasm-numeric-rotation-integer-width (shift (- width shift))))
           :in-theory (disable wasm-numeric-shl-for-rotation unsigned-byte-p))))

; A comparison result is a tagged i32.
(local
 (defthm wasm-boolean-value-has-i32
   (wasm-value-has-type-p :i32 (wasm-boolean-value test))))

; An integer tag and the bounded bits form a valid runtime operand.
(defthm wasm-value-has-type-p-of-bounded-bits
  (implies (and (wasm-integer-valtype-p type)
                (unsigned-byte-p (wasm-value-width type) bits))
           (wasm-value-has-type-p type (cons type bits)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p))))

; An integer constructor returns a tagged pair.
(local
 (defthm wasm-make-integer-value-consp
   (implies (wasm-integer-valtype-p type) (consp (wasm-make-value type bits)))))

; The comparison result is present for either truth value.
(local
 (defthm wasm-boolean-value-consp
   (consp (wasm-boolean-value test))))

; A typed operand carries a natural unsigned bit pattern.
(local
 (defthm wasm-value-bits-natural
   (implies (wasm-value-has-type-p type value)
            (natp (wasm-value-bits value)))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (disable ash)))))

; Reducing the shift count gives a natural number.
(local
 (defthm wasm-shift-amount-natural
   (natp (wasm-shift-amount width bits))
   :rule-classes :type-prescription))

; The shift count of either integer type is less than its width.
(local
 (defthm wasm-shift-amount-in-word
   (implies (or (equal width 32) (equal width 64))
            (< (wasm-shift-amount width bits) width))
   :rule-classes (:rewrite :linear)
   :hints (("Goal" :in-theory (disable bits-u)))))

; An admitted unary integer instruction produces its declared result type.
(defthm wasm-integer-result-for-unary-signature
  (let ((signature (wasm-find-integer-signature op *wasm-integer-opcode-groups*)))
    (implies (and signature (not (consp (cdar signature)))
                  (wasm-value-has-type-p (caar signature) operand))
             (wasm-value-has-type-p (caadr signature) (wasm-integer-unary op operand))))
  :hints (("Goal" :in-theory (disable wasm-value-has-type-p wasm-make-value
                                      wasm-value-type wasm-boolean-value bits-u bits-s
                                      wasm-clz-loop wasm-ctz-loop wasm-popcnt-loop))))

; An arithmetic exception from division or remainder is a dynamic trap.
(local
 (defthm wasm-integer-divrem-type-stop
   (implies (mv-nth 0 (wasm-integer-divrem width signedp remainderp x y))
            (equal (car (mv-nth 0 (wasm-integer-divrem width signedp remainderp x y)))
                   :trap))
   :hints (("Goal" :in-theory (disable ash bits-s wasm-unsigned-divrem)))))

; An admitted binary integer instruction either traps or produces its
; declared result type.
(defthm wasm-integer-result-for-binary-signature
  (let* ((signature (wasm-find-integer-signature op *wasm-integer-opcode-groups*))
         (effect (wasm-integer-binary op left right)))
    (implies (and (consp (cdar signature))
                  (wasm-value-has-type-p (caar signature) left)
                  (wasm-value-has-type-p (cadar signature) right))
             (if (mv-nth 0 effect)
                 (eq (car (mv-nth 0 effect)) :trap)
               (wasm-value-has-type-p (caadr signature) (mv-nth 1 effect)))))
  :hints (("Goal"
           :in-theory (disable wasm-value-has-type-p wasm-make-value
                               wasm-boolean-value wasm-value-type wasm-value-bits
                               wasm-integer-divrem
                               bits-u bits-and bits-or bits-xor bits-shl bits-ashr bits-lshr
                               unsigned-byte-p wasm-numeric-shl-for-rotation
                               wasm-rotate-left wasm-rotate-right wasm-shift-amount))))

; An instruction can trap dynamically or continue with the predicted stack.
(defun wasm-instruction-progress-p (types machine)
  (let ((stop (wasm-state-stop machine))
        (frames (wasm-state-frames machine)))
    (or (eq (car stop) :trap)
        (and (null stop) (consp frames)
             (wasm-values-have-types-p types (wasm-frame-stack (car frames)))))))

; Installing a correctly typed stack satisfies the continuation predicate.
(local
 (defthm wasm-instruction-progress-after-continuing
   (implies (and (not (wasm-state-stop machine))
                 (wasm-values-have-types-p types stack))
            (wasm-instruction-progress-p types (wasm-continue-with-stack stack frame machine)))))

; Installing a correctly typed frame satisfies the continuation predicate.
(local
 (defthm wasm-instruction-progress-after-replacing
   (implies (and (not (wasm-state-stop machine))
                 (wasm-values-have-types-p types (wasm-frame-stack frame)))
            (wasm-instruction-progress-p types (wasm-replace-frame frame machine)))))

; An explicit architectural trap is a permitted instruction outcome.
(local
 (defthm wasm-instruction-progress-after-setting-trap
   (implies (eq (car stop) :trap)
            (wasm-instruction-progress-p types (wasm-state-with-stop stop machine)))))

; The trap constructor satisfies the trap alternative of progress.
(local
 (defthm wasm-instruction-progress-after-trap
   (wasm-instruction-progress-p types (wasm-trap reason machine))))

; A progressing instruction does not report a failed runtime typing invariant.
(defthm wasm-instruction-progress-implies-no-invalid-state
  (implies (wasm-instruction-progress-p types machine)
           (not (eq (car (wasm-state-stop machine)) :invalid-state)))
  :hints (("Goal" :in-theory (disable wasm-state-stop wasm-state-frames
                                      wasm-values-have-types-p))))

; The empty list is not a runtime integer value.
(local
 (defthm wasm-nil-has-no-value-type
   (not (wasm-value-has-type-p type nil))))

; Numeric execution implements the stack effect of its decoder signature.
(local
 (defthm wasm-numeric-instruction-progress
   (let* ((signature (wasm-find-integer-signature op *wasm-integer-opcode-groups*))
          (next-types (wasm-validation-effect (car signature) (cadr signature) types)))
     (implies (and signature (true-listp types)
                   (wasm-values-have-types-p types (wasm-frame-stack frame))
                   (not (eq next-types :invalid))
                   (not (wasm-state-stop machine)))
              (wasm-instruction-progress-p next-types
                                           (wasm-execute-integer op signature frame machine))))
     :hints (("Goal"
            :use ((:instance wasm-integer-result-for-unary-signature
                             (operand (car (wasm-frame-stack frame))))
                  (:instance wasm-integer-result-for-binary-signature
                             (left (cadr (wasm-frame-stack frame)))
                             (right (car (wasm-frame-stack frame)))))
            :in-theory (disable wasm-integer-binary wasm-integer-unary
                                       wasm-value-has-type-p wasm-frame-stack
                                       wasm-instruction-progress-p
                                       wasm-continue-with-stack
                                       wasm-state-stop wasm-state-with-stop)))))

; Constants, select, drop and nop implement their validation stack effects.
(local
 (defthm wasm-primitive-instruction-progress
   (let ((next-types (wasm-validation-instruction instruction types labels context locals results)))
     (implies (and (member-eq (car instruction) '(:nop :i32.const :i64.const :drop :select :select_t))
                   (true-listp types)
                   (wasm-values-have-types-p types (wasm-frame-stack frame))
                   (not (eq next-types :invalid))
                   (not (wasm-state-stop machine)))
              (wasm-instruction-progress-p next-types
                                           (wasm-execute-instruction instruction frame machine))))
   :hints (("Goal" :in-theory (disable wasm-find-integer-signature wasm-find-memory-mnemonic
                                       wasm-execute-number-or-access
                                       wasm-execute-local wasm-execute-global
                                       wasm-execute-memory-size wasm-execute-bulk-memory
                                       wasm-execute-data-drop wasm-validation-call
                                       wasm-validation-branch wasm-validation-branch-table
                                       wasm-validation-bulk-memory wasm-validation-local-type
                                       wasm-instruction-progress-p wasm-value-has-type-p
                                       wasm-continue-with-stack wasm-replace-frame
                                       wasm-make-value wasm-state-stop wasm-frame-stack wasm-value-type)))))

; This checks the static declarations used by an instruction against the
; accessed runtime locals, globals, memories and data segment index space.
(defun wasm-straight-context-agrees-p (instruction context locals frame machine)
  (let ((op (car instruction))
        (index (cadr instruction))
        (second-index (caddr instruction)))
    (case op
      ((:local.get :local.set :local.tee)
       (wasm-value-has-type-p (wasm-validation-local-type index locals)
                              (wasm-local-read index (wasm-frame-locals frame))))
      ((:global.get :global.set)
       (let* ((declaration (nth index (nth 4 context)))
              (global (wasm-state-global index machine)))
         (and global (equal (wasm-global-mutable-p global) (cadr declaration))
              (wasm-value-has-type-p (car declaration) (wasm-global-value global)))))
      ((:memory.size :memory.grow :memory.fill) (consp (wasm-state-memory index machine)))
      (:memory.copy
       (and (wasm-state-memory index machine)
            (wasm-state-memory second-index machine)))
      (:memory.init
       (and (wasm-state-data-index-p index machine)
            (wasm-state-memory second-index machine)))
      (:data.drop (wasm-state-data-index-p index machine))
      (otherwise
       (if (wasm-find-memory-mnemonic op *wasm-memory-opcodes*)
           (and (natp second-index)
                (wasm-state-memory (cadddr instruction) machine))
         t)))))

; Writing one store entry preserves the invocation status.
(defthm wasm-state-stop-after-store-value
  (equal (wasm-state-stop (wasm-state-with-store-value space index value machine))
         (wasm-state-stop machine))
  :hints (("Goal" :in-theory (disable wasm-state-store wasm-vector-put))))

; Consuming a growth decision preserves the invocation status.
(local
 (defthm wasm-state-stop-after-growth
   (equal (wasm-state-stop (wasm-state-with-growth growth machine))
          (wasm-state-stop machine))))

; Typed local and global instructions preserve the predicted operand types.
(local
 (defthm wasm-variable-instruction-progress
   (let ((next-types (wasm-validation-instruction instruction types labels context locals results)))
     (implies (and (member-eq (car instruction)
                              '(:local.get :local.set :local.tee :global.get :global.set))
                   (wasm-straight-context-agrees-p instruction context locals frame machine)
                   (true-listp types)
                   (wasm-values-have-types-p types (wasm-frame-stack frame))
                   (not (eq next-types :invalid))
                   (not (wasm-state-stop machine)))
              (wasm-instruction-progress-p next-types
                                           (wasm-execute-instruction instruction frame machine))))
   :hints (("Goal" :in-theory (disable wasm-find-integer-signature wasm-find-memory-mnemonic
                                       wasm-execute-number-or-access wasm-execute-control
                                       wasm-execute-memory-size wasm-execute-bulk-memory
                                       wasm-execute-data-drop wasm-validation-call
                                       wasm-validation-branch wasm-validation-branch-table
                                       wasm-validation-bulk-memory wasm-validation-local-type
                                       wasm-instruction-progress-p wasm-value-has-type-p
                                       wasm-continue-with-stack wasm-replace-frame
                                       wasm-frame-stack wasm-value-type
                                       wasm-state-global wasm-global-mutable-p wasm-global-value
                                       wasm-local-read wasm-local-write wasm-state-stop
                                       wasm-state-with-store-value)))))

; Memory size and growth preserve the declared i32 stack effects.
(local
 (defthm wasm-memory-size-instruction-progress
   (let ((next-types (wasm-validation-instruction instruction types labels context locals results)))
     (implies (and (member-eq (car instruction) '(:memory.size :memory.grow))
                   (wasm-straight-context-agrees-p instruction context locals frame machine)
                   (true-listp types)
                   (wasm-values-have-types-p types (wasm-frame-stack frame))
                   (not (eq next-types :invalid))
                   (not (wasm-state-stop machine)))
              (wasm-instruction-progress-p next-types
                                           (wasm-execute-instruction instruction frame machine))))
   :hints (("Goal" :in-theory (disable wasm-find-integer-signature wasm-find-memory-mnemonic
                                       wasm-execute-number-or-access wasm-execute-control
                                       wasm-execute-local wasm-execute-global
                                       wasm-execute-bulk-memory wasm-execute-data-drop
                                       wasm-validation-call wasm-validation-branch
                                       wasm-validation-branch-table wasm-validation-bulk-memory
                                       wasm-validation-local-type
                                       wasm-instruction-progress-p wasm-value-has-type-p
                                       wasm-continue-with-stack wasm-replace-frame
                                       wasm-make-value wasm-value-type wasm-frame-stack
                                       wasm-state-memory wasm-memory-pages
                                       wasm-memory-may-grow-p wasm-memory-grow
                                       wasm-state-stop wasm-state-with-growth
                                       wasm-state-with-store-value)))))

; A memory opcode row gives an integer type and either load or store.
(local
 (defthm wasm-memory-opcode-has-valid-row
   (let ((row (wasm-find-memory-mnemonic op *wasm-memory-opcodes*)))
     (implies row
              (and (wasm-integer-valtype-p (caddr row))
                   (or (eq (nth 4 row) :load) (eq (nth 4 row) :store)))))
   :rule-classes nil))

; Integer loads and stores preserve their types or take a bounds trap.
(local
 (defthm wasm-memory-access-instruction-progress
   (let* ((row (wasm-find-memory-mnemonic (car instruction) *wasm-memory-opcodes*))
          (next-types (wasm-validation-access instruction row memory-count types)))
     (implies (and row (true-listp types)
                   (wasm-values-have-types-p types (wasm-frame-stack frame))
                   (natp (caddr instruction))
                   (wasm-state-memory (cadddr instruction) machine)
                   (not (eq next-types :invalid))
                   (not (wasm-state-stop machine)))
              (wasm-instruction-progress-p next-types
                                           (wasm-execute-memory-access
                                            instruction row frame machine))))
   :hints (("Goal"
            :use ((:instance wasm-memory-opcode-has-valid-row (op (car instruction))))
            :in-theory (disable wasm-find-memory-mnemonic
                                       wasm-instruction-progress-p
                                       wasm-value-has-type-p wasm-value-type
                                       wasm-continue-with-stack wasm-replace-frame
                                       wasm-make-value wasm-frame-stack
                                       wasm-memory-read wasm-memory-write
                                       wasm-memory-in-bounds-p wasm-signed-load-p
                                       wasm-state-memory wasm-state-stop
                                       wasm-state-with-store-value wasm-trap wasm-state-with-stop
                                       bits-s ash acl2::ash-to-floor)))))

; With valid immediate indices, a rejected bulk write is a bounds trap.
(local
 (defthm wasm-bulk-write-stop-is-trap
   (let ((result (wasm-bulk-write op first second destination source count memory machine)))
     (implies (and (or (not (eq op :memory.copy)) (wasm-state-memory second machine))
                   (or (not (eq op :memory.init)) (wasm-state-data-index-p first machine))
                   (mv-nth 0 result))
              (eq (car (mv-nth 0 result)) :trap)))
   :hints (("Goal" :in-theory (disable wasm-memory-in-bounds-p wasm-state-memory
                                       wasm-state-data-index-p wasm-state-data
                                       wasm-memory-copy wasm-memory-fill
                                       wasm-initialize-memory length)))))

; Three typed operands suffice for the pop used by bulk memory.
(local
 (defthm wasm-pop-three-i32-values
   (implies (and (wasm-value-has-type-p :i32 (car stack))
                 (wasm-value-has-type-p :i32 (cadr stack))
                 (wasm-value-has-type-p :i32 (caddr stack)))
            (and (mv-nth 0 (wasm-pop-values '(:i32 :i32 :i32) stack))
                 (equal (mv-nth 2 (wasm-pop-values '(:i32 :i32 :i32) stack))
                        (cdddr stack))))
   :hints (("Goal" :in-theory (disable wasm-value-has-type-p)))))

; Bulk memory and data drop preserve their decoded stack effects.
(local
 (defthm wasm-bulk-memory-instruction-progress
   (let ((next-types (wasm-validation-instruction instruction types labels context locals results)))
     (implies (and (member-eq (car instruction)
                              '(:memory.copy :memory.fill :memory.init :data.drop))
                   (wasm-straight-context-agrees-p instruction context locals frame machine)
                   (true-listp types)
                   (wasm-values-have-types-p types (wasm-frame-stack frame))
                   (not (eq next-types :invalid))
                   (not (wasm-state-stop machine)))
              (wasm-instruction-progress-p next-types
                                           (wasm-execute-instruction instruction frame machine))))
   :hints (("Goal"
            :in-theory (disable wasm-find-integer-signature wasm-find-memory-mnemonic
                                wasm-execute-number-or-access wasm-execute-control
                                wasm-execute-local wasm-execute-global
                                wasm-execute-memory-size
                                wasm-validation-call wasm-validation-branch
                                wasm-validation-branch-table wasm-validation-local-type
                                wasm-instruction-progress-p wasm-value-has-type-p
                                wasm-continue-with-stack wasm-replace-frame
                                wasm-make-value wasm-value-type wasm-value-bits
                                wasm-frame-stack wasm-pop-values wasm-state-memory
                                wasm-state-data-index-p wasm-bulk-write
                                wasm-state-stop wasm-state-with-stop
                                wasm-state-with-store-value)))))

; This recognizes the instruction cases that leave existing control labels
; in place. Validation still checks the opcode and the operands.
(defun wasm-straight-line-instruction-p (instruction)
  (not (member-eq (car instruction) '(:unreachable :block :loop :if :br :br_if :br_table
                                       :return :call :call_indirect))))

; An admitted straight-line instruction progresses and preserves the
; expected operand types. The frame already holds its continuation.
(defthm wasm-execute-checked-straight-line-instruction
  (let ((next-types (wasm-validation-instruction instruction types labels context locals results)))
    (implies (and (wasm-straight-line-instruction-p instruction)
                  (wasm-straight-context-agrees-p instruction context locals frame machine)
                  (true-listp types)
                  (wasm-values-have-types-p types (wasm-frame-stack frame))
                  (not (eq next-types :invalid))
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p next-types
                                          (wasm-execute-instruction instruction frame machine))))
  :hints (("Goal"
           :use ((:instance wasm-primitive-instruction-progress)
                 (:instance wasm-variable-instruction-progress)
                 (:instance wasm-memory-size-instruction-progress)
                 (:instance wasm-bulk-memory-instruction-progress)
                 (:instance wasm-numeric-instruction-progress (op (car instruction)))
                 (:instance wasm-memory-access-instruction-progress (memory-count (cadddr context))))
           :do-not-induct t
           :in-theory (disable wasm-find-integer-signature wasm-find-memory-mnemonic
                               wasm-execute-control wasm-execute-parametric
                               wasm-execute-local wasm-execute-global
                               wasm-execute-memory-size wasm-execute-bulk-memory
                               wasm-execute-data-drop wasm-execute-integer
                               wasm-execute-memory-access wasm-validation-effect
                               wasm-validation-select wasm-validation-typed-select
                               wasm-validation-call wasm-validation-branch
                               wasm-validation-branch-table wasm-validation-local-type
                               wasm-validation-access wasm-validation-bulk-memory
                               wasm-instruction-progress-p wasm-value-has-type-p
                               wasm-continue-with-stack wasm-replace-frame
                               wasm-make-value wasm-value-type wasm-value-bits
                               wasm-frame-stack wasm-state-stop wasm-state-memory
                               wasm-state-global wasm-state-data-index-p
                               wasm-local-read wasm-state-with-store-value))))

; This reads the type tags of an operand stack in top-first order.
(defun wasm-stack-value-types (stack)
  (if (consp stack)
      (cons (wasm-value-type (car stack)) (wasm-stack-value-types (cdr stack)))
    nil))

; A concrete typed stack projects to its assigned type sequence.
(defthm wasm-stack-value-types-of-typed-values
  (implies (and (true-listp types) (wasm-values-have-types-p types stack))
           (equal (wasm-stack-value-types stack) types))
  :hints (("Goal" :induct (wasm-values-have-types-p types stack)
           :in-theory (disable wasm-value-type wasm-value-has-type-p))))

; A proper sequence of runtime operand types is in the integer subset.
(defthm wasm-typed-values-have-integer-types
  (implies (and (true-listp types) (wasm-values-have-types-p types stack))
           (wasm-integer-types-p types))
  :hints (("Goal" :induct (wasm-values-have-types-p types stack)
           :in-theory (disable wasm-value-has-type-p wasm-integer-valtype-p))))

; A successful concrete pop identifies both the type prefix and its tail.
(defthm wasm-validation-pop-decomposes-concrete-types
  (let ((tail-types (wasm-validation-pop-types needed types)))
    (implies (and (wasm-integer-types-p needed)
                  (wasm-integer-types-p types) (not (eq tail-types :invalid)))
             (equal (append needed tail-types) types)))
  :hints (("Goal" :induct (wasm-validation-pop-types needed types)))
  :rule-classes nil)

; A successful pop from a proper type stack leaves a proper type stack.
(defthm wasm-validation-pop-types-returns-proper-list
  (implies (and (true-listp types) (not (eq (wasm-validation-pop-types needed types) :invalid)))
           (true-listp (wasm-validation-pop-types needed types)))
  :hints (("Goal" :induct (wasm-validation-pop-types needed types))))

; The control update installs exactly the supplied operand stack.
(local
 (defthm wasm-frame-stack-of-with-control-for-typing
   (equal (wasm-frame-stack (wasm-frame-with-control code stack labels frame)) stack)))

; This gives the validator label entries of the active runtime labels.
(defun wasm-static-label-types (labels)
  (if (consp labels)
      (cons (list (wasm-label-branch-types (car labels)))
            (wasm-static-label-types (cdr labels)))
    nil))

; The selected abstract label exists exactly when the runtime target exists.
(defthm wasm-static-label-type-at-depth
  (equal (nth depth (wasm-static-label-types labels))
         (let ((target (wasm-indexed-tail depth labels)))
           (and (consp target) (list (wasm-label-branch-types (car target))))))
  :hints (("Goal" :induct (wasm-indexed-tail depth labels)
           :in-theory (disable wasm-label-branch-types))))

; A branch to a loop stacks its arguments alone. Other targets put
; their results onto their saved outer operands.
(defun wasm-branch-target-stack-types (label)
  (revappend (wasm-label-branch-types label)
             (if (eq (wasm-label-kind label) :loop)
                 nil
               (wasm-stack-value-types (wasm-label-outer-stack label)))))

; This recognizes a well-typed saved operand stack whenever a branch
; can restore that stack.
(defun wasm-label-outer-stack-typed-p (label)
  (or (eq (wasm-label-kind label) :loop)
      (let ((outer-stack (wasm-label-outer-stack label)))
        (wasm-values-have-types-p (wasm-stack-value-types outer-stack) outer-stack))))

; A successful check of an existing branch target gives its typed
; replacement stack without a runtime invalid-state stop.
(defthm wasm-branch-to-checked-stack-progress
  (let* ((label (car targets))
         (parameters (wasm-label-branch-types label)))
    (implies (and (consp targets)
                  (wasm-integer-types-p parameters)
                  (wasm-label-outer-stack-typed-p label)
                  (true-listp types)
                  (wasm-values-have-types-p types (wasm-frame-stack frame))
                  (not (eq (wasm-validation-branch (list parameters) nil types) :invalid))
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p (wasm-branch-target-stack-types label)
                                          (wasm-branch-to targets frame machine))))
  :hints (("Goal"
           :use ((:instance wasm-validation-pop-values
                            (parameters (wasm-label-branch-types (car targets)))
                            (stack (wasm-frame-stack frame))))
           :in-theory (disable wasm-pop-values wasm-validation-pop-types
                               wasm-validation-pop-values wasm-values-have-types-p
                               acl2::revappend-removal
                               wasm-instruction-progress-p
                               wasm-frame-with-control wasm-frame-stack
                               wasm-state-stop wasm-replace-frame
                               wasm-label-kind wasm-label-branch-types wasm-label-body
                               wasm-label-after wasm-label-outer-stack
                               wasm-stack-value-types)))
  :rule-classes nil)

; A checked set of block arguments supplies the typed stack of the
; newly entered label.
(defthm wasm-enter-label-with-typed-arguments
  (let* ((signature (wasm-runtime-block-signature block-type machine))
         (parameters (car signature)))
    (implies (and signature (wasm-integer-types-p parameters)
                  (true-listp types)
                  (wasm-values-have-types-p types (wasm-frame-stack frame))
                  (not (eq (wasm-validation-effect parameters nil types) :invalid))
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p (revappend parameters nil)
               (wasm-enter-label kind block-type body frame machine))))
  :hints (("Goal"
           :use ((:instance wasm-validation-pop-values
                            (parameters (car (wasm-runtime-block-signature block-type machine)))
                            (stack (wasm-frame-stack frame))))
           :in-theory (disable wasm-validation-pop-values wasm-pop-values
                               wasm-validation-pop-types
                               wasm-runtime-block-signature wasm-frame-stack
                               wasm-instruction-progress-p wasm-state-stop
                               wasm-frame-with-control wasm-replace-frame
                               wasm-values-have-types-p acl2::revappend-removal)))
  :rule-classes nil)

; This recognizes a runtime label stack ready for typed branch transfers.
(defun wasm-typed-labels-p (labels)
  (if (consp labels)
      (and (wasm-integer-types-p (wasm-label-branch-types (car labels)))
           (wasm-label-outer-stack-typed-p (car labels))
           (wasm-typed-labels-p (cdr labels)))
    (null labels)))

; Each existing target in a typed label stack has typed branch operands.
(local
 (defthm wasm-typed-label-at-depth
   (let ((targets (wasm-indexed-tail depth labels)))
     (implies (and (wasm-typed-labels-p labels) (consp targets))
              (and (wasm-integer-types-p (wasm-label-branch-types (car targets)))
                   (wasm-label-outer-stack-typed-p (car targets)))))
   :hints (("Goal" :induct (wasm-indexed-tail depth labels)
            :in-theory (disable wasm-integer-types-p wasm-label-branch-types
                                wasm-label-outer-stack-typed-p)))
   :rule-classes nil))

; A validated direct branch has a present target with a typed landing stack.
(defthm wasm-checked-branch-progress
  (let* ((labels (wasm-frame-labels frame))
         (targets (wasm-indexed-tail depth labels))
         (abstract (nth depth (wasm-static-label-types labels))))
    (implies (and (wasm-typed-labels-p labels)
                  (true-listp types)
                  (wasm-values-have-types-p types (wasm-frame-stack frame))
                  (not (eq (wasm-validation-branch abstract nil types) :invalid))
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p (wasm-branch-target-stack-types (car targets))
                                          (wasm-branch depth frame machine))))
  :hints (("Goal"
           :use ((:instance wasm-typed-label-at-depth (labels (wasm-frame-labels frame)))
                 (:instance wasm-branch-to-checked-stack-progress
                            (targets (wasm-indexed-tail depth (wasm-frame-labels frame)))))
           :in-theory (disable wasm-typed-labels-p wasm-static-label-types wasm-indexed-tail
                               wasm-label-branch-types wasm-label-outer-stack-typed-p
                               wasm-branch-target-stack-types wasm-branch-to
                               wasm-frame-labels wasm-frame-stack
                               wasm-instruction-progress-p wasm-state-stop
                               wasm-values-have-types-p wasm-validation-pop-types)))
  :rule-classes nil)

; Appending a reversed list preserves the suffix of its reverse append.
(local
 (defthm wasm-append-reverse-onto
   (equal (append (revappend reversed nil) suffix) (revappend reversed suffix))))

; A checked conditional branch has an i32 condition and permits the
; corresponding unconditional branch after consuming that condition.
(defthm wasm-checked-conditional-label-use
  (let ((next (wasm-validation-branch label t types)))
    (implies (and (wasm-integer-types-p types)
                  (wasm-integer-types-p (car label))
                  (not (eq next :invalid)))
             (and (consp types)
                  (eq (car types) :i32)
                  (not (eq (wasm-validation-branch label nil (cdr types)) :invalid))
                  (equal next (cdr types)))))
  :hints (("Goal" :use ((:instance wasm-validation-pop-decomposes-concrete-types
                                   (needed (revappend (car label) nil)) (types (cdr types))))
           :in-theory (disable acl2::revappend-removal)))
  :rule-classes nil)

; Replacing a frame stack leaves its active label stack in place.
(local
 (defthm wasm-frame-labels-after-stack-change-for-typing
   (equal (wasm-frame-labels (wasm-frame-with-stack stack frame))
          (wasm-frame-labels frame))))

; A validated br reaches the typed operands of its runtime target.
(defthm wasm-execute-checked-br
  (let* ((labels (wasm-frame-labels frame))
         (instruction (list :br depth))
         (target (car (wasm-indexed-tail depth labels))))
    (implies (and (true-listp types)
                  (wasm-typed-labels-p labels)
                  (wasm-values-have-types-p types (wasm-frame-stack frame))
                  (not (eq (wasm-validation-instruction
                            instruction types (wasm-static-label-types labels)
                            context locals results)
                           :invalid))
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p (wasm-branch-target-stack-types target)
                                          (wasm-execute-instruction instruction frame machine))))
  :hints (("Goal" :use ((:instance wasm-checked-branch-progress))
           :in-theory (disable wasm-validation-branch wasm-static-label-types
                               wasm-execute-number-or-access wasm-branch wasm-indexed-tail
                               wasm-frame-labels wasm-frame-stack wasm-state-stop
                               wasm-branch-target-stack-types wasm-instruction-progress-p
                               wasm-typed-labels-p wasm-values-have-types-p)))
  :rule-classes nil)

; A validated br_if preserves the fall-through types or reaches the
; typed operands of its target.
(defthm wasm-execute-checked-br-if
  (let* ((labels (wasm-frame-labels frame))
         (stack (wasm-frame-stack frame))
         (instruction (list :br_if depth))
         (target (car (wasm-indexed-tail depth labels)))
         (next (wasm-validation-instruction instruction types (wasm-static-label-types labels)
                                           context locals results)))
    (implies (and (true-listp types)
                  (wasm-typed-labels-p labels)
                  (wasm-values-have-types-p types stack)
                  (not (eq next :invalid))
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p
              (if (equal (wasm-value-bits (car stack)) 0)
                  next
                (wasm-branch-target-stack-types target))
              (wasm-execute-instruction instruction frame machine))))
  :hints (("Goal"
           :use ((:instance wasm-typed-label-at-depth (labels (wasm-frame-labels frame)))
                 (:instance wasm-typed-values-have-integer-types (stack (wasm-frame-stack frame)))
                 (:instance wasm-checked-conditional-label-use
                            (label (nth depth (wasm-static-label-types (wasm-frame-labels frame)))))
                 (:instance wasm-checked-branch-progress
                            (types (cdr types))
                            (frame (wasm-frame-with-stack (cdr (wasm-frame-stack frame)) frame))))
           :in-theory (disable wasm-validation-branch wasm-static-label-types
                               wasm-indexed-tail wasm-label-branch-types
                               wasm-frame-labels wasm-frame-stack wasm-state-stop
                               wasm-execute-number-or-access wasm-branch
                               wasm-typed-labels-p wasm-label-outer-stack-typed-p
                               wasm-branch-target-stack-types wasm-instruction-progress-p
                               wasm-value-bits wasm-value-has-type-p
                               wasm-frame-with-stack wasm-continue-with-stack)))
  :rule-classes nil)

; Selecting from a checked branch table gives the required label type.
(defthm wasm-branch-table-selected-label-type
  (let ((entry (wasm-indexed-tail selector depths)))
    (implies (wasm-branch-label-types-agree-p depths default-label labels)
             (equal (nth (if (consp entry) (car entry) default) labels)
                    (if (consp entry) default-label (nth default labels)))))
  :hints (("Goal" :induct (wasm-indexed-tail selector depths)
           :in-theory (disable nth)))
  :rule-classes nil)

; Popping a condition or selector from a concrete stack requires i32.
(defthm wasm-pop-i32-from-concrete-types
  (implies (and (wasm-integer-types-p types)
                (not (eq (wasm-validation-pop :i32 types) :invalid)))
           (and (consp types) (eq (car types) :i32)
                (equal (wasm-validation-pop :i32 types) (cdr types))))
  :rule-classes nil)

; A branch cannot type-check after an invalid operand operation.
(local
 (defthm wasm-branch-validation-on-invalid
   (equal (wasm-validation-branch label conditionalp :invalid) :invalid)))

; A validated br_table takes a present label and supplies its types.
(defthm wasm-execute-checked-br-table
  (let* ((labels (wasm-frame-labels frame))
         (stack (wasm-frame-stack frame))
         (instruction (list :br_table depths default))
         (entry (wasm-indexed-tail (wasm-value-bits (car stack)) depths))
         (depth (if (consp entry) (car entry) default))
         (target (car (wasm-indexed-tail depth labels))))
    (implies (and (true-listp types)
                  (wasm-typed-labels-p labels)
                  (wasm-values-have-types-p types stack)
                  (not (eq (wasm-validation-instruction
                            instruction types (wasm-static-label-types labels)
                            context locals results)
                           :invalid))
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p
              (wasm-branch-target-stack-types target)
              (wasm-execute-instruction instruction frame machine))))
  :hints (("Goal"
           :use ((:instance wasm-typed-values-have-integer-types (stack (wasm-frame-stack frame)))
                 (:instance wasm-pop-i32-from-concrete-types)
                 (:instance wasm-branch-table-selected-label-type
                            (labels (wasm-static-label-types (wasm-frame-labels frame)))
                            (default-label (nth default (wasm-static-label-types
                                                        (wasm-frame-labels frame))))
                            (selector (wasm-value-bits (car (wasm-frame-stack frame)))))
                 (:instance wasm-checked-branch-progress
                            (depth (let ((entry (wasm-indexed-tail
                                                 (wasm-value-bits (car (wasm-frame-stack frame)))
                                                 depths)))
                                     (if (consp entry) (car entry) default)))
                            (types (cdr types))
                            (frame (wasm-frame-with-stack (cdr (wasm-frame-stack frame)) frame))))
           :in-theory (disable wasm-validation-branch wasm-static-label-types
                               wasm-indexed-tail wasm-label-branch-types
                               wasm-frame-labels wasm-frame-stack wasm-state-stop
                               wasm-execute-number-or-access wasm-branch
                               wasm-typed-labels-p wasm-label-outer-stack-typed-p
                               wasm-branch-target-stack-types wasm-instruction-progress-p
                               wasm-value-bits wasm-value-has-type-p wasm-validation-pop
                               wasm-branch-label-types-agree-p wasm-frame-with-stack)))
  :rule-classes nil)

; A validated return supplies the result types of the function label.
(defthm wasm-execute-checked-return
  (let* ((targets (wasm-function-label-suffix (wasm-frame-labels frame)))
         (label (car targets)))
    (implies (and (consp targets) (wasm-integer-types-p results)
                  (equal (wasm-label-branch-types label) results)
                  (wasm-label-outer-stack-typed-p label)
                  (true-listp types)
                  (wasm-values-have-types-p types (wasm-frame-stack frame))
                  (not (eq (wasm-validation-instruction
                            '(:return) types labels context locals results)
                           :invalid))
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p (wasm-branch-target-stack-types label)
                                          (wasm-execute-instruction '(:return) frame machine))))
  :hints (("Goal"
           :use ((:instance wasm-branch-to-checked-stack-progress
                            (targets (wasm-function-label-suffix (wasm-frame-labels frame)))))
           :in-theory (disable wasm-validation-branch
                               wasm-function-label-suffix wasm-branch-to
                               wasm-label-outer-stack-typed-p wasm-label-branch-types
                               wasm-branch-target-stack-types wasm-frame-stack
                               wasm-frame-labels wasm-state-stop
                               wasm-instruction-progress-p wasm-values-have-types-p)))
  :rule-classes nil)

; A stack effect preserves a previous validation failure.
(defthm wasm-validation-effect-on-invalid
  (equal (wasm-validation-effect operands results :invalid) :invalid))

; A validated structured instruction resolves a type and checks its
; initial parameters after any condition has been consumed.
(defthm wasm-structured-head-validation-uses-parameters
  (let* ((kind (caar instructions))
         (signature (wasm-block-signature (cadar instructions) (car context)))
         (after-condition (if (eq kind :if) (wasm-validation-pop :i32 types) types)))
    (implies (and (consp instructions) (member-eq kind '(:block :loop :if))
                  (wasm-validation-body-p instructions types labels frames context locals results))
             (and signature
                  (not (eq (wasm-validation-effect (car signature) nil after-condition)
                           :invalid)))))
  :hints (("Goal" :expand ((wasm-validation-body-p instructions types labels frames
                                                  context locals results))
           :in-theory (disable wasm-validation-body-p wasm-block-signature
                               wasm-validation-pop wasm-validation-effect
                               wasm-validation-instruction)))
  :rule-classes nil)

; A checked block, loop or if starts with its declared parameter types.
(defthm wasm-execute-checked-structured-head
  (let* ((instruction (car instructions))
         (kind (car instruction))
         (block-type (cadr instruction))
         (signature (wasm-block-signature block-type (car context))))
    (implies (and (consp instructions) (member-eq kind '(:block :loop :if))
                  (equal (wasm-runtime-block-signature block-type machine) signature)
                  (wasm-integer-types-p (car signature))
                  (true-listp types)
                  (wasm-values-have-types-p types (wasm-frame-stack frame))
                  (wasm-validation-body-p instructions types labels frames context locals results)
                  (not (wasm-state-stop machine)))
             (wasm-instruction-progress-p (revappend (car signature) nil)
                                          (wasm-execute-instruction instruction frame machine))))
  :hints (("Goal"
           :use ((:instance wasm-structured-head-validation-uses-parameters)
                 (:instance wasm-typed-values-have-integer-types (stack (wasm-frame-stack frame)))
                 (:instance wasm-pop-i32-from-concrete-types)
                 (:instance wasm-enter-label-with-typed-arguments
                            (kind (caar instructions)) (block-type (cadar instructions))
                            (body (caddar instructions)))
                 (:instance wasm-enter-label-with-typed-arguments
                            (kind :if) (block-type (cadar instructions))
                            (body (if (equal (wasm-value-bits (car (wasm-frame-stack frame))) 0)
                                      (cadddr (car instructions))
                                    (caddar instructions)))
                            (types (cdr types))
                            (frame (wasm-frame-with-stack (cdr (wasm-frame-stack frame)) frame))))
           :in-theory (disable wasm-block-signature wasm-runtime-block-signature
                               wasm-validation-body-p wasm-validation-pop wasm-validation-effect
                               wasm-enter-label wasm-execute-number-or-access
                               wasm-instruction-progress-p wasm-state-stop
                               wasm-value-has-type-p wasm-frame-stack wasm-frame-with-stack)))
  :rule-classes nil)

; These instructions use only their current operand stack and continuation.
(defun wasm-stack-only-instruction-p (instruction)
  (let ((op (car instruction)))
    (or (member-eq op '(:nop :drop :select :select_t :i32.const :i64.const))
        (wasm-find-integer-signature op *wasm-integer-opcode-groups*))))

; This recognizes a function with only stack-local instructions.
(defun wasm-stack-only-code-p (code)
  (if (consp code)
      (and (wasm-stack-only-instruction-p (car code))
           (wasm-stack-only-code-p (cdr code)))
    (null code)))

; A stack-local instruction requires no agreement about store or local indices.
(defthm wasm-stack-only-instruction-is-straight
  (implies (wasm-stack-only-instruction-p instruction)
           (and (wasm-straight-line-instruction-p instruction)
                (wasm-straight-context-agrees-p instruction context locals frame machine)))
  :hints (("Goal" :in-theory (disable wasm-value-has-type-p wasm-state-memory
                                      wasm-state-data-index-p wasm-state-global
                                      wasm-local-read wasm-validation-local-type
                                      wasm-frame-locals))))

; Validation of a stack-local instruction leaves a proper type list.
(defthm wasm-stack-only-types-remain-proper
  (let ((next (wasm-validation-instruction instruction types labels context locals results)))
    (implies (and (wasm-stack-only-instruction-p instruction)
                  (true-listp types)
                  (not (eq next :invalid)))
             (true-listp next)))
  :hints (("Goal" :in-theory (disable wasm-validation-call wasm-validation-branch
                                      wasm-validation-branch-table wasm-validation-local-type
                                      wasm-validation-bulk-memory wasm-find-memory-mnemonic))))

; A checked unstructured head admits its continuation at its output types.
(defthm wasm-validation-unstructured-head
  (let ((next-types
         (wasm-validation-instruction (car code) types labels context locals results)))
    (implies (and (consp code) (not (member-eq (caar code) '(:block :loop :if))))
             (equal (wasm-validation-body-p code types labels frames context locals results)
                    (and (not (eq next-types :invalid))
                         (wasm-validation-body-p (cdr code) next-types labels frames
                                                 context locals results)))))
  :hints (("Goal" :expand ((wasm-validation-body-p code types labels frames
                                                  context locals results))
           :in-theory (disable wasm-validation-body-p wasm-validation-instruction
                               wasm-validation-effect wasm-block-signature
                               wasm-validation-pop)))
  :rule-classes nil)

; A continuing stack-local instruction installs the supplied continuation
; and labels and preserves the store and the rest of the activation stack.
(defthm wasm-stack-only-raw-preserves-control
  (let ((next (wasm-execute-instruction instruction frame machine)))
    (implies (and (wasm-stack-only-instruction-p instruction) (not (wasm-state-stop next)))
             (let ((new-frames (wasm-state-frames next)))
               (and (consp new-frames)
                    (equal (cdr new-frames) (cdr (wasm-state-frames machine)))
                    (equal (wasm-frame-code (car new-frames)) (wasm-frame-code frame))
                    (equal (wasm-frame-labels (car new-frames)) (wasm-frame-labels frame))
                    (equal (wasm-state-store next) (wasm-state-store machine))))))
  :hints (("Goal" :in-theory (disable wasm-execute-call wasm-execute-call-indirect
                                      wasm-execute-local wasm-execute-global
                                      wasm-execute-memory-access wasm-execute-memory-size
                                      wasm-execute-bulk-memory wasm-execute-data-drop
                                      wasm-enter-label wasm-branch wasm-branch-to
                                      wasm-integer-binary wasm-integer-unary
                                      wasm-make-value wasm-value-has-type-p
                                      wasm-find-memory-mnemonic)))
  :rule-classes nil)

; A validated concrete result stack has exactly its declared result types.
(defthm wasm-concrete-validation-results-p
  (implies (and (wasm-integer-types-p results) (wasm-integer-types-p types)
                (wasm-validation-results-p results types))
           (equal types (revappend results nil)))
  :hints (("Goal"
           :use ((:instance wasm-validation-pop-decomposes-concrete-types
                            (needed (revappend results nil)))
                 (:instance wasm-validation-pop-types-returns-proper-list
                            (needed (revappend results nil))))
           :in-theory (disable wasm-validation-pop-types wasm-integer-types-p
                               acl2::revappend-removal
                               wasm-validation-pop-types-returns-proper-list)))
  :rule-classes nil)

; A stack of runtime operands with the declared types is a proper list.
(local
 (defthm wasm-typed-values-list-is-proper
   (implies (wasm-values-have-types-p types stack) (true-listp stack))
   :hints (("Goal" :induct (wasm-values-have-types-p types stack)
            :in-theory (disable wasm-value-has-type-p)))))

; This induction consumes the entire typed stack one value at a time.
(local
 (defun wasm-pop-result-induction (types stack prefix)
   (if (endp types)
       (list stack prefix)
     (wasm-pop-result-induction (cdr types) (cdr stack) (cons (car stack) prefix)))))

; An exact pop consumes the whole stack and collects its values in reverse.
(local
 (defthm wasm-pop-loop-of-exact-result-stack
   (implies (wasm-values-have-types-p types stack)
            (equal (wasm-pop-values-loop types stack prefix)
                   (mv t (revappend stack prefix) nil)))
   :hints (("Goal" :induct (wasm-pop-result-induction types stack prefix)
            :in-theory (disable wasm-value-has-type-p acl2::revappend-removal)))))

; Popping a completed function stack gives its values in signature order.
(local
 (defthm wasm-pop-values-of-exact-result-stack
   (implies (wasm-values-have-types-p (revappend results nil) stack)
            (equal (wasm-pop-values results stack)
                   (mv t (revappend stack nil) nil)))
   :hints (("Goal" :in-theory (disable wasm-pop-values-loop wasm-values-have-types-p
                                      acl2::revappend-removal)))))

; Closing an exhausted function label returns all its typed results.
(local
 (defthm wasm-ready-closes-single-function-label
   (let* ((frames (wasm-state-frames machine))
          (frame (car frames))
          (stack (wasm-frame-stack frame)))
     (implies (and (consp frames) (null (cdr frames))
                   (not (wasm-state-stop machine)) (endp (wasm-frame-code frame))
                   (equal (wasm-frame-labels frame)
                          (list (wasm-make-label :function nil results nil nil nil)))
                   (wasm-values-have-types-p (revappend results nil) stack))
              (and (equal (wasm-state-stop (wasm-ready machine)) '(:returned))
                   (equal (wasm-state-results (wasm-ready machine)) (revappend stack nil)))))
   :hints (("Goal" :in-theory (disable wasm-pop-values wasm-values-have-types-p)))
   :rule-classes nil))

; This checks the reachable continuation of a single stack-local activation.
(defun wasm-stack-only-invocation-typed-p (machine context locals results)
  (let* ((frames (wasm-state-frames machine))
         (frame (car frames))
         (code (wasm-frame-code frame))
         (stack (wasm-frame-stack frame))
         (types (wasm-stack-value-types stack)))
    (and (null (wasm-state-stop machine))
         (consp frames) (null (cdr frames))
         (equal (wasm-frame-labels frame)
                (list (wasm-make-label :function nil results nil nil nil)))
         (wasm-integer-types-p results)
         (wasm-values-have-types-p types stack)
         (wasm-stack-only-code-p code)
         (wasm-validation-body-p code types (list (list results)) nil
                                 context locals results))))

; A stack-local invocation is typed and live, traps, exhausts the configured
; call stack, or returns with correctly typed results.
(defun wasm-stack-only-invocation-safe-p (machine context locals results)
  (let ((stop (wasm-state-stop machine)))
    (or (eq (car stop) :trap)
        (equal stop '(:exhaustion :call-stack))
        (if (equal stop '(:returned))
            (wasm-values-have-types-p results (wasm-state-results machine))
          (wasm-stack-only-invocation-typed-p machine context locals results)))))

; Reversing a completed result stack gives the function signature order.
(defthm wasm-reversed-results-have-signature
  (implies (and (true-listp results)
                (wasm-values-have-types-p (revappend results nil) stack))
           (wasm-values-have-types-p results (revappend stack nil)))
  :hints (("Goal"
           :use ((:instance wasm-values-have-types-p-of-revappend
                            (types (revappend results nil)) (values stack)
                            (suffix-types nil) (suffix nil)))
           :in-theory (disable wasm-values-have-types-p))))

; Administrative closure preserves the stack-local invocation invariant.
(local
 (defthm wasm-ready-preserves-stack-only-invocation
   (implies (wasm-stack-only-invocation-safe-p machine context locals results)
            (wasm-stack-only-invocation-safe-p (wasm-ready machine) context locals results))
   :hints (("Goal"
            :use ((:instance wasm-ready-closes-single-function-label)
                  (:instance wasm-reversed-results-have-signature
                             (stack (wasm-frame-stack (car (wasm-state-frames machine)))))
                  (:instance wasm-concrete-validation-results-p
                             (types (wasm-stack-value-types
                                     (wasm-frame-stack (car (wasm-state-frames machine))))))
                  (:instance wasm-typed-values-have-integer-types
                             (types (wasm-stack-value-types
                                     (wasm-frame-stack (car (wasm-state-frames machine)))))
                             (stack (wasm-frame-stack (car (wasm-state-frames machine))))))
            :expand ((wasm-validation-body-p
                      (wasm-frame-code (car (wasm-state-frames machine)))
                      (wasm-stack-value-types (wasm-frame-stack (car (wasm-state-frames machine))))
                      (list (list results)) nil context locals results)
                     (wasm-ready machine))
            :in-theory (disable wasm-close-frames wasm-state-stop
                                wasm-state-frames wasm-state-results
                                wasm-state-with-control wasm-frame-code
                                wasm-frame-stack wasm-frame-labels wasm-make-label
                                wasm-validation-body-p wasm-validation-results-p
                                wasm-validation-effect wasm-validation-pop
                                wasm-validation-instruction wasm-block-signature
                                wasm-stack-value-types wasm-values-have-types-p)))))

; This supplies the continuation and operands at the instruction boundary.
(local
 (defun wasm-soundness-post-fetch-frame (frame)
   (wasm-frame-with-control (cdr (wasm-frame-code frame))
                            (wasm-frame-stack frame) (wasm-frame-labels frame) frame)))

; Running a checked stack-local instruction preserves a typed continuation.
(local
 (defthm wasm-typed-stack-only-continuation
   (let* ((stack-types (wasm-stack-value-types (wasm-frame-stack frame)))
          (next-types (wasm-validation-instruction instruction stack-types (list (list results))
                                                   context locals results))
          (next (wasm-execute-instruction instruction frame machine)))
     (implies (and (wasm-values-have-types-p stack-types (wasm-frame-stack frame))
                   (wasm-stack-only-instruction-p instruction)
                   (not (eq next-types :invalid))
                   (wasm-stack-only-code-p (wasm-frame-code frame))
                   (wasm-validation-body-p (wasm-frame-code frame) next-types (list (list results))
                                           nil context locals results)
                   (wasm-integer-types-p results)
                   (equal (wasm-frame-labels frame)
                          (list (wasm-make-label :function nil results nil nil nil)))
                   (null (cdr (wasm-state-frames machine)))
                   (not (wasm-state-stop machine)))
              (wasm-stack-only-invocation-safe-p next context locals results)))
   :hints (("Goal"
            :use ((:instance wasm-stack-only-instruction-is-straight)
                  (:instance wasm-execute-checked-straight-line-instruction
                             (types (wasm-stack-value-types (wasm-frame-stack frame)))
                             (labels (list (list results))))
                  (:instance wasm-stack-only-raw-preserves-control)
                  (:instance wasm-stack-only-types-remain-proper
                             (types (wasm-stack-value-types (wasm-frame-stack frame)))
                             (labels (list (list results))))
                  (:instance wasm-stack-value-types-of-typed-values
                             (types (wasm-validation-instruction
                                     instruction (wasm-stack-value-types (wasm-frame-stack frame))
                                     (list (list results)) context locals results))
                             (stack (wasm-frame-stack
                                     (car (wasm-state-frames
                                           (wasm-execute-instruction instruction frame machine)))))))
            :in-theory (disable wasm-stack-only-code-p wasm-stack-only-instruction-p
                                wasm-validation-instruction wasm-validation-body-p
                                wasm-state-frames wasm-state-stop wasm-state-results
                                wasm-frame-stack wasm-frame-code wasm-frame-labels
                                wasm-values-have-types-p wasm-stack-value-types
                                wasm-make-label wasm-execute-instruction wasm-straight-line-instruction-p
                                wasm-straight-context-agrees-p wasm-stack-only-instruction-is-straight
                                wasm-integer-types-p)))
   :rule-classes nil))

; Executing the fetched head of a typed activation retains its invariant.
(local
 (defthm wasm-stack-only-execute-head-safety
   (let* ((frame (car (wasm-state-frames machine)))
          (code (wasm-frame-code frame))
          (next (wasm-execute-instruction
                 (car code) (wasm-soundness-post-fetch-frame frame) machine)))
     (implies (and (wasm-stack-only-invocation-typed-p machine context locals results)
                   (consp code))
              (wasm-stack-only-invocation-safe-p next context locals results)))
   :hints (("Goal"
            :use ((:instance wasm-typed-stack-only-continuation
                             (instruction (car (wasm-frame-code (car (wasm-state-frames machine)))))
                             (frame (wasm-soundness-post-fetch-frame
                                     (car (wasm-state-frames machine)))))
                  (:instance wasm-stack-only-instruction-is-straight
                             (instruction (car (wasm-frame-code (car (wasm-state-frames machine))))))
                  (:instance wasm-validation-unstructured-head
                             (code (wasm-frame-code (car (wasm-state-frames machine))))
                             (types (wasm-stack-value-types
                                     (wasm-frame-stack (car (wasm-state-frames machine)))))
                             (labels (list (list results))) (frames nil)))
            :in-theory (disable wasm-stack-only-invocation-safe-p
                                wasm-validation-instruction wasm-validation-body-p
                                wasm-execute-instruction wasm-find-integer-signature
                                wasm-state-frames wasm-state-stop wasm-state-results
                                wasm-values-have-types-p wasm-stack-value-types
                                wasm-make-label wasm-integer-types-p)))
   :rule-classes nil))

; An empty function body checks its final result stack.
(local
 (defthm wasm-validation-of-an-empty-function-body
   (equal (wasm-validation-body-p nil types labels nil context locals results)
          (wasm-validation-results-p results types))))

; An exhausted, typed stack-local function returns normally.
(local
 (defthm wasm-ready-of-empty-typed-stack-only-frame
   (implies (and (wasm-stack-only-invocation-typed-p machine context locals results)
                 (endp (wasm-frame-code (car (wasm-state-frames machine)))))
            (equal (wasm-state-stop (wasm-ready machine)) '(:returned)))
   :hints (("Goal"
            :use ((:instance wasm-ready-closes-single-function-label)
                  (:instance wasm-concrete-validation-results-p
                             (types (wasm-stack-value-types
                                     (wasm-frame-stack (car (wasm-state-frames machine))))))
                  (:instance wasm-typed-values-have-integer-types
                             (types (wasm-stack-value-types
                                     (wasm-frame-stack (car (wasm-state-frames machine)))))
                             (stack (wasm-frame-stack (car (wasm-state-frames machine))))))
            :expand ((wasm-validation-body-p
                      (wasm-frame-code (car (wasm-state-frames machine)))
                      (wasm-stack-value-types (wasm-frame-stack (car (wasm-state-frames machine))))
                      (list (list results)) nil context locals results))
            :in-theory (disable wasm-ready wasm-state-stop wasm-state-frames wasm-frame-code
                                wasm-frame-stack wasm-frame-labels wasm-make-label
                                wasm-validation-body-p wasm-validation-results-p
                                wasm-validation-effect wasm-validation-pop
                                wasm-validation-instruction wasm-block-signature
                                wasm-stack-value-types wasm-values-have-types-p)))
   :rule-classes nil))

; The step observes an administrative return or trap before fetching.
(local
 (defthm wasm-step-when-ready-has-stopped
   (implies (wasm-state-stop (wasm-ready machine))
            (equal (wasm-step machine) (wasm-ready machine)))
   :hints (("Goal" :in-theory (disable wasm-ready wasm-state-stop
                                       wasm-execute-instruction)))))

; A bounded-run step preserves the stack-local invocation invariant.
(defthm wasm-step-preserves-stack-only-invocation-safety
  (implies (wasm-stack-only-invocation-safe-p machine context locals results)
           (wasm-stack-only-invocation-safe-p (wasm-step machine) context locals results))
  :hints (("Goal"
            :cases ((wasm-state-stop machine)
                   (consp (wasm-frame-code (car (wasm-state-frames machine)))))
           :use ((:instance wasm-step-when-stopped)
                 (:instance wasm-step-when-ready-has-stopped)
                 (:instance wasm-ready-preserves-stack-only-invocation)
                 (:instance wasm-step-with-code)
                 (:instance wasm-stack-only-execute-head-safety)
                 (:instance wasm-ready-of-empty-typed-stack-only-frame)
                 (:instance wasm-ready-preserves-stack-only-invocation
                            (machine (wasm-execute-instruction
                                      (car (wasm-frame-code (car (wasm-state-frames machine))))
                                      (wasm-soundness-post-fetch-frame
                                       (car (wasm-state-frames machine))) machine))))
           :in-theory (disable wasm-ready wasm-step wasm-execute-instruction
                               wasm-step-when-stopped wasm-step-when-ready-has-stopped
                               wasm-ready-preserves-stack-only-invocation
                               wasm-stack-only-invocation-typed-p
                               wasm-state-stop wasm-state-frames wasm-state-results
                               wasm-frame-code wasm-frame-stack wasm-frame-labels
                               wasm-frame-with-control wasm-values-have-types-p))))

; The stack-local invariant rules out failed runtime typing checks.
(local
 (defthm wasm-stack-only-invocation-safety-excludes-invalid-state
   (implies (wasm-stack-only-invocation-safe-p machine context locals results)
            (not (eq (car (wasm-state-stop machine)) :invalid-state)))
   :hints (("Goal" :in-theory (disable wasm-state-stop wasm-state-frames
                                       wasm-validation-body-p wasm-values-have-types-p)))))

; Any instruction budget preserves the invariant and rules out invalid state.
(defthm wasm-run-preserves-stack-only-invocation-safety
  (implies (wasm-stack-only-invocation-safe-p machine context locals results)
           (and (wasm-stack-only-invocation-safe-p (mv-nth 1 (wasm-run steps machine))
                                                   context locals results)
                (not (eq (car (mv-nth 0 (wasm-run steps machine))) :invalid-state))))
  :hints (("Goal" :induct (wasm-run steps machine)
           :in-theory (disable wasm-stack-only-invocation-safe-p
                               wasm-step wasm-state-stop wasm-state-frames))
          ("Subgoal *1/1" :use ((:instance wasm-stack-only-invocation-safety-excludes-invalid-state)))))

; A checked stack-local body with typed arguments starts a typed invocation.
(defthm wasm-start-checked-stack-only-function
  (let* ((function (wasm-state-function index machine))
         (signature (wasm-runtime-function-signature function))
         (results (cadr signature))
         (body (wasm-runtime-function-body function)))
    (implies (and (not (wasm-state-frames machine))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned)))
                  function (not (wasm-runtime-function-host-name function))
                  (wasm-values-have-types-p (car signature) arguments)
                  (wasm-integer-types-p results)
                  (wasm-stack-only-code-p body)
                  (wasm-validation-body-p body nil (list (list results)) nil
                                          context locals results))
             (wasm-stack-only-invocation-safe-p
              (wasm-start-invocation index arguments machine) context locals results)))
  :hints (("Goal"
           :in-theory (disable wasm-state-function wasm-ready wasm-make-locals
                               wasm-call-frame-available-p
                               wasm-runtime-function-signature wasm-runtime-function-host-name
                               wasm-runtime-function-body wasm-integer-types-p
                               wasm-stack-only-code-p wasm-validation-body-p
                               wasm-values-have-types-p))))

; Selecting a stack-local definition from a validated module and installing
; that definition as the invoked function ensures a safe bounded invocation.
(defthm wasm-invoke-validated-stack-only-function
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
                  (not (wasm-state-frames machine))
                  (or (null (wasm-state-stop machine))
                      (equal (wasm-state-stop machine) '(:returned)))
                  (wasm-values-have-types-p parameters arguments)
                  (wasm-integer-types-p results)
                  (wasm-stack-only-code-p body))
             (and (not (eq (car (mv-nth 0 (wasm-invoke index arguments steps machine)))
                           :invalid-state))
                  (wasm-stack-only-invocation-safe-p
                   (mv-nth 1 (wasm-invoke index arguments steps machine))
                   context locals results))))
  :hints (("Goal"
           :use ((:instance wasm-validated-module-function-at-index
                            (index definition-index))
                 (:instance wasm-start-checked-stack-only-function
                            (context (mv-nth 0 (wasm-validation-context-for-module module)))
                            (locals (wasm-validation-local-context
                                     (nth definition-index (wasm-module-functions module))
                                     (nth (wasm-function-type-index
                                           (nth definition-index (wasm-module-functions module)))
                                          (car (mv-nth 0 (wasm-validation-context-for-module module)))))))
                 (:instance wasm-run-preserves-stack-only-invocation-safety
                            (machine (wasm-start-invocation index arguments machine))
                            (context (mv-nth 0 (wasm-validation-context-for-module module)))
                            (locals (wasm-validation-local-context
                                     (nth definition-index (wasm-module-functions module))
                                     (nth (wasm-function-type-index
                                           (nth definition-index (wasm-module-functions module)))
                                          (car (mv-nth 0 (wasm-validation-context-for-module module))))))
                            (results (cadr (nth (wasm-function-type-index
                                                 (nth definition-index (wasm-module-functions module)))
                                                (car (mv-nth 0
                                                            (wasm-validation-context-for-module module))))))))
           :in-theory (disable wasm-validate-module wasm-validation-context-for-module
                               wasm-module-functions wasm-function-type-index
                               wasm-function-body wasm-function-locals
                               wasm-validation-local-context wasm-state-function
                               wasm-state-frames wasm-state-stop wasm-start-invocation
                               wasm-run wasm-stack-only-invocation-safe-p
                               wasm-stack-only-code-p wasm-validation-body-p
                               wasm-values-have-types-p wasm-integer-types-p)))
  :rule-classes nil)
