(in-package "BOYMOO-COMPILER")

(include-book "../rega")

(logic)
(set-verify-guards-eagerness 0)

(defun rega-home-p (home nspill)
  (and (consp home)
       (case (car home)
         (:x (and (member-equal (cdr home) *rega-registers*) t))
         (:m (and (natp (cdr home)) (< (cdr home) nspill)))
         (otherwise nil))))

(defun rega-surviving-home-p (kind home)
  (case kind
    (:call (eq (car home) :m))
    (:rt (or (eq (car home) :m)
             (and (eq (car home) :x) (member-equal (cdr home) *rega-kept-registers*) t)))
    (otherwise t)))

; A definition can overwrite its own home. The other live values must
; survive both that write and any clobber of the instruction.
(defun rega-live-safe-p (live dest home kind homes nspill)
  (if (endp live)
      t
    (let ((place (ntab-get (car live) homes)))
      (and (or (equal (car live) dest)
               (and (rega-home-p place nspill) (not (equal home place))
                    (rega-surviving-home-p kind place)))
           (rega-live-safe-p (cdr live) dest home kind homes nspill)))))

(defun rega-operands-have-homes-p (operands homes nspill)
  (if (endp operands)
      t
    (let ((operand (car operands)))
      (and (or (qir-const-p operand)
               (and (qir-temp-p operand) (rega-home-p (ntab-get (cdr operand) homes) nspill)))
           (rega-operands-have-homes-p (cdr operands) homes nspill)))))

(defun rega-parameters-have-distinct-homes-p (params homes nspill used)
  (if (endp params)
      t
    (let ((place (ntab-get (cdar params) homes)))
      (and (qir-dtemp-p (car params)) (rega-home-p place nspill) (not (member-equal place used))
           (rega-parameters-have-distinct-homes-p (cdr params) homes nspill (cons place used))))))

(defun rega-instruction-safe-p (inst after homes nspill)
  (let* ((dest (mir-dest inst))
         (number (and dest (cdr dest)))
         (home (and dest (ntab-get number homes))))
    (and (or (not dest) (and (qir-temp-p dest) (rega-home-p home nspill)))
         (rega-operands-have-homes-p (mir-sources inst) homes nspill)
         (rega-live-safe-p after number home (car inst) homes nspill))))

(defun rega-check-instructions (reversed live homes nspill)
  (if (endp reversed)
      (mv t live)
    (let ((inst (car reversed)))
      (if (rega-instruction-safe-p inst live homes nspill)
          (rega-check-instructions (cdr reversed) (mir-inst-live inst live) homes nspill)
        (mv nil live)))))

(defun rega-successors-known-p (labels blocks)
  (if (endp labels)
      t
    (and (qir-get (car labels) blocks)
         (rega-successors-known-p (cdr labels) blocks))))

(defun rega-blocks-safe-p (blocks block-map live homes nspill)
  (if (endp blocks)
      t
    (let* ((block (car blocks))
           (term (caddr block)))
      (mv-let (safe entry-live)
        (rega-check-instructions (reverse-onto (cadr block) nil)
                                    (mir-block-end-live block live) homes nspill)
        (and safe (equal (ntab-get (car block) live) entry-live)
             (rega-successors-known-p (mir-term-successors term) block-map)
             (rega-operands-have-homes-p (mir-term-sources term) homes nspill)
             (rega-blocks-safe-p (cdr blocks) block-map live homes nspill))))))

; The supplied live-in sets must be a fixed point of the MIR transfer
; functions. Each live-in parameter is initialized by the caller.
(defun rega-validate (function homes nspill live)
  (let ((params (caddr function))
        (blocks (car (cddddr function))))
    (and (consp blocks) (natp nspill)
         (qir-labels-distinct-p blocks nil)
         (subsetp-equal (ntab-get (caar blocks) live) (mir-numbers params nil))
         (rega-parameters-have-distinct-homes-p params homes nspill nil)
         (rega-blocks-safe-p blocks (qir-block-map blocks nil) live homes nspill))))

(defun rega-allocation-valid-p (function allocation)
  (rega-validate function (car allocation) (cadr allocation) (caddr allocation)))

(defun rega-validated-program (functions)
  (if (endp functions)
      nil
    (let* ((function (car functions))
           (allocation (rega-allocation function)))
      (if (rega-allocation-valid-p function allocation)
          (cons (rega-apply function allocation) (rega-validated-program (cdr functions)))
        (compiler-error "Register assignment failed validation: ~x0." (cadr function))))))

; Other targets. The checks above name the registers of aarch64 only in
; REGA-HOME-P (*REGA-REGISTERS*) and REGA-SURVIVING-HOME-P
; (*REGA-KEPT-REGISTERS*), and otherwise only compare homes for equality.
; An assignment made with the registers of another target (rega.lisp,
; REGA-TARGET-POOL) is checked by the same functions on its homes renamed
; by a one-to-one map of registers: the target's kept registers go to
; those of *REGA-KEPT-REGISTERS*, in order, its other registers of the
; pool to the registers of *REGA-REGISTERS* that are not kept, in order,
; and every other register R to R + 64, outside *REGA-REGISTERS*. Each
; check then gives what it would give with the target's pool and kept
; registers in place of aarch64's; a target with more registers than
; aarch64 of either kind fails the check. The assignment applied is the
; one before renaming.

(defun rega-index-of (x xs i)
  (cond ((atom xs) nil)
        ((equal x (car xs)) i)
        (t (rega-index-of x (cdr xs) (+ 1 i)))))

(defun rega-element (i xs)
  (cond ((atom xs) nil)
        ((zp i) (car xs))
        (t (rega-element (- i 1) (cdr xs)))))

(defun rega-renamed-register (r target)
  (let* ((kept (rega-target-kept target))
         (k (rega-index-of r kept 0))
         (o (rega-index-of r (rega-remove-all kept (rega-target-pool target)) 0)))
    (cond (k (rega-element k *rega-kept-registers*))
          (o (rega-element o (rega-remove-all *rega-kept-registers* *rega-registers*)))
          (t (+ 64 (nfix r))))))

(defun rega-renamed-home (home target)
  (if (and (consp home) (eq (car home) :x))
      (cons :x (rega-renamed-register (cdr home) target))
    home))

(defun rega-renamed-homes (keys homes target acc)
  (if (atom keys)
      acc
    (rega-renamed-homes (cdr keys) homes target
                        (ntab-put (car keys) (rega-renamed-home (ntab-get (car keys) homes) target)
                                  acc))))

(defun rega-allocation-valid-for-p (function allocation target)
  (let ((homes (car allocation)))
    (rega-validate function (rega-renamed-homes (rega-tree-keys homes nil) homes target nil)
                   (cadr allocation) (caddr allocation))))

; REGA-VALIDATED-PROGRAM for the registers of TARGET.
(defun rega-validated-program-for (functions target)
  (if (endp functions)
      nil
    (let* ((function (car functions))
           (allocation (rega-allocation-for function target)))
      (if (rega-allocation-valid-for-p function allocation target)
          (cons (rega-apply function allocation) (rega-validated-program-for (cdr functions) target))
        (compiler-error "Register assignment failed validation: ~x0." (cadr function))))))
