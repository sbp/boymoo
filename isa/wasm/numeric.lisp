(in-package "BOYMOO-ISA")

(include-book "state")

; The WebAssembly Core Specification 2.0 sections "Numerics" and
; "Numeric Instructions" define integer operations on fixed-width bit
; patterns. Signed operations interpret the patterns in two's complement.
; Numeric instructions return an integer value or trap.

; The i32 result of an integer test or comparison.
(defun wasm-boolean-value (test)
  (cons :i32 (if test 1 0)))

; COUNT plus the number of leading zero bits among the low WIDTH bits
; of BITS. BITS has already been reduced to WIDTH bits.
(defun wasm-clz-loop (width bits count)
  (declare (xargs :measure (nfix width)))
  (if (or (zp width) (not (equal (ash bits (- 1 width)) 0)))
      count
    (wasm-clz-loop (1- width) bits (1+ count))))

; COUNT plus the number of trailing zero bits, up to WIDTH bits.
(defun wasm-ctz-loop (width bits count)
  (declare (xargs :measure (nfix width)))
  (if (or (zp width) (equal (bits-u 1 bits) 1))
      count
    (wasm-ctz-loop (1- width) (ash bits -1) (1+ count))))

; COUNT plus the number of set bits among the low WIDTH bits of BITS.
(defun wasm-popcnt-loop (width bits count)
  (declare (xargs :measure (nfix width)))
  (if (or (zp width) (equal bits 0))
      count
    (wasm-popcnt-loop (1- width) (ash bits -1)
                      (+ count (bits-u 1 bits)))))

; A quotient and remainder computed by testing successive powers of two
; times DIVISOR. QUOTIENT holds the contributions already found.
(defun wasm-divrem-loop (left remainder divisor quotient)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (mv quotient remainder)
    (let* ((shift (1- left))
           (multiple (ash divisor shift)))
      (if (< remainder multiple)
          (wasm-divrem-loop shift remainder divisor quotient)
        (wasm-divrem-loop shift (- remainder multiple) divisor
                          (+ quotient (ash 1 shift)))))))

; The unsigned quotient and remainder of X divided by positive Y. WIDTH
; bounds the number of bits in X and therefore the number of trials.
(defun wasm-unsigned-divrem (width x y)
  (cond ((< x y) (mv 0 x))
        ((equal y 1) (mv x 0))
        (t (wasm-divrem-loop width x y 0))))

; The integer quotient or remainder, with trap reasons for a zero
; divisor and a signed quotient that is outside the signed range.
; Signed division truncates toward zero. Signed remainder has the
; dividend's sign and is defined even in the quotient-overflow case.
(defun wasm-integer-divrem (width signedp remainderp x y)
  (let ((dividend (if signedp (bits-s width x) x))
        (divisor (if signedp (bits-s width y) y)))
    (cond
     ((equal divisor 0) (mv '(:trap :integer-divide-by-zero) nil))
     ((and signedp (not remainderp)
           (equal dividend (- (ash 1 (1- width))))
           (equal divisor -1))
      (mv '(:trap :integer-overflow) nil))
     (t
      (mv-let (quotient remainder)
          (wasm-unsigned-divrem width (abs dividend) (abs divisor))
        (mv nil
            (if remainderp
                (if (< dividend 0) (- remainder) remainder)
              (if (eq (< dividend 0) (< divisor 0)) quotient (- quotient)))))))))

; The shift distance reduced modulo the integer width.
(defun wasm-shift-amount (width bits)
  (bits-u (if (equal width 32) 5 6) bits))

; The low WIDTH bits of BITS rotated left by the reduced distance K.
(defun wasm-rotate-left (width bits k)
  (if (zp k)
      (bits-u width bits)
    (+ (bits-shl width bits k) (bits-lshr width bits (- width k)))))

; The low WIDTH bits of BITS rotated right by the reduced distance K.
(defun wasm-rotate-right (width bits k)
  (if (zp k)
      (bits-u width bits)
    (+ (bits-lshr width bits k) (bits-shl width bits (- width k)))))

; The result of an immediate-free unary integer instruction.
(defun wasm-integer-unary (op value)
  (let* ((type (wasm-value-type value))
         (width (wasm-value-width type))
         (bits (wasm-value-bits value)))
    (case op
      ((:i32.eqz :i64.eqz) (wasm-boolean-value (equal bits 0)))
      ((:i32.clz :i64.clz) (wasm-make-value type (wasm-clz-loop width bits 0)))
      ((:i32.ctz :i64.ctz) (wasm-make-value type (wasm-ctz-loop width bits 0)))
      ((:i32.popcnt :i64.popcnt)
       (wasm-make-value type (wasm-popcnt-loop width bits 0)))
      (:i32.wrap_i64 (wasm-make-value :i32 bits))
      (:i64.extend_i32_s (wasm-make-value :i64 (bits-s 32 bits)))
      (:i64.extend_i32_u (wasm-make-value :i64 bits))
      ((:i32.extend8_s :i64.extend8_s) (wasm-make-value type (bits-s 8 bits)))
      ((:i32.extend16_s :i64.extend16_s)
       (wasm-make-value type (bits-s 16 bits)))
      (:i64.extend32_s (wasm-make-value :i64 (bits-s 32 bits)))
      (otherwise nil))))

; An integer binary operation outside the division and remainder family.
(defun wasm-integer-binary-other (op type width x y)
  (case op
    ((:i32.eq :i64.eq) (wasm-boolean-value (equal x y)))
    ((:i32.ne :i64.ne) (wasm-boolean-value (not (equal x y))))
    ((:i32.lt_u :i64.lt_u) (wasm-boolean-value (< x y)))
    ((:i32.gt_u :i64.gt_u) (wasm-boolean-value (> x y)))
    ((:i32.le_u :i64.le_u) (wasm-boolean-value (<= x y)))
    ((:i32.ge_u :i64.ge_u) (wasm-boolean-value (>= x y)))
    ((:i32.lt_s :i64.lt_s) (wasm-boolean-value (< (bits-s width x) (bits-s width y))))
    ((:i32.gt_s :i64.gt_s) (wasm-boolean-value (> (bits-s width x) (bits-s width y))))
    ((:i32.le_s :i64.le_s) (wasm-boolean-value (<= (bits-s width x) (bits-s width y))))
    ((:i32.ge_s :i64.ge_s) (wasm-boolean-value (>= (bits-s width x) (bits-s width y))))
    ((:i32.add :i64.add) (wasm-make-value type (+ x y)))
    ((:i32.sub :i64.sub) (wasm-make-value type (- x y)))
    ((:i32.mul :i64.mul) (wasm-make-value type (* x y)))
    ((:i32.and :i64.and) (cons type (bits-and width x y)))
    ((:i32.or :i64.or) (cons type (bits-or width x y)))
    ((:i32.xor :i64.xor) (cons type (bits-xor width x y)))
    ((:i32.shl :i64.shl) (cons type (bits-shl width x (wasm-shift-amount width y))))
    ((:i32.shr_s :i64.shr_s)
     (cons type (bits-ashr width x (wasm-shift-amount width y))))
    ((:i32.shr_u :i64.shr_u)
     (cons type (bits-lshr width x (wasm-shift-amount width y))))
    ((:i32.rotl :i64.rotl)
     (cons type (wasm-rotate-left width x (wasm-shift-amount width y))))
    ((:i32.rotr :i64.rotr)
     (cons type (wasm-rotate-right width x (wasm-shift-amount width y))))
    (otherwise nil)))

; The stop reason and result of a binary integer instruction. LEFT is
; the earlier operand and RIGHT is the value on top of the stack.
(defun wasm-integer-binary (op left right)
  (let* ((type (wasm-value-type left))
         (width (wasm-value-width type))
         (x (wasm-value-bits left))
         (y (wasm-value-bits right)))
    (if (member-eq op '(:i32.div_s :i32.div_u :i32.rem_s :i32.rem_u
                        :i64.div_s :i64.div_u :i64.rem_s :i64.rem_u))
        (mv-let (stop bits)
            (wasm-integer-divrem
             width (member-eq op '(:i32.div_s :i32.rem_s :i64.div_s :i64.rem_s))
             (member-eq op '(:i32.rem_s :i32.rem_u :i64.rem_s :i64.rem_u))
             x y)
          (if stop (mv stop nil) (mv nil (wasm-make-value type bits))))
      (let ((result (wasm-integer-binary-other op type width x y)))
        (if result (mv nil result) (mv (list :unsupported op) nil))))))

; An unsigned division or remainder by zero traps at either width.
(defthm wasm-unsigned-divrem-by-zero-traps
  (equal (mv-nth 0 (wasm-integer-divrem width nil remainderp x 0))
         '(:trap :integer-divide-by-zero)))

; A left and right shift distance of zero preserves the normalized bits.
(defthm wasm-rotate-left-by-zero
  (equal (wasm-rotate-left width bits 0) (bits-u width bits)))

(local (include-book "arithmetic-5/top" :dir :system))

; A natural left shift multiplies by the corresponding power of two.
(local
 (defthm wasm-division-ash-left
   (implies (and (integerp value) (natp shift))
            (equal (ash value shift) (* value (expt 2 shift))))
   :hints (("Goal" :in-theory (enable ash)))))

; A further shift doubles the shifted divisor.
(local
 (defthm wasm-division-ash-step
   (implies (and (integerp divisor) (posp left))
            (equal (ash divisor left) (* 2 (ash divisor (1- left)))))
   :rule-classes nil
   :hints (("Goal" :expand ((expt 2 left)) :in-theory (enable ash)))))

; Each division trial preserves the original dividend as the sum of the
; partial quotient times the divisor and the remaining part.
(defthm wasm-divrem-loop-reconstruction
  (implies (and (integerp remainder) (integerp divisor) (integerp quotient))
           (let ((result (wasm-divrem-loop left remainder divisor quotient)))
             (equal (+ (* divisor (mv-nth 0 result)) (mv-nth 1 result))
                    (+ (* divisor quotient) remainder))))
  :hints (("Goal" :induct (wasm-divrem-loop left remainder divisor quotient)
                  :in-theory (disable ash acl2::ash-to-floor))))

; The quotient assembled from its successive bits is natural.
(defthm wasm-divrem-loop-natural-quotient
  (implies (natp quotient)
           (natp (mv-nth 0 (wasm-divrem-loop left remainder divisor quotient))))
  :hints (("Goal" :induct (wasm-divrem-loop left remainder divisor quotient)
                  :in-theory (disable ash acl2::ash-to-floor))))

; With enough trials the remaining part is nonnegative and below the divisor.
(defthm wasm-divrem-loop-remainder-bound
  (implies (and (natp left) (natp remainder) (posp divisor)
                (< remainder (ash divisor left)))
           (let ((result (mv-nth 1 (wasm-divrem-loop left remainder divisor quotient))))
             (and (natp result) (< result divisor))))
  :hints (("Goal" :induct (wasm-divrem-loop left remainder divisor quotient)
                  :in-theory (disable ash acl2::ash-to-floor wasm-division-ash-left))
          ("Subgoal *1/3" :use wasm-division-ash-step)
          ("Subgoal *1/2" :use wasm-division-ash-step)
          ("Subgoal *1/1" :use ((:instance wasm-division-ash-left
                                          (value divisor) (shift 0))))))

; For unsigned division, the quotient and remainder reconstruct X and
; the remainder is smaller than the positive divisor Y.
(defthm wasm-unsigned-divrem-characterization
  (implies (and (natp width) (natp x) (posp y) (< x (expt 2 width)))
           (let* ((result (wasm-unsigned-divrem width x y))
                  (quotient (mv-nth 0 result))
                  (remainder (mv-nth 1 result)))
             (and (natp quotient) (natp remainder) (< remainder y)
                  (equal (+ (* y quotient) remainder) x))))
  :hints (("Goal" :in-theory (disable wasm-divrem-loop ash acl2::ash-to-floor
                                      wasm-divrem-loop-remainder-bound)
                  :use ((:instance wasm-divrem-loop-remainder-bound
                                   (left width) (remainder x) (divisor y) (quotient 0)))
                  :nonlinearp t)))

; The smallest signed integer divided by minus one overflows at both widths.
(defthm wasm-signed-division-overflow-cases
  (and (equal (mv-nth 0 (wasm-integer-divrem 32 t nil #x80000000 #xffffffff))
              '(:trap :integer-overflow))
       (equal (mv-nth 0 (wasm-integer-divrem 64 t nil #x8000000000000000 #xffffffffffffffff))
              '(:trap :integer-overflow))))

; The overflowing quotient case has a defined signed remainder of zero.
(defthm wasm-signed-remainder-overflow-cases
  (and (equal (wasm-integer-divrem 32 t t #x80000000 #xffffffff) (list nil 0))
       (equal (wasm-integer-divrem 64 t t #x8000000000000000 #xffffffffffffffff)
              (list nil 0))))
