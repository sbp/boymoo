(in-package "BOYMOO-ISA")

; A width or distance is fixed to a natural number. Values are fixed to
; integers. Bit zero is the least significant bit.

; Return the low N bits of X as an unsigned integer.
(defund bits-u (n x)
  (declare (xargs :verify-guards t))
  (let ((n (nfix n))
        (x (ifix x)))
    (- x (ash (ash x (- n)) n))))

; Return the low N bits of X as a signed integer in two's complement.
(defund bits-s (n x)
  (declare (xargs :verify-guards t))
  (if (posp n)
      (let ((unsigned (bits-u n x))
            (half (ash 1 (1- n))))
        (if (< unsigned half)
            unsigned
          (- unsigned (+ half half))))
    0))

; Return the W bits of X starting at bit LO as an unsigned integer.
(defund bits-field (lo w x)
  (declare (xargs :verify-guards t))
  (bits-u w (ash (ifix x) (- (nfix lo)))))

; Return bit I of X as a natural number.
(defund bits-bit (i x)
  (declare (xargs :verify-guards t))
  (bits-field i 1 x))

; Return the conjunction of the low N bits of X and Y.
(defund bits-and (n x y)
  (declare (xargs :verify-guards t))
  (let ((x (ifix x))
        (y (ifix y)))
    (bits-u n (ash (- (+ x y) (logxor x y)) -1))))

; Return the inclusive disjunction of the low N bits of X and Y.
(defund bits-or (n x y)
  (declare (xargs :verify-guards t))
  (let ((x (ifix x))
        (y (ifix y)))
    (bits-u n (ash (+ x y (logxor x y)) -1))))

; Return the exclusive disjunction of the low N bits of X and Y.
(defund bits-xor (n x y)
  (declare (xargs :verify-guards t))
  (bits-u n (logxor (ifix x) (ifix y))))

; Return the complement of the low N bits of X.
(defund bits-not (n x)
  (declare (xargs :verify-guards t))
  (bits-u n (lognot (ifix x))))

; Shift X left by K places and return the low N bits.
(defund bits-shl (n x k)
  (declare (xargs :verify-guards t))
  (let ((k (nfix k)))
    (if (< k (nfix n))
        (bits-u n (ash (ifix x) k))
      0)))

; Shift the unsigned N-bit value of X right by K places.
(defund bits-lshr (n x k)
  (declare (xargs :verify-guards t))
  (ash (bits-u n x) (- (nfix k))))

; Shift the signed N-bit value of X right by K places and return N bits.
(defund bits-ashr (n x k)
  (declare (xargs :verify-guards t))
  (bits-u n (ash (bits-s n x) (- (nfix k)))))

; Add PLACE times the little-endian value of BYTES to VALUE.
(defund bits-le-value-loop (bytes place value)
  (declare (xargs :guard (and (integerp place) (integerp value))
                  :verify-guards t))
  (if (consp bytes)
      (bits-le-value-loop (cdr bytes)
                          (* 256 place)
                          (+ value (* place (bits-u 8 (car bytes)))))
    value))

; Return the natural represented by BYTES in little-endian order. Each
; element contributes its low eight bits. A terminal atom contributes no bytes.
(defund bits-le-value (bytes)
  (declare (xargs :verify-guards t))
  (bits-le-value-loop bytes 1 0))

; Return REVERSED in forward order followed by the K low bytes of X,
; least significant first.
(defund bits-le-bytes-loop (k x reversed)
  (declare (xargs :measure (nfix k)
                  :guard (true-listp reversed)
                  :verify-guards t))
  (if (not (posp k))
      (revappend reversed nil)
    (bits-le-bytes-loop (1- k)
                        (ash (ifix x) -8)
                        (cons (bits-u 8 x) reversed))))

; Return the K low bytes of X in little-endian order. Truncate first so
; each iteration works only on the bytes still to be returned.
(defund bits-le-bytes (k x)
  (declare (xargs :verify-guards t))
  (if (posp k)
      (bits-le-bytes-loop k (bits-u (* 8 k) x) nil)
    nil))

(include-book "ihs/basic-definitions" :dir :system)
(include-book "std/typed-lists/unsigned-byte-listp" :dir :system)
(local (include-book "ihs/logops-lemmas" :dir :system))
(local (include-book "arithmetic-5/top" :dir :system))

(local (in-theory (disable ash loghead logtail acl2::logapp logext)))

(local
 (defthm bits-ash-left
   (implies (natp n)
            (equal (ash x n) (* (ifix x) (expt 2 n))))
   :hints (("Goal" :in-theory (enable ash)))))

(local (in-theory (disable nfix)))
(local
 (defthm bits-ash-right
   (equal (ash x (- (nfix n))) (logtail n x))
   :hints (("Goal" :in-theory (enable ash logtail nfix)))))
(local (in-theory (enable nfix)))

(defthmd bits-u-is-loghead
  (equal (bits-u n x) (loghead (nfix n) x))
  :hints (("Goal" :in-theory (enable bits-u loghead logtail mod))))

(defthmd bits-u-is-mod
  (equal (bits-u n x) (mod (ifix x) (expt 2 (nfix n))))
  :hints (("Goal" :in-theory (enable bits-u-is-loghead loghead))))

(defthm natp-of-bits-u
  (natp (bits-u n x))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-u-is-loghead))))

(defthm unsigned-byte-p-of-bits-u
  (implies (and (natp m) (<= (nfix n) m))
           (unsigned-byte-p m (bits-u n x)))
  :hints (("Goal" :in-theory (enable bits-u-is-loghead))))

(defthm bits-u-upper-bound
  (< (bits-u n x) (expt 2 (nfix n)))
  :rule-classes :linear
  :hints (("Goal" :in-theory (enable bits-u-is-loghead))))

(defthmd bits-field-is-loghead-of-logtail
  (equal (bits-field lo w x) (loghead (nfix w) (logtail lo (ifix x))))
  :hints (("Goal" :in-theory (enable bits-field bits-u-is-loghead))))

(defthm natp-of-bits-field
  (natp (bits-field lo w x))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-field))))

(defthm unsigned-byte-p-of-bits-field
  (implies (and (natp m) (<= (nfix w) m))
           (unsigned-byte-p m (bits-field lo w x)))
  :hints (("Goal" :in-theory (enable bits-field))))

(defthmd bits-bit-is-logbitp
  (equal (bits-bit i x) (if (logbitp i x) 1 0))
  :hints (("Goal" :in-theory (enable bits-bit bits-field-is-loghead-of-logtail
                                     loghead logtail logbitp oddp evenp))))

(local (in-theory (disable bitp)))
(defthm bitp-of-bits-bit
  (bitp (bits-bit i x))
  :hints (("Goal" :in-theory (enable bitp bits-bit-is-logbitp))))
(local (in-theory (enable bitp)))

(local (in-theory (disable nfix acl2::|(+ y x)|)))
(defthmd bits-u-split
  (equal (+ (bits-u lo x) (* (expt 2 (nfix lo)) (bits-field lo w x)))
         (bits-u (+ (nfix lo) (nfix w)) x))
  :hints (("Goal"
           :use ((:instance acl2::loghead-logapp-loghead-logtail
                            (acl2::size (nfix lo))
                            (acl2::size1 (nfix w))
                            (acl2::i (ifix x))))
           :in-theory (e/d (bits-u-is-loghead bits-field-is-loghead-of-logtail
                            acl2::logapp logtail nfix acl2::|(+ y x)|)
                           (acl2::loghead-logapp-loghead-logtail)))))
(local (in-theory (enable nfix acl2::|(+ y x)|)))

(local
 (defthm bits-field-of-one
   (equal (bits-field i 1 x) (bits-bit i x))
   :hints (("Goal" :in-theory (enable bits-bit)))))

(defthmd bits-s-is-logext
  (implies (posp n)
           (equal (bits-s n x) (logext n x)))
  :hints (("Goal"
           :use ((:instance bits-u-split (lo (1- n)) (w 1)))
           :in-theory (enable bits-s bits-bit-is-logbitp bits-u-is-loghead
                              logext acl2::logapp))))

(defthm bits-s-of-width-zero
  (implies (not (posp n))
           (equal (bits-s n x) 0))
  :hints (("Goal" :in-theory (enable bits-s))))

(defthm integerp-of-bits-s
  (integerp (bits-s n x))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-s))))

(defthm signed-byte-p-of-bits-s
  (implies (posp n)
           (signed-byte-p n (bits-s n x)))
  :hints (("Goal" :in-theory (enable bits-s-is-logext))))

(local
 (defthm bits-sum-of-logcar-and-double-logcdr
   (implies (integerp x)
            (equal (+ (acl2::logcar x) (* 2 (acl2::logcdr x))) x))
   :rule-classes nil
   :hints (("Goal" :use ((:instance acl2::logcar-logcdr-elim (acl2::i x)))
            :in-theory (e/d (acl2::logcons) (acl2::logcar-logcdr-elim))))))

(local
 (defthm bits-logical-operation-sums
   (implies (and (integerp x) (integerp y))
            (and (equal (- (+ x y) (logxor x y)) (* 2 (binary-logand x y)))
                 (equal (+ x y (logxor x y)) (* 2 (binary-logior x y)))))
   :rule-classes nil
   :hints (("Goal" :induct (acl2::logcdr-induction-2 x y)
            :in-theory (e/d (lognot) (binary-logand binary-logior acl2::binary-logxor)))
           ("Subgoal *1/5"
            :use ((:instance bits-sum-of-logcar-and-double-logcdr)
                  (:instance bits-sum-of-logcar-and-double-logcdr (x y))
                  (:instance acl2::logand* (acl2::i x) (acl2::j y))
                  (:instance acl2::logior* (acl2::i x) (acl2::j y))
                  (:instance acl2::logxor* (acl2::i x) (acl2::j y)))
            :in-theory (enable acl2::logcons acl2::b-and acl2::b-ior acl2::b-xor)))))

(local
 (defthm bits-ash-of-double
   (implies (integerp x)
            (equal (ash (* 2 x) -1) x))
   :hints (("Goal" :in-theory (enable ash)))))

(local
 (defthm bits-ash-of-logical-sums
   (implies (and (integerp x) (integerp y))
            (and (equal (ash (- (+ x y) (logxor x y)) -1) (binary-logand x y))
                 (equal (ash (+ x y (logxor x y)) -1) (binary-logior x y))))
   :hints (("Goal"
            :use ((:instance bits-logical-operation-sums)
                  (:instance bits-ash-of-double (x (binary-logand x y)))
                  (:instance bits-ash-of-double (x (binary-logior x y))))
            :in-theory (union-theories
                        (theory 'minimal-theory)
                        '((:type-prescription acl2::binary-logand)
                          (:type-prescription acl2::binary-logior)))))))

(defthmd bits-and-is-loghead-of-logand
  (equal (bits-and n x y)
         (loghead (nfix n) (binary-logand (ifix x) (ifix y))))
  :hints (("Goal" :in-theory (union-theories
                              (theory 'minimal-theory)
                              '(bits-and bits-u-is-loghead bits-ash-of-logical-sums
                                (:type-prescription ifix))))))

(defthmd bits-or-is-loghead-of-logior
  (equal (bits-or n x y)
         (loghead (nfix n) (binary-logior (ifix x) (ifix y))))
  :hints (("Goal" :in-theory (union-theories
                              (theory 'minimal-theory)
                              '(bits-or bits-u-is-loghead bits-ash-of-logical-sums
                                (:type-prescription ifix))))))

(defthmd bits-xor-is-loghead-of-logxor
  (equal (bits-xor n x y)
         (loghead (nfix n) (logxor (ifix x) (ifix y))))
  :hints (("Goal" :in-theory (enable bits-xor bits-u-is-loghead))))

(defthmd bits-not-is-loghead-of-lognot
  (equal (bits-not n x) (loghead (nfix n) (lognot (ifix x))))
  :hints (("Goal" :in-theory (enable bits-not bits-u-is-loghead))))

(defthm unsigned-byte-p-of-bits-and
  (implies (and (natp m) (<= (nfix n) m))
           (unsigned-byte-p m (bits-and n x y)))
  :hints (("Goal" :in-theory (enable bits-and))))

(defthm unsigned-byte-p-of-bits-or
  (implies (and (natp m) (<= (nfix n) m))
           (unsigned-byte-p m (bits-or n x y)))
  :hints (("Goal" :in-theory (enable bits-or))))

(defthm unsigned-byte-p-of-bits-xor
  (implies (and (natp m) (<= (nfix n) m))
           (unsigned-byte-p m (bits-xor n x y)))
  :hints (("Goal" :in-theory (enable bits-xor))))

(defthm unsigned-byte-p-of-bits-not
  (implies (and (natp m) (<= (nfix n) m))
           (unsigned-byte-p m (bits-not n x)))
  :hints (("Goal" :in-theory (enable bits-not))))

(local
 (defthm bits-loghead-of-large-left-shift
   (implies (and (natp n) (natp k) (<= n k))
            (equal (loghead n (ash x k)) 0))
   :hints (("Goal"
            :use ((:instance acl2::mod-mult-n
                             (acl2::a (* (ifix x) (expt 2 (- k n))))
                             (acl2::n (expt 2 n)))
                  (:instance acl2::|(expt x (+ m n))|
                             (acl2::x 2) (acl2::m (- k n)) (acl2::n n)))
            :in-theory (enable loghead)))))

(defthmd bits-shl-is-loghead-of-ash
  (equal (bits-shl n x k)
         (loghead (nfix n) (ash (ifix x) (nfix k))))
  :hints (("Goal" :in-theory (e/d (bits-shl bits-u-is-loghead)
                            (bits-ash-left acl2::ash-to-floor)))))

(defthmd bits-lshr-is-ash-of-loghead
  (equal (bits-lshr n x k)
         (ash (loghead (nfix n) x) (- (nfix k))))
  :hints (("Goal" :in-theory (enable bits-lshr bits-u-is-loghead))))

(defthmd bits-ashr-is-loghead-of-ash
  (equal (bits-ashr n x k)
         (loghead (nfix n)
                  (ash (if (posp n) (logext n x) 0) (- (nfix k)))))
  :hints (("Goal" :cases ((posp n))
           :in-theory (e/d (bits-ashr bits-u-is-loghead bits-s-is-logext)
                           (bits-ash-right acl2::ash-to-floor)))))

(defthm unsigned-byte-p-of-bits-shl
  (implies (and (natp m) (<= (nfix n) m))
           (unsigned-byte-p m (bits-shl n x k)))
  :hints (("Goal" :in-theory (enable bits-shl))))

(defthm unsigned-byte-p-of-bits-lshr
  (implies (and (natp m) (<= (nfix n) m))
           (unsigned-byte-p m (bits-lshr n x k)))
  :hints (("Goal" :in-theory (e/d (bits-lshr) (bits-ash-right acl2::ash-to-floor unsigned-byte-p)))))

(defthm unsigned-byte-p-of-bits-ashr
  (implies (and (natp m) (<= (nfix n) m))
           (unsigned-byte-p m (bits-ashr n x k)))
  :hints (("Goal" :in-theory (enable bits-ashr))))

(defthm bits-u-when-unsigned-byte-p
  (implies (unsigned-byte-p n x)
           (equal (bits-u n x) x))
  :hints (("Goal" :in-theory (enable bits-u-is-loghead))))

(defthm bits-s-when-signed-byte-p
  (implies (signed-byte-p n x)
           (equal (bits-s n x) x))
  :hints (("Goal" :in-theory (enable bits-s-is-logext))))

(defthm bits-u-of-bits-u
  (equal (bits-u m (bits-u n x))
         (bits-u (min (nfix m) (nfix n)) x))
  :hints (("Goal" :in-theory (enable bits-u-is-loghead loghead))))

(defthm bits-u-of-bits-s
  (equal (bits-u n (bits-s n x)) (bits-u n x))
  :hints (("Goal" :in-theory (enable bits-s bits-u-is-mod)
           :cases ((posp n)))
          ("Subgoal 1" :expand ((expt 2 n)))))

(defthm bits-s-of-bits-u
  (equal (bits-s n (bits-u n x)) (bits-s n x))
  :hints (("Goal" :in-theory (enable bits-s))))

(defthm bits-u-of-+-of-bits-u-right
  (implies (and (integerp x) (integerp y))
           (equal (bits-u n (+ x (bits-u n y)))
                  (bits-u n (+ x y))))
  :hints (("Goal" :in-theory (e/d (bits-u-is-loghead) (nfix)))))

(defthm bits-u-of-+-of-bits-u-left
  (implies (and (integerp x) (integerp y))
           (equal (bits-u n (+ (bits-u n x) y))
                  (bits-u n (+ x y))))
  :hints (("Goal" :use ((:instance bits-u-of-+-of-bits-u-right (x y) (y x)))
           :in-theory (disable bits-u-of-+-of-bits-u-right))))

(defthm bits-u-of-*-of-bits-u-right
  (implies (and (integerp x) (integerp y))
           (equal (bits-u n (* x (bits-u n y)))
                  (bits-u n (* x y))))
  :hints (("Goal" :in-theory (enable bits-u-is-mod))))

(defthm bits-u-of-*-of-bits-u-left
  (implies (and (integerp x) (integerp y))
           (equal (bits-u n (* (bits-u n x) y))
                  (bits-u n (* x y))))
  :hints (("Goal" :use ((:instance bits-u-of-*-of-bits-u-right (x y) (y x)))
           :in-theory (disable bits-u-of-*-of-bits-u-right))))

; The following recursions expose the first byte for induction. The two
; public functions use accumulator loops.

; Add the first byte to 256 times the value of the remaining bytes.
(local
 (defun bits-le-value-spec (bytes)
   (declare (xargs :verify-guards t))
   (if (consp bytes)
       (+ (bits-u 8 (car bytes)) (* 256 (bits-le-value-spec (cdr bytes))))
     0)))

(local
 (defthm bits-le-value-loop-is-spec
   (implies (and (integerp place) (integerp value))
            (equal (bits-le-value-loop bytes place value)
                   (+ value (* place (bits-le-value-spec bytes)))))
   :hints (("Goal" :induct (bits-le-value-loop bytes place value)
            :in-theory (enable bits-le-value-loop)))))

(local
 (defthmd bits-le-value-is-spec
   (equal (bits-le-value bytes) (bits-le-value-spec bytes))
   :hints (("Goal" :in-theory (enable bits-le-value)))))

(defthm bits-le-value-when-atom
  (implies (atom (double-rewrite bytes))
           (equal (bits-le-value bytes) 0))
  :hints (("Goal" :in-theory (enable bits-le-value-is-spec))))

(defthm bits-le-value-of-cons
  (equal (bits-le-value (cons byte bytes))
         (+ (bits-u 8 byte) (* 256 (bits-le-value bytes))))
  :hints (("Goal" :in-theory (enable bits-le-value-is-spec))))

(defthm natp-of-bits-le-value
  (natp (bits-le-value bytes))
  :rule-classes :type-prescription
  :hints (("Goal" :induct (bits-le-value-spec bytes)
           :in-theory (enable bits-le-value-is-spec))))

(local
 (defthmd bits-le-value-spec-as-logapp
   (implies (consp (double-rewrite bytes))
            (equal (bits-le-value-spec bytes)
                   (acl2::logapp 8 (ifix (car (double-rewrite bytes)))
                                 (bits-le-value-spec (cdr (double-rewrite bytes))))))
   :hints (("Goal" :in-theory (enable acl2::logapp bits-u-is-loghead loghead)))))

(local
 (defthm bits-le-value-spec-when-atom
   (implies (atom (double-rewrite bytes))
            (equal (bits-le-value-spec bytes) 0))))

(defthm unsigned-byte-p-of-bits-le-value
  (unsigned-byte-p (* 8 (len bytes)) (bits-le-value bytes))
  :hints (("Goal" :induct (len bytes)
           :in-theory (e/d (bits-le-value-is-spec bits-le-value-spec-as-logapp)
                           (bits-le-value-spec unsigned-byte-p)))))

; Form the list by taking one low byte at a time.
(local
 (defun bits-le-bytes-spec (k x)
   (declare (xargs :measure (nfix k)
                   :verify-guards t))
   (if (not (posp k))
       nil
     (cons (bits-u 8 x) (bits-le-bytes-spec (1- k) (ash (ifix x) -8))))))

(local
 (defthm bits-le-bytes-loop-is-spec
   (equal (bits-le-bytes-loop k x reversed)
          (revappend (double-rewrite reversed) (bits-le-bytes-spec k x)))
   :hints (("Goal" :induct (bits-le-bytes-loop k x reversed)
            :in-theory (enable bits-le-bytes-loop)))))

(local
 (defthmd bits-byte-shift-is-logtail
   (equal (ash x -8) (logtail 8 (ifix x)))
   :hints (("Goal" :in-theory (enable ash logtail)))))

(local
 (defthm bits-byte-shift-of-bits-u
   (implies (natp n)
            (equal (ash (bits-u n x) -8)
                   (bits-u (nfix (- n 8)) (ash (ifix x) -8))))
   :hints (("Goal"
            :cases ((integerp x))
            :in-theory (e/d (bits-byte-shift-is-logtail bits-u-is-loghead)
                            (acl2::ash-to-floor acl2::logtail-loghead))
            :use ((:instance acl2::logtail-loghead
                             (acl2::size1 8) (acl2::size n) (acl2::i (ifix x)))))
           ("Subgoal 2"
            :in-theory (enable loghead logtail bits-u-is-loghead)))))

(local
 (defthm bits-le-bytes-spec-of-bits-u
   (equal (bits-le-bytes-spec k (bits-u (* 8 (nfix k)) x))
          (bits-le-bytes-spec k x))
   :rule-classes nil
   :hints (("Goal" :induct (bits-le-bytes-spec k x)
            :in-theory (disable acl2::ash-to-floor))
           ("Subgoal *1/2"
            :expand ((:free (operand) (bits-le-bytes-spec k operand)))))))
(local (in-theory (disable bits-byte-shift-of-bits-u)))

(local
 (defthmd bits-le-bytes-is-spec
   (equal (bits-le-bytes k x) (bits-le-bytes-spec k x))
   :hints (("Goal" :use bits-le-bytes-spec-of-bits-u
            :in-theory (enable bits-le-bytes)))))

(defthm bits-le-bytes-when-zp
  (implies (zp k)
           (equal (bits-le-bytes k x) nil))
  :hints (("Goal" :in-theory (enable bits-le-bytes-is-spec))))

(defthmd bits-le-bytes-when-posp
  (implies (posp k)
           (equal (bits-le-bytes k x)
                  (cons (bits-u 8 x)
                        (bits-le-bytes (1- k) (ash (ifix x) -8)))))
  :hints (("Goal" :in-theory (enable bits-le-bytes-is-spec))))

(defthm len-of-bits-le-bytes
  (equal (len (bits-le-bytes k x)) (nfix k))
  :hints (("Goal" :induct (bits-le-bytes-spec k x)
           :in-theory (enable bits-le-bytes-is-spec))))

(defthm unsigned-byte-listp-of-bits-le-bytes
  (acl2::unsigned-byte-listp 8 (bits-le-bytes k x))
  :hints (("Goal" :induct (bits-le-bytes-spec k x)
           :in-theory (enable bits-le-bytes-is-spec))))

(defthm true-listp-of-bits-le-bytes
  (true-listp (bits-le-bytes k x))
  :rule-classes :type-prescription
  :hints (("Goal" :induct (bits-le-bytes-spec k x)
           :in-theory (enable bits-le-bytes-is-spec))))

(defthm bits-le-value-of-bits-le-bytes
  (equal (bits-le-value (bits-le-bytes k x))
         (bits-u (* 8 (nfix k)) x))
  :hints (("Goal" :induct (bits-le-bytes-spec k x)
           :in-theory (enable bits-le-value-is-spec bits-le-bytes-is-spec))
          ("Subgoal *1/2"
           :use ((:instance bits-u-split (lo 8) (w (* 8 (1- k)))))
           :in-theory (e/d (bits-field bits-le-value-is-spec bits-le-bytes-is-spec)
                           (bits-ash-right)))))

(local
 (defthm bits-le-value-spec-low-byte
   (implies (and (consp (double-rewrite bytes))
                 (integerp (car (double-rewrite bytes))))
            (equal (bits-u 8 (bits-le-value-spec bytes))
                   (bits-u 8 (car (double-rewrite bytes)))))
   :hints (("Goal" :in-theory (e/d (bits-u-is-loghead bits-le-value-spec-as-logapp)
                                   (bits-le-value-spec))))))

(local
 (defthm bits-le-value-spec-high-bytes
   (implies (consp (double-rewrite bytes))
            (equal (ash (bits-le-value-spec bytes) -8)
                   (bits-le-value-spec (cdr bytes))))
   :hints (("Goal"
            :use ((:instance bits-ash-right (x (bits-le-value-spec bytes)) (n 8)))
            :in-theory (e/d (bits-le-value-spec-as-logapp)
                            (bits-le-value-spec bits-ash-right acl2::ash-to-floor))))))

(defthm bits-le-bytes-of-bits-le-value
  (implies (acl2::unsigned-byte-listp 8 bytes)
           (equal (bits-le-bytes (len bytes) (bits-le-value bytes)) bytes))
  :hints (("Goal" :induct (len bytes)
           :in-theory (e/d (acl2::unsigned-byte-listp
                            bits-le-value-is-spec bits-le-bytes-is-spec)
                           (bits-le-value-spec acl2::ash-to-floor)))))

(defthm bits-field-of-zero-index
  (equal (bits-field 0 w x) (bits-u w x))
  :hints (("Goal" :in-theory (enable bits-field ash bits-u-is-loghead loghead))))

(defthm bits-u-of-low-bits-of-bits-s
  (implies (<= (nfix m) (nfix n))
           (equal (bits-u m (bits-s n x)) (bits-u m x)))
  :hints (("Goal" :in-theory (disable bits-u-of-bits-u)
           :use ((:instance bits-u-of-bits-u (x (bits-s n x)))
                 (:instance bits-u-of-bits-u)))))

(defthm natp-of-bits-bit
  (natp (bits-bit i x))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (e/d (bits-bit) (bits-field-of-one)))))

(defthm natp-of-bits-and
  (natp (bits-and n x y))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-and))))

(defthm natp-of-bits-or
  (natp (bits-or n x y))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-or))))

(defthm natp-of-bits-xor
  (natp (bits-xor n x y))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-xor))))

(defthm natp-of-bits-not
  (natp (bits-not n x))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-not))))

(defthm natp-of-bits-shl
  (natp (bits-shl n x k))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-shl))))

(defthm natp-of-bits-lshr
  (natp (bits-lshr n x k))
  :rule-classes :type-prescription
  :hints (("Goal" :use ((:instance unsigned-byte-p-of-bits-lshr (m (nfix n))))
           :in-theory (e/d (unsigned-byte-p) (unsigned-byte-p-of-bits-lshr)))))

(defthm natp-of-bits-ashr
  (natp (bits-ashr n x k))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable bits-ashr))))
