; Inversion of the decimal runs that stand for rational numbers.

(in-package "ACL2")

(include-book "round-trip-text")

(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (include-book "arithmetic-5/lib/basic-ops/numerator-and-denominator"
                     :dir :system))

(local (in-theory (disable floor mod rt-plain-char-p)))

; The positive part of a decimal numeral, followed by a given suffix.
; At zero it returns the suffix. The numeral for zero is handled separately.
(local
 (defun rt-decimal-prefix (n suffix)
   (declare (xargs :measure (nfix n)))
   (if (zp n)
       suffix
     (rt-decimal-prefix (floor n 10)
                        (cons (digit-to-char (mod n 10)) suffix)))))

(local
 (defthm rt-explode-to-decimal-prefix
   (equal (explode-nonnegative-integer n 10 suffix)
          (if (and (zp n) (not suffix))
              '(#\0)
            (rt-decimal-prefix n suffix)))))

(local
 (defthm rt-decimal-digit
   (implies (and (natp d) (< d 10))
            (and (characterp (digit-to-char d))
                 (equal (char-code (digit-to-char d)) (+ 48 d))
                 (equal (equal (digit-to-char d) #\0) (equal d 0))
                 (not (equal (digit-to-char d) #\-))
                 (not (equal (digit-to-char d) #\/))
                 (rt-plain-char-p (digit-to-char d))))
   :hints (("Goal" :in-theory (enable digit-to-char rt-plain-char-p)))))

(local (in-theory (disable digit-to-char explode-nonnegative-integer)))

(local
 (defthm rt-decimal-prefix-leading-digit
   (implies (posp n)
            (and (consp (rt-decimal-prefix n suffix))
                 (not (equal (car (rt-decimal-prefix n suffix)) #\0))
                 (not (equal (car (rt-decimal-prefix n suffix)) #\-))))
   :hints (("Goal" :induct (rt-decimal-prefix n suffix)))))

(local
 (defthm rt-decimal-is-not-a-single-zero
   (implies (posp n)
            (not (equal (explode-nonnegative-integer n 10 nil) '(#\0))))
   :hints (("Goal"
            :use ((:instance rt-decimal-prefix-leading-digit (suffix nil)))
            :in-theory (disable rt-decimal-prefix
                                rt-decimal-prefix-leading-digit)))))

(local
 (defthm rt-decimal-first-not-minus
   (not (equal (car (explode-nonnegative-integer n 10 nil)) #\-))
   :hints (("Goal" :in-theory (disable rt-decimal-prefix)))))

; A decimal numeral is a plain run, has no slash, and is a true list.
(local
 (defun rt-no-slash-p (cs)
   (if (consp cs)
       (and (not (equal (car cs) #\/))
            (rt-no-slash-p (cdr cs)))
     (equal cs nil))))

(local
 (defthm rt-decimal-prefix-is-plain
   (implies (rt-all-plain-p suffix)
            (rt-all-plain-p (rt-decimal-prefix n suffix)))))

(local
 (defthm rt-decimal-prefix-has-no-slash
   (implies (rt-no-slash-p suffix)
            (rt-no-slash-p (rt-decimal-prefix n suffix)))))

(local
 (defthm rt-decimal-is-plain
   (rt-all-plain-p (explode-nonnegative-integer n 10 nil))
   :hints (("Goal" :in-theory (disable rt-decimal-prefix)))))

(local
 (defthm rt-decimal-has-no-slash
   (rt-no-slash-p (explode-nonnegative-integer n 10 nil))
   :hints (("Goal" :in-theory (disable rt-decimal-prefix)))))

(local
 (defthm rt-decimal-consp
   (consp (explode-nonnegative-integer n 10 nil))
   :hints (("Goal" :in-theory (disable rt-decimal-prefix)))))

(local
 (defthm rt-decimal-prefix-characters
   (implies (character-listp suffix)
            (character-listp (rt-decimal-prefix n suffix)))))

(local
 (defthm rt-decimal-characters
   (character-listp (explode-nonnegative-integer n 10 nil))
   :hints (("Goal" :in-theory (disable rt-decimal-prefix)))))

(local (in-theory (disable rt-explode-to-decimal-prefix)))

(defund rt-integer-text (i)
  (if (< i 0)
      (cons #\- (explode-nonnegative-integer (- i) 10 nil))
    (explode-nonnegative-integer i 10 nil)))

(defund rt-rational-text (r)
  (if (integerp r)
      (rt-integer-text r)
    (append (rt-integer-text (numerator r))
            (cons #\/ (explode-nonnegative-integer (denominator r) 10 nil)))))

; The reverse accumulators of the three number printers.
(local
 (defthm rt-print-integer
   (equal (bm-int i acc) (revappend (rt-integer-text i) acc))
   :hints (("Goal" :in-theory (enable rt-integer-text)))))

(defthm rt-print-rational
  (implies (rationalp r)
           (equal (bm-rat r acc) (revappend (rt-rational-text r) acc)))
  :hints (("Goal" :in-theory (e/d (rt-rational-text) (bm-int)))))

; The integer scanner is used on both sides of the optional slash.
(local
 (defthm rt-all-plain-of-append
   (equal (rt-all-plain-p (append x y))
          (and (rt-all-plain-p x) (rt-all-plain-p y)))))

(defthm rt-rational-text-is-plain
  (rt-all-plain-p (rt-rational-text r))
  :hints (("Goal" :in-theory (enable rt-rational-text rt-integer-text
                                    rt-plain-char-p)
           :do-not-induct t)))

(defthm rt-rational-text-consp
  (consp (rt-rational-text r))
  :hints (("Goal" :in-theory (enable rt-rational-text rt-integer-text)
           :do-not-induct t)))

(defthm rt-rational-text-characters
  (character-listp (rt-rational-text r))
  :hints (("Goal" :in-theory (enable rt-rational-text rt-integer-text))))

(defthm rt-rational-text-first-plain
  (rt-plain-char-p (car (rt-rational-text r)))
  :hints (("Goal" :use ((:instance rt-all-plain-first (cs (rt-rational-text r)))))))

; For the converse, extending a positive decimal accumulation by a
; digit puts that same digit at the end of the numeral.

; The value represented by a known sequence of decimal digits.
(local
 (defun rt-digit-accumulate (digits value)
   (if (consp digits)
       (rt-digit-accumulate (cdr digits)
                            (+ (* 10 value) (- (char-code (car digits)) 48)))
     value)))

(local
 (defun rt-digit-char-p (c)
   (and (characterp c)
        (<= 48 (char-code c))
        (< (char-code c) 58))))

(local
 (defun rt-digit-chars-p (chars)
   (if (consp chars)
       (and (rt-digit-char-p (car chars)) (rt-digit-chars-p (cdr chars)))
     (equal chars nil))))

(local
 (defthm rt-decimal-byte-p
   (equal (boymoo-checker::decimal-byte-p (char-code c))
          (and (<= 48 (char-code c)) (< (char-code c) 58)))))

(local
 (defthm rt-zero-code
   (implies (characterp c)
            (equal (equal (char-code c) 48) (equal c #\0)))
   :hints (("Goal" :use ((:instance rt-equal-char-codes (x c) (y #\0)))
            :in-theory (disable rt-equal-char-codes)))))

(defthm rt-minus-code
  (implies (characterp c)
           (equal (equal (char-code c) 45) (equal c #\-)))
  :hints (("Goal" :use ((:instance rt-equal-char-codes (x c) (y #\-)))
           :in-theory (disable rt-equal-char-codes))))

(local
 (defthm rt-decimal-prefix-digits
   (implies (rt-digit-chars-p suffix)
            (rt-digit-chars-p (rt-decimal-prefix n suffix)))))

(local
 (defthm rt-decimal-prefix-value
   (implies (natp n)
            (equal (rt-digit-accumulate (rt-decimal-prefix n suffix) 0)
                   (rt-digit-accumulate suffix n)))
   :hints (("Goal" :induct (rt-decimal-prefix n suffix)))))

(local
 (defthm rt-exploded-decimal-is-digits
   (rt-digit-chars-p (explode-nonnegative-integer n 10 nil))
   :hints (("Goal" :in-theory (e/d (rt-explode-to-decimal-prefix)
                                   (rt-decimal-prefix))))))

(local
 (defthm rt-exploded-decimal-value
   (implies (natp n)
            (equal (rt-digit-accumulate (explode-nonnegative-integer n 10 nil) 0) n))
   :hints (("Goal" :in-theory (e/d (rt-explode-to-decimal-prefix)
                                   (rt-decimal-prefix))))))

(local
 (defthm rt-exploded-decimal-starts-at-zero-only-for-zero
   (implies (natp n)
            (equal (equal (car (explode-nonnegative-integer n 10 nil)) #\0)
                   (equal n 0)))
   :hints (("Goal" :in-theory (e/d (rt-explode-to-decimal-prefix)
                                   (rt-decimal-prefix))))))

(local
 (defun rt-decimal-run-induction (start digits value)
   (if (consp digits)
       (rt-decimal-run-induction
        (1+ start) (cdr digits)
        (+ (* 10 value) (- (char-code (car digits)) 48)))
     (cons start value))))

(local
 (defthm rt-read-decimal-at-end
   (implies (natp end)
            (equal (boymoo-checker::read-decimal-run text end end value)
                   (cons value end)))
   :hints (("Goal" :expand ((boymoo-checker::read-decimal-run text end end value))))))

(local
 (defthm rt-read-decimal-run-of-digits
   (implies (and (natp start) (integerp end)
                 (rt-digit-chars-p digits)
                 (equal (rt-suffix text start) (append digits rest))
                 (<= (+ start (len digits)) end)
                 (or (equal (+ start (len digits)) end)
                     (and (consp rest) (characterp (car rest))
                          (not (rt-digit-char-p (car rest))))))
            (equal (boymoo-checker::read-decimal-run text start end value)
                   (cons (rt-digit-accumulate digits value)
                         (+ start (len digits)))))
   :rule-classes nil
   :hints (("Goal" :induct (rt-decimal-run-induction start digits value)
            :in-theory (disable boymoo-checker::read-decimal-run))
           ("Subgoal *1/2" :expand ((boymoo-checker::read-decimal-run text start end value)))
           ("Subgoal *1/1" :expand ((boymoo-checker::read-decimal-run text start end value))))))

(local
 (defthm rt-unsigned-integer-uses-decimal-run
   (implies (and (natp start) (integerp end) (< start end)
                 (rt-digit-char-p (car (rt-suffix text start)))
                 (not (equal (car (rt-suffix text start)) #\0)))
            (equal (boymoo-checker::read-unsigned-integer text start end)
                   (boymoo-checker::read-decimal-run text start end 0)))
   :hints (("Goal" :expand ((boymoo-checker::read-decimal-run text start end 0))))))

(local
 (defthm rt-digit-list-starts-with-digit
   (implies (and (rt-digit-chars-p chars) (consp chars))
            (rt-digit-char-p (car chars)))))

(local
 (defthm rt-read-unsigned-zero
   (implies (and (natp start) (integerp end) (< start end)
                 (equal (car (rt-suffix text start)) #\0))
            (equal (boymoo-checker::read-unsigned-integer text start end)
                   (cons 0 (+ 1 start))))))

(local
 (defthm rt-read-printed-unsigned-integer
   (let* ((digits (explode-nonnegative-integer n 10 nil))
          (stop (+ start (len digits))))
     (implies (and (natp n) (natp start) (integerp end)
                   (equal (rt-suffix text start) (append digits rest))
                   (<= stop end)
                   (or (equal stop end)
                       (and (consp rest) (characterp (car rest))
                            (not (rt-digit-char-p (car rest))))))
              (equal (boymoo-checker::read-unsigned-integer text start end)
                     (cons n stop))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-unsigned-integer-uses-decimal-run rt-read-unsigned-zero
                  (:instance rt-read-decimal-run-of-digits
                             (digits (explode-nonnegative-integer n 10 nil)) (value 0))
                  (:instance rt-car-of-known-suffix
                             (suffix (append (explode-nonnegative-integer n 10 nil) rest))))
            :in-theory (disable rt-decimal-prefix rt-digit-char-p
                                boymoo-checker::read-unsigned-integer
                                boymoo-checker::read-decimal-run)
            :do-not-induct t))))

(local (in-theory (disable boymoo-checker::read-unsigned-integer
                           boymoo-checker::read-decimal-run)))

(local
 (defthm rt-decimal-first-character
   (characterp (car (explode-nonnegative-integer n 10 nil)))
   :hints (("Goal" :use ((:instance rt-digit-list-starts-with-digit
                                    (chars (explode-nonnegative-integer n 10 nil))))
            :in-theory (disable rt-digit-list-starts-with-digit)))))

(local
 (defthm rt-read-printed-integer
   (let ((stop (+ start (len (rt-integer-text n)))))
     (implies (and (integerp n) (natp start) (integerp end)
                   (equal (rt-suffix text start) (append (rt-integer-text n) rest))
                   (<= stop end)
                   (or (equal stop end)
                       (and (consp rest) (characterp (car rest))
                            (not (rt-digit-char-p (car rest))))))
              (equal (boymoo-checker::read-integer text start end) (cons n stop))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-read-printed-unsigned-integer
                  (:instance rt-read-printed-unsigned-integer
                             (start (1+ start)) (n (- n)))
                  (:instance rt-car-of-known-suffix
                             (suffix (append (rt-integer-text n) rest))))
            :in-theory (e/d (rt-integer-text)
                             (rt-unsigned-integer-uses-decimal-run rt-digit-char-p))
            :do-not-induct t))))

(local (in-theory (disable boymoo-checker::read-integer)))

(defthm rt-read-printed-rational
  (implies (and (rationalp r) (natp start)
                (equal (rt-suffix text start)
                       (append (rt-rational-text r) rest)))
           (equal (boymoo-checker::read-rational-span
                   text start (+ start (len (rt-rational-text r))))
                  (list r)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-read-printed-integer
                            (n r) (end (+ start (len (rt-rational-text r)))))
                 (:instance rt-read-printed-integer
                            (n (numerator r))
                            (rest (list* #\/
                                         (append (explode-nonnegative-integer
                                                  (denominator r) 10 nil)
                                                 rest)))
                            (end (+ start (len (rt-rational-text r)))))
                 (:instance rt-suffix-after-prefix (prefix (rt-integer-text (numerator r)))
                            (rest (list* #\/
                                         (append (explode-nonnegative-integer
                                                  (denominator r) 10 nil)
                                                 rest))))
                 (:instance rt-read-printed-unsigned-integer
                            (n (denominator r))
                            (start (+ 1 start (len (rt-integer-text (numerator r)))))
                            (end (+ start (len (rt-rational-text r))))))
           :in-theory (e/d (rt-rational-text) (bm-rat))
           :do-not-induct t)))

(in-theory (disable bm-rat boymoo-checker::read-rational-span))

; Recover the spelling of a rational that the reader has accepted.
(local
 (defthm rt-digit-value-is-a-digit
   (implies (rt-digit-char-p c)
            (and (natp (- (char-code c) 48))
                 (< (- (char-code c) 48) 10)
                 (equal (digit-to-char (- (char-code c) 48)) c)))
   :hints (("Goal" :use ((:instance rt-decimal-digit (d (- (char-code c) 48)))
                         (:instance rt-equal-char-codes (x c)
                                    (y (digit-to-char (- (char-code c) 48)))))
            :in-theory (e/d (rt-digit-char-p) (rt-decimal-digit rt-equal-char-codes))
            :do-not-induct t))))

(local
 (defthm rt-positive-decimal-prefix-step
   (implies (posp n)
            (equal (rt-decimal-prefix n tail)
                   (rt-decimal-prefix (floor n 10) (cons (digit-to-char (mod n 10)) tail))))
   :rule-classes nil
   :hints (("Goal" :expand ((rt-decimal-prefix n tail))
            :in-theory (disable rt-decimal-prefix)))))

(local
 (defthm rt-decimal-prefix-with-appended-digit
   (let* ((d (- (char-code digit) 48))
          (next (+ (* 10 value) d)))
     (implies (and (natp value) (rt-digit-char-p digit) (posp next))
              (equal (rt-decimal-prefix next tail) (rt-decimal-prefix value (cons digit tail)))))
   :hints (("Goal"
            :use ((:instance rt-positive-decimal-prefix-step
                             (n (+ (* 10 value) (- (char-code digit) 48))))
                  (:instance cancel-floor-+-basic
                             (x (* 10 value)) (y (- (char-code digit) 48)) (z 10) (i value))
                  (:instance cancel-mod-+-basic
                             (x (* 10 value)) (y (- (char-code digit) 48)) (z 10) (i value))
                  (:instance rt-digit-value-is-a-digit (c digit)))
            :in-theory (disable rt-decimal-prefix floor mod cancel-floor-+-basic
                                cancel-mod-+-basic rt-digit-char-p)
            :do-not-induct t))))

(local
 (defthm rt-appending-nonzero-decimal-digit-preserves-positive-value
   (implies (and (rt-digit-char-p digit) (natp value)
                 (or (< 0 value) (not (equal digit #\0))))
            (posp (+ (* 10 value) (- (char-code digit) 48))))
   :hints (("Goal" :use ((:instance rt-zero-code (c digit)))
            :in-theory (e/d (rt-digit-char-p) (rt-zero-code))
            :do-not-induct t))))

(local
 (defthm rt-accumulated-digits-reappear-in-prefix
   (implies (and (natp value) (rt-digit-chars-p digits)
                 (or (< 0 value) (not (consp digits)) (not (equal (car digits) #\0))))
            (equal (rt-decimal-prefix (rt-digit-accumulate digits value) tail)
                   (rt-decimal-prefix value (append digits tail))))
   :hints (("Goal" :induct (rt-digit-accumulate digits value)
            :in-theory (disable rt-decimal-prefix rt-digit-char-p floor mod))
           ("Subgoal *1/1"
            :use ((:instance rt-appending-nonzero-decimal-digit-preserves-positive-value
                             (digit (car digits)))
                  (:instance rt-decimal-prefix-with-appended-digit
                             (digit (car digits)) (tail (append (cdr digits) tail))))
            :in-theory (disable rt-decimal-prefix-with-appended-digit
                                rt-decimal-prefix rt-digit-char-p floor mod)))))

(local
 (defthm rt-digit-code-comes-from-a-digit-character
   (implies (and (<= 48 (char-code c)) (< (char-code c) 58))
            (rt-digit-char-p c))
   :hints (("Goal" :use ((:instance completion-of-char-code (x c)))
            :in-theory (enable rt-digit-char-p)
            :do-not-induct t))))

(local
 (defthm rt-decimal-run-span
   (let* ((parsed (boymoo-checker::read-decimal-run text start end value))
          (stop (cdr parsed))
          (digits (rt-text-span text start stop)))
     (implies (and (natp start) (integerp end) (<= start end))
              (and (integerp stop) (<= start stop) (<= stop end)
                   (rt-digit-chars-p digits)
                   (equal (car parsed) (rt-digit-accumulate digits value))
                   (equal (rt-suffix text start) (append digits (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal" :induct (boymoo-checker::read-decimal-run text start end value)
            :in-theory (e/d ((:induction boymoo-checker::read-decimal-run) rt-text-span
                             boymoo-checker::decimal-byte-p)
                            ((:definition boymoo-checker::read-decimal-run)
                             rt-suffix rt-digit-char-p)))
           ("Subgoal *1/1" :expand ((boymoo-checker::read-decimal-run text start end value)))
           ("Subgoal *1/2" :expand ((boymoo-checker::read-decimal-run text start end value))))))

(local
 (defthm rt-accumulating-digits-preserves-positive-value
   (implies (and (posp value) (rt-digit-chars-p digits))
            (posp (rt-digit-accumulate digits value)))
   :hints (("Goal" :induct (rt-digit-accumulate digits value)
            :in-theory (enable rt-digit-char-p)))))

(local
 (defthm rt-accumulating-digits-keeps-an-integer
   (implies (integerp value)
            (integerp (rt-digit-accumulate digits value)))
   :rule-classes :type-prescription
   :hints (("Goal" :induct (rt-digit-accumulate digits value)))))

(local
 (defthm rt-digit-sequence-is-a-true-list
   (implies (rt-digit-chars-p digits) (true-listp digits))))

(local
 (defthm rt-explode-preserves-a-nonzero-first-digit
   (let ((value (- (char-code c) 48)))
     (implies (and (rt-digit-char-p c) (not (equal c #\0)) (rt-digit-chars-p digits))
              (equal (explode-nonnegative-integer (rt-digit-accumulate digits value) 10 nil)
                     (cons c digits))))
   :hints (("Goal"
            :use ((:instance rt-accumulated-digits-reappear-in-prefix
                             (value (- (char-code c) 48)) (tail nil))
                  (:instance rt-decimal-prefix-with-appended-digit (value 0) (digit c) (tail digits))
                  (:instance rt-appending-nonzero-decimal-digit-preserves-positive-value
                             (value 0) (digit c))
                  (:instance rt-accumulating-digits-preserves-positive-value
                             (value (- (char-code c) 48))))
            :expand ((rt-decimal-prefix 0 (cons c digits)))
            :in-theory (e/d (rt-explode-to-decimal-prefix)
                            (rt-decimal-prefix rt-digit-accumulate rt-digit-char-p
                             rt-accumulated-digits-reappear-in-prefix
                             rt-accumulating-digits-preserves-positive-value
                             rt-decimal-prefix-with-appended-digit floor mod))
            :do-not-induct t))))

(local
 (defthm rt-unsigned-reader-spells-the-result
   (let* ((parsed (boymoo-checker::read-unsigned-integer text start end))
          (value (car parsed))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (integerp end) (<= end (length text)) parsed)
              (and (natp value) (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (explode-nonnegative-integer value 10 nil)
                                  (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-decimal-run-span (start (1+ start))
                             (value (- (char-code (car (rt-suffix text start))) 48)))
                  (:instance rt-zero-code (c (car (rt-suffix text start))))
                  (:instance rt-appending-nonzero-decimal-digit-preserves-positive-value
                             (value 0) (digit (car (rt-suffix text start))))
                  (:instance rt-accumulating-digits-preserves-positive-value
                             (value (- (char-code (car (rt-suffix text start))) 48))
                             (digits (rt-text-span
                                      text (1+ start)
                                      (cdr (boymoo-checker::read-decimal-run
                                            text (1+ start) end
                                            (- (char-code (car (rt-suffix text start))) 48)))))))
            :cases ((consp (rt-suffix text start)))
            :expand ((boymoo-checker::read-unsigned-integer text start end))
            :in-theory (disable rt-decimal-prefix rt-zero-code
                                boymoo-checker::read-decimal-run rt-digit-accumulate)
            :do-not-induct t))))

(local
 (defthm rt-two-negations-preserve-number
   (implies (acl2-numberp n) (equal (- (- n)) n))
   :hints (("Goal" :use ((:instance associativity-of-+ (x n) (y (- n)) (z (- (- n)))))
            :in-theory (disable associativity-of-+)))))

(local
 (defthm rt-integer-reader-spells-the-result
   (let* ((parsed (boymoo-checker::read-integer text start end))
          (value (car parsed))
          (stop (cdr parsed)))
     (implies (and (stringp text) (natp start) (integerp end) (<= end (length text)) parsed)
              (and (integerp value) (natp stop) (< start stop) (<= stop end)
                   (equal (rt-suffix text start)
                          (append (rt-integer-text value) (rt-suffix text stop))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-unsigned-reader-spells-the-result
                  (:instance rt-unsigned-reader-spells-the-result (start (1+ start)))
                  (:instance rt-minus-code (c (car (rt-suffix text start))))
                  (:instance rt-digit-code-comes-from-a-digit-character
                             (c (car (rt-suffix text start)))))
            :cases ((consp (rt-suffix text start)))
            :in-theory (e/d (boymoo-checker::read-integer boymoo-checker::negative-integer-read
                             rt-integer-text)
                            (boymoo-checker::read-unsigned-integer rt-minus-code))
            :do-not-induct t))))

(local
 (defthm rt-reduced-fraction-recovers-numerator
   (let* ((ratio (* numerator (/ denom)))
          (parsed (boymoo-checker::reduced-fraction numerator denom)))
     (implies (and (integerp numerator) (posp denom) (< 1 denom) parsed)
              (and (rationalp ratio) (equal (car parsed) ratio) (not (integerp ratio))
                   (equal (numerator ratio) numerator)
                   (equal (denominator ratio) denom))))
   :hints (("Goal"
            :use ((:instance |(* r (denominator r))| (r (* numerator (/ denom)))))
            :in-theory (e/d (boymoo-checker::reduced-fraction)
                            (|(* r (denominator r))|))
            :do-not-induct t))))

(local
 (defthm rt-fraction-reader-spells-denominator
   (let* ((parsed (boymoo-checker::read-fraction numerator text start end))
          (ratio (car parsed)))
     (implies (and (integerp numerator) (stringp text) (natp start)
                   (integerp end) (<= end (length text)) parsed)
              (and (rationalp ratio) (not (integerp ratio))
                   (equal (numerator ratio) numerator)
                   (equal (rt-suffix text start)
                          (append (explode-nonnegative-integer (denominator ratio) 10 nil)
                                  (rt-suffix text end))))))
   :rule-classes nil
   :hints (("Goal"
            :use (rt-unsigned-reader-spells-the-result
                  (:instance rt-reduced-fraction-recovers-numerator
                             (denom (car (boymoo-checker::read-unsigned-integer text start end)))))
            :in-theory (e/d (boymoo-checker::read-fraction)
                            (boymoo-checker::read-unsigned-integer boymoo-checker::reduced-fraction
                             rt-reduced-fraction-recovers-numerator))
            :do-not-induct t))))

(local
 (defthm rt-prefix-before-known-character
   (implies (and (equal chars (append prefix tail)) (consp tail) (equal (car tail) c))
            (equal chars (append prefix (cons c (cdr tail)))))
   :rule-classes nil))

(defthm rt-read-rational-span-recovers-spelling
  (let ((parsed (boymoo-checker::read-rational-span text start end)))
    (implies (and (stringp text) (natp start) (integerp end) (<= end (length text)) parsed)
             (and (rationalp (car parsed))
                  (equal (rt-suffix text start)
                         (append (rt-rational-text (car parsed)) (rt-suffix text end))))))
  :rule-classes nil
  :hints (("Goal"
           :use (rt-integer-reader-spells-the-result
                 (:instance rt-fraction-reader-spells-denominator
                            (numerator (car (boymoo-checker::read-integer text start end)))
                            (start (1+ (cdr (boymoo-checker::read-integer text start end)))))
                 (:instance rt-equal-char-codes
                            (x (car (rt-suffix text (cdr (boymoo-checker::read-integer text start end)))))
                            (y #\/))
                 (:instance rt-prefix-before-known-character
                            (chars (rt-suffix text start))
                            (prefix (rt-integer-text (car (boymoo-checker::read-integer text start end))))
                            (tail (rt-suffix text (cdr (boymoo-checker::read-integer text start end))))
                            (c #\/)))
           :cases ((consp (rt-suffix text (cdr (boymoo-checker::read-integer text start end)))))
           :in-theory (e/d (boymoo-checker::read-rational-span rt-rational-text)
                           (boymoo-checker::read-integer boymoo-checker::read-fraction))
           :do-not-induct t)))
