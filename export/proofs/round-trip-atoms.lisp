; The printer and checker reader agree on the data and extent of each atom.

(in-package "ACL2")

(include-book "round-trip-numbers")
(include-book "round-trip-bare-lexical")

(defund rt-print-bare-p (package x)
  (and (stringp package)
       (symbolp x)
       (bm-bare-symbol-p (pkg-witness package) x)))

(defund rt-atom-text (package x)
  (cond ((rationalp x) (rt-rational-text x))
        ((complex-rationalp x)
         (list* #\# #\C #\(
                (append (rt-rational-text (realpart x))
                        (cons #\Space (append (rt-rational-text (imagpart x))
                                               '(#\)))))))
        ((characterp x) (list #\# #\\ x))
        ((stringp x)
         (cons #\" (append (rt-escaped-text (coerce x 'list) #\") '(#\"))))
        ((rt-print-bare-p package x)
         (rt-part-text (coerce (symbol-name x) 'list)))
        (t (rt-symbol-text (symbol-package-name x) (symbol-name x)))))

(defthm rt-symbol-text-characters
  (implies (and (stringp package) (stringp name))
           (character-listp (rt-symbol-text package name)))
  :hints (("Goal" :in-theory (enable rt-symbol-text))))

(defthm rt-symbol-text-nonempty
  (consp (rt-symbol-text package name))
  :hints (("Goal" :in-theory (enable rt-symbol-text))))

(defthm rt-atom-text-characters
  (implies (rt-format-datum-p x)
           (character-listp (rt-atom-text package x)))
  :hints (("Goal" :in-theory (enable rt-atom-text))))

(defthm rt-atom-text-nonempty
  (consp (rt-atom-text package x))
  :hints (("Goal" :in-theory (enable rt-atom-text))))

(defthm rt-print-atom
  (implies (and (rt-format-datum-p x) (not (consp x)))
           (equal (bm-obj x acc) (revappend (rt-atom-text nil x) acc)))
  :hints (("Goal" :in-theory (e/d (rt-atom-text rt-symbol-text rt-print-bare-p)
                                  (rt-escaped-text))
           :expand ((bm-obj x acc)))))

(defthm rt-print-atom-in
  (implies (and (stringp package) (rt-format-datum-p x) (not (consp x)))
           (equal (bm-atom-in (pkg-witness package) x acc)
                  (revappend (rt-atom-text package x) acc)))
  :hints (("Goal" :in-theory (e/d (rt-atom-text rt-print-bare-p)
                                  (bm-bare-symbol-p bm-obj
                                   rt-escaped-text rt-format-datum-p)))))

; An atom's package context resolves the symbols that the printer writes.
(defund rt-atom-readable-p (package x packages current)
  (if (symbolp x)
      (if (rt-print-bare-p package x)
          (rt-bare-symbol-readable-p x current)
        (rt-qualified-symbol-readable-p x packages))
    t))

(local
 (defthm rt-rational-atom-path
   (implies (and (natp start) (integerp end) (< start end)
                 (rt-plain-char-p (car (rt-suffix text start)))
                 (equal (boymoo-checker::end-of-plain-part text start end) stop)
                 (not (boymoo-checker::symbol-separator-p text stop end))
                 (equal (boymoo-checker::read-rational-span text start stop) (list r)))
            (equal (boymoo-checker::read-input-atom text start end packages current)
                   (cons r stop)))
   :rule-classes nil
   :hints (("Goal" :use (rt-end-of-plain-part-after-first
                         (:instance rt-plain-character-is-not-special-prefix
                                    (c (car (rt-suffix text start)))))
            :in-theory (e/d (boymoo-checker::read-input-atom)
                            (boymoo-checker::symbol-separator-p
                             boymoo-checker::read-rational-span
                             boymoo-checker::read-hash-atom
                             boymoo-checker::part-requires-qualification-p))))))

(local
 (defthm rt-read-printed-rational-atom
   (implies (and (rationalp r) (natp start) (integerp end)
                 (equal (rt-suffix text start) (append (rt-rational-text r) rest))
                 (rt-atom-boundary-p rest)
                 (<= (+ start (len (rt-rational-text r))) end))
            (equal (boymoo-checker::read-input-atom text start end packages current)
                   (cons r (+ start (len (rt-rational-text r))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-end-of-plain-part-of-prefix (chars (rt-rational-text r)))
                  rt-read-printed-rational
                  (:instance rt-suffix-after-prefix (prefix (rt-rational-text r)))
                  (:instance rt-car-of-known-suffix (suffix (append (rt-rational-text r) rest)))
                  (:instance rt-atom-boundary-is-not-colon (start (+ start (len (rt-rational-text r)))))
                  (:instance rt-rational-atom-path (stop (+ start (len (rt-rational-text r))))))
            :in-theory (disable boymoo-checker::symbol-separator-p)
            :do-not-induct t))))

(defthm rt-suffix-at-three-positions
  (implies (natp start)
           (equal (rt-suffix text (+ 3 start)) (cdddr (rt-suffix text start))))
  :hints (("Goal" :use (rt-suffix-at-next-position
                        (:instance rt-suffix-at-two-positions (start (1+ start))))
           :in-theory (disable rt-suffix-at-two-positions rt-suffix-at-next-position))))

(defthm rt-suffix-three-cons-properties
  (implies (equal (rt-suffix text start) (list* a b c rest))
           (and (equal (caddr (rt-suffix text start)) c)
                (equal (cdddr (rt-suffix text start)) rest)))
  :rule-classes :forward-chaining)

(local
 (defthm rt-read-printed-character-atom
   (implies (and (characterp x) (natp start) (integerp end)
                 (equal (rt-suffix text start) (list* #\# #\\ x rest))
                 (rt-atom-boundary-p rest) (< (+ 3 start) end))
            (equal (boymoo-checker::read-input-atom text start end packages current)
                   (cons x (+ 3 start))))
   :rule-classes nil
   :hints (("Goal" :in-theory
            (e/d (boymoo-checker::read-input-atom rt-atom-boundary-p)
                 (boymoo-checker::read-complex-parts
                  boymoo-checker::read-barred-atom boymoo-checker::read-plain-atom))))))

(local
 (defthm rt-read-printed-string-atom
   (let* ((chars (coerce x 'list))
          (contents (rt-escaped-text chars #\"))
          (stop (+ 2 start (len contents))))
     (implies (and (stringp x) (stringp text) (natp start) (integerp end)
                   (equal (rt-suffix text start) (cons #\" (append contents (cons #\" rest))))
                   (<= stop end))
              (equal (boymoo-checker::read-input-atom text start end packages current)
                     (cons x stop))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-read-delimited-text
                                    (start (1+ start)) (chars (coerce x 'list)) (delimiter #\")))
            :in-theory
            (e/d (boymoo-checker::read-input-atom)
                 (rt-escaped-text boymoo-checker::read-hash-atom
                  boymoo-checker::read-barred-atom boymoo-checker::read-plain-atom))))))

(local
 (defthm rt-readable-complex-terms
   (implies (complex-rationalp x)
            (and (rationalp (realpart x))
                 (rationalp (imagpart x))
                 (not (equal (imagpart x) 0))
                 (equal (complex (realpart x) (imagpart x)) x)))))

(local
 (defthm rt-read-printed-imaginary-part
   (let* ((chars (rt-rational-text imag))
          (stop (+ start (len chars))))
     (implies (and (rationalp real) (rationalp imag) (not (equal imag 0))
                   (natp start) (integerp end) (< stop end)
                   (equal (rt-suffix text start) (append chars (cons #\) rest))))
              (equal (boymoo-checker::read-imaginary-part real text start end)
                     (cons (complex real imag) (+ 1 stop)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-end-of-plain-part-of-prefix
                             (chars (rt-rational-text imag)) (rest (cons #\) rest)))
                  (:instance rt-read-printed-rational (r imag) (rest (cons #\) rest)))
                  (:instance rt-suffix-after-prefix
                             (prefix (rt-rational-text imag)) (rest (cons #\) rest))))
            :do-not-induct t))))

(local
 (defthm rt-read-printed-complex-parts
   (let* ((re (rt-rational-text real))
          (im (rt-rational-text imag))
          (stop (+ 2 start (len re) (len im))))
     (implies (and (rationalp real) (rationalp imag) (not (equal imag 0))
                   (natp start) (integerp end) (<= stop end)
                   (equal (rt-suffix text start) (append re
                          (cons #\Space (append im (cons #\) rest))))))
              (equal (boymoo-checker::read-complex-parts text start end)
                     (cons (complex real imag) stop))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-end-of-plain-part-of-prefix (chars (rt-rational-text real))
                             (rest (cons #\Space (append (rt-rational-text imag) (cons #\) rest)))))
                  (:instance rt-read-printed-rational (r real)
                             (rest (cons #\Space (append (rt-rational-text imag) (cons #\) rest)))))
                  (:instance rt-suffix-after-prefix (prefix (rt-rational-text real))
                             (rest (cons #\Space (append (rt-rational-text imag) (cons #\) rest)))))
                  (:instance rt-read-printed-imaginary-part
                             (start (+ 1 start (len (rt-rational-text real))))))
            :in-theory (disable boymoo-checker::read-imaginary-part)
            :do-not-induct t))))

(local
 (defthm rt-read-printed-complex-atom
   (let* ((re (rt-rational-text (realpart x)))
          (im (rt-rational-text (imagpart x)))
          (stop (+ 5 start (len re) (len im))))
     (implies (and (complex-rationalp x) (natp start) (integerp end) (<= stop end)
                   (equal (rt-suffix text start)
                          (list* #\# #\C #\(
                                 (append re (cons #\Space (append im (cons #\) rest)))))))
              (equal (boymoo-checker::read-input-atom text start end packages current)
                     (cons x stop))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rt-read-printed-complex-parts (real (realpart x))
                             (imag (imagpart x)) (start (+ 3 start))))
            :in-theory (e/d (boymoo-checker::read-input-atom)
                            (boymoo-checker::read-complex-parts
                             boymoo-checker::read-barred-atom boymoo-checker::read-plain-atom))
            :do-not-induct t))))

(local
 (defthm rt-print-bare-implies-bare-name
   (implies (rt-print-bare-p package x)
            (bm-bare-name-p (coerce (symbol-name x) 'list)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (rt-print-bare-p)
                                    (bm-bare-name-p))))))

(defthm rt-read-printed-atom
  (let* ((chars (rt-atom-text package x))
         (stop (+ start (len chars))))
    (implies (and (rt-format-datum-p x) (not (consp x))
                  (stringp text) (natp start) (integerp end) (< stop end)
                  (rt-atom-boundary-p rest)
                  (rt-atom-readable-p package x packages current)
                  (equal (rt-suffix text start) (append chars rest)))
             (equal (boymoo-checker::read-input-atom text start end packages current)
                    (cons (rt-datum-form x) stop))))
  :rule-classes nil
  :hints (("Goal"
           :cases ((rationalp x) (complex-rationalp x) (characterp x)
                   (stringp x) (rt-print-bare-p package x))
           :in-theory (e/d (rt-atom-text rt-atom-readable-p)
                           (rt-escaped-text bm-bare-symbol-p bm-bare-name-p rt-atom-boundary-p))
           :do-not-induct t)
          ("Subgoal 6" :use ((:instance rt-read-printed-qualified-symbol (symbol x))))
          ("Subgoal 5" :use ((:instance rt-read-printed-rational-atom (r x))))
          ("Subgoal 4" :use rt-read-printed-complex-atom)
          ("Subgoal 3" :use rt-read-printed-character-atom)
          ("Subgoal 2" :use rt-read-printed-string-atom)
          ("Subgoal 1" :use (rt-print-bare-implies-bare-name
                              (:instance rt-read-printed-bare-symbol (symbol x)))
           :in-theory (e/d (rt-atom-text rt-atom-readable-p rt-print-bare-p)
                           (bm-bare-symbol-p bm-bare-name-p rt-escaped-text rt-atom-boundary-p)))))
