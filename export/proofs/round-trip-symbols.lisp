; Resolve printed symbol names with the checker's package records.

(in-package "ACL2")

(include-book "round-trip-text")

(defund rt-symbol-text (package name)
  (append (rt-part-text (coerce package 'list))
          (list* #\: #\: (rt-part-text (coerce name 'list)))))

; The checker uses native symbols in the packages with native anchors.
; For the other packages, the representation contains both name parts.
(defund rt-symbol-form (symbol)
  (let ((package (symbol-package-name symbol)))
    (if (boymoo-checker::native-input-package-anchor package)
        symbol
      (boymoo-checker::intern-dynamic-input-symbol package (symbol-name symbol)))))

(defun rt-datum-form (x)
  (cond ((consp x) (cons (rt-datum-form (car x)) (rt-datum-form (cdr x))))
        ((symbolp x) (rt-symbol-form x))
        (t x)))

(defun rt-format-datum-p (x)
  (cond ((consp x)
         (and (rt-format-datum-p (car x)) (rt-format-datum-p (cdr x))))
        ((symbolp x) (not (equal (symbol-package-name x) "")))
        (t (or (rationalp x) (complex-rationalp x) (characterp x) (stringp x)))))

(defthm rt-symbol-form-is-symbol
  (implies (symbolp x) (symbolp (rt-symbol-form x)))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable rt-symbol-form))))

(defthm rt-datum-form-of-nil
  (equal (rt-datum-form nil) nil)
  :hints (("Goal" :in-theory (enable rt-symbol-form))))

(defthm rt-datum-form-of-cons
  (equal (rt-datum-form (cons a d)) (cons (rt-datum-form a) (rt-datum-form d))))

; A qualified spelling requires an open home package and a name owned
; by that package. A native record resolves by interning with its witness.
(defund rt-qualified-symbol-readable-p (symbol packages)
  (let* ((package (symbol-package-name symbol))
         (record (boymoo-checker::find-package package packages))
         (witness (boymoo-checker::package-native-witness record)))
    (and record
         (not (boymoo-checker::package-hidden-p record))
         (if (boymoo-checker::native-input-package-anchor package)
             (and witness (symbolp witness)
                  (equal (symbol-package-name witness) package))
           (and (not witness)
                (not (boymoo-checker::package-import (symbol-name symbol) record)))))))

(defthm rt-read-qualified-symbol
  (implies (and (symbolp symbol)
                (rt-qualified-symbol-readable-p symbol packages))
           (equal (boymoo-checker::read-qualified-symbol
                   (symbol-package-name symbol) (cons (symbol-name symbol) stop) packages)
                  (cons (rt-symbol-form symbol) stop)))
  :hints (("Goal"
           :use ((:instance intern-in-package-of-symbol-symbol-name
                            (x symbol)
                            (y (boymoo-checker::package-native-witness
                                (boymoo-checker::find-package
                                 (symbol-package-name symbol) packages)))))
           :in-theory
           (e/d (rt-symbol-form rt-qualified-symbol-readable-p)
                (boymoo-checker::package-import boymoo-checker::find-package
                 boymoo-checker::package-native-witness
                 boymoo-checker::native-input-package-anchor
                 boymoo-checker::intern-dynamic-input-symbol
                 intern-in-package-of-symbol-symbol-name))
           :do-not-induct t)))

; The bare name must resolve through the current package to its expected
; reader representation. An import entry can hold the symbol NIL.
(defund rt-bare-symbol-readable-p (symbol current)
  (let* ((record (cdr current))
         (name (symbol-name symbol))
         (witness (boymoo-checker::package-native-witness record))
         (import (boymoo-checker::package-import name record))
         (expected (rt-symbol-form symbol)))
    (and current
         (if witness
             (equal (intern-in-package-of-symbol name witness) expected)
           (if import
               (equal (car import) expected)
             (equal (boymoo-checker::intern-dynamic-input-symbol
                     (car current) name) expected))))))

(defthm rt-read-bare-symbol
  (implies (and (symbolp symbol) (rt-bare-symbol-readable-p symbol current))
           (equal (boymoo-checker::read-bare-symbol (symbol-name symbol) stop current)
                  (cons (rt-symbol-form symbol) stop)))
  :hints (("Goal" :in-theory
           (e/d (rt-bare-symbol-readable-p)
                (boymoo-checker::package-import
                 boymoo-checker::intern-dynamic-input-symbol)))))

(in-theory (disable boymoo-checker::read-qualified-symbol boymoo-checker::read-bare-symbol))

; A printed part begins with a plain byte or its opening bar.
(defthm rt-part-first-character
  (implies (character-listp chars)
           (characterp (car (rt-part-text chars))))
  :hints (("Goal" :in-theory (enable rt-part-text)
           :expand ((character-listp chars)))))

(defthm rt-part-first-byte-kind
  (implies (character-listp chars)
           (or (equal (car (rt-part-text chars)) #\|)
               (rt-plain-char-p (car (rt-part-text chars)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable rt-part-text))))

(defthm rt-plain-character-is-not-special-prefix
  (implies (rt-plain-char-p c)
           (and (not (equal (char-code c) 34))
                (not (equal (char-code c) 35))
                (not (equal (char-code c) 124))))
  :hints (("Goal" :in-theory (enable rt-plain-char-p))))

(defthm rt-end-of-plain-part-after-first
  (implies (and (natp start) (integerp end) (< start end)
                (boymoo-checker::plain-symbol-byte-p
                 (boymoo-checker::text-byte text start end)))
           (equal (boymoo-checker::end-of-plain-part text (+ 1 start) end)
                  (boymoo-checker::end-of-plain-part text start end)))
  :rule-classes nil
  :hints (("Goal" :expand ((boymoo-checker::end-of-plain-part text start end)))))

(defthm rt-part-stop-of-plain-start
  (implies (and (natp start) (integerp end) (< start end)
                (boymoo-checker::plain-symbol-byte-p
                 (boymoo-checker::text-byte text start end))
                (equal (boymoo-checker::read-symbol-part text start end)
                       (cons part stop)))
           (and (equal (boymoo-checker::end-of-plain-part text (+ 1 start) end) stop)
                (equal (subseq text start stop) part)))
  :rule-classes nil
  :hints (("Goal" :use (rt-end-of-plain-part-after-first
                        (:instance rt-plain-character-is-not-special-prefix
                                   (c (car (rt-suffix text start)))))
           :in-theory (e/d (boymoo-checker::read-symbol-part) (subseq))
           :do-not-induct t)))

(defthm rt-colons-separate-symbol-parts
  (implies (and (natp start) (integerp end) (< (+ 1 start) end)
                (equal (rt-suffix text start) (list* #\: #\: rest)))
           (boymoo-checker::symbol-separator-p text start end)))

(defthm rt-plain-character-code
  (implies (rt-plain-char-p c) (characterp c))
  :hints (("Goal" :in-theory (enable rt-plain-char-p))))

(local
 (defthm rt-qualified-atom-path
   (implies (and (natp start) (integerp end) (< start end)
                 (or (equal (car (rt-suffix text start)) #\|)
                     (rt-plain-char-p (car (rt-suffix text start))))
                 (equal (boymoo-checker::read-symbol-part text start end)
                        (cons package separator))
                 (boymoo-checker::symbol-separator-p text separator end)
                 (equal (boymoo-checker::read-symbol-part text (+ 2 separator) end)
                        (cons name stop)))
            (equal (boymoo-checker::read-input-atom text start end packages current)
                   (boymoo-checker::read-qualified-symbol
                    package (cons name stop) packages)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-part-stop-of-plain-start (part package) (stop separator)))
            :in-theory (disable boymoo-checker::symbol-separator-p
                                boymoo-checker::read-unqualified-plain
                                boymoo-checker::read-hash-atom subseq)))))


(defthm rt-part-text-length-positive
  (< 0 (len (rt-part-text chars)))
  :rule-classes :linear)

(defthm rt-read-printed-qualified-symbol
  (let* ((package (symbol-package-name symbol))
         (name (symbol-name symbol))
         (stop (+ start (len (rt-symbol-text package name)))))
    (implies (and (symbolp symbol) (stringp text) (natp start) (integerp end)
                  (rt-qualified-symbol-readable-p symbol packages)
                  (equal (rt-suffix text start) (append (rt-symbol-text package name) rest))
                  (<= stop end)
                  (or (equal stop end)
                      (and (consp rest) (characterp (car rest))
                           (not (rt-plain-char-p (car rest))))))
             (equal (boymoo-checker::read-input-atom text start end packages current)
                    (cons (rt-symbol-form symbol) stop))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rt-read-printed-symbol-part
                            (chars (coerce (symbol-package-name symbol) 'list))
                            (rest (list* #\: #\: (append
                                    (rt-part-text (coerce (symbol-name symbol) 'list)) rest))))
                 (:instance rt-read-printed-symbol-part
                            (chars (coerce (symbol-name symbol) 'list))
                            (start (+ 2 start
                                      (len (rt-part-text
                                            (coerce (symbol-package-name symbol) 'list))))))
                 (:instance rt-suffix-after-prefix
                            (prefix (rt-part-text (coerce (symbol-package-name symbol) 'list)))
                            (rest (list* #\: #\: (append
                                    (rt-part-text (coerce (symbol-name symbol) 'list)) rest))))
                 (:instance rt-car-of-known-suffix
                            (suffix (append (rt-symbol-text (symbol-package-name symbol)
                                                            (symbol-name symbol)) rest)))
                 (:instance rt-part-first-byte-kind
                            (chars (coerce (symbol-package-name symbol) 'list)))
                 (:instance rt-qualified-atom-path
                            (package (symbol-package-name symbol)) (name (symbol-name symbol))
                            (separator (+ start
                                          (len (rt-part-text
                                                (coerce (symbol-package-name symbol) 'list)))))
                            (stop (+ start (len (rt-symbol-text (symbol-package-name symbol)
                                                               (symbol-name symbol)))))))
           :in-theory (e/d (rt-symbol-text)
                           (boymoo-checker::read-input-atom boymoo-checker::symbol-separator-p))
           :do-not-induct t)))

(in-theory (disable boymoo-checker::read-input-atom))

; The four prefix bytes are part of the interned name, including when
; some of the bytes are zero.
(defthm rt-write-length-prefix-bytes
  (equal (boymoo-checker::write-length-prefix size tail)
         (list* (code-char (boymoo-checker::low-byte (ash size -24)))
                (code-char (boymoo-checker::low-byte (ash size -16)))
                (code-char (boymoo-checker::low-byte (ash size -8)))
                (code-char (boymoo-checker::low-byte (ash size 0))) tail))
  :hints (("Goal"
           :expand ((boymoo-checker::write-big-endian size -8 tail)
                    (boymoo-checker::write-big-endian size 0 tail))
           :in-theory (disable ash boymoo-checker::low-byte))))

(defund rt-dynamic-symbol-characters (package name)
  (boymoo-checker::write-length-prefix
   (length package) (append (coerce package 'list) (coerce name 'list))))

(defthm rt-dynamic-symbol-characters-p
  (implies (and (stringp package) (stringp name))
           (character-listp (rt-dynamic-symbol-characters package name)))
  :hints (("Goal" :in-theory (enable rt-dynamic-symbol-characters))))

(defthm rt-dynamic-symbol-characters-length
  (equal (len (rt-dynamic-symbol-characters package name))
         (+ 4 (len (coerce package 'list)) (len (coerce name 'list))))
  :hints (("Goal" :in-theory (enable rt-dynamic-symbol-characters))))

(defthm rt-dynamic-input-symbol-name
  (implies (and (stringp package) (stringp name))
           (equal (symbol-name
                   (boymoo-checker::intern-dynamic-input-symbol package name))
                  (coerce (rt-dynamic-symbol-characters package name) 'string)))
  :hints (("Goal" :in-theory (enable rt-dynamic-symbol-characters))))

(local
 (defthm rt-dynamic-input-symbol-is-not-nil
   (implies (and (stringp package) (stringp name))
            (not (equal (boymoo-checker::intern-dynamic-input-symbol package name) nil)))
   :hints (("Goal"
            :use (rt-dynamic-input-symbol-name rt-dynamic-symbol-characters-length
                  (:instance coerce-inverse-1
                             (x (rt-dynamic-symbol-characters package name))))
            :in-theory
            (disable boymoo-checker::intern-dynamic-input-symbol
                     rt-dynamic-input-symbol-name rt-dynamic-symbol-characters-length)))))

(defthm rt-datum-form-preserves-nil
  (equal (equal (rt-datum-form x) nil) (equal x nil))
  :hints (("Goal" :use ((:instance rt-dynamic-input-symbol-is-not-nil
                                    (package (symbol-package-name x)) (name (symbol-name x))))
           :in-theory (e/d (rt-symbol-form)
                                  (boymoo-checker::intern-dynamic-input-symbol
                                   boymoo-checker::native-input-package-anchor))
           :expand ((rt-datum-form x)))))

(defthm rt-datum-form-is-nonnil
  (iff (rt-datum-form x) x)
  :hints (("Goal" :use rt-datum-form-preserves-nil
           :in-theory (disable rt-datum-form rt-datum-form-preserves-nil))))
