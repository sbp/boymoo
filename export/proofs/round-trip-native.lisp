; Decode the two name parts of the checker's represented symbols.

(in-package "ACL2")

(include-book "round-trip-bare-form")

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local
 (defthm rt-low-byte-is-loghead
   (equal (boymoo-checker::low-byte n) (loghead 8 n))
   :hints (("Goal" :in-theory (e/d (boymoo-checker::low-byte)
                                    (ash loghead acl2::binary-logxor))
            :do-not-induct t)
           (bitops::equal-by-logbitp-hammer))))

(local
 (defthm rt-prefix-four-byte-value
   (implies (unsigned-byte-p 32 n)
            (equal (logapp 8 (loghead 8 n)
                     (logapp 8 (loghead 8 (ash n -8))
                       (logapp 8 (loghead 8 (ash n -16))
                                 (loghead 8 (ash n -24)))))
                   n))
   :hints (("Goal" :in-theory (disable ash loghead logapp unsigned-byte-p)
            :do-not-induct t)
           (bitops::equal-by-logbitp-hammer))))

(local
 (defthm rt-prefix-append-byte
   (implies (and (unsigned-byte-p 8 byte) (integerp upper))
            (equal (+ (ash upper 8) byte) (logapp 8 byte upper)))
   :hints (("Goal" :in-theory (e/d (logapp bitops::ash-is-expt-*-x)
                                  (unsigned-byte-p))))))

(local
 (defthm rt-prefix-reader-as-logapps
   (equal (boymoo-checker::read-length-prefix text 0)
          (logapp 8 (char-code (char text 3))
            (logapp 8 (char-code (char text 2))
              (logapp 8 (char-code (char text 1))
                        (char-code (char text 0))))))
   :hints (("Goal"
            :expand ((:free (value) (boymoo-checker::read-big-endian text 0 4 value))
                     (:free (value) (boymoo-checker::read-big-endian text 1 3 value))
                     (:free (value) (boymoo-checker::read-big-endian text 2 2 value))
                     (:free (value) (boymoo-checker::read-big-endian text 3 1 value))
                     (:free (value) (boymoo-checker::read-big-endian text 4 0 value)))
            :in-theory (disable ash logapp char rt-char-at
                                boymoo-checker::read-big-endian)))))

(local
 (defthm rt-prefix-characters
   (implies (equal (rt-suffix text 0) (list* a b c d rest))
            (and (equal (char text 0) a)
                 (equal (char text 1) b)
                 (equal (char text 2) c)
                 (equal (char text 3) d)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-suffix-at-next-position (start 0))
                          (:instance rt-suffix-at-two-positions (start 0))
                          (:instance rt-suffix-at-three-positions (start 0)))
            :in-theory (disable rt-suffix rt-suffix-at-next-position
                                rt-suffix-at-two-positions rt-suffix-at-three-positions)
            :do-not-induct t))))

(local
 (defthm rt-char-code-of-prefix-byte
   (implies (unsigned-byte-p 8 n)
            (equal (char-code (code-char n)) n))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

(local
 (defthm rt-prefix-reader-of-printed-bytes
   (implies (and (unsigned-byte-p 32 n)
                 (equal (rt-suffix text 0) (boymoo-checker::write-length-prefix n rest)))
            (equal (boymoo-checker::read-length-prefix text 0) n))
   :hints (("Goal"
            :use (rt-prefix-four-byte-value rt-prefix-reader-as-logapps
                  (:instance rt-prefix-characters
                             (a (code-char (boymoo-checker::low-byte (ash n -24))))
                             (b (code-char (boymoo-checker::low-byte (ash n -16))))
                             (c (code-char (boymoo-checker::low-byte (ash n -8))))
                             (d (code-char (boymoo-checker::low-byte n)))))
            :in-theory (disable ash loghead logapp loghead-identity unsigned-byte-p
                                bitops::logapp-of-loghead boymoo-checker::read-length-prefix
                                boymoo-checker::write-length-prefix
                                boymoo-checker::write-big-endian rt-prefix-reader-as-logapps)
            :do-not-induct t))))

(local
 (defthm rt-dynamic-symbol-length-prefix
   (implies (and (stringp package) (stringp name)
                 (< (length package) 4294967296))
            (equal (boymoo-checker::read-length-prefix
                    (symbol-name (boymoo-checker::intern-dynamic-input-symbol package name)) 0)
                   (length package)))
   :hints (("Goal"
            :use (rt-dynamic-symbol-characters-p
                  (:instance rt-prefix-reader-of-printed-bytes
                             (n (length package))
                             (text (coerce (rt-dynamic-symbol-characters package name) 'string))
                             (rest (append (coerce package 'list) (coerce name 'list)))))
            :in-theory (e/d (rt-dynamic-symbol-characters length unsigned-byte-p)
                            (ash loghead logapp boymoo-checker::intern-dynamic-input-symbol
                             boymoo-checker::read-length-prefix
                             boymoo-checker::write-length-prefix rt-prefix-reader-as-logapps
                             rt-dynamic-symbol-characters-p rt-write-length-prefix-bytes))))))

; The checker package imports ACL2 primitive symbols. An encoded name
; starts with a zero byte or has length greater than any imported name.
(local
 (defun rt-import-name-bounds-p (imports)
   (if (consp imports)
       (let ((name (symbol-name (car imports))))
         (and (not (equal (char name 0) (code-char 0)))
              (< (length name) 64)
              (rt-import-name-bounds-p (cdr imports))))
     t)))

(local
 (defthm rt-checker-import-name-bounds
   (rt-import-name-bounds-p (pkg-imports "BOYMOO-CHECKER"))))

(local
 (defthm rt-import-cannot-have-encoded-name
   (implies (and (rt-import-name-bounds-p imports)
                 (or (equal (char spelling 0) (code-char 0))
                     (<= 64 (length spelling))))
            (not (member-symbol-name spelling imports)))
   :hints (("Goal" :in-theory (e/d (member-symbol-name) (rt-char-at char))))))

(local
 (defthm rt-encoded-dynamic-name-has-prefix-or-length
   (implies (and (stringp package) (stringp name))
            (let ((encoded (coerce (rt-dynamic-symbol-characters package name) 'string)))
              (or (equal (char encoded 0) (code-char 0)) (<= 64 (length encoded)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-dynamic-symbol-characters-length))
            :cases ((< (length package) 16777216))
            :in-theory (e/d (rt-dynamic-symbol-characters length ash floor unsigned-byte-p)
                            (rt-dynamic-symbol-characters-length loghead))
            :do-not-induct t))))

(local
 (defthm rt-dynamic-symbol-is-owned
   (implies (and (stringp package) (stringp name))
            (equal (symbol-package-name
                    (boymoo-checker::intern-dynamic-input-symbol package name))
                   "BOYMOO-CHECKER"))
   :hints (("Goal"
            :use (rt-encoded-dynamic-name-has-prefix-or-length
                  (:instance rt-import-cannot-have-encoded-name
                             (imports (pkg-imports "BOYMOO-CHECKER"))
                             (spelling (coerce (rt-dynamic-symbol-characters package name) 'string)))
                  (:instance symbol-package-name-intern-in-package-of-symbol
                             (x (coerce (rt-dynamic-symbol-characters package name) 'string))
                             (y 'boymoo-checker::input-symbol)))
            :in-theory (e/d (rt-dynamic-symbol-characters)
                            (rt-import-cannot-have-encoded-name rt-char-at
                             boymoo-checker::write-length-prefix rt-write-length-prefix-bytes
                             rt-dynamic-symbol-characters-length
                             symbol-package-name-intern-in-package-of-symbol))))))

(defthm rt-dynamic-symbol-parts
  (implies (and (stringp package) (stringp name) (< (length package) 4294967296))
           (let ((symbol (boymoo-checker::intern-dynamic-input-symbol package name)))
             (and (equal (boymoo-checker::input-symbol-package symbol) package)
                  (equal (boymoo-checker::input-symbol-name symbol) name))))
  :rule-classes nil
  :hints (("Goal"
           :use (rt-dynamic-symbol-length-prefix
                 (:instance rt-subseq-of-prefix (start 4) (prefix (coerce package 'list))
                            (text (coerce (rt-dynamic-symbol-characters package name) 'string))
                            (rest (coerce name 'list)))
                 (:instance rt-subseq-of-prefix
                            (start (+ 4 (length package))) (prefix (coerce name 'list))
                            (text (coerce (rt-dynamic-symbol-characters package name) 'string))
                            (rest nil)))
           :in-theory (e/d (rt-dynamic-symbol-characters rt-suffix length)
                           (subseq ash boymoo-checker::low-byte
                            boymoo-checker::intern-dynamic-input-symbol
                            boymoo-checker::read-length-prefix rt-prefix-reader-as-logapps
                            rt-dynamic-symbol-length-prefix))
           :do-not-induct t)))

(defund rt-native-symbol (package name)
  (intern-in-package-of-symbol name (pkg-witness package)))

(defun rt-native-datum (x)
  (cond ((consp x)
         (cons (rt-native-datum (car x)) (rt-native-datum (cdr x))))
        ((symbolp x)
         (rt-native-symbol (boymoo-checker::input-symbol-package x)
                           (boymoo-checker::input-symbol-name x)))
        (t x)))

(defun rt-encodable-datum-p (x)
  (cond ((consp x)
         (and (rt-encodable-datum-p (car x)) (rt-encodable-datum-p (cdr x))))
        ((symbolp x)
         (let ((home (symbol-package-name x)))
           (and (not (equal home "")) (< (length home) 4294967296))))
        (t (rt-format-datum-p x))))

(local
 (defthm rt-resolve-native-name
   (implies (and (symbolp x) (not (equal (symbol-package-name x) "")))
            (equal (rt-native-symbol (symbol-package-name x) (symbol-name x)) x))
   :hints (("Goal"
            :use ((:instance intern-in-package-of-symbol-symbol-name
                             (y (pkg-witness (symbol-package-name x)))))
            :in-theory (e/d (rt-native-symbol)
                             (intern-in-package-of-symbol-symbol-name))))))

(defthm rt-native-anchor-is-outside-checker-package
  (implies (boymoo-checker::native-input-package-anchor package)
           (not (equal package "BOYMOO-CHECKER"))))

(local
 (defthm rt-native-reader-symbol-inverse
   (implies (and (symbolp x) (rt-encodable-datum-p x))
            (equal (rt-native-datum (rt-symbol-form x)) x))
   :hints (("Goal"
            :use (rt-resolve-native-name
                  (:instance rt-dynamic-symbol-parts
                             (package (symbol-package-name x)) (name (symbol-name x))))
            :in-theory (e/d (rt-symbol-form)
                            (boymoo-checker::native-input-package-anchor
                             boymoo-checker::intern-dynamic-input-symbol
                             boymoo-checker::read-length-prefix
                             rt-prefix-reader-as-logapps rt-resolve-native-name
                             subseq rt-dynamic-symbol-is-owned rt-dynamic-input-symbol-name))
            :do-not-induct t))))

(defthm rt-native-datum-inverts-datum-form
  (implies (rt-encodable-datum-p x)
           (equal (rt-native-datum (rt-datum-form x)) x))
  :rule-classes nil
  :hints (("Goal" :induct (rt-datum-form x)
           :in-theory (disable rt-symbol-form rt-native-symbol)
           :expand ((rt-native-datum (rt-datum-form x))))))

(defthm rt-datum-form-injective
  (implies (and (rt-encodable-datum-p x) (rt-encodable-datum-p y))
           (equal (equal (rt-datum-form x) (rt-datum-form y)) (equal x y)))
  :rule-classes nil
  :hints (("Goal" :use (rt-native-datum-inverts-datum-form
                        (:instance rt-native-datum-inverts-datum-form (x y)))
           :in-theory (disable rt-datum-form rt-native-datum rt-encodable-datum-p)
           :do-not-induct t)))
