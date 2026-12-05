; Character spans and the spelling of escaped and plain text.

(in-package "ACL2")

(include-book "canon")
(include-book "checker-reader")

(defthm rt-reverse-onto-is-revappend
  (equal (boymoo-checker::reverse-onto x tail) (revappend x tail)))

(in-theory (disable boymoo-checker::reverse-onto))

(defthm rt-append-associative
  (equal (append (append x y) z) (append x (append y z))))

(defthm rt-append-nil
  (implies (true-listp x) (equal (append x nil) x)))

(defthm rt-append-characters
  (implies (and (character-listp x) (character-listp y))
           (character-listp (append x y))))

(defthm rt-revappend-of-append
  (equal (revappend (append x y) z)
         (revappend y (revappend x z))))

(defthm rt-append-of-revappend
  (equal (append (revappend x y) z)
         (revappend x (append y z))))

(defthm rt-revappend-of-revappend
  (equal (revappend (revappend x y) z)
         (revappend y (append x z))))

(defthm rt-consp-of-append
  (equal (consp (append x y)) (or (consp x) (consp y))))

(defthm rt-car-of-append
  (equal (car (append x y)) (if (consp x) (car x) (car y))))

(defthm rt-consp-of-revappend
  (equal (consp (revappend x y)) (or (consp x) (consp y))))

(defthm rt-len-of-append
  (equal (len (append x y)) (+ (len x) (len y))))

(defun rt-plain-char-p (c)
  (and (characterp c)
       (let ((n (char-code c)))
         (or (and (<= 65 n) (<= n 90))
             (and (<= 48 n) (<= n 57))
             (if (member-equal c '(#\- #\+ #\* #\/ #\< #\= #\> #\! #\?
                                   #\$ #\% #\& #\_ #\^ #\~ #\. #\@))
                 t nil)))))

(defun rt-all-plain-p (cs)
  (if (consp cs)
      (and (rt-plain-char-p (car cs)) (rt-all-plain-p (cdr cs)))
    t))

(defthm rt-all-plain-first
  (implies (and (consp cs) (rt-all-plain-p cs))
           (rt-plain-char-p (car cs)))
  :rule-classes ((:forward-chaining :trigger-terms ((rt-all-plain-p cs)))))

; Exhaust the 256 character codes to compare the two alphabets with the
; specification.
(local
 (defun rt-byte-check (n)
   (let ((c (code-char n)))
     (and (iff (bm-plain-charp c) (rt-plain-char-p c))
          (equal (boymoo-checker::plain-symbol-byte-p (char-code c)) (rt-plain-char-p c))))))

(local
 (defun rt-byte-check-through (n)
   (and (rt-byte-check n)
        (or (zp n) (rt-byte-check-through (1- n))))))

(local
 (defthm rt-byte-check-of-lesser-code
   (implies (and (natp n) (rt-byte-check-through n) (natp i) (<= i n))
            (rt-byte-check i))
   :hints (("Goal" :in-theory (disable rt-byte-check)))))

(local
 (defthm rt-byte-check-of-code
   (implies (and (natp n) (< n 256)) (rt-byte-check n))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rt-byte-check-of-lesser-code
                                     (n 255) (i n)))
            :in-theory (disable rt-byte-check)))))

(defthm rt-bm-plain-char
  (implies (characterp c)
           (iff (bm-plain-charp c) (rt-plain-char-p c)))
  :hints (("Goal" :use ((:instance rt-byte-check-of-code (n (char-code c))))
           :in-theory (disable rt-plain-char-p bm-plain-charp
                               boymoo-checker::plain-symbol-byte-p))))

(defthm rt-reader-plain-char
  (implies (characterp c)
           (equal (boymoo-checker::plain-symbol-byte-p (char-code c))
                  (rt-plain-char-p c)))
  :hints (("Goal" :use ((:instance rt-byte-check-of-code (n (char-code c))))
           :in-theory (disable bm-plain-charp rt-plain-char-p
                               boymoo-checker::plain-symbol-byte-p))))

(defthm rt-equal-char-codes
  (implies (and (characterp x) (characterp y))
           (equal (equal (char-code x) (char-code y)) (equal x y)))
  :hints (("Goal" :use ((:instance code-char-char-code-is-identity (c x))
                         (:instance code-char-char-code-is-identity (c y)))
           :in-theory (disable code-char-char-code-is-identity))))

(defthm rt-bm-all-plain
  (implies (character-listp cs)
           (equal (bm-all-plain cs) (rt-all-plain-p cs)))
  :hints (("Goal" :in-theory (disable bm-plain-charp rt-plain-char-p))))

(defun rt-escaped-char (c close)
  (if (or (equal c close) (equal c #\\))
      (list #\\ c)
    (list c)))

(defun rt-escaped-text (cs close)
  (if (consp cs)
      (append (rt-escaped-char (car cs) close)
              (rt-escaped-text (cdr cs) close))
    nil))

(defthm rt-escaped-text-characters
  (implies (and (character-listp cs) (characterp close))
           (character-listp (rt-escaped-text cs close))))

(defund rt-part-text (cs)
  (if (and (consp cs) (rt-all-plain-p cs))
      cs
    (cons #\| (append (rt-escaped-text cs #\|) '(#\|)))))

; Reversing the printer's accumulator gives the escaped text in order.
(defthm rt-print-escaped
  (equal (bm-escaped cs close acc)
         (revappend (rt-escaped-text cs close) acc))
  :hints (("Goal" :induct (bm-escaped cs close acc))))

(defthm rt-print-part
  (implies (stringp s)
           (equal (bm-part s acc)
                  (revappend (rt-part-text (coerce s 'list)) acc)))
  :hints (("Goal" :in-theory (enable rt-part-text))))

(in-theory (disable bm-escaped bm-part bm-plain-charp bm-all-plain
                    boymoo-checker::plain-symbol-byte-p rt-plain-char-p))

; The characters of TEXT from position START onward.
(defund rt-suffix (text start)
  (nthcdr start (coerce text 'list)))

(local
 (defun rt-position-induction (start chars)
   (if (zp start)
       chars
     (rt-position-induction (1- start) (cdr chars)))))

(defthm rt-nthcdr-of-sum
  (implies (and (natp start) (natp count))
           (equal (nthcdr (+ start count) chars)
                  (nthcdr count (nthcdr start chars))))
  :hints (("Goal" :induct (rt-position-induction start chars))))

(defthm rt-suffix-at-zero
  (equal (rt-suffix text 0) (coerce text 'list))
  :hints (("Goal" :in-theory (enable rt-suffix))))

(defthm rt-suffix-at-next-position
  (implies (natp start)
           (equal (rt-suffix text (+ 1 start))
                  (cdr (rt-suffix text start))))
  :hints (("Goal" :use ((:instance rt-nthcdr-of-sum (count 1)
                                   (chars (coerce text 'list))))
           :in-theory (e/d (rt-suffix) (rt-nthcdr-of-sum)))))

(defthm rt-suffix-at-two-positions
  (implies (natp start)
           (equal (rt-suffix text (+ 2 start))
                  (cddr (rt-suffix text start))))
  :hints (("Goal"
           :use (rt-suffix-at-next-position
                 (:instance rt-suffix-at-next-position (start (+ 1 start))))
           :in-theory (disable rt-suffix-at-next-position))))


(defthm rt-nthcdr-of-prefix
  (equal (nthcdr (len prefix) (append prefix suffix)) suffix)
  :hints (("Goal" :induct (len prefix))))

(defthm rt-suffix-after-prefix
  (implies (and (natp start)
                (equal (rt-suffix text start) (append prefix rest)))
           (equal (rt-suffix text (+ start (len prefix))) rest))
  :rule-classes nil
  :hints (("Goal" :use ((:instance rt-nthcdr-of-sum (count (len prefix))
                                   (chars (coerce text 'list))))
           :in-theory (e/d (rt-suffix) (rt-nthcdr-of-sum)))))

(local
 (defthm rt-char-at-nthcdr
   (equal (nth start chars) (car (nthcdr start chars)))
   :hints (("Goal" :induct (rt-position-induction start chars)))))

(defthm rt-char-at
  (equal (char text start) (car (rt-suffix text start)))
  :hints (("Goal" :in-theory (enable rt-suffix char))))

(defthm rt-byte-at
  (implies (and (natp start) (integerp end))
           (equal (boymoo-checker::text-byte text start end)
                  (if (< start end)
                      (char-code (car (rt-suffix text start)))
                    -1)))
  :hints (("Goal" :in-theory (enable boymoo-checker::text-byte))))

(defthm rt-take-of-prefix
  (implies (true-listp prefix)
           (equal (take (len prefix) (append prefix rest)) prefix))
  :hints (("Goal" :induct (len prefix))))

(defthm rt-add-subtract
  (implies (acl2-numberp n)
           (equal (+ start (- start) n) n))
  :hints (("Goal" :use ((:instance associativity-of-+
                                   (x start) (y (- start)) (z n))))))

(defthm rt-subseq-of-prefix
  (implies (and (stringp text) (natp start) (character-listp prefix)
                (equal (rt-suffix text start) (append prefix rest)))
           (equal (subseq text start (+ start (len prefix)))
                  (coerce prefix 'string)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable subseq subseq-list rt-suffix))))

(in-theory (disable char boymoo-checker::text-byte))

(defthm rt-suffix-cons-properties
  (implies (equal (rt-suffix text start) (cons c rest))
           (and (equal (car (rt-suffix text start)) c)
                (equal (cdr (rt-suffix text start)) rest)))
  :rule-classes :forward-chaining)

(defthm rt-suffix-two-cons-properties
  (implies (equal (rt-suffix text start) (list* c d rest))
           (and (equal (cadr (rt-suffix text start)) d)
                (equal (cddr (rt-suffix text start)) rest)))
  :rule-classes :forward-chaining)

(defthm rt-backslash-code
  (implies (characterp c)
           (equal (equal (char-code c) 92) (equal c #\\)))
  :hints (("Goal" :use ((:instance rt-equal-char-codes (x c) (y #\\)))
           :in-theory (disable rt-equal-char-codes))))

; Read a delimited sequence starting after its opening delimiter. The
; caller may already hold some of the decoded characters in reverse.
(local
 (defun rt-escape-induction (text start chars delimiter reversed)
   (if (consp chars)
       (rt-escape-induction text
                            (+ start (len (rt-escaped-char (car chars) delimiter)))
                            (cdr chars) delimiter (cons (car chars) reversed))
     (list text start reversed))))

(defthm rt-read-escaped-text
  (implies (and (natp start) (integerp end)
                (character-listp chars) (characterp delimiter)
                (not (equal delimiter #\\))
                (equal (rt-suffix text start)
                       (append (rt-escaped-text chars delimiter)
                               (cons delimiter rest)))
                (< (+ start (len (rt-escaped-text chars delimiter))) end))
           (equal (boymoo-checker::read-escaped-text
                   text start end (char-code delimiter) reversed)
                  (cons (coerce (revappend reversed chars) 'string)
                        (+ 1 start (len (rt-escaped-text chars delimiter))))))
  :rule-classes nil
  :hints (("Goal" :induct (rt-escape-induction text start chars delimiter reversed)
           :in-theory (disable boymoo-checker::read-escaped-text))
          ("Subgoal *1/2"
           :expand ((boymoo-checker::read-escaped-text
                     text start end (char-code delimiter) reversed)))
          ("Subgoal *1/1"
           :expand ((boymoo-checker::read-escaped-text
                     text start end (char-code delimiter) reversed)))))

(local
 (defun rt-span-induction (start chars)
   (if (consp chars)
       (rt-span-induction (1+ start) (cdr chars))
     start)))

(defthm rt-end-of-plain-part-at-bound
  (implies (and (natp start) (character-listp chars)
                (equal (rt-suffix text start) (append chars rest)))
           (equal (equal (boymoo-checker::end-of-plain-part
                          text start (+ start (len chars)))
                         (+ start (len chars)))
                  (rt-all-plain-p chars)))
  :rule-classes nil
  :hints (("Goal" :induct (rt-span-induction start chars)
           :in-theory (disable boymoo-checker::end-of-plain-part))
          ("Subgoal *1/2" :expand ((:free (end)
                              (boymoo-checker::end-of-plain-part text start end))))
          ("Subgoal *1/1" :expand ((:free (end)
                              (boymoo-checker::end-of-plain-part text start end))))))

(defthm rt-len-is-zero
  (equal (equal (len chars) 0) (not (consp chars))))

(defthm rt-plain-part-p
  (implies (stringp part)
           (equal (boymoo-checker::plain-part-p part)
                  (and (consp (coerce part 'list))
                       (rt-all-plain-p (coerce part 'list)))))
  :hints (("Goal" :use ((:instance rt-end-of-plain-part-at-bound
                                    (text part) (start 0)
                                    (chars (coerce part 'list)) (rest nil)))
           :in-theory (enable length))))

(defthm rt-end-of-plain-part-at-end
  (implies (natp end)
           (equal (boymoo-checker::end-of-plain-part text end end) end))
  :hints (("Goal" :expand ((boymoo-checker::end-of-plain-part text end end)))))

(defthm rt-end-of-plain-part-of-prefix
  (implies (and (natp start) (integerp end)
                (character-listp chars) (rt-all-plain-p chars)
                (equal (rt-suffix text start) (append chars rest))
                (<= (+ start (len chars)) end)
                (or (equal (+ start (len chars)) end)
                    (and (consp rest) (characterp (car rest))
                         (not (rt-plain-char-p (car rest))))))
           (equal (boymoo-checker::end-of-plain-part text start end)
                  (+ start (len chars))))
  :rule-classes nil
  :hints (("Goal" :induct (rt-span-induction start chars)
           :in-theory (disable boymoo-checker::end-of-plain-part))
          ("Subgoal *1/2"
           :expand ((boymoo-checker::end-of-plain-part text start end)))
          ("Subgoal *1/1"
           :expand ((boymoo-checker::end-of-plain-part text start end)))))

(in-theory (disable boymoo-checker::end-of-plain-part
                    boymoo-checker::plain-part-p
                    boymoo-checker::read-escaped-text))

; The initial unescaped run of the string and the remaining data.
(defun rt-unescaped-prefix (chars delimiter)
  (if (and (consp chars)
           (not (equal (car chars) delimiter))
           (not (equal (car chars) #\\)))
      (cons (car chars) (rt-unescaped-prefix (cdr chars) delimiter))
    nil))

(defun rt-escaped-suffix (chars delimiter)
  (if (and (consp chars)
           (not (equal (car chars) delimiter))
           (not (equal (car chars) #\\)))
      (rt-escaped-suffix (cdr chars) delimiter)
    chars))

(defthm rt-unescaped-and-escaped-data
  (implies (true-listp chars)
           (equal (append (rt-unescaped-prefix chars delimiter)
                          (rt-escaped-suffix chars delimiter))
                  chars))
  :hints (("Goal" :induct (rt-unescaped-prefix chars delimiter))))

(defthm rt-escaped-text-split
  (equal (rt-escaped-text chars delimiter)
         (append (rt-unescaped-prefix chars delimiter)
                 (rt-escaped-text (rt-escaped-suffix chars delimiter) delimiter)))
  :rule-classes nil
  :hints (("Goal" :induct (rt-unescaped-prefix chars delimiter))))

(defthm rt-split-character-lists
  (implies (character-listp chars)
           (and (character-listp (rt-unescaped-prefix chars delimiter))
                (character-listp (rt-escaped-suffix chars delimiter))))
  :hints (("Goal" :induct (rt-unescaped-prefix chars delimiter))))

(local
 (defun rt-unescaped-induction (start chars delimiter)
   (if (and (consp chars)
            (not (equal (car chars) delimiter))
            (not (equal (car chars) #\\)))
       (rt-unescaped-induction (1+ start) (cdr chars) delimiter)
     start)))

(local
 (defthm rt-first-escape
   (implies (and (consp (rt-escaped-suffix chars delimiter))
                 (not (equal delimiter #\\)))
            (equal (car (rt-escaped-text (rt-escaped-suffix chars delimiter)
                                         delimiter))
                   #\\))
   :hints (("Goal" :induct (rt-escaped-suffix chars delimiter)))))

(defthm rt-end-of-unescaped-printed-text
  (implies (and (natp start) (integerp end)
                (character-listp chars) (characterp delimiter)
                (not (equal delimiter #\\))
                (equal (rt-suffix text start)
                       (append (rt-escaped-text chars delimiter)
                               (cons delimiter rest)))
                (< (+ start (len (rt-escaped-text chars delimiter))) end))
           (equal (boymoo-checker::end-of-unescaped-text
                   text start end (char-code delimiter))
                  (+ start (len (rt-unescaped-prefix chars delimiter)))))
  :rule-classes nil
  :hints (("Goal" :induct (rt-unescaped-induction start chars delimiter)
           :in-theory (disable boymoo-checker::end-of-unescaped-text char))
          ("Subgoal *1/2"
           :expand ((boymoo-checker::end-of-unescaped-text
                     text start end (char-code delimiter))))
          ("Subgoal *1/1"
           :expand ((boymoo-checker::end-of-unescaped-text
                     text start end (char-code delimiter))))))

(in-theory (disable boymoo-checker::end-of-unescaped-text))

(defthm rt-escaped-suffix-delimiter
  (implies (and (true-listp chars) (not (equal delimiter #\\)))
           (equal (car (append (rt-escaped-text (rt-escaped-suffix chars delimiter)
                                               delimiter)
                               (cons delimiter rest)))
                  (if (consp (rt-escaped-suffix chars delimiter))
                      #\\
                    delimiter)))
  :hints (("Goal" :induct (rt-escaped-suffix chars delimiter))))

(local
 (defthm rt-unescaped-prefix-is-all-when-no-escapes
   (implies (and (true-listp chars)
                 (not (consp (rt-escaped-suffix chars delimiter))))
            (equal (rt-unescaped-prefix chars delimiter) chars))
   :hints (("Goal" :induct (rt-escaped-suffix chars delimiter)))))

(defthm rt-car-of-known-suffix
  (implies (equal (rt-suffix text start) suffix)
           (equal (car (rt-suffix text start)) (car suffix)))
  :rule-classes nil)

(defthm rt-escaped-text-of-atom
  (implies (not (consp chars)) (equal (rt-escaped-text chars delimiter) nil)))

(defthm rt-read-delimited-text
  (implies (and (stringp text) (natp start) (integerp end)
                (character-listp chars) (characterp delimiter)
                (not (equal delimiter #\\))
                (equal (rt-suffix text start)
                       (append (rt-escaped-text chars delimiter)
                               (cons delimiter rest)))
                (< (+ start (len (rt-escaped-text chars delimiter))) end))
           (equal (boymoo-checker::read-delimited-text
                   text start end (char-code delimiter))
                  (cons (coerce chars 'string)
                        (+ 1 start (len (rt-escaped-text chars delimiter))))))
  :rule-classes nil
  :hints (("Goal"
           :use (rt-escaped-text-split rt-end-of-unescaped-printed-text
                 (:instance rt-subseq-of-prefix
                            (prefix (rt-unescaped-prefix chars delimiter))
                            (rest (append (rt-escaped-text
                                           (rt-escaped-suffix chars delimiter) delimiter)
                                          (cons delimiter rest))))
                 (:instance rt-suffix-after-prefix
                            (prefix (rt-unescaped-prefix chars delimiter))
                            (rest (append (rt-escaped-text
                                           (rt-escaped-suffix chars delimiter) delimiter)
                                          (cons delimiter rest))))
                 (:instance rt-car-of-known-suffix
                            (start (+ start (len (rt-unescaped-prefix chars delimiter))))
                            (suffix (append (rt-escaped-text
                                             (rt-escaped-suffix chars delimiter) delimiter)
                                            (cons delimiter rest))))
                 (:instance rt-read-escaped-text
                            (start (+ start (len (rt-unescaped-prefix chars delimiter))))
                            (chars (rt-escaped-suffix chars delimiter))
                            (reversed (revappend (rt-unescaped-prefix chars delimiter) nil))))
           :do-not-induct t
           :in-theory (disable subseq rt-escaped-text rt-unescaped-prefix
                               rt-escaped-suffix))))

(in-theory (disable boymoo-checker::read-delimited-text))

(defthm rt-part-text-characters
  (implies (character-listp chars)
           (character-listp (rt-part-text chars)))
  :hints (("Goal" :in-theory (enable rt-part-text))))

(defthm rt-part-text-nonempty
  (consp (rt-part-text chars))
  :hints (("Goal" :in-theory (enable rt-part-text))))

(defthm rt-plain-run-starts-without-a-bar
  (implies (rt-all-plain-p chars) (not (equal (car chars) #\|)))
  :hints (("Goal" :in-theory (enable rt-plain-char-p))))

(defthm rt-bar-code
  (implies (characterp c)
           (equal (equal (char-code c) 124) (equal c #\|)))
  :hints (("Goal" :use ((:instance rt-equal-char-codes (x c) (y #\|)))
           :in-theory (disable rt-equal-char-codes))))

(defthm rt-read-printed-symbol-part
  (let* ((printed (rt-part-text chars))
         (stop (+ start (len printed))))
    (implies (and (stringp text) (natp start) (integerp end)
                  (character-listp chars)
                  (equal (rt-suffix text start) (append printed rest))
                  (<= stop end)
                  (or (equal stop end)
                      (and (consp rest) (characterp (car rest))
                           (not (rt-plain-char-p (car rest))))))
             (equal (boymoo-checker::read-symbol-part text start end)
                    (cons (coerce chars 'string) stop))))
  :rule-classes nil
  :hints (("Goal"
           :use (rt-end-of-plain-part-of-prefix
                 (:instance rt-subseq-of-prefix (prefix chars))
                 (:instance rt-read-delimited-text
                            (start (1+ start)) (delimiter #\|)))
           :in-theory (e/d (rt-part-text) (subseq rt-escaped-text))
           :do-not-induct t)))

(in-theory (disable boymoo-checker::read-symbol-part))

(local
 (defthm rt-length-of-nthcdr
   (implies (natp start)
            (equal (len (nthcdr start chars)) (nfix (- (len chars) start))))
   :hints (("Goal" :induct (nthcdr start chars)))))

(defthm rt-length-of-suffix
  (implies (and (stringp text) (natp start))
           (equal (len (rt-suffix text start)) (nfix (- (length text) start))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable rt-suffix length))))

(defund rt-text-span (text start stop)
  (take (- stop start) (rt-suffix text start)))

(defthm rt-text-span-at-one-position
  (equal (rt-text-span text start start) nil)
  :hints (("Goal" :in-theory (enable rt-text-span))))

(defthm rt-text-span-over-next-character
  (implies (and (natp start) (integerp stop) (< start stop))
           (equal (rt-text-span text start stop)
                  (cons (car (rt-suffix text start)) (rt-text-span text (1+ start) stop))))
  :hints (("Goal" :in-theory (enable rt-text-span))))

(defthmd rt-native-subseq-is-the-text-span
  (implies (and (stringp text) (natp start) (integerp stop) (<= start stop))
           (equal (subseq text start stop) (coerce (rt-text-span text start stop) 'string)))
  :hints (("Goal" :in-theory (enable rt-text-span subseq subseq-list rt-suffix))))
