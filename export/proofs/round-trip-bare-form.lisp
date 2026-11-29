; One form written for a current package reads as its word and data.

(in-package "ACL2")

(include-book "round-trip-bare-packages")

(defund rt-atom-text-in (witness x)
  (if (and (symbolp x) (bm-bare-symbol-p witness x))
      (rt-part-text (coerce (symbol-name x) 'list))
    (rt-atom-text x)))

(mutual-recursion
 (defun rt-object-text-in (witness x rest)
   (if (consp x)
       (cons #\( (rt-object-text-in witness (car x)
                                      (rt-tail-text-in witness (cdr x) rest)))
     (append (rt-atom-text-in witness x) rest)))
 (defun rt-tail-text-in (witness x rest)
   (cond ((consp x)
          (cons #\Space (rt-object-text-in witness (car x)
                                           (rt-tail-text-in witness (cdr x) rest))))
         ((null x) (cons #\) rest))
         (t (list* #\Space #\. #\Space
                   (append (rt-atom-text-in witness x) (cons #\) rest)))))))

(defun rt-arguments-text-in (witness args rest)
  (if (consp args)
      (cons #\Space (rt-object-text-in witness (car args)
                                       (rt-arguments-text-in witness (cdr args) rest)))
    rest))

; Undo the accumulator reversal so that each piece of the form has its
; text in the order consumed by the reader.
(local
 (defthm rt-print-atom-in
   (implies (and (rt-format-datum-p x) (not (consp x)))
            (equal (bm-atom-in witness x acc)
                   (revappend (rt-atom-text-in witness x) acc)))
   :hints (("Goal" :in-theory (e/d (rt-atom-text-in)
                                   (bm-bare-symbol-p bm-obj rt-format-datum-p))))))

(local
 (defun rt-printer-in-induction (tailp witness x acc rest)
   (if (consp x)
       (let ((start (cons (if tailp #\Space #\() acc)))
         (list (rt-printer-in-induction nil witness (car x) start
                                        (rt-tail-text-in witness (cdr x) rest))
               (rt-printer-in-induction t witness (cdr x)
                                        (bm-obj-in witness (car x) start) rest)))
     (list tailp x acc rest))))

(local
 (defthm rt-printer-in-writes-forward-text
   (implies (rt-format-datum-p x)
            (if tailp
                (equal (revappend (bm-tail-in witness x acc) rest)
                       (revappend acc (rt-tail-text-in witness x rest)))
              (equal (revappend (bm-obj-in witness x acc) rest)
                     (revappend acc (rt-object-text-in witness x rest)))))
   :rule-classes nil
   :hints (("Goal" :induct (rt-printer-in-induction tailp witness x acc rest)
            :expand ((bm-obj-in witness x acc) (bm-tail-in witness x acc)
                     (rt-object-text-in witness x rest) (rt-tail-text-in witness x rest))
            :in-theory (disable bm-atom-in bm-obj-in bm-tail-in
                                rt-object-text-in rt-tail-text-in)))))

(local
 (defthm rt-print-in-arguments-in-order
   (implies (rt-format-datum-p args)
            (equal (revappend (bm-args-in witness args acc) rest)
                   (revappend acc (rt-arguments-text-in witness args rest))))
   :hints (("Goal" :induct (bm-args-in witness args acc)
            :in-theory (disable bm-obj-in rt-object-text-in))
           ("Subgoal *1/2"
            :use ((:instance rt-printer-in-writes-forward-text
                             (tailp nil) (x (car args))
                             (acc (cons #\Space acc))
                             (rest (rt-arguments-text-in witness (cdr args) rest))))))))

(local
 (defthm rt-bm-form-in-reverses-characters
   (implies (stringp word)
            (equal (coerce (bm-form-in pkg word args) 'list)
                   (revappend (bm-args-in (pkg-witness pkg) args
                                          (revappend (coerce word 'list) '(#\()))
                              '(#\)))))
   :hints (("Goal" :use ((:instance bm-args-in-preserves-characters
                                    (witness (pkg-witness pkg))
                                    (acc (revappend (coerce word 'list) '(#\()))))
            :in-theory (disable bm-args-in bm-args-in-preserves-characters
                                rt-print-in-arguments-in-order)))))

(defthm rt-bm-form-in-characters
  (implies (and (stringp word) (rt-format-datum-p args))
           (equal (coerce (bm-form-in pkg word args) 'list)
                  (cons #\( (append (coerce word 'list)
                                    (rt-arguments-text-in
                                     (pkg-witness pkg) args '(#\)))))))
  :hints (("Goal" :in-theory (disable bm-form-in bm-args-in rt-arguments-text-in))))

; Each atom is scanned either by the bare-symbol rule or by the rule
; for its canonical text.
(local
 (defthm rt-lex-atom-of-text-in
   (implies (and (stringp pkg)
                 (rt-format-datum-p x) (not (consp x))
                 (rt-written-symbols-readable-in-p pkg x pkgs)
                 (rt-atom-boundary-p rest))
            (equal (boymoo::lex-atom
                    (append (rt-atom-text-in (pkg-witness pkg) x) rest)
                    pkgs (rt-current-package pkg))
                   (cons (rt-datum-form x) rest)))
   :hints (("Goal" :in-theory (e/d (rt-atom-text-in)
                                   (bm-bare-name-p rt-bare-name-selects-readable-text
                                    rt-datum-form rt-format-datum-p))))))

(local
 (defthm rt-reader-whitespace-cannot-start-atom
   (implies (boymoo::space-char-p (car cs))
            (not (boymoo::lex-atom cs pkgs cur)))
   :hints (("Goal" :in-theory (enable boymoo::space-char-p boymoo::lex-atom)))))

(local
 (defthm rt-atom-in-starts-with-data
   (implies (and (stringp pkg)
                 (rt-format-datum-p x) (not (consp x))
                 (rt-written-symbols-readable-in-p pkg x pkgs)
                 (rt-atom-boundary-p rest))
            (let ((cs (append (rt-atom-text-in (pkg-witness pkg) x) rest)))
              (and (not (equal (car cs) #\())
                   (not (boymoo::space-char-p (car cs)))
                   (not (boymoo::lone-dot-p cs)))))
   :hints (("Goal"
            :use (rt-lex-atom-of-text-in
                  (:instance rt-lex-atom-refuses-open-parenthesis
                             (cs (append (rt-atom-text-in (pkg-witness pkg) x) rest))
                             (cur (rt-current-package pkg)))
                  (:instance rt-reader-whitespace-cannot-start-atom
                             (cs (append (rt-atom-text-in (pkg-witness pkg) x) rest))
                             (cur (rt-current-package pkg)))
                  (:instance rt-lone-dot-is-not-an-atom
                             (cs (append (rt-atom-text-in (pkg-witness pkg) x) rest))
                             (cur (rt-current-package pkg))))
            :in-theory (disable rt-datum-form rt-lex-atom-of-text-in
                                rt-lex-atom-refuses-open-parenthesis
                                rt-reader-whitespace-cannot-start-atom
                                rt-lone-dot-is-not-an-atom boymoo::lone-dot-p
                                boymoo::space-char-p)
            :do-not-induct t))))

(local
 (defthm rt-object-in-starts-with-data
   (implies (and (stringp pkg) (rt-format-datum-p x)
                 (rt-written-symbols-readable-in-p pkg x pkgs)
                 (rt-atom-boundary-p rest))
            (let ((cs (rt-object-text-in (pkg-witness pkg) x rest)))
              (and (not (boymoo::space-char-p (car cs)))
                   (not (boymoo::lone-dot-p cs)))))
   :hints (("Goal" :expand ((rt-object-text-in (pkg-witness pkg) x rest))
            :use rt-atom-in-starts-with-data
            :in-theory (disable rt-atom-in-starts-with-data rt-atom-boundary-p)))))

(local
 (defthm rt-tail-in-has-atom-boundary
   (rt-atom-boundary-p (rt-tail-text-in witness x rest))
   :hints (("Goal" :in-theory (enable rt-atom-boundary-p)
            :expand ((rt-tail-text-in witness x rest))))))

(local
 (defthm rt-arguments-in-have-atom-boundary
   (implies (rt-atom-boundary-p rest)
            (rt-atom-boundary-p (rt-arguments-text-in witness args rest)))
   :hints (("Goal" :in-theory (enable rt-atom-boundary-p)))))

; A frame of the parser's stack holds the reversed elements of an open
; list or of the outer form. Opening, closing and spacing are independent
; of the current package.
(local (in-theory (disable boymoo::parse-loop)))

(local
 (defthm rt-open-in-list
   (equal (boymoo::parse-loop (cons #\( rest) stack t pkgs cur)
          (boymoo::parse-loop rest (cons nil stack) t pkgs cur))
   :hints (("Goal" :expand ((boymoo::parse-loop (cons #\( rest) stack t pkgs cur))))))

(local
 (defthm rt-close-in-list
   (implies (consp (cdr stack))
            (equal (boymoo::parse-loop (cons #\) rest) stack nil pkgs cur)
                   (boymoo::parse-loop
                    rest
                    (cons (cons (revappend (car stack) nil) (cadr stack))
                          (cddr stack))
                    nil pkgs cur)))
   :hints (("Goal" :expand ((boymoo::parse-loop (cons #\) rest) stack nil pkgs cur))))))

(local
 (defthm rt-skip-in-one-space
   (implies (not (boymoo::space-char-p (car rest)))
            (equal (boymoo::skip-space (cons #\Space rest) nil) rest))
   :hints (("Goal" :expand ((boymoo::skip-space (cons #\Space rest) nil)
                            (boymoo::skip-space rest nil))
            :in-theory (enable boymoo::space-char-p)))))

(local
 (defthm rt-space-in-before-element
   (implies (and (not (boymoo::space-char-p (car rest)))
                 (not (boymoo::lone-dot-p rest)))
            (equal (boymoo::parse-loop (cons #\Space rest) stack nil pkgs cur)
                   (boymoo::parse-loop rest stack t pkgs cur)))
   :hints (("Goal" :expand ((boymoo::parse-loop (cons #\Space rest) stack nil pkgs cur))
            :in-theory (e/d (boymoo::space-char-p)
                            (boymoo::lone-dot-p boymoo::skip-space))))))

(local
 (defthm rt-parse-in-after-atom
   (implies (and (stringp pkg)
                 (rt-format-datum-p x) (not (consp x))
                 (rt-written-symbols-readable-in-p pkg x pkgs)
                 (rt-atom-boundary-p rest))
            (let ((cur (rt-current-package pkg))
                  (cs (append (rt-atom-text-in (pkg-witness pkg) x) rest)))
              (equal (boymoo::parse-loop cs stack t pkgs cur)
                     (boymoo::parse-loop
                      rest (cons (cons (rt-datum-form x) (car stack)) (cdr stack))
                      nil pkgs cur))))
   :hints (("Goal" :use rt-atom-in-starts-with-data
            :expand ((boymoo::parse-loop
                      (append (rt-atom-text-in (pkg-witness pkg) x) rest)
                      stack t pkgs (rt-current-package pkg)))
            :in-theory (disable rt-datum-form rt-written-symbols-readable-in-p
                                rt-atom-in-starts-with-data)))))

(local
 (defthm rt-nonnil-datum-in-has-nonnil-form
   (implies (rt-format-datum-p x)
            (iff (rt-datum-form x) x))
   :hints (("Goal" :use ((:instance rt-datum-form-injective (y nil)))
            :in-theory (disable rt-datum-form rt-datum-form-injective)))))

(local
 (defthm rt-close-in-dotted-list
   (implies (and (stringp pkg) (consp (cdr stack))
                 (rt-format-datum-p x) (not (consp x)) x
                 (rt-written-symbols-readable-in-p pkg x pkgs))
            (let ((cur (rt-current-package pkg))
                  (cs (list* #\Space #\. #\Space
                             (append (rt-atom-text-in (pkg-witness pkg) x)
                                     (cons #\) rest)))))
              (equal (boymoo::parse-loop cs stack nil pkgs cur)
                     (boymoo::parse-loop
                      rest
                      (cons (cons (revappend (car stack) (rt-datum-form x))
                                  (cadr stack))
                            (cddr stack))
                      nil pkgs cur))))
   :hints (("Goal"
            :use ((:instance rt-atom-in-starts-with-data (rest (cons #\) rest))))
            :expand ((boymoo::parse-loop
                      (list* #\Space #\. #\Space
                             (append (rt-atom-text-in (pkg-witness pkg) x)
                                     (cons #\) rest)))
                      stack nil pkgs (rt-current-package pkg)))
            :in-theory (e/d (rt-atom-boundary-p boymoo::lone-dot-p boymoo::space-char-p)
                            (rt-datum-form boymoo::skip-space
                             rt-written-symbols-readable-in-p
                             rt-atom-in-starts-with-data))))))

; Descend through a printed object and the tail of its open list.
(local
 (defun rt-parser-in-induction (pkg tailp x rest stack)
   (if (consp x)
       (let ((frame (if tailp stack (cons nil stack))))
         (list (rt-parser-in-induction pkg nil (car x)
                                       (rt-tail-text-in (pkg-witness pkg) (cdr x) rest)
                                       frame)
               (rt-parser-in-induction pkg t (cdr x) rest
                                       (cons (cons (rt-datum-form (car x)) (car frame))
                                             (cdr frame)))))
     (list tailp rest stack))))

(local
 (defthm rt-parser-in-advances-through-object-and-tail
   (implies (and (stringp pkg) (rt-format-datum-p x))
            (let ((cur (rt-current-package pkg))
                  (witness (pkg-witness pkg)))
              (if tailp
                  (implies (and (consp (cdr stack))
                                (or (null x) (rt-written-symbols-readable-in-p pkg x pkgs)))
                           (equal (boymoo::parse-loop
                                   (rt-tail-text-in witness x rest) stack nil pkgs cur)
                                  (boymoo::parse-loop
                                   rest
                                   (cons (cons (revappend (car stack) (rt-datum-form x))
                                               (cadr stack))
                                         (cddr stack))
                                   nil pkgs cur)))
                (implies (and (consp stack)
                              (rt-written-symbols-readable-in-p pkg x pkgs)
                              (rt-atom-boundary-p rest))
                         (equal (boymoo::parse-loop
                                 (rt-object-text-in witness x rest) stack t pkgs cur)
                                (boymoo::parse-loop
                                 rest
                                 (cons (cons (rt-datum-form x) (car stack)) (cdr stack))
                                 nil pkgs cur))))))
   :rule-classes nil
   :hints (("Goal" :induct (rt-parser-in-induction pkg tailp x rest stack)
            :in-theory (disable rt-atom-boundary-p rt-object-text-in rt-tail-text-in
                                bm-bare-symbol-p)
            :expand ((rt-object-text-in (pkg-witness pkg) x rest)
                     (rt-tail-text-in (pkg-witness pkg) x rest))))))

(local
 (defthm rt-parse-in-object
   (implies (and (stringp pkg) (rt-format-datum-p x)
                 (rt-written-symbols-readable-in-p pkg x pkgs)
                 (consp stack) (rt-atom-boundary-p rest))
            (let ((cur (rt-current-package pkg)))
              (equal (boymoo::parse-loop
                      (rt-object-text-in (pkg-witness pkg) x rest) stack t pkgs cur)
                     (boymoo::parse-loop
                      rest (cons (cons (rt-datum-form x) (car stack)) (cdr stack))
                      nil pkgs cur))))
   :hints (("Goal" :use ((:instance rt-parser-in-advances-through-object-and-tail
                                     (tailp nil)))
            :in-theory (disable rt-object-text-in)))))

(local
 (defun rt-arguments-in-parser-induction (args stack)
   (if (consp args)
       (rt-arguments-in-parser-induction
        (cdr args) (cons (cons (rt-datum-form (car args)) (car stack)) (cdr stack)))
     stack)))

(local
 (defthm rt-parse-in-arguments
   (implies (and (stringp pkg) (rt-format-datum-p args) (consp stack)
                 (or (null args) (rt-written-symbols-readable-in-p pkg args pkgs))
                 (rt-atom-boundary-p rest))
            (let ((cur (rt-current-package pkg)))
              (equal (boymoo::parse-loop
                      (rt-arguments-text-in (pkg-witness pkg) args rest) stack nil pkgs cur)
                     (boymoo::parse-loop
                      rest (cons (revappend (rt-datum-form args) (car stack)) (cdr stack))
                      nil pkgs cur))))
   :hints (("Goal" :induct (rt-arguments-in-parser-induction args stack)
            :in-theory (disable rt-atom-boundary-p rt-object-text-in rt-tail-text-in
                                bm-bare-symbol-p)))))

(local
 (defthm rt-lex-in-print-word
   (implies (and (rt-word-chars-p cs) (not (rt-word-char-p (car rest))))
            (equal (boymoo::lex-word (append cs rest) acc)
                   (cons (revappend cs acc) rest)))
   :hints (("Goal" :induct (revappend cs acc)
            :in-theory (disable rt-equal-char-codes)))))

(local
 (defthm rt-boundary-after-word-in
   (implies (rt-atom-boundary-p rest)
            (not (rt-word-char-p (car rest))))
   :hints (("Goal" :in-theory (enable rt-atom-boundary-p)))))

(local
 (defthm rt-datum-form-of-true-list-in
   (implies (true-listp args)
            (true-listp (rt-datum-form args)))
   :rule-classes :type-prescription))

(local
 (defthm rt-close-in-form
   (implies (not (consp (cdr stack)))
            (equal (boymoo::parse-loop (cons #\) rest) stack nil pkgs cur)
                   (cons (revappend (car stack) nil) rest)))
   :hints (("Goal" :expand ((boymoo::parse-loop (cons #\) rest) stack nil pkgs cur))))))

; The lookup condition concerns only the symbols that the form writes.
(defthm rt-parse-printed-form-in-with-lookups
  (implies (and (stringp pkg) (not (equal pkg ""))
                (rt-word-p word) (rt-word-admitted-p word words)
                (true-listp args) (rt-format-datum-p args)
                (or (null args) (rt-written-symbols-readable-in-p pkg args pkgs)))
           (equal (boymoo::parse-form (coerce (bm-form-in pkg word args) 'list)
                                      words pkgs (rt-current-package pkg))
                  (cons (cdr (boymoo::pair-of (coerce word 'list) words))
                        (rt-datum-form args))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable bm-form-in boymoo::lex-word
                                     boymoo::pair-of rt-arguments-text-in
                                     rt-datum-form rt-written-symbols-readable-in-p)
           :use ((:instance rt-arguments-in-have-atom-boundary
                            (witness (pkg-witness pkg)) (rest '(#\))))))))

; Package declarations and the native imports supply the lookup
; conditions without references to the text the printer chooses.
(defthm rt-parse-printed-form-in
  (implies (and (rt-visible-current-package-p pkg pkgs)
                (rt-current-package-imports-agree-p pkg pkgs)
                (rt-word-p word) (rt-word-admitted-p word words)
                (true-listp args) (rt-format-datum-p args)
                (or (null args) (rt-declarations-cover-written-symbols-p args pkgs)))
           (equal (boymoo::parse-form (coerce (bm-form-in pkg word args) 'list)
                                      words pkgs (rt-current-package pkg))
                  (cons (cdr (boymoo::pair-of (coerce word 'list) words))
                        (rt-datum-form args))))
  :rule-classes nil
  :hints (("Goal" :use (rt-parse-printed-form-in-with-lookups
                        (:instance rt-declarations-supply-printed-symbol-lookups (x args)))
           :in-theory (e/d (rt-visible-current-package-p)
                           (bm-form-in boymoo::parse-form boymoo::pair-of boymoo::trie-get
                            rt-word-p rt-word-admitted-p rt-datum-form rt-format-datum-p
                            rt-declarations-cover-written-symbols-p
                            rt-written-symbols-readable-in-p)))))
