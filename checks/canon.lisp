; The text of a datum, as spec/formats.md defines it, written by ACL2.
; It is the one printer of the formats in this repository: the checks,
; the exporter, its read-back check and the tests of the runner all print
; with it, the scripts through checks/canon.lsp.  It is a book with no
; state, and it prints a form in one of two ways:
;
;   - (bm-form WORD ARGS) is the canonical text of the form whose word is
;     WORD and whose data are ARGS, without the line feed that follows
;     each form in canonical text, and (bm-obj X ACC) puts the canonical
;     text of the datum X, in reverse, before the characters ACC;
;   - (bm-form-in PKG WORD ARGS) is the text of the same form in a text
;     whose current package is PKG, a package that ACL2 holds and does not
;     hide: each symbol that can be written bare there is written bare
;     (BM-BARE-SYMBOL-P), and everything else is written as BM-FORM writes
;     it.  The exporter writes its files with it, after the statement
;     (in-package "ACL2").
;
; Its functions are in logic mode with verified guards.
;
; The text of every atom is ACL2's own, so that ACL2's reader reads the
; text as the same datum.  In a string only the double quote and the
; backslash are written after a backslash, and between bars only the bar
; and the backslash; every other character, whatever its code from 0 to
; 255, is written as its one byte.  A character is #\ followed by its one
; byte.  A string, a part between bars or a character may therefore hold
; a line feed, and so may the text of a form, which is one line of
; canonical text only when none of its atoms holds one.

(in-package "ACL2")

(logic)

; Every function below adds characters to ACC, a list of characters in
; reverse order.

(defun bm-plain-charp (c)
  (declare (xargs :guard (characterp c) :verify-guards t))
  (or (and (char<= #\A c) (char<= c #\Z))
      (and (char<= #\0 c) (char<= c #\9))
      (member c '(#\- #\+ #\* #\/ #\< #\= #\> #\! #\? #\$ #\% #\& #\_
                  #\^ #\~ #\. #\@))))

(defun bm-all-plain (chars)
  (declare (xargs :guard (character-listp chars) :verify-guards t))
  (or (endp chars)
      (and (bm-plain-charp (car chars))
           (bm-all-plain (cdr chars)))))

; The characters of a string or of a name between bars.  DELIM is the
; closing character, #\" or #\|.  It and the backslash are each written
; after a backslash; every other character is written as itself.

(defun bm-escaped (chars delim acc)
  (declare (xargs :guard (and (character-listp chars) (characterp delim)
                             (character-listp acc))
                  :verify-guards nil))
  (cond ((endp chars) acc)
        (t (let ((c (car chars)))
             (bm-escaped (cdr chars) delim
                         (if (or (eql c delim) (eql c #\\))
                             (list* c #\\ acc)
                           (cons c acc)))))))

; One part of a symbol: the name of its package, or its own name.

(defun bm-part (s acc)
  (declare (xargs :guard (and (stringp s) (character-listp acc))
                  :verify-guards nil))
  (let ((chars (coerce s 'list)))
    (if (and (consp chars) (bm-all-plain chars))
        (revappend chars acc)
      (cons #\| (bm-escaped chars #\| (cons #\| acc))))))

(defun bm-nat (n acc)
  (declare (xargs :guard (and (natp n) (character-listp acc))
                  :verify-guards nil))
  (revappend (explode-nonnegative-integer n 10 nil) acc))

(defun bm-int (i acc)
  (declare (xargs :guard (and (integerp i) (character-listp acc))
                  :verify-guards nil))
  (if (< i 0)
      (bm-nat (- i) (cons #\- acc))
    (bm-nat i acc)))

(defun bm-rat (r acc)
  (declare (xargs :guard (and (rationalp r) (character-listp acc))
                  :verify-guards nil))
  (if (integerp r)
      (bm-int r acc)
    (bm-nat (denominator r) (cons #\/ (bm-int (numerator r) acc)))))

(mutual-recursion

 (defun bm-obj (x acc)
   (declare (xargs :measure (* 2 (acl2-count x))
                   :guard (character-listp acc) :verify-guards nil))
   (cond ((consp x)
          (bm-tail (cdr x) (bm-obj (car x) (cons #\( acc))))
         ((rationalp x) (bm-rat x acc))
         ((complex-rationalp x)
          (cons #\) (bm-rat (imagpart x)
                            (cons #\Space
                                  (bm-rat (realpart x)
                                          (revappend '(#\# #\C #\()
                                                     acc))))))
         ((characterp x) (list* x #\\ #\# acc))
         ((stringp x)
          (cons #\" (bm-escaped (coerce x 'list) #\" (cons #\" acc))))
         ((symbolp x)
          (bm-part (symbol-name x)
                   (cons #\: (cons #\: (bm-part (symbol-package-name x)
                                                acc)))))
         ; The executable hard error has a guard. ILLEGAL calls it.
         (t (mbe :logic (er hard 'bm-obj "Not a datum of ACL2 Core: ~x0" x)
                 :exec (er hard? 'bm-obj "Not a datum of ACL2 Core: ~x0" x)))))

 (defun bm-tail (x acc)
   (declare (xargs :measure (+ 1 (* 2 (acl2-count x)))
                   :guard (character-listp acc)))
   (cond ((consp x)
          (bm-tail (cdr x) (bm-obj (car x) (cons #\Space acc))))
         ((null x) (cons #\) acc))
         (t (cons #\) (bm-obj x (revappend '(#\Space #\. #\Space)
                                           acc)))))))

(defun bm-args (args acc)
  (declare (xargs :guard (and (true-listp args) (character-listp acc))
                  :verify-guards nil))
  (cond ((endp args) acc)
        (t (bm-args (cdr args) (bm-obj (car args) (cons #\Space acc))))))

; A form: a word, which is a string of lower case letters and hyphens,
; and the data after it.

(defun bm-form (word args)
  (declare (xargs :guard (and (stringp word) (true-listp args))
                  :verify-guards nil))
  (coerce (reverse (cons #\) (bm-args args
                                      (revappend (coerce word 'list)
                                                 (list #\()))))
          'string))

(encapsulate
 ()

 ; Each printing step preserves a character-list accumulator.
 (verify-guards bm-escaped)
 (local (defthm bm-character-listp-escaped
          (implies (and (character-listp chars) (character-listp acc))
                   (character-listp (bm-escaped chars delim acc)))))

 (verify-guards bm-part)
 (local (defthm bm-character-listp-part
          (implies (character-listp acc)
                   (character-listp (bm-part s acc)))))
 (local (defthm bm-characterp-digit-to-char
          (characterp (digit-to-char n))))
 (local (defthm bm-character-listp-explode
          (implies (character-listp acc)
                   (character-listp (explode-nonnegative-integer n base acc)))
          :hints (("Goal" :in-theory (disable floor mod digit-to-char)))))
 (local (in-theory (disable explode-nonnegative-integer)))
 (verify-guards bm-nat)
 (verify-guards bm-int)
 (verify-guards bm-rat)
 (local (defthm bm-character-listp-rat
          (implies (character-listp acc)
                   (character-listp (bm-rat r acc)))))

 (local (defun bm-character-list-induction (tailp x acc)
          (declare (xargs :measure (+ (* 2 (acl2-count x)) (if tailp 1 0))))
          (cond ((consp x)
                 (let ((start (cons (if tailp #\Space #\() acc)))
                   (list (bm-character-list-induction nil (car x) start)
                         (bm-character-list-induction t (cdr x)
                                                      (bm-obj (car x) start)))))
                ((and tailp x)
                 (bm-character-list-induction nil x
                                              (revappend '(#\Space #\. #\Space) acc)))
                (t (list tailp acc)))))
 (local (defthm bm-object-and-tail-preserve-characters
          (implies (character-listp acc)
                   (if tailp
                       (character-listp (bm-tail x acc))
                     (character-listp (bm-obj x acc))))
          :rule-classes nil
          :hints (("Goal" :induct (bm-character-list-induction tailp x acc)
                   :in-theory (e/d (illegal) (bm-escaped bm-part bm-rat))
                   :expand ((bm-obj x acc) (bm-tail x acc))))))
 (local (defthm bm-character-listp-obj
          (implies (character-listp acc) (character-listp (bm-obj x acc)))
          :hints (("Goal" :use ((:instance bm-object-and-tail-preserve-characters
                                           (tailp nil)))))))
 (local (defthm bm-bad-datum-error-equals-illegal
          (equal (er hard 'bm-obj "Not a datum of ACL2 Core: ~x0" x)
                 (er hard? 'bm-obj "Not a datum of ACL2 Core: ~x0" x))
          :hints (("Goal" :in-theory (enable illegal)))))
 (verify-guards bm-obj
   :hints (("Goal" :in-theory (disable bm-escaped bm-part bm-rat))))

 (verify-guards bm-args)
 (local (defthm bm-character-listp-args
          (implies (character-listp acc)
                   (character-listp (bm-args args acc)))))
 (verify-guards bm-form
   :hints (("Goal" :use ((:instance bm-character-listp-args
                                    (acc (revappend (coerce word 'list)
                                                    (list #\()))))
                   :in-theory (disable bm-args bm-character-listp-args)))))

; A plain name cannot stand bare if it is made of dots or if it starts
; like a number and contains a digit. Names between bars can stand bare.

(defun bm-digit-charp (c)
  (declare (xargs :guard (characterp c)))
  (and (char<= #\0 c) (char<= c #\9)))

(defun bm-has-digit-p (cs)
  (declare (xargs :guard (character-listp cs)))
  (and (consp cs)
       (or (bm-digit-charp (car cs)) (bm-has-digit-p (cdr cs)))))

(defun bm-only-dots-p (cs)
  (declare (xargs :guard (character-listp cs)))
  (or (endp cs)
      (and (eql (car cs) #\.) (bm-only-dots-p (cdr cs)))))

(defun bm-bare-name-p (cs)
  (declare (xargs :guard (character-listp cs)))
  (if (and (consp cs) (bm-all-plain cs))
      (not (or (bm-only-dots-p cs)
               (and (or (bm-digit-charp (car cs))
                        (member (car cs) '(#\+ #\- #\. #\^ #\_)))
                    (bm-has-digit-p cs))))
    t))

; WITNESS names the current package. Interning consults that package's
; imports and gives an owned symbol when the name is absent from them.
(defun bm-bare-symbol-p (witness x)
  (declare (xargs :guard (and (symbolp witness) (symbolp x))))
  (and (bm-bare-name-p (coerce (symbol-name x) 'list))
       (eq (intern-in-package-of-symbol (symbol-name x) witness) x)))

(defun bm-atom-in (witness x acc)
  (declare (xargs :guard (and (symbolp witness) (character-listp acc))
                  :verify-guards nil))
  (if (and (symbolp x) (bm-bare-symbol-p witness x))
      (bm-part (symbol-name x) acc)
    (bm-obj x acc)))

(mutual-recursion
 (defun bm-obj-in (witness x acc)
   (declare (xargs :measure (acl2-count x)
                   :guard (and (symbolp witness) (character-listp acc))
                   :verify-guards nil))
   (if (consp x)
       (bm-tail-in witness (cdr x)
                   (bm-obj-in witness (car x) (cons #\( acc)))
     (bm-atom-in witness x acc)))
 (defun bm-tail-in (witness x acc)
   (declare (xargs :measure (acl2-count x)
                   :guard (and (symbolp witness) (character-listp acc))))
   (cond ((consp x)
          (bm-tail-in witness (cdr x)
                      (bm-obj-in witness (car x) (cons #\Space acc))))
         ((null x) (cons #\) acc))
         (t (cons #\) (bm-atom-in witness x (list* #\Space #\. #\Space acc)))))))

(defun bm-args-in (witness args acc)
  (declare (xargs :guard (and (symbolp witness) (true-listp args)
                             (character-listp acc))
                  :verify-guards nil))
  (if (endp args)
      acc
    (bm-args-in witness (cdr args)
                (bm-obj-in witness (car args) (cons #\Space acc)))))

; The text of a form read in the visible ACL2 package named by PKG.
(defun bm-form-in (pkg word args)
  (declare (xargs :guard (and (stringp pkg) (not (equal pkg ""))
                             (stringp word) (true-listp args))
                  :verify-guards nil))
  (coerce (reverse (cons #\) (bm-args-in (pkg-witness pkg) args
                                        (revappend (coerce word 'list)
                                                   (list #\()))))
          'string))

(encapsulate
 ()

 (local (defthm bm-in-escaped-preserves-characters
          (implies (and (character-listp cs) (character-listp acc))
                   (character-listp (bm-escaped cs delim acc)))))
 (local (defthm bm-in-part-preserves-characters
          (implies (character-listp acc)
                   (character-listp (bm-part s acc)))))
 (local (defthm bm-in-digits-preserve-characters
          (implies (character-listp acc)
                   (character-listp (explode-nonnegative-integer n base acc)))
          :hints (("Goal" :in-theory (disable floor mod digit-to-char)))))
 (local (defthm bm-in-rational-preserves-characters
          (implies (character-listp acc)
                   (character-listp (bm-rat r acc)))
          :hints (("Goal" :in-theory (disable explode-nonnegative-integer)))))
 (local (defthm bm-atom-in-preserves-characters
          (implies (and (not (consp x)) (character-listp acc))
                   (character-listp (bm-atom-in witness x acc)))
          :hints (("Goal" :expand ((bm-obj x acc))
                   :in-theory (e/d (illegal)
                                   (bm-part bm-rat bm-escaped bm-bare-symbol-p))))))
 (verify-guards bm-atom-in)

 (local (defun bm-in-character-list-induction (tailp witness x acc)
          (if (consp x)
              (let ((start (cons (if tailp #\Space #\() acc)))
                (list (bm-in-character-list-induction nil witness (car x) start)
                      (bm-in-character-list-induction
                       t witness (cdr x) (bm-obj-in witness (car x) start))))
            acc)))
 (local (defthm bm-obj-and-tail-in-preserve-characters
          (implies (character-listp acc)
                   (if tailp
                       (character-listp (bm-tail-in witness x acc))
                     (character-listp (bm-obj-in witness x acc))))
          :rule-classes nil
          :hints (("Goal" :induct (bm-in-character-list-induction tailp witness x acc)
                   :in-theory (disable bm-atom-in bm-obj-in bm-tail-in)
                   :expand ((bm-obj-in witness x acc) (bm-tail-in witness x acc))))))
 (local (defthm bm-obj-in-preserves-characters
          (implies (character-listp acc)
                   (character-listp (bm-obj-in witness x acc)))
          :hints (("Goal" :use ((:instance bm-obj-and-tail-in-preserve-characters
                                           (tailp nil)))
                   :in-theory (disable bm-obj-in)))))
 (verify-guards bm-obj-in
   :hints (("Goal" :in-theory (disable bm-atom-in bm-obj-in bm-tail-in))))

 (verify-guards bm-args-in)
 (defthm bm-args-in-preserves-characters
   (implies (character-listp acc)
            (character-listp (bm-args-in witness args acc)))
   :hints (("Goal" :in-theory (disable bm-obj-in))))
 (verify-guards bm-form-in
   :hints (("Goal" :use ((:instance bm-args-in-preserves-characters
                                    (witness (pkg-witness pkg))
                                    (acc (revappend (coerce word 'list)
                                                    (list #\()))))
                   :in-theory (disable bm-args-in bm-args-in-preserves-characters)))))
