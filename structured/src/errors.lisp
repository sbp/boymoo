; errors.lisp: the errors of the structured proof compiler, their
; classes, and the printing of terms in the language's syntax.
;
; An error is the list (:ERROR CLASS WHERE MESSAGE DETAILS CONTEXT).
; CLASS is one of the keywords of the classes below. WHERE is the byte
; offset in the structured text of the form that the error concerns, or
; NIL. MESSAGE is a string. DETAILS is a list of pairs (LABEL . DATUM),
; each printed after the message on its own line, the datum in the
; language's syntax; LABEL is a string. CONTEXT is NIL or
; (PROOF PATH LABEL): the name of the proof, lemma or termination form,
; the step's path as a string (structured/SPEC.md, section 13.2), and the
; step's label or NIL.
;
; The classes are those of structured/SPEC.md, section 13.1:
;
;   :SYNTAX         a form or token the language does not have
;   :NAME           an unknown function, fact, label or package; a label
;                   that is reserved, names a fact or repeats one
;   :PAIRING        a proof with no statement, two proofs of one
;                   statement, or a statement with no proof
;   :FIT            a step's clause is not included in its meaning, or a
;                   block's last sequent is not its goal
;   :JUSTIFICATION  no way of justifying the step applies
;   :AMBIGUOUS      an instance or a rewrite place is not unique
;   :CONDITION      a condition of a conditional equation is not discharged
;   :INDUCTION      the stated cases or hypotheses are not the scheme's
;   :BOUND          a step exceeded its count of match attempts
;   :BUDGET         a compiled entry would exceed the checker's room
;   :HOLE           a hole, reported like an error but not one

(in-package "BOYMOO-STRUCTURED")

(program)

; == Error records ==

; The error of CLASS at WHERE with MESSAGE and DETAILS.
(defun err-make (class where message details)
  (list :error class where message details nil))

; Whether X is an error.
(defun err-p (x)
  (if (consp x) (eq (car x) :error) nil))

(defun err-class (e) (car (cdr e)))
(defun err-where (e) (car (cdr (cdr e))))
(defun err-message (e) (car (cdr (cdr (cdr e)))))
(defun err-details (e) (car (cdr (cdr (cdr (cdr e))))))
(defun err-context (e) (car (cdr (cdr (cdr (cdr (cdr e)))))))

; The error E with WHERE set, when it has none.
(defun err-at (e where)
  (if (err-where e)
      e
    (list :error (err-class e) where (err-message e) (err-details e)
          (err-context e))))

; The error E with its context (PROOF PATH LABEL), when it has none.
(defun err-in (e proof path label)
  (if (err-context e)
      e
    (list :error (err-class e) (err-where e) (err-message e) (err-details e)
          (list proof path label))))

; The errors ES, each with WHERE and its context set where absent.
(defun err-all-in (es where proof path label)
  (if (consp es)
      (cons (err-in (err-at (car es) where) proof path label)
            (err-all-in (cdr es) where proof path label))
    nil))

; The name of an error class as the report prints it.
(defun err-class-name (class)
  (case class
    (:syntax "syntax")
    (:name "name")
    (:hole "hole")
    (:trace "trace")
    (:pairing "pairing")
    (:fit "fit")
    (:justification "justification")
    (:ambiguous "ambiguous")
    (:condition "condition")
    (:induction "induction")
    (:bound "bound")
    (:budget "budget")
    (:fault "fault")
    (otherwise "internal")))

; == Text ==

; The string of the characters CS.
(defun err-implode (cs)
  (coerce cs 'string))

; The decimal text of the integer N. The checker's DECIMAL-TEXT computes
; digits by subtraction, since FLOOR runs in time linear in the quotient.
(defun err-integer-text (n)
  (if (< n 0)
      (concatenate 'string "-" (boymoo-checker::decimal-text (- n)))
    (boymoo-checker::decimal-text n)))

; The one-based line of the byte offset WHERE in TEXT, counting from the
; byte offset START, at which the text begins.
(defun err-line-from (text pos where line)
  (if (< pos where)
      (err-line-from text (+ pos 1) where
                     (if (equal (char text pos) (code-char 10)) (+ line 1) line))
    line))

(defun err-line (text start where)
  (err-line-from text start where 1))

; == Printing data in the language's syntax ==
;
; Text is built as a list of characters in reverse order, which the
; printers extend, and turned into a string once at the end.

; ACC extended by the characters of the string S.
(defun err-push (s acc)
  (revappend (coerce s 'list) acc))

; Whether the characters CS of a symbol name can be written without bars
; in lower case: no lower-case letter, no character that ends or escapes
; a token, and not a number's spelling (a name of digits alone).
(defun err-plain-chars-p (cs)
  (if (consp cs)
      (let ((n (char-code (car cs))))
        (cond ((and (<= 97 n) (<= n 122)) nil)
              ((<= n 32) nil)
              ((< 126 n) nil)
              ((member n '(40 41 39 96 44 34 59 124 92 58)) nil)
              (t (err-plain-chars-p (cdr cs)))))
    t))

(defun err-digits-p (cs)
  (if (consp cs)
      (if (and (<= 48 (char-code (car cs))) (<= (char-code (car cs)) 57))
          (err-digits-p (cdr cs))
        nil)
    t))

; The characters CS with the letters A to Z in lower case.
(defun err-downcase-list (cs)
  (if (consp cs)
      (cons (let ((n (char-code (car cs))))
              (if (and (<= 65 n) (<= n 90)) (code-char (+ n 32)) (car cs)))
            (err-downcase-list (cdr cs)))
    nil))

; The characters CS with bars and backslashes escaped, after ACC.
(defun err-escape-chars (cs delimiter acc)
  (if (consp cs)
      (err-escape-chars (cdr cs) delimiter
                        (if (or (equal (car cs) delimiter) (equal (car cs) #\\))
                            (cons (car cs) (cons #\\ acc))
                          (cons (car cs) acc)))
    acc))

; ACC extended by NAME, a symbol or package name, as the language writes
; it.
(defun err-push-name (name acc)
  (let ((cs (coerce name 'list)))
    (if (and (consp cs) (err-plain-chars-p cs) (not (err-digits-p cs)))
        (revappend (err-downcase-list cs) acc)
      (cons #\| (err-escape-chars cs #\| (cons #\| acc))))))

; ACC extended by the symbol X: lower case where possible, with a
; package prefix outside ACL2 and COMMON-LISP and a colon for a keyword.
(defun err-push-symbol (x acc)
  (let ((pkg (k-symbol-package x))
        (name (k-symbol-name x)))
    (cond ((equal pkg "KEYWORD") (err-push-name name (cons #\: acc)))
          ((or (equal pkg "ACL2") (equal pkg "COMMON-LISP"))
           (err-push-name name acc))
          (t (err-push-name name (err-push "::" (err-push-name pkg acc)))))))

; The text of the symbol X.
(defun err-symbol-text (x)
  (coerce (revappend (err-push-symbol x nil) nil) 'string))

; ACC extended by the rational R.
(defun err-push-rational (r acc)
  (if (integerp r)
      (err-push (err-integer-text r) acc)
    (err-push (err-integer-text (denominator r))
              (cons #\/ (err-push (err-integer-text (numerator r)) acc)))))

; ACC extended by the character C, as #\C or by its name.
(defun err-push-character (c acc)
  (let ((n (char-code c)))
    (err-push (cond ((equal n 32) "Space")
                    ((equal n 10) "Newline")
                    ((equal n 9) "Tab")
                    ((equal n 12) "Page")
                    ((equal n 13) "Return")
                    ((equal n 127) "Rubout")
                    ((equal n 8) "Backspace")
                    ((equal n 0) "Null")
                    (t (coerce (list c) 'string)))
              (cons #\\ (cons #\# acc)))))

(mutual-recursion

; ACC extended by the datum X.
(defun err-push-datum (x acc)
  (cond ((symbolp x) (err-push-symbol x acc))
        ((rationalp x) (err-push-rational x acc))
        ((acl2-numberp x)
         (cons #\) (err-push-rational
                    (imagpart x)
                    (cons #\Space (err-push-rational
                                   (realpart x) (err-push "#c(" acc))))))
        ((stringp x)
         (cons #\" (err-escape-chars (coerce x 'list) #\" (cons #\" acc))))
        ((characterp x) (err-push-character x acc))
        ((and (eq (car x) 'quote) (consp (cdr x)) (null (cdr (cdr x))))
         (err-push-datum (car (cdr x)) (cons #\' acc)))
        (t (cons #\) (err-push-tail (cdr x)
                                    (err-push-datum (car x) (cons #\( acc)))))))

; ACC extended by the elements of the tail XS of a list, each after a
; space, and a dotted tail.
(defun err-push-tail (xs acc)
  (cond ((null xs) acc)
        ((consp xs)
         (err-push-tail (cdr xs) (err-push-datum (car xs) (cons #\Space acc))))
        (t (err-push-datum xs (err-push " . " acc)))))
)

; The text of the datum X.
(defun err-datum-text (x)
  (coerce (revappend (err-push-datum x nil) nil) 'string))

; == Terms in the language's syntax ==
;
; A translated term is printed as the author would write it, so that it
; can be pasted into a proof and translates back to the same term:
; integers, strings, T and NIL unquoted; BINARY-+ and BINARY-* as + and
; * of all the right-nested arguments; UNARY-- and UNARY-/ as - and /;
; (IF A B 'NIL) as AND of the right-nested conjuncts.

(defun err-call-of-p (x f n)
  (and (consp x) (eq (car x) f) (true-listp x) (equal (len (cdr x)) n)))

(mutual-recursion
(defun err-untranslate (x)
  (cond ((atom x) x)
        ((eq (car x) 'quote)
         (let ((c (car (cdr x))))
           (if (or (integerp c) (stringp c) (eq c t) (eq c nil)) c x)))
        ((consp (car x))
         (cons (car x) (err-untranslate-list (cdr x))))
        ((err-call-of-p x 'acl2::binary-+ 2)
         (cons '+ (err-untranslate-spine x 'acl2::binary-+)))
        ((err-call-of-p x 'acl2::binary-* 2)
         (cons '* (err-untranslate-spine x 'acl2::binary-*)))
        ((err-call-of-p x 'acl2::unary-- 1)
         (list '- (err-untranslate (car (cdr x)))))
        ((err-call-of-p x 'acl2::unary-/ 1)
         (list '/ (err-untranslate (car (cdr x)))))
        ((and (err-call-of-p x 'if 3) (equal (car (cdr (cdr (cdr x)))) ''nil))
         (cons 'and (err-untranslate-conjuncts x)))
        (t (cons (car x) (err-untranslate-list (cdr x))))))

(defun err-untranslate-list (xs)
  (if (consp xs)
      (cons (err-untranslate (car xs)) (err-untranslate-list (cdr xs)))
    xs))

; The arguments of the right-nested calls of F at X, untranslated.
(defun err-untranslate-spine (x f)
  (if (err-call-of-p x f 2)
      (cons (err-untranslate (car (cdr x)))
            (err-untranslate-spine (car (cdr (cdr x))) f))
    (list (err-untranslate x))))

; The conjuncts of the right-nested (IF A B 'NIL) at X, untranslated.
(defun err-untranslate-conjuncts (x)
  (if (and (err-call-of-p x 'if 3) (equal (car (cdr (cdr (cdr x)))) ''nil))
      (cons (err-untranslate (car (cdr x)))
            (err-untranslate-conjuncts (car (cdr (cdr x)))))
    (list (err-untranslate x))))
)

; X untranslated: a term, or a list of terms such as a clause.
(defun err-untranslate-any (x)
  (if (and (consp x) (consp (car x))
           (not (eq (car (car x)) 'lambda)))
      (err-untranslate-list x)
    (err-untranslate x)))

; == Reports ==
;
; A report is a line (structured/SPEC.md, section 13.2)
;
;   SOURCE:LINE: CLASS: PROOF PATH[ (LABEL)]: MESSAGE
;
; followed by one indented line per detail. An error without context is
; reported with - for PROOF and 0 for PATH.

; The text of the line feed.
(defun err-newline ()
  (coerce (list (code-char 10)) 'string))

; The detail lines of DETAILS, each ending in a line feed.
(defun err-detail-lines (details)
  (if (consp details)
      (concatenate 'string "  " (car (car details)) ": "
                   (err-datum-text (err-untranslate-any (cdr (car details))))
                   (err-newline)
                   (err-detail-lines (cdr details)))
    ""))

; The report of the error E, with SOURCE the name of the structured text
; and TEXT[START, ...) the text, for line numbers.
(defun err-report (e source text start)
  (let* ((context (err-context e))
         (proof (if context (car context) nil))
         (path (if context (car (cdr context)) "0"))
         (label (if context (car (cdr (cdr context))) nil)))
    (concatenate 'string
                 source ":"
                 (if (err-where e)
                     (err-integer-text (err-line text start (err-where e)))
                   "0")
                 ": " (err-class-name (err-class e)) ": "
                 (if proof (err-symbol-text proof) "-") " " path
                 (if label (concatenate 'string " (" (err-symbol-text label) ")") "")
                 ": " (err-message e) (err-newline)
                 (err-detail-lines (err-details e)))))

; The reports of the errors ES, in order.
(defun err-reports (es source text start)
  (if (consp es)
      (concatenate 'string (err-report (car es) source text start)
                   (err-reports (cdr es) source text start))
    ""))
