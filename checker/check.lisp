; Boymoo, the checker: the order of checking and the verdict
; (spec/formats.md, sections 5 to 9).
;
; (check-four GROUND LIBRARY STATEMENTS PROOFS LIBRARY-PROOFS) takes the
; bytes of spec/ground.txt and the four inputs as strings. It returns a
; list of the verdict without its line feed (spec/formats.md, section 9)
; and an explanation that is empty if every form was admitted.
; (check GROUND LIBRARY STATEMENTS PROOFS) uses empty library proofs.

(in-package "BOYMOO")

(include-book "admit")

; ---------------------------------------------------------------------------
; Words

(defun strings-p (xs)
  (declare (xargs :guard t))
  (if (consp xs)
      (and (stringp (car xs)) (strings-p (cdr xs)))
    (equal xs nil)))

(defun word-table (strings keywords)
  (declare (xargs :guard (and (strings-p strings)
                              (true-listp keywords))))
  (if (consp strings)
      (cons (cons (coerce (car strings) 'list) (car keywords))
            (word-table (cdr strings) (cdr keywords)))
    nil))

(defconst *ground-words*
  (word-table '("package" "specials" "primitive" "define" "clause")
              '(:package :specials :primitive :define :clause)))

(defconst *statement-words*
  (word-table '("package" "hidden-package" "define" "constrain" "choose"
                "theorem" "axiom" "reserve")
              '(:package :hidden-package :define :constrain :choose
                :theorem :axiom :reserve)))

(defconst *proof-words*
  (word-table '("define" "lemma" "choose" "theorem" "measure" "witness" "skip"
                "fact" "instantiate" "subsume" "cut" "substitute" "beta"
                "compute" "induct" "qed")
              '(:define :lemma :choose :theorem :measure :witness :skip
                :fact :instantiate :subsume :cut :substitute :beta
                :compute :induct :qed)))

(defconst *step-words*
  '(:fact :instantiate :subsume :cut :substitute :beta :compute :induct))

(defconst *unreadable*
  "not a form of the format, a word that may not stand here, or a symbol that does not exist")

; ---------------------------------------------------------------------------
; The forms of an input, read from its string (spec/formats.md, section 1).

; The K characters of the string S before the position J, followed by ACC.
(defun string-chars (s j k acc)
  (declare (xargs :guard (and (stringp s) (natp j) (natp k) (<= k j)
                              (<= j (length s)) (character-listp acc))
                  :verify-guards nil
                  :measure (acl2-count k)))
  (if (zp k)
      acc
    (string-chars s (+ -1 j) (+ -1 k) (cons (char s (+ -1 j)) acc))))

; The forms of the string S from the position I on, each written
; (S START . END), for the characters of S from START up to END: from the
; opening parenthesis of the form to its closing one.  K is the number of
; characters of S from I on, DEPTH the number of lists open at I, START
; where the form that holds I began, and ACC the forms before it, the last
; first.  MODE says what holds I:
;
;   :SPACE    whitespace between forms, or the start of the text;
;   :AFTER    the end of a form, after which whitespace must stand;
;   :COMMENT  a comment, between forms or inside one;
;   :FORM     a form, outside its strings, bars, characters and comments;
;   :SHARP    a form, just after a #;
;   :CHAR     a form, just after #\, where any character stands for itself;
;   :STRING   a string, after its opening double quote;
;   :BARS     a part of a symbol, after its opening bar;
;   :STRING-ESCAPE, :BARS-ESCAPE
;             a string or a part between bars, just after a backslash,
;             where the character stands for itself.
;
; A form ends where its outermost parenthesis closes; a parenthesis inside
; a string, between bars, as a character or in a comment does not count,
; nor does a double quote, a bar, a semicolon or a line feed there.  If the
; text from some point on is not whitespace and forms, the last element is
; NIL, which stands for one more form, and one that fails: a form
; unfinished at the end of the text, a form after another with no
; whitespace between them, anything else that is not an opening
; parenthesis where a form must begin, or a byte between forms that is
; neither whitespace nor in a comment from 32 to 126.  The bytes inside a
; form are tested when the form is read (PARSE-FORM).  Only CHAR reads S,
; and every form shares it, so that an input is held once, as its string,
; and RUN makes a form a list of characters only when it reads that form
; (FORM-CHARS).
(defun string-forms (s start i k depth mode acc)
  (declare (xargs :guard (and (stringp s) (natp start) (natp i) (natp k)
                              (natp depth) (equal (+ i k) (length s))
                              (true-listp acc))
                  :verify-guards nil
                  :measure (acl2-count k)))
  (if (zp k)
      (rev (if (equal depth 0) acc (cons nil acc)))
    (let ((c (char s i)))
      (cond ((equal mode :string)
             (string-forms s start (+ 1 i) (+ -1 k) depth
                           (if (equal c #\") :form
                             (if (equal c #\\) :string-escape :string))
                           acc))
            ((equal mode :bars)
             (string-forms s start (+ 1 i) (+ -1 k) depth
                           (if (equal c #\|) :form
                             (if (equal c #\\) :bars-escape :bars))
                           acc))
            ((equal mode :string-escape)
             (string-forms s start (+ 1 i) (+ -1 k) depth :string acc))
            ((equal mode :bars-escape)
             (string-forms s start (+ 1 i) (+ -1 k) depth :bars acc))
            ((equal mode :char)
             (string-forms s start (+ 1 i) (+ -1 k) depth :form acc))
            ((equal mode :comment)
             (if (equal c #\Newline)
                 (string-forms s start (+ 1 i) (+ -1 k) depth
                               (if (equal depth 0) :space :form) acc)
               (if (or (text-char-p c) (not (equal depth 0)))
                   (string-forms s start (+ 1 i) (+ -1 k) depth :comment acc)
                 (rev (cons nil acc)))))
            ((equal depth 0)
             (cond ((or (equal c #\Space) (equal c #\Newline))
                    (string-forms s start (+ 1 i) (+ -1 k) 0 :space acc))
                   ((equal c #\;)
                    (string-forms s start (+ 1 i) (+ -1 k) 0 :comment acc))
                   ((and (equal c #\() (equal mode :space))
                    (string-forms s i (+ 1 i) (+ -1 k) 1 :form acc))
                   (t (rev (cons nil acc)))))
            ((and (equal mode :sharp) (equal c #\\))
             (string-forms s start (+ 1 i) (+ -1 k) depth :char acc))
            ((equal c #\()
             (string-forms s start (+ 1 i) (+ -1 k) (+ 1 depth) :form acc))
            ((equal c #\))
             (if (equal depth 1)
                 (string-forms s start (+ 1 i) (+ -1 k) 0 :after
                               (cons (cons s (cons start (+ 1 i))) acc))
               (string-forms s start (+ 1 i) (+ -1 k) (+ -1 depth) :form acc)))
            ((equal c #\")
             (string-forms s start (+ 1 i) (+ -1 k) depth :string acc))
            ((equal c #\|)
             (string-forms s start (+ 1 i) (+ -1 k) depth :bars acc))
            ((equal c #\;)
             (string-forms s start (+ 1 i) (+ -1 k) depth :comment acc))
            ((equal c #\#)
             (string-forms s start (+ 1 i) (+ -1 k) depth :sharp acc))
            (t (string-forms s start (+ 1 i) (+ -1 k) depth :form acc))))))

; The characters of a form: of a form (S START . END) of STRING-FORMS,
; those of S from START up to END; and anything else, NIL among them, is
; taken as the list of its characters already.
(defun form-chars (x)
  (declare (xargs :guard t :verify-guards nil))
  (if (and (consp x) (stringp (car x)) (consp (cdr x))
           (natp (car (cdr x))) (natp (cdr (cdr x)))
           (<= (car (cdr x)) (cdr (cdr x)))
           (<= (cdr (cdr x)) (length (car x))))
      (string-chars (car x) (cdr (cdr x)) (- (cdr (cdr x)) (car (cdr x))) nil)
    x))

; The forms of the string TEXT, as STRING-FORMS gives them.
(defun text-forms (text)
  (declare (xargs :guard (stringp text) :verify-guards nil))
  (string-forms text 0 0 (length text) 0 :space nil))

; ---------------------------------------------------------------------------
; The current package (spec/formats.md, section 2)
;
; A form (in-package "NAME") sets the current package, with which bare
; symbols are read, for the forms after it in the same text; each text
; begins with none.  NAME must name a package that exists there and is not
; hidden.  Such a form is not counted among the forms of its text: it
; belongs to the form after it, as whitespace does, and if it fails, that
; form fails, or one more form after the last if none follows.

(defconst *in-package-words* (word-table '("in-package") '(:in-package)))

(defconst *in-package-chars* (coerce "in-package" 'list))

; The characters of the string S from the position I on, before END, begin
; with the characters CS.
(defun chars-at-p (s i cs end)
  (declare (xargs :guard (and (stringp s) (natp i) (natp end)
                              (<= end (length s)) (character-listp cs))
                  :verify-guards nil
                  :measure (len cs)))
  (if (consp cs)
      (and (< i end)
           (equal (char s i) (car cs))
           (chars-at-p s (+ 1 i) (cdr cs) end))
    t))

; The form X of STRING-FORMS has the word in-package: after its opening
; parenthesis stand the ten characters of that word and then a character
; that is neither a letter from a to z nor a hyphen.
(defun in-package-form-p (x)
  (declare (xargs :guard t :verify-guards nil))
  (if (and (consp x) (stringp (car x)) (consp (cdr x))
           (natp (car (cdr x))) (natp (cdr (cdr x)))
           (<= (cdr (cdr x)) (length (car x))))
      (let ((s (car x))
            (i (+ 1 (car (cdr x))))
            (end (cdr (cdr x))))
        (and (chars-at-p s i *in-package-chars* end)
             (< (+ 10 i) end)
             (let ((n (char-code (char s (+ 10 i)))))
               (not (if (equal n 45) t (and (< 96 n) (< n 123)))))))
    nil))

; The current package that the in-package form FORM, as PARSE-FORM gives
; it, sets: the characters of the name and its text as a part of a symbol;
; or NIL if FORM is not one string that names a package of PKGS that is
; not hidden.
(defun in-package-current (form pkgs)
  (declare (xargs :guard (guard-trie-p pkgs :package)
                  :verify-guards nil))
  (if (and (consp form) (equal (car form) :in-package)
           (consp (cdr form)) (stringp (car (cdr form)))
           (equal (cdr (cdr form)) nil))
      (let* ((name (coerce (car (cdr form)) 'list))
             (rec (trie-get name pkgs)))
        (if (and (consp name) rec (not (prec-hidden rec)))
            (cons name (part-text name))
          nil))
    nil))

; Some form of FORMS remains that is not an in-package form that may stand
; with the packages PKGS.
(defun forms-remain-p (forms pkgs)
  (declare (xargs :guard (guard-trie-p pkgs :package)
                  :verify-guards nil))
  (if (consp forms)
      (if (and (in-package-form-p (car forms))
               (in-package-current
                (parse-form (form-chars (car forms)) *in-package-words* pkgs nil)
                pkgs))
          (forms-remain-p (cdr forms) pkgs)
        t)
    nil))

; The next form of FORMS that is not an in-package form, read with the
; words WORDS, the packages PKGS and the current package CUR as the
; in-package forms before it set it: (FORM REST . CUR), with REST the forms
; after it and CUR the current package after it.  FORM is NIL if the form
; fails, or an in-package form before it.
(defun next-form (forms words pkgs cur)
  (declare (xargs :guard (and (guard-trie-p pkgs :package)
                              (guard-current-package-p cur))
                  :verify-guards nil))
  (if (consp forms)
      (if (in-package-form-p (car forms))
          (let ((new (in-package-current
                      (parse-form (form-chars (car forms)) *in-package-words* pkgs cur)
                      pkgs)))
            (if new
                (next-form (cdr forms) words pkgs new)
              (cons nil (cons (cdr forms) cur))))
        (cons (parse-form (form-chars (car forms)) words pkgs cur)
              (cons (cdr forms) cur)))
    (cons nil (cons nil cur))))

(local
 (defthm next-form-shorter
   (implies (consp forms)
            (< (len (car (cdr (next-form forms words pkgs cur)))) (len forms)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (disable parse-form form-chars in-package-form-p
                                       in-package-current)))))

(local
 (defthm forms-remain-are-cons
   (implies (forms-remain-p forms pkgs) (consp forms))
   :rule-classes :forward-chaining))

; ---------------------------------------------------------------------------
; The ground theory (spec/logic.md, section 3)

(defun set-sfacts (v w)
  (declare (xargs :guard (true-listp w)))
  (make-world (w-pkgs w) (w-names w) v (w-specials w) (w-counts w) (w-acl2 w)))

(defun set-specials (v w)
  (declare (xargs :guard (true-listp w)))
  (make-world (w-pkgs w) (w-names w) (w-sfacts w) v (w-counts w) (w-acl2 w)))

(defun set-acl2 (v w)
  (declare (xargs :guard (true-listp w)))
  (make-world (w-pkgs w) (w-names w) (w-sfacts w) (w-specials w) (w-counts w) v))

(defun specials-trie (l node)
  (declare (xargs :guard (symbol-listp l)))
  (if (consp l)
      (specials-trie (cdr l) (trie-put (sym-text (car l)) t node))
    node))

; Before the ground theory, the package COMMON-LISP, which its first form
; names, and the names T and NIL.
(defun initial-world ()
  (declare (xargs :guard t
                  :verify-guards nil))
  (put-entry t (list nil nil nil)
             (put-entry nil (list nil nil nil)
                        (declare-package *cl-chars* nil nil nil
                                         (make-world nil nil nil nil
                                                     (list 0 0 0 0) nil)))))

(defun guard-ground-form-p (form)
  (declare (xargs :guard t))
  (and (true-listp form)
       (let ((data (cdr form)))
         (case (car form)
           (:package (and (stringp (car data)) (symbol-listp (cadr data))))
           (:specials (symbol-listp (car data)))
           (:primitive (and (symbolp (car data)) (natp (cadr data))))
           (:define (and (true-listp (cadr data)) (symbolp (car (cadr data)))))
           (:clause (or (symbolp (car data)) (stringp (car data))))
           (otherwise t)))))

; The ground theory is part of the specification and is taken as it
; stands.  Its packages bring the names of their rules into use, all but
; COMMON-LISP, for which ACL2 has no axiom (spec/logic.md, section 4).
(defun ground-form (form w)
  (declare (xargs :guard
                  (and (guard-ground-form-p form)
                       (guard-world-p w))
                  :verify-guards nil))
  (let ((word (car form))
        (data (cdr form)))
    (cond
     ((equal word :package)
      (let* ((string (car data))
             (name (coerce string 'list))
             (imports (car (cdr data)))
             (w (declare-package name imports nil nil w))
             (w (if (equal name *acl2-chars*)
                    (set-acl2 (import-trie imports (symbol-names imports) nil) w)
                  w)))
        (if (equal name *cl-chars*)
            w
          (put-entry (package-rule-name name w)
                     (list nil (package-fact string imports) nil)
                     w))))
     ((equal word :specials)
      (set-specials (specials-trie (car data) nil) w))
     ((equal word :primitive)
      (put-entry (car data) (list (car (cdr data)) nil nil) w))
     ((equal word :define)
      (let ((d (car (cdr data))))
        (put-entry (car d)
                   (list (len (car (cdr d)))
                         (equation (car d) (car (cdr d)) (car (cdr (cdr d))))
                         nil)
                   w)))
     ((equal word :clause)
      (let ((name (car data))
            (fact (cons (cdr data) (sizes (cdr data)))))
        (if (stringp name)
            (set-sfacts (cons (cons name fact) (w-sfacts w)) w)
          (put-entry name (list nil fact nil) w))))
     (t w))))

; The forms of the ground theory, from TEXT-FORMS, with the current package
; CUR, which is NIL at the start of the text.
(defun load-ground (forms cur w)
  (declare (xargs :guard (and (guard-current-package-p cur)
                              (guard-world-p w))
                  :verify-guards nil
                  :measure (len forms)
                  :hints (("Goal" :in-theory (disable next-form forms-remain-p)))))
  (if (forms-remain-p forms (w-pkgs w))
      (let* ((next (next-form forms *ground-words* (w-pkgs w) cur))
             (form (car next)))
        (if (and form (guard-ground-form-p form))
            (load-ground (car (cdr next)) (cdr (cdr next)) (ground-form form w))
          :bad))
    w))

; ---------------------------------------------------------------------------
; Rejections

(defun rejection (input n reason)
  (declare (xargs :guard t))
  (list :rejected input n reason))

(defun rejected-p (x)
  (declare (xargs :guard t))
  (and (consp x) (equal (car x) :rejected)))

; ---------------------------------------------------------------------------
; The proofs
;
; While a statement with obligations waits for its entry, the checker reads
; the proofs one form at a time, in a context:
;
;   (:ENTRY P)             a define, lemma or choose entry comes next, or
;                          the entry of the pending statement P;
;   (:DEFINE-ENTRY D P)    the measure or the skip of the define entry D,
;                          and then P again;
;   (:PROOF GOALS FIN BACK STEPS COUNT TOTAL)
;                          a step or the (qed) of the proof of the first
;                          clause of GOALS.  When all are proved, FIN, a
;                          pending statement or entry, is finished and the
;                          context is BACK, NIL if FIN is the statement.
;                          STEPS are the conclusions so far, the latest
;                          first, COUNT their number and TOTAL the sum of
;                          their sizes.
;
; A pending statement or entry is (:THEOREM NAME TERM), (:DEFINE RULERS
; DEFS), (:CONSTRAIN FNS FORMULAS) or (:LEMMA NAME FACT).  Each function
; below gives (CONTEXT . W), or a string if the form fails.

(defun guard-pending-p (p)
  (declare (xargs :guard t))
  (and (true-listp p)
       (case (car p)
         (:theorem (symbolp (cadr p)))
         (:define (guard-definition-list-p (caddr p)))
         (:constrain (and (guard-function-arities-p (cadr p))
                          (formulas-shape-p (caddr p))
                          (symbol-listp (formula-names (caddr p)))))
         (:lemma (and (symbolp (cadr p)) (guard-sized-clause-p (caddr p))))
         (otherwise nil))))

; A proof in progress has proper goal and clause lists and numeric
; counters, and the context to resume is itself well shaped.
(defun guard-proof-context-p (ctx)
  (declare (xargs :guard t :measure (acl2-count ctx)))
  (and (true-listp ctx)
       (if (consp ctx)
           (case (car ctx)
             (:entry (guard-pending-p (cadr ctx)))
             (:define-entry (and (guard-pending-p (cadr ctx))
                                 (guard-pending-p (caddr ctx))))
             (:proof (let ((steps-and-counts (cddddr ctx)))
                       (and (true-listp (cadr ctx))
                            (guard-pending-p (caddr ctx))
                            (guard-proof-context-p (cadddr ctx))
                            (proof-clauses-p (car steps-and-counts))
                            (natp (cadr steps-and-counts))
                            (integerp (caddr steps-and-counts)))))
             (otherwise nil))
         t)))

(defun pending-name (p)
  (declare (xargs :guard
                  (and (true-listp p)
                       (cond ((equal (car p) :define)
                              (defs-shape-p (caddr p)))
                             ((equal (car p) :constrain)
                              (let ((fns (cadr p)))
                                (and (or (consp fns) (equal fns nil))
                                     (or (consp (car fns)) (equal (car fns) nil)))))
                             (t t)))))
  (let ((kind (car p)))
    (cond ((equal kind :define) (car (car (car (cdr (cdr p))))))
          ((equal kind :constrain) (car (car (car (cdr p)))))
          (t (car (cdr p))))))

; The facts of P become facts, and its functions are in use.
(defun finish (p w)
  (declare (xargs :guard (and (guard-pending-p p)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((kind (car p)))
    (cond ((equal kind :theorem)
           (add-facts (list (car (cdr p))) (list (unit-fact (car (cdr (cdr p))))) w))
          ((equal kind :define)
           (add-definitions (car (cdr (cdr p))) w))
          ((equal kind :constrain)
           (add-constraint (car (cdr p)) (car (cdr (cdr p))) w))
          ((equal kind :lemma)
           (add-facts (list (car (cdr p))) (list (car (cdr (cdr p)))) w))
          (t w))))

(defun give-statement (p w)
  (declare (xargs :guard (and (guard-pending-p p) (guard-world-p w))
                  :verify-guards nil))
  (count-one (if (equal (car p) :theorem) 3 2) (finish p w)))

; Admit one statement, taking library obligations as given.
(defun admit (form input w)
  (declare (xargs :guard (and (true-listp form) (guard-world-p w))
                  :verify-guards nil))
  (let ((r (prepare-statement form input w)))
    (if (and (equal input :library) (consp r) (cdr r))
        (cons (give-statement (cdr r) (car r)) nil)
      r)))

(defun start-proofs (goals p back w)
  (declare (xargs :guard (true-listp w)))
  (cons (list :proof goals p back nil 0 0) w))

; (measure F M1 ... Mk), for the pending definition P.
(defun measure-entry (data p back w)
  (declare (xargs :guard (and (guard-pending-p p)
                              (equal (car p) :define)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((defs (car (cdr (cdr p)))))
    (if (and (consp data)
             (equal (car data) (pending-name p))
             (measures-p (cdr data) defs w))
        (let ((obligations (termination-obligations defs (cdr data) (car (cdr p)))))
          (if (equal obligations :over)
              "the obligations of termination pass the budget"
            (start-proofs obligations p back (enable-fns (def-arities defs) w))))
      "a measure entry that does not fit the definition")))

; (witness F G1 ... Gk), for the pending constraint P.
(defun witness-entry (data p back w)
  (declare (xargs :guard (and (guard-pending-p p)
                              (equal (car p) :constrain)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((fns (car (cdr p)))
        (formulas (car (cdr (cdr p)))))
    (if (and (consp data)
             (equal (car data) (pending-name p))
             (witnesses-p (cdr data) fns w))
        (start-proofs (witness-obligations (formula-terms formulas)
                                           (pair-up (def-names fns) (cdr data)))
                      p back w)
      "a witness entry that does not fit the constraint")))

; The entry of the pending statement or define entry P. GIVE-ON-SKIP
; holds for a statement of the library.
(defun pending-entry (form p back give-on-skip w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-pending-p p)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((word (car form))
        (data (cdr form))
        (kind (car p)))
    (cond ((equal word :skip)
           (if (and (consp data) (equal (cdr data) nil)
                    (equal (car data) (pending-name p)))
               (cons back (if give-on-skip
                              (give-statement p w)
                            (count-one 0 (finish p w))))
             "a skip entry that is not the entry of the statement"))
          ((and (equal word :theorem) (equal kind :theorem))
           (if (and (consp data) (equal (cdr data) nil)
                    (equal (car data) (pending-name p)))
               (start-proofs (list (list (car (cdr (cdr p))))) p back w)
             "a theorem entry that is not the entry of the statement"))
          ((and (equal word :measure) (equal kind :define))
           (measure-entry data p back w))
          ((and (equal word :witness) (equal kind :constrain))
           (witness-entry data p back w))
          (t "a form that is not the entry of the statement"))))

; (lemma NAME L1 ... Ln), while P is pending.
(defun lemma-head (data p w)
  (declare (xargs :guard (guard-world-p w)
                  :verify-guards nil))
  (if (and (consp data) (consp (cdr data))
           (new-name-p (car data) w)
           (terms-p (cdr data) :any nil w))
      (let ((lits (cdr data)))
        (start-proofs (list lits)
                      (list :lemma (car data) (cons lits (sizes lits)))
                      (list :entry p)
                      (put-entry (car data) (list nil nil nil) w)))
    "a lemma that may not be admitted"))

(defun entry-head (form p library w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-pending-p p)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((word (car form)))
    (cond ((or (equal word :define) (equal word :choose))
           (let ((r (prepare-statement form :proofs w)))
             (if (stringp r)
                 r
               (cons (if (cdr r)
                         (list :define-entry (cdr r) p)
                       (list :entry p))
                     (car r)))))
          ((equal word :lemma) (lemma-head (cdr form) p w))
          (t (pending-entry form p nil library w)))))

(defun proof-step (form ctx w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-proof-context-p ctx)
                              (equal (car ctx) :proof)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((word (car form))
        (data (cdr form))
        (goals (car (cdr ctx)))
        (p (car (cdr (cdr ctx))))
        (back (car (cdr (cdr (cdr ctx)))))
        (steps (car (cdr (cdr (cdr (cdr ctx))))))
        (count (car (cdr (cdr (cdr (cdr (cdr ctx)))))))
        (total (car (cdr (cdr (cdr (cdr (cdr (cdr ctx)))))))))
    (if (equal word :qed)
        (if (and (equal data nil)
                 (consp steps)
                 (equal (car (car steps)) (car goals)))
            (if (consp (cdr goals))
                (start-proofs (cdr goals) p back w)
              (cons back (finish p w)))
          "a (qed) that does not end a proof of its clause")
      (if (member-p word *step-words*)
          (let ((c (check-step word data steps count (- *budget* total) w)))
            (if c
                (cons (list :proof goals p back (cons c steps) (+ 1 count)
                            (+ total (sum (cdr c))))
                      w)
              "a step that does not follow, or passes the budget"))
        "a head inside a proof"))))

(defun proof-form (form ctx library w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-proof-context-p ctx)
                              (consp ctx)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((kind (car ctx)))
    (cond ((equal kind :entry) (entry-head form (car (cdr ctx)) library w))
          ((equal kind :define-entry)
           (if (or (equal (car form) :measure) (equal (car form) :skip))
               (pending-entry form (car (cdr ctx))
                              (list :entry (car (cdr (cdr ctx)))) nil w)
             "a form that is not the measure or the skip of the define entry"))
          (t (proof-step form ctx w)))))

; ---------------------------------------------------------------------------
; One pair of statements and proofs (spec/formats.md, section 7).
; SN and PN count the forms read from each input so far, in-package forms
; not counted.  SCUR and PCUR are the current packages of the two inputs,
; NIL at the start of each.

(defun run (sforms sn scur pforms pn pcur ctx input w)
  (declare (xargs :guard (and (natp sn)
                              (natp pn)
                              (guard-current-package-p scur)
                              (guard-current-package-p pcur)
                              (guard-proof-context-p ctx)
                              (guard-world-p w))
                  :verify-guards nil
                  :measure (+ (len sforms) (len pforms))
                  :hints (("Goal" :in-theory (disable admit next-form forms-remain-p
                                                    prepare-statement proof-form)))))
  (let* ((library (equal input :library))
         (sname (if library "library" "statements"))
         (pname (if library "library-proofs" "proofs"))
         (pkgs (w-pkgs w)))
    (if (equal ctx nil)
        (if (forms-remain-p sforms pkgs)
            (let* ((next (next-form sforms *statement-words* pkgs scur))
                   (form (car next)))
              (if form
                  (let ((r (if (and library (not (forms-remain-p pforms pkgs)))
                               (admit form input w)
                             (prepare-statement form input w))))
                    (if (stringp r)
                        (rejection sname (+ 1 sn) r)
                      (run (car (cdr next)) (+ 1 sn) (cdr (cdr next)) pforms pn pcur
                           (if (cdr r) (list :entry (cdr r)) nil) input (car r))))
                (rejection sname (+ 1 sn) *unreadable*)))
          (if (forms-remain-p pforms pkgs)
              (rejection pname (+ 1 pn) "a form of the proofs after the statements are done")
            w))
      (if (forms-remain-p pforms pkgs)
          (let* ((next (next-form pforms *proof-words* pkgs pcur))
                 (form (car next)))
            (if form
                (let ((r (proof-form form ctx library w)))
                  (if (stringp r)
                      (rejection pname (+ 1 pn) r)
                    (run sforms sn scur (car (cdr next)) (+ 1 pn) (cdr (cdr next))
                         (car r) input (cdr r))))
              (rejection pname (+ 1 pn) *unreadable*)))
        (rejection sname sn "the proofs end before those of the statement")))))

(defun check-library (forms n w)
  (declare (xargs :guard (and (natp n) (guard-world-p w))
                  :verify-guards nil))
  (run forms n nil nil 0 nil nil :library w))

; ---------------------------------------------------------------------------
; The verdict (spec/formats.md, section 9)

(defun verdict (w)
  (declare (xargs :guard (and (true-listp w) (true-listp (w-counts w)))
                  :verify-guards nil))
  (let* ((c (w-counts w))
         (s (car c))
         (a (car (cdr c)))
         (d (car (cdr (cdr c))))
         (f (car (cdr (cdr (cdr c))))))
    (if (and (equal s 0) (equal a 0) (equal d 0) (equal f 0))
        "accepted"
      (coerce (app (coerce "provisional skipped " 'list)
                   (app (decimal s)
                        (app (coerce " assumed " 'list)
                             (app (decimal a)
                                  (app (coerce " given-definitions " 'list)
                                       (app (decimal d)
                                            (app (coerce " given-facts " 'list)
                                                 (decimal f))))))))
              'string))))

(defun rejection-verdict (r)
  (declare (xargs :guard (and (true-listp r) (stringp (car (cdr r))))
                  :verify-guards nil))
  (list (coerce (app (coerce "rejected " 'list)
                     (app (coerce (car (cdr r)) 'list)
                          (cons #\Space (decimal (car (cdr (cdr r)))))))
                'string)
        (car (cdr (cdr (cdr r))))))

(defun check-four (ground library statements proofs library-proofs)
  (declare (xargs :guard (and (stringp ground) (stringp library)
                             (stringp statements) (stringp proofs)
                             (stringp library-proofs))
                  :verify-guards nil))
  (let ((g (load-ground (text-forms ground) nil (initial-world))))
    (if (equal g :bad)
        (list "the ground theory could not be read" "")
      (let ((w (run (text-forms library) 0 nil (text-forms library-proofs) 0 nil
                    nil :library g)))
        (if (rejected-p w)
            (rejection-verdict w)
          (let ((w (run (text-forms statements) 0 nil (text-forms proofs) 0 nil
                        nil :statements w)))
            (if (rejected-p w)
                (rejection-verdict w)
              (list (verdict w) ""))))))))

(defun check (ground library statements proofs)
  (declare (xargs :guard (and (stringp ground) (stringp library)
                             (stringp statements) (stringp proofs))
                  :verify-guards nil))
  (check-four ground library statements proofs ""))
