; Boymoo, the checker: the order of checking and the verdict
; (spec/formats.md, sections 5 to 9).
;
; (check-four GROUND LIBRARY STATEMENTS PROOFS LIBRARY-PROOFS) takes the
; native startup source and the four inputs as strings. It returns a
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

(defconst *statement-words*
  (word-table '("defpkg" "defun" "mutual-recursion" "encapsulate" "defchoose"
                "defthm" "defaxiom" "defmacro" "set-bogus-mutual-recursion-ok"
                "verify-termination" "defstobj")
              '(:defpkg :defun :mutual-recursion :encapsulate :defchoose
                :defthm :defaxiom :defmacro :bogus-mutual-recursion :verify-termination :defstobj)))

(defconst *ground-words*
  (cons (cons (coerce "defconst" 'list) :defconst) *statement-words*))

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
; The logical data of native statement events.  Definition declarations and
; local encapsulate witnesses supply information for ACL2's admission.
; The checker's measures and witnesses belong to its proof input.

(defun core-quote-p (term)
  (declare (xargs :guard t))
  (and (consp term) (equal (car term) '|COMMON-LISP::QUOTE|)
       (consp (cdr term)) (equal (cdr (cdr term)) nil)))

(defun core-synp-argument (term)
  (declare (xargs :guard t))
  (if (and (consp term)
           (equal (car term) '(|COMMON-LISP::LAMBDA| (|ACL2::BOYMOO-SYNP-DATA|)
                               |ACL2::BOYMOO-SYNP-DATA|))
           (consp (cdr term)) (not (cddr term)) (core-quote-p (cadr term)))
      (cadr term)
    term))

; The free variables of a translated term, in reverse order of first use.
(mutual-recursion
 (defun core-variables (term seen)
   (declare (xargs :guard t :measure (acl2-count term)))
   (cond ((and (symbolp term) term (not (equal term t)))
          (if (member-p term seen) seen (cons term seen)))
         ((and (consp term) (not (core-quote-p term)))
          (core-variables-list (cdr term) seen))
         (t seen)))
 (defun core-variables-list (terms seen)
   (declare (xargs :guard t :measure (acl2-count terms)))
   (if (consp terms)
       (core-variables-list (cdr terms) (core-variables (car terms) seen))
     seen)))

(defun core-unbound (variables formals)
  (declare (xargs :guard t))
  (cond ((equal variables formals) nil)
        ((consp variables) (cons (car variables) (core-unbound (cdr variables) formals)))
        (t nil)))

(defun core-mv-variable (n remaining avoid)
  (declare (xargs :guard (and (natp n) (natp remaining))
                  :verify-guards nil :measure (acl2-count remaining)))
  (if (zp remaining)
      '|ACL2::MV|
    (let ((name (text-symbol (app (coerce "ACL2::MV" 'list) (decimal n)))))
      (if (member-p name avoid)
          (core-mv-variable (+ 1 n) (+ -1 remaining) avoid)
        name))))

(defun core-state-let (value body)
  (declare (xargs :guard t))
  (let* ((bound '(|ACL2::STATE|))
         (free (core-unbound (core-variables body bound) bound)))
    (cons (list '|COMMON-LISP::LAMBDA| (app bound free) body) (cons value free))))

(defun core-hide-projections (bound projections ignored)
  (declare (xargs :guard t))
  (if (and (consp bound) (consp projections))
      (cons (if (member-p (car bound) ignored)
                (list '|ACL2::HIDE| (car projections))
              (car projections))
            (core-hide-projections (cdr bound) (cdr projections) ignored))
    nil))

(defun core-mv-let (bound value body ignored)
  (declare (xargs :guard (true-listp bound) :verify-guards nil))
  (let* ((free (core-unbound (core-variables body bound) bound))
         (avoid (core-variables value free))
         (mv (if (member-p '|ACL2::MV| avoid)
                 (core-mv-variable 0 (+ 1 (acl2-count avoid)) avoid)
               '|ACL2::MV|))
         (projections (core-hide-projections bound (mv-nth-terms 0 (len bound) mv) ignored))
         (inner (cons (list '|COMMON-LISP::LAMBDA| (app bound free) body)
                      (app projections free))))
    (cons (list '|COMMON-LISP::LAMBDA| (cons mv free) inner) (cons value free))))

(defun core-bound-names-p (names bound)
  (declare (xargs :guard t))
  (if (consp names)
      (and (member-p (car names) bound) (core-bound-names-p (cdr names) bound))
    (equal names nil)))

(defun core-mv-ignored (clauses bound)
  (declare (xargs :guard t))
  (cond ((equal clauses nil) (list t))
        ((and (consp clauses) (consp (car clauses))
              (member-p (caar clauses) '(|COMMON-LISP::IGNORE| |COMMON-LISP::IGNORABLE|))
              (core-bound-names-p (cdar clauses) bound))
         (let ((rest (core-mv-ignored (cdr clauses) bound)))
           (if (and rest (equal (caar clauses) '|COMMON-LISP::IGNORE|))
               (cons t (app (cdar clauses) (cdr rest)))
             rest)))
        (t nil)))

; Recover the translated terms that the proof certificate uses.
(mutual-recursion
 (defun core-logical-term (term)
   (declare (xargs :guard t :verify-guards nil :measure (acl2-count term)))
   (if (and (consp term) (not (core-quote-p term)))
       (let ((head (car term)) (args (cdr term)))
         (cond ((and (equal head '|ACL2::MV|) (consp args) (consp (cdr args)) (true-listp args))
                (core-logical-terms args t))
               ((and (equal head '|ACL2::SYNP|) (consp args) (consp (cdr args))
                     (consp (cddr args)) (not (cdddr args)))
                (list head (core-logical-term (car args)) (core-logical-term (cadr args))
                      (core-synp-argument (core-logical-term (caddr args)))))
               ((and (equal head '|COMMON-LISP::LET|) (consp args) (consp (cdr args))
                     (not (cddr args)) (consp (car args)) (not (cdar args))
                     (consp (caar args)) (equal (caaar args) '|ACL2::STATE|)
                     (consp (cdaar args)) (not (cddaar args)))
                (core-state-let (core-logical-term (cadaar args)) (core-logical-term (cadr args))))
               ((and (equal head '|ACL2::MV-LET|) (consp args) (consp (cdr args))
                     (consp (cddr args)) (symbol-listp (car args))
                     (consp (car args)) (consp (cdar args)))
                (cond ((not (cdddr args))
                       (core-mv-let (car args) (core-logical-term (cadr args))
                                    (core-logical-term (caddr args)) nil))
                      ((and (consp (cdddr args)) (not (cddddr args))
                            (consp (caddr args)) (equal (caaddr args) '|COMMON-LISP::DECLARE|))
                       (let ((ignored (core-mv-ignored (cdaddr args) (car args))))
                         (if (consp ignored)
                             (core-mv-let (car args) (core-logical-term (cadr args))
                                          (core-logical-term (cadddr args)) (cdr ignored))
                           term)))
                      (t term)))
               ((and (equal head '(|COMMON-LISP::LAMBDA| (|ACL2::BOYMOO-MV-LIST-DATA|)
                                   |ACL2::BOYMOO-MV-LIST-DATA|))
                     (consp args) (not (cdr args)) (consp (car args))
                     (equal (caar args) '|ACL2::MV-LIST|)
                     (consp (cdar args)) (consp (cddar args)) (not (cdddar args))
                     (core-quote-p (cadar args)) (integerp (cadr (cadar args)))
                     (<= 2 (cadr (cadar args))))
                (core-logical-term (caddar args)))
               ((and (consp head) (equal (car head) '|COMMON-LISP::LAMBDA|)
                     (consp (cdr head)) (consp (cddr head)) (not (cdddr head)))
                (cons (list (car head) (cadr head) (core-logical-term (caddr head)))
                      (core-logical-terms args nil)))
               (t (cons head (core-logical-terms args nil)))))
     term))
 (defun core-logical-terms (terms mv)
   (declare (xargs :guard t :verify-guards nil :measure (acl2-count terms)))
   (if (consp terms)
       (let ((term (core-logical-term (car terms)))
             (rest (core-logical-terms (cdr terms) mv)))
         (if mv (list '|COMMON-LISP::CONS| term rest) (cons term rest)))
     (if mv *nil-term* terms))))

(defun core-xargs (args rulers)
  (declare (xargs :guard t :verify-guards nil))
  (cond ((equal args nil) (cons t rulers))
        ((and (consp args) (consp (cdr args))
              (symbolp (car args)) (keyword-sym-p (car args)))
         (let ((key (car args)) (value (car (cdr args))))
           (cond ((equal key '|KEYWORD::RULER-EXTENDERS|)
                  (and (not rulers) (core-xargs (cdr (cdr args)) (list value))))
                 ((equal key '|KEYWORD::MODE|)
                  (and (equal value '|KEYWORD::LOGIC|) (core-xargs (cdr (cdr args)) rulers)))
                 ((equal key '|KEYWORD::VERIFY-GUARDS|)
                  (and (symbolp value) (core-xargs (cdr (cdr args)) rulers)))
                 ((equal key '|KEYWORD::NON-EXECUTABLE|)
                  (and (booleanp value) (core-xargs (cdr (cdr args)) rulers)))
                 ((member-p key '(|KEYWORD::GUARD| |KEYWORD::MEASURE| |KEYWORD::STOBJS|
                                  |KEYWORD::WELL-FOUNDED-RELATION|))
                  (core-xargs (cdr (cdr args)) rulers))
                 (t nil))))
        (t nil)))

(defun core-declarations (clauses rulers)
  (declare (xargs :guard t :verify-guards nil))
  (cond ((equal clauses nil) (cons t rulers))
        ((and (consp clauses) (consp (car clauses)))
         (let* ((clause (car clauses)) (head (car clause)))
           (cond ((equal head '|ACL2::XARGS|)
                  (let ((r (core-xargs (cdr clause) rulers)))
                    (and r (core-declarations (cdr clauses) (cdr r)))))
                 ((or (equal head '|COMMON-LISP::IGNORE|)
                      (equal head '|COMMON-LISP::IGNORABLE|))
                  (and (symbol-listp (cdr clause)) (core-declarations (cdr clauses) rulers)))
                 (t nil))))
        (t nil)))

; (RULERS BODY), after the name and formals of DEFUN.
(defun core-definition-body (events rulers)
  (declare (xargs :guard t :verify-guards nil))
  (and (consp events)
       (cond ((equal (cdr events) nil) (list (total-car rulers) (core-logical-term (car events))))
             ((and (consp (car events)) (equal (car (car events)) '|COMMON-LISP::DECLARE|))
              (let ((r (core-declarations (cdr (car events)) rulers)))
                (and r (core-definition-body (cdr events) (cdr r)))))
             (t nil))))

(defun core-definition (data)
  (declare (xargs :guard t :verify-guards nil))
  (and (consp data) (consp (cdr data))
       (let ((body (core-definition-body (cdr (cdr data)) nil)))
         (and body
              (list (car body) (list (car data) (car (cdr data)) (car (cdr body))))))))

(defun core-definitions (events rulers defs)
  (declare (xargs :guard t :verify-guards nil))
  (cond ((equal events nil) (and defs (cons :define (cons rulers (rev defs)))))
        ((and (consp events) (consp (car events))
              (equal (car (car events)) '|COMMON-LISP::DEFUN|))
         (let ((d (core-definition (cdr (car events)))))
           (and d (or (not defs) (equal rulers (car d)))
                (core-definitions (cdr events) (car d) (cons (car (cdr d)) defs)))))
        (t nil)))

(defun core-formula (data allow-well-founded-relation)
  (declare (xargs :guard t :verify-guards nil))
  (and (consp data) (consp (cdr data))
       (or (equal (cdr (cdr data)) (list '|KEYWORD::RULE-CLASSES| nil))
           (and allow-well-founded-relation
                (equal (cdr (cdr data))
                       (list '|KEYWORD::RULE-CLASSES| '|KEYWORD::WELL-FOUNDED-RELATION|))))
       (list (car data) (core-logical-term (car (cdr data))))))

(defun core-signature-arity (arguments)
  (declare (xargs :guard t :verify-guards nil))
  (cond ((equal arguments nil) 0)
        ((and (consp arguments) (member-p (car arguments) '(|COMMON-LISP::*| |ACL2::STATE|)))
         (let ((arity (core-signature-arity (cdr arguments))))
           (and (natp arity) (+ 1 arity))))
        (t nil)))

(defun core-signature-result-p (result)
  (declare (xargs :guard t :verify-guards nil))
  (or (member-p result '(|COMMON-LISP::*| |ACL2::STATE|))
      (and (consp result) (equal (car result) '|ACL2::MV|)
           (consp (cdr result)) (consp (cddr result))
           (natp (core-signature-arity (cdr result))))))

(defun core-signature-options-p (options)
  (declare (xargs :guard t))
  (and (true-listp options)
       (let ((keys '(|KEYWORD::FORMALS| |KEYWORD::GUARD|)))
         (case (len options)
           (0 t)
           (2 (member-p (car options) keys))
           (4 (and (member-p (car options) keys) (member-p (caddr options) keys)
                   (not (equal (car options) (caddr options)))))
           (otherwise nil)))))

(defun core-signatures (rows)
  (declare (xargs :guard t :verify-guards nil))
  (cond ((equal rows nil) nil)
        ((and (consp rows) (consp (car rows)) (consp (caar rows))
              (consp (cdar rows)) (equal (cadar rows) '|ACL2::=>|)
              (consp (cddar rows)) (core-signature-options-p (cdddar rows))
              (core-signature-result-p (caddar rows)))
         (let* ((call (car (car rows)))
                (arity (core-signature-arity (cdr call)))
                (rest (core-signatures (cdr rows))))
           (if (and (symbolp (car call)) (natp arity) (not (equal rest :bad)))
               (cons (list (car call) arity) rest)
             :bad)))
        (t :bad)))

(defun core-formulas (events)
  (declare (xargs :guard t :verify-guards nil))
  (cond ((equal events nil) nil)
        ((and (consp events) (consp (car events))
              (equal (car (car events)) '|ACL2::DEFTHM|))
         (let ((formula (core-formula (cdr (car events)) nil))
               (rest (core-formulas (cdr events))))
           (if (and formula (not (equal rest :bad))) (cons formula rest) :bad)))
        (t :bad)))

(defun core-remove-signature (name functions)
  (declare (xargs :guard t :verify-guards nil))
  (if (consp functions)
      (if (equal (total-car (car functions)) name)
          (cdr functions)
        (cons (car functions) (core-remove-signature name (cdr functions))))
    nil))

; Native witnesses may use ACL2 macros. For a call of a known function,
; check its arity and the argument expressions. A macro name can be known
; even when its native term syntax is outside the checker's proof terms.
(mutual-recursion
 (defun core-witness-body-p (term available w)
   (declare (xargs :guard (true-listp w) :verify-guards nil :measure (acl2-count term)))
   (if (consp term)
       (let ((head (car term)) (args (cdr term)))
         (cond ((equal head '|COMMON-LISP::QUOTE|) (core-quote-p term))
               ((and (symbolp head) head (not (equal head t)) (not (keyword-sym-p head)))
                (let* ((local (pair-of head available))
                       (entry (name-entry head w))
                       (arity (if local (cdr local) (total-car entry))))
                  (and (or local entry)
                       (or (not arity)
                           (and (true-listp args) (equal arity (len args))
                                (core-witness-args-p args available w))))))
               ((and (consp head) (equal (car head) '|COMMON-LISP::LAMBDA|)
                     (consp (cdr head)) (consp (cddr head)) (not (cdddr head))
                     (symbol-listp (cadr head)) (true-listp args)
                     (equal (len args) (len (cadr head))))
                (and (core-witness-body-p (caddr head) available w)
                     (core-witness-args-p args available w)))
               (t nil)))
     t))
 (defun core-witness-args-p (args available w)
   (declare (xargs :guard (true-listp w) :verify-guards nil :measure (acl2-count args)))
   (if (consp args)
       (and (core-witness-body-p (car args) available w)
            (core-witness-args-p (cdr args) available w))
     (equal args nil))))

(defun core-witnesses (events pending available w)
  (declare (xargs :guard (guard-world-p w) :verify-guards nil))
  (if (consp pending)
      (if (and (consp events) (consp (car events))
               (equal (car (car events)) '|ACL2::LOCAL|)
               (consp (cdr (car events))) (equal (cdr (cdr (car events))) nil))
          (let ((witness (car (cdr (car events)))))
            (if (and (consp witness) (equal (car witness) '|COMMON-LISP::DEFUN|))
                (let* ((d (core-definition (cdr witness)))
                       (row (total-car (total-cdr d)))
                       (name (total-car row))
                       (signature (pair-of name pending))
                       (formals (total-car (total-cdr row)))
                       (arity (total-car (total-cdr signature)))
                       (known (cons (cons name arity) available)))
                  (if (and d signature (variable-list-p formals w) (distinct-p formals)
                           (equal arity (len formals))
                           (core-witness-body-p (total-car (total-cdr (total-cdr row))) known w))
                      (core-witnesses (cdr events) (core-remove-signature name pending) known w)
                    :bad))
              :bad))
        :bad)
    (core-formulas events)))

; ACL2's generated variables advance the decimal suffix and avoid the bound
; and free variables, including the variables already generated.
(defun choice-name-parts (reversed digits)
  (declare (xargs :guard t :verify-guards nil))
  (if (and (consp reversed) (characterp (car reversed))
           (<= 48 (char-code (car reversed))) (<= (char-code (car reversed)) 57))
      (choice-name-parts (cdr reversed) (cons (car reversed) digits))
    (cons (rev reversed) (nfix (digits-value digits 0)))))

(defun choice-fresh-variable (pkg root n limit avoid w)
  (declare (xargs :guard (and (character-listp pkg) (character-listp root)
                             (natp n) (natp limit) (guard-world-p w))
                  :verify-guards nil :measure (acl2-count limit)))
  (if (zp limit)
      nil
    (let ((v (intern-sym (app root (decimal n)) pkg w)))
      (if (and (not (member-p v avoid)) (variable-p v w))
          v
        (choice-fresh-variable pkg root (+ 1 n) (+ -1 limit) avoid w)))))

(defun choice-generated-variables (free avoid w)
  (declare (xargs :guard (guard-world-p w) :verify-guards nil))
  (if (and (consp free) (symbolp (car free)))
      (let* ((parts (sym-parts (car free)))
             (pkg (if (equal (car parts) *cl-chars*) *acl2-chars* (car parts)))
             (name (choice-name-parts (rev (cdr parts)) nil))
             (root (car name))
             (root (if (or (not root) (member-p (total-car root) '(#\* #\&))) (cons #\V root) root))
             (limit (+ 1 (len avoid) (len (prec-imports (trie-get pkg (w-pkgs w))))))
             (var (choice-fresh-variable pkg root (+ 1 (cdr name)) limit avoid w)))
        (cons var (choice-generated-variables (cdr free) (cons var avoid) w)))
    nil))

; ACL2 checks both branches of MBE for calls among the group.  The tests
; are written (if A t B) rather than (or A B), which translates to (if A A B)
; and would evaluate a true A twice, once at each level of nesting.
(mutual-recursion
 (defun core-clique-call-p (term names)
   (declare (xargs :guard t :measure (acl2-count term)))
   (and (consp term) (not (core-quote-p term))
        (if (if (consp (car term))
                (core-clique-call-p (total-car (total-cdr (cdar term))) names)
              (member-p (car term) names))
            t
          (core-clique-arg-call-p (cdr term) names))))
 (defun core-clique-arg-call-p (terms names)
   (declare (xargs :guard t :measure (acl2-count terms)))
   (and (consp terms)
        (if (core-clique-call-p (car terms) names)
            t
          (core-clique-arg-call-p (cdr terms) names)))))

(defun core-clique-callers-p (defs names)
  (declare (xargs :guard t))
  (or (not (consp defs))
      (and (core-clique-call-p (total-car (total-cdr (total-cdr (car defs)))) names)
           (core-clique-callers-p (cdr defs) names))))

(defun core-event-data (form w)
  (declare (xargs :guard (guard-world-p w) :verify-guards nil))
  (let ((data (total-cdr form)))
    (case (total-car form)
      (:defpkg
       (let ((imports (total-car (total-cdr data)))
             (options (total-cdr (total-cdr data))))
         (and (core-quote-p imports)
              (or (equal options nil) (equal options (list nil nil t)))
              (list (if options :hidden-package :package) (total-car data)
                    (total-car (total-cdr imports))))))
      (:defun (let ((d (core-definition data))) (and d (cons :define d))))
      (:mutual-recursion
       (let* ((group (core-definitions data nil nil))
              (defs (total-cdr (total-cdr group))))
         (and group
              (or (w-bogus w) (not (consp (total-cdr defs)))
                  (and (guard-definition-list-p defs)
                       (core-clique-callers-p defs (def-names defs))))
              group)))
      (:bogus-mutual-recursion
       (and (member-p data '((nil) (t) (|KEYWORD::WARN|))) form))
      (:verify-termination
       (and (consp data) (symbolp (car data)) (true-listp data) form))
      (:defstobj
       (and (consp data) (symbolp (car data)) (null (cdr data)) form))
      (:defthm (let ((f (core-formula data t))) (and f (cons :theorem f))))
      (:defaxiom (let ((f (core-formula data nil))) (and f (cons :axiom f))))
      (:defmacro
       (and (consp data) (equal (cdr data) (list nil nil)) (list :reserve (car data))))
      (:encapsulate
       (let ((signatures (core-signatures (total-car data))))
         (and (consp signatures)
              (let ((formulas (core-witnesses (total-cdr data) signatures nil w)))
                (and (not (equal formulas :bad)) (list :constrain signatures formulas))))))
      (:defchoose
       (let* ((tail (total-cdr (total-cdr data)))
              (name (total-car data))
              (bound (total-car (total-cdr data)))
              (free (total-car tail))
              (body (core-logical-term (total-car (total-cdr tail))))
              (options (total-cdr (total-cdr tail))))
         (cond ((equal (len data) 4) (list :choose name bound free body nil))
               ((and (equal options (list '|KEYWORD::STRENGTHEN| t))
                     (symbol-listp free) (symbol-listp bound))
                (let ((second (choice-generated-variables free (app bound free) w)))
                  (if second
                      (list :choose name bound free body second)
                    (list :choose name bound free body nil t))))
               (t nil))))
      (otherwise nil))))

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
(defconst *acl2-head-chars* (coerce "ACL2::" 'list))
(defconst *core-setting-words*
  (word-table '("in-package" "set-ignore-ok" "set-irrelevant-formals-ok")
              '(:in-package :setting :setting)))
(defconst *ignore-setting-chars* (coerce "set-ignore-ok" 'list))
(defconst *irrelevant-setting-chars* (coerce "set-irrelevant-formals-ok" 'list))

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
(defun form-head-p (x word native)
  (declare (xargs :guard (character-listp word) :verify-guards nil))
  (if (and (consp x) (stringp (car x)) (consp (cdr x))
           (natp (car (cdr x))) (natp (cdr (cdr x)))
           (<= (cdr (cdr x)) (length (car x))))
      (let ((s (car x))
            (i (+ 1 (car (cdr x))))
            (end (cdr (cdr x))))
        (let* ((i (if (and native (chars-at-p s i *acl2-head-chars* end)) (+ i 6) i))
               (after (+ (len word) i)))
          (and (chars-at-p s i word end)
               (< after end)
               (let ((n (char-code (char s after))))
                 (not (if (equal n 45) t (and (< 96 n) (< n 123))))))))
    nil))

(defun in-package-form-p (x)
  (declare (xargs :guard t :verify-guards nil))
  (form-head-p x *in-package-chars* nil))

(defun core-control-form-p (x)
  (declare (xargs :guard t :verify-guards nil))
  (or (form-head-p x *in-package-chars* t)
      (form-head-p x *ignore-setting-chars* t)
      (form-head-p x *irrelevant-setting-chars* t)))

(defun core-uppercase (chars)
  (declare (xargs :guard t :verify-guards nil))
  (if (and (consp chars) (characterp (car chars)))
      (let* ((c (car chars)) (n (char-code c)))
        (cons (if (and (<= 97 n) (<= n 122)) (code-char (- n 32)) c)
              (core-uppercase (cdr chars))))
    nil))

; As PARSE-FORM, with ACL2 event heads.  A bare head must resolve to the
; event symbol in the current package.  The initial event package is ACL2.
(defun core-parse-form (chars words pkgs cur)
  (declare (xargs :guard (and (guard-trie-p pkgs :package)
                              (guard-current-package-p cur))
                  :verify-guards nil))
  (and (consp chars) (equal (car chars) #\()
       (let* ((qualified (prefix-p *acl2-head-chars* (cdr chars)))
              (start (if qualified (cddr (cddddr (cdr chars))) (cdr chars)))
              (r (lex-word start nil))
              (word (rev (car r)))
              (entry (pair-of word words)))
         (and entry
              (or (not cur) qualified
                  (let* ((name (core-uppercase word))
                         (pkg (car cur))
                         (rec (trie-get pkg pkgs))
                         (import (and rec (trie-get name (total-car (total-cdr rec)))))
                         (home (if (member-p (cdr entry) '(:defun :defmacro :in-package))
                                   *cl-chars* *acl2-chars*)))
                    (and rec
                         (if import
                             (let ((s (total-car import)))
                               (and (symbolp s) (equal (car (sym-parts s)) home)))
                           (equal pkg home)))))
              (let ((p (parse-loop (cdr r) (list (list (cdr entry))) nil pkgs cur)))
                (and p (equal (cdr p) nil) (car p)))))))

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

(defun core-control (x pkgs cur)
  (declare (xargs :guard (and (guard-trie-p pkgs :package)
                              (guard-current-package-p cur))
                  :verify-guards nil))
  (let ((form (core-parse-form (form-chars x) *core-setting-words* pkgs cur)))
    (and (consp form)
         (cond ((equal (car form) :in-package)
                (let ((new (in-package-current form pkgs))) (and new (cons t new))))
               ((and (equal (car form) :setting) (consp (cdr form))
                     (equal (cdr (cdr form)) nil)
                     (member-p (car (cdr form)) '(nil t |KEYWORD::WARN|)))
                (cons t cur))
               (t nil)))))

(defun core-forms-remain-p (forms pkgs cur)
  (declare (xargs :guard (and (guard-trie-p pkgs :package)
                              (guard-current-package-p cur))
                  :verify-guards nil))
  (if (consp forms)
      (if (core-control-form-p (car forms))
          (let ((control (core-control (car forms) pkgs cur)))
            (if control (core-forms-remain-p (cdr forms) pkgs (cdr control)) t))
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

; As NEXT-FORM, reading native events and skipping declaration settings.
(defun next-core-form (forms words cur w)
  (declare (xargs :guard (and (guard-current-package-p cur) (guard-world-p w))
                  :verify-guards nil))
  (if (consp forms)
      (let ((pkgs (w-pkgs w)) (x (car forms)))
        (if (core-control-form-p x)
            (let ((control (core-control x pkgs cur)))
              (if control
                  (next-core-form (cdr forms) words (cdr control) w)
                (cons nil (cons (cdr forms) cur))))
          (cons (core-parse-form (form-chars x) words pkgs cur)
                (cons (cdr forms) cur))))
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

(local
 (defthm next-core-form-shorter
   (implies (consp forms)
            (< (len (car (cdr (next-core-form forms words cur w)))) (len forms)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (disable core-control core-control-form-p core-parse-form
                                       form-chars)))))

(local
 (defthm core-forms-remain-are-cons
   (implies (core-forms-remain-p forms pkgs cur) (consp forms))
   :rule-classes :forward-chaining))

; ---------------------------------------------------------------------------
; The ground theory (spec/logic.md, section 3)

(defun set-sfacts (v w)
  (declare (xargs :guard (true-listp w)))
  (make-world (w-pkgs w) (w-names w) v (w-specials w) (w-counts w) (w-acl2 w)
              (w-bogus w)))

(defun set-specials (v w)
  (declare (xargs :guard (true-listp w)))
  (make-world (w-pkgs w) (w-names w) (w-sfacts w) v (w-counts w) (w-acl2 w)
              (w-bogus w)))

(defun set-acl2 (v w)
  (declare (xargs :guard (true-listp w)))
  (make-world (w-pkgs w) (w-names w) (w-sfacts w) (w-specials w) (w-counts w) v
              (w-bogus w)))

(defun specials-trie (l node)
  (declare (xargs :guard (symbol-listp l)))
  (if (consp l)
      (specials-trie (cdr l) (trie-put (sym-text (car l)) t node))
    node))

; The startup declarations can name these packages before supplying imports.
(defun initial-world ()
  (declare (xargs :guard t
                  :verify-guards nil))
  (put-entry t (list nil nil nil)
             (put-entry nil (list nil nil nil)
                        (declare-package *cl-chars* nil nil nil
                          (declare-package *acl2-chars* nil nil nil
                            (declare-package *keyword-chars* nil nil nil
                              (make-world nil nil nil nil (list 0 0 0 0) nil nil)))))))

(defun ground-event-data (form w)
  (declare (xargs :guard (guard-world-p w) :verify-guards nil))
  (if (equal (total-car form) :defconst)
      (let ((name (total-car (total-cdr form)))
            (value (total-car (total-cdr (total-cdr form)))))
        (and (equal (len form) 3) (core-quote-p value)
             (case name
               (|ACL2::*BOYMOO-PRIMITIVE-ARITIES*|
                (list :primitives (total-car (total-cdr value))))
               (|ACL2::*COMMON-LISP-SPECIALS-AND-CONSTANTS*|
                (list :specials (total-car (total-cdr value))))
               (|ACL2::*BOYMOO-INITIAL-NAMES*|
                (list :occupied (total-car (total-cdr value))))
               (|ACL2::*BOYMOO-INITIAL-UPGRADES*|
                (list :initial-upgrades (total-car (total-cdr value))))
               (otherwise nil))))
    (core-event-data form w)))

(defun guard-initial-upgrades-p (entries)
  (declare (xargs :guard t))
  (if (consp entries)
      (let* ((record (car entries)) (args (total-car record))
             (definition (total-cdr record)))
        (and (true-listp record) (consp args) (symbolp (car args)) (true-listp args)
             (consp definition)
             (or (equal (car definition) '|KEYWORD::ALL|) (symbol-listp (car definition)))
             (consp (cdr definition)) (guard-definition-list-p (cdr definition))
             (equal (car args) (total-car (total-car (cdr definition))))
             (guard-initial-upgrades-p (cdr entries))))
    (equal entries nil)))

(defun guard-ground-form-p (form)
  (declare (xargs :guard t))
  (and (true-listp form)
       (let ((data (cdr form)))
         (case (car form)
           ((:package :hidden-package)
            (and (stringp (car data)) (symbol-listp (cadr data))))
           ((:specials :occupied) (symbol-listp (car data)))
           (:initial-upgrades (guard-initial-upgrades-p (car data)))
           (:bogus-mutual-recursion (member-p data '((nil) (t) (|KEYWORD::WARN|))))
           (:primitives (constrain-fns-p (car data)))
           (:define (guard-definition-list-p (cdr data)))
           ((:axiom :theorem :reserve) (symbolp (car data)))
           (:constrain (and (constrain-fns-p (car data))
                            (formulas-shape-p (cadr data))
                            (symbol-listp (formula-names (cadr data)))))
           (:choose (and (symbolp (car data)) (true-listp (cadr data))))
           (otherwise nil)))))

(defconst *ground-clause-prefix* (coerce "BM-CLAUSE-" 'list))

(defun ground-lowercase (chars)
  (declare (xargs :guard t :verify-guards nil))
  (if (and (consp chars) (characterp (car chars)))
      (let* ((c (car chars)) (n (char-code c)))
        (cons (if (and (<= 65 n) (<= n 90)) (code-char (+ n 32)) c)
              (ground-lowercase (cdr chars))))
    nil))

(defun ground-clause-name (symbol)
  (declare (xargs :guard (symbolp symbol) :verify-guards nil))
  (let* ((parts (sym-parts symbol)) (name (cdr parts)))
    (and (equal (car parts) *acl2-chars*) (prefix-p *ground-clause-prefix* name)
         (coerce (ground-lowercase (nthcdr (len *ground-clause-prefix*) name)) 'string))))

(defun ground-literals (formula)
  (declare (xargs :guard t))
  (if (and (consp formula) (equal (car formula) '|COMMON-LISP::OR|)
           (true-listp (cdr formula)))
      (cdr formula)
    (list formula)))

(defun reserve-ground-names (names w)
  (declare (xargs :guard (and (symbol-listp names) (guard-world-p w))
                  :verify-guards nil))
  (if (consp names)
      (reserve-ground-names (cdr names)
                            (if (name-entry (car names) w)
                                w
                              (put-entry (car names) *initial-name-record* w)))
    w))

(defun install-initial-upgrades (entries w)
  (declare (xargs :guard (and (guard-initial-upgrades-p entries) (guard-world-p w))
                  :verify-guards nil))
  (if (consp entries)
      (install-initial-upgrades (cdr entries)
                                (put-entry (caar (car entries))
                                           (list nil nil (cons :initial-definition (car entries)))
                                           w))
    w))

; Install the package rules, function equations, axioms and checked clauses
; of the initial world before reading ordinary documents.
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
     ((equal word :hidden-package)
      (declare-package (coerce (car data) 'list) (cadr data) t nil w))
     ((equal word :specials)
      (set-specials (specials-trie (car data) nil) w))
     ((equal word :primitives)
      (enable-fns (constrain-arities (car data)) w))
     ((equal word :occupied)
      (reserve-ground-names (car data) w))
     ((equal word :initial-upgrades)
      (install-initial-upgrades (car data) w))
     ((equal word :bogus-mutual-recursion)
      (set-bogus (if (car data) t nil) w))
     ((equal word :define)
      (add-definitions (cdr data) w))
     ((equal word :constrain)
      (add-constraint (constrain-arities (car data)) (cadr data) w))
     ((equal word :choose)
      (let* ((name (car data)) (bound (cadr data)) (free (caddr data))
             (body (cadddr data)) (free2 (nth 4 data))
             (formula (choice-axiom name bound free body free2 (or free2 (nth 5 data)))))
        (put-entry name (list (len free) (unit-fact formula) nil) w)))
     ((equal word :reserve)
      (put-entry (car data) (list nil nil nil) w))
     ((member-p word '(:axiom :theorem))
      (let* ((name (car data))
             (clause-name (and (equal word :theorem) (ground-clause-name name)))
             (literals (ground-literals (cadr data)))
             (fact (cons literals (sizes literals))))
        (if clause-name
            (set-sfacts (cons (cons clause-name fact) (w-sfacts w)) w)
          (put-entry name (list nil fact nil) w))))
     (t w))))

; The forms of the ground theory, from TEXT-FORMS, with the current package
; CUR, which is NIL at the start of the text.
(defun load-ground (forms cur w)
  (declare (xargs :guard (and (guard-current-package-p cur)
                              (guard-world-p w))
                  :verify-guards nil
                  :measure (len forms)
                  :hints (("Goal" :in-theory (disable next-core-form core-forms-remain-p
                                                    ground-event-data)))))
  (if (core-forms-remain-p forms (w-pkgs w) cur)
      (let* ((next (next-core-form forms *ground-words* cur w))
             (form (ground-event-data (car next) w)))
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
(defun admit (form original input w)
  (declare (xargs :guard (and (true-listp form) (true-listp original) (guard-world-p w))
                  :verify-guards nil))
  (let ((r (prepare-statement form original input w)))
    (if (and (member-p input '(:library :initial-library)) (consp r) (cdr r))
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
           (let ((r (prepare-statement form nil :proofs w)))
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
                                                    next-core-form core-forms-remain-p
                                                    core-event-data prepare-statement proof-form)))))
  (let* ((library (member-p input '(:library :initial-library)))
         (sname (if library "library" "statements"))
         (pname (if library "library-proofs" "proofs"))
         (pkgs (w-pkgs w)))
    (if (equal ctx nil)
        (if (core-forms-remain-p sforms pkgs scur)
            (let* ((next (next-core-form sforms *statement-words* scur w))
                   (original (car next))
                   (form (core-event-data original w)))
              (if form
                  (let ((r (if (and library (not (forms-remain-p pforms pkgs)))
                               (admit form original input w)
                             (prepare-statement form original input w))))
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

(defun check-with-library (ground library statements proofs library-proofs input)
  (declare (xargs :guard (and (stringp ground) (stringp library)
                             (stringp statements) (stringp proofs)
                             (stringp library-proofs))
                  :verify-guards nil))
  (let ((g (load-ground (text-forms ground) nil (initial-world))))
    (if (equal g :bad)
        (list "the ground theory could not be read" "")
      (let ((w (run (text-forms library) 0 nil (text-forms library-proofs) 0 nil
                    nil input g)))
        (if (rejected-p w)
            (rejection-verdict w)
          (let ((w (run (text-forms statements) 0 nil (text-forms proofs) 0 nil
                        nil :statements w)))
            (if (rejected-p w)
                (rejection-verdict w)
              (list (verdict w) ""))))))))

(defun check-four (ground library statements proofs library-proofs)
  (declare (xargs :guard (and (stringp ground) (stringp library)
                             (stringp statements) (stringp proofs)
                             (stringp library-proofs))
                  :verify-guards nil))
  (check-with-library ground library statements proofs library-proofs :library))

(defun check-startup-audit (ground library statements proofs library-proofs)
  (declare (xargs :guard (and (stringp ground) (stringp library)
                             (stringp statements) (stringp proofs)
                             (stringp library-proofs))
                  :verify-guards nil))
  (check-with-library ground library statements proofs library-proofs :initial-library))

(defun check (ground library statements proofs)
  (declare (xargs :guard (and (stringp ground) (stringp library)
                             (stringp statements) (stringp proofs))
                  :verify-guards nil))
  (check-four ground library statements proofs ""))
