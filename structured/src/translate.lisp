; translate.lisp: terms as ACL2 translates them, and the parse of the
; structured forms into the representation that elaborate.lisp walks.
;
; == Terms ==
;
; A term of the structured text is an untranslated term of ACL2
; (structured/SPEC.md, section 4). It is translated exactly as ACL2 8.7
; translates it, into the checker's terms (structured/src/INTERFACE.md,
; section 1.2): integers, strings, keywords, T and NIL are quoted; a
; call of a function is checked against the function's
; arity in the world, or among the local definitions of the text; and
; these macros of ACL2 are expanded as ACL2's definitions expand them,
; following the expanders of bootstrap/light-to-core.core: AND, OR, COND,
; LIST, LIST*, APPEND, +, -, *, /, 1+, 1-, <=, >, >=, CAAR to CDDDDR,
; FIRST to NINTH, REST and LET*. A macro of the books given to the
; compiler (structured/SPEC.md, section 4.1) is expanded by its template.
; LET and a LAMBDA application give ACL2's
; closed LAMBDA: its formals are the bound variables followed by the other
; variables of the body, in the order of ACL2's ALL-VARS. A symbol whose
; name begins with ? and that names an abbreviation in scope stands for
; the abbreviation's translated term; ? alone is kept as a variable, the
; hole of a draft.
;
; == Parsed forms ==
;
; POS is the byte offset of a form in the text. A parsed text is a list
; of items:
;
;   (:DEFINE POS NAME FORMALS BODY)
;   (:LEMMA POS NAME FORMULA BODY)
;   (:PROOF POS NAME BODY)
;   (:TERMINATION POS NAME MEASURE BODY)
;   (:TRANSITIVITY POS R1 R2 R FACT)
;
; A BODY is (:BY POS JUST) or (:STEPS STEP...). A STEP is one of
;
;   (:ASSUME POS ((LABEL . FORMULA) ...))
;   (:ABBREV POS ((NAME . TERM) ...))
;   (:OBTAIN POS NAME TERM)
;   (:STEP POS KIND LABEL FORMULA JUST)   KIND :HAVE :HENCE :SHOW :THUS
;   (:CALC POS CALC)
;   (:CASES POS LABEL CASES)              CASES ((POS FORMULA STEPS) ...)
;   (:INDUCT POS CALL MEASURE JUST CASES) MEASURE a term or NIL
;
; LABEL is a symbol or NIL. Abbreviations are already expanded in every
; later term of their block, so the :ABBREV and :OBTAIN steps only record
; them. A JUST is
;
;   NIL                         none given: a step without :by
;   (:REFS REF...)              references; () gives (:REFS)
;   (:PROC NAME REFS OPTIONS)   a named procedure: NAME is :OPEN, :REWRITE,
;                               :REWRITE*, :EVAL, :PROP or :CONGRUENCE;
;                               OPTIONS is an alist with (:THEN . REFS),
;                               (:ALL . T) and (:REPEAT . T)
;   (:GAP)                      a hole
;   (:CALC . CALC)              a chain given as a step's justification
;
; A REF is a symbol (a fact, definition or label), a string (a ground
; clause by its name) or (:INSTANCE NAME ((VARIABLE . TERM) ...)). A CALC
; is (T0 LINKS) with
; LINKS a list of (RELATION JUST TERM POS), RELATION being one of the
; strings "=", "==>", "<==", "<" and "<=".

(in-package "BOYMOO-STRUCTURED")

(program)

; == Positions ==

; The offset of the form whose WHERE is W.
(defun tr-pos (w)
  (if (consp w) (car w) w))

; The WHERE of element N, from 0, of the list whose WHERE is W, or the
; list's own offset when the element has none.
(defun tr-nth-where (n w)
  (if (consp w)
      (let ((ws (nthcdr n (cdr w))))
        (if (consp ws) (car ws) (car w)))
    w))

; The WHEREs of the elements of the list whose WHERE is W, from element N.
(defun tr-wheres-from (n w)
  (if (consp w) (nthcdr n (cdr w)) nil))

; The syntax error at the form of WHERE W.
(defun tr-syntax (w message)
  (err-make :syntax (tr-pos w) message nil))

; == Names ==

(defun tr-symbol-text (x)
  (err-symbol-text x))

; Whether X is a symbol other than NIL whose name is NAME.
(defun tr-named-p (x name)
  (rd-named-p x name))

; Whether X is the keyword named NAME.
(defun tr-keyword-p (x name)
  (if (symbolp x)
      (if x
          (if (equal (k-symbol-package x) "KEYWORD")
              (equal (k-symbol-name x) name)
            nil)
        nil)
    nil))

; Whether X is a keyword.
(defun tr-keywordp (x)
  (if (symbolp x)
      (if x (equal (k-symbol-package x) "KEYWORD") nil)
    nil))

; Whether X is a symbol that may name a fact, label or function: not
; NIL, T or a keyword.
(defun tr-name-p (x)
  (if (symbolp x)
      (if (eq x nil) nil (if (eq x t) nil (not (tr-keywordp x))))
    nil))

; The name of the head of the form X, or NIL.
(defun tr-head (x)
  (if (consp x)
      (if (tr-name-p (car x)) (k-symbol-name (car x)) nil)
    nil))

; Whether the name of the symbol X begins with ?.
(defun tr-abbrev-name-p (x)
  (if (tr-name-p x)
      (let ((name (k-symbol-name x)))
        (if (< 0 (length name)) (equal (char name 0) #\?) nil))
    nil))

; == Variables ==

(mutual-recursion

; ACL2's ALL-VARS1: the variables of TERM before ANS, each once, in
; reverse order of first occurrence; a lambda's body is not entered.
(defun tr-all-vars1 (term ans)
  (if (symbolp term)
      (if (member-equal term ans) ans (cons term ans))
    (if (eq (car term) 'quote)
        ans
      (tr-all-vars1-list (cdr term) ans))))

(defun tr-all-vars1-list (terms ans)
  (if (consp terms)
      (tr-all-vars1-list (cdr terms) (tr-all-vars1 (car terms) ans))
    ans))
)

; ACL2's ALL-VARS.
(defun tr-all-vars (term)
  (tr-all-vars1 term nil))

; The elements of X that are not in Y, in the order of X.
(defun tr-set-difference (x y)
  (if (consp x)
      (if (member-equal (car x) y)
          (tr-set-difference (cdr x) y)
        (cons (car x) (tr-set-difference (cdr x) y)))
    nil))

; ACL2's closed lambda for a LET: ((LAMBDA (FORMALS . EXTRA) BODY)
; ACTUALS . EXTRA), EXTRA being the other variables of BODY.
(defun tr-make-lambda-term (formals actuals body)
  (let ((extra (tr-set-difference (tr-all-vars body) formals)))
    (cons (list 'lambda (append formals extra) body)
          (append actuals extra))))

; Whether VARS is a list of distinct variables of WORLD.
(defun tr-variables-p (vars world)
  (if (consp vars)
      (if (k-variable-p (car vars) world)
          (if (member-equal (car vars) (cdr vars))
              nil
            (tr-variables-p (cdr vars) world))
        nil)
    (null vars)))

; == Macros ==

(defun tr-and-macro (args)
  (if (consp args)
      (if (consp (cdr args))
          (list 'if (car args) (tr-and-macro (cdr args)) nil)
        (car args))
    t))

(defun tr-or-macro (args)
  (if (consp args)
      (if (consp (cdr args))
          (list 'if (car args) (car args) (tr-or-macro (cdr args)))
        (car args))
    nil))

(defun tr-list-macro (args)
  (if (consp args)
      (list 'cons (car args) (tr-list-macro (cdr args)))
    nil))

(defun tr-list*-macro (args)
  (if (endp (cdr args))
      (car args)
    (list 'cons (car args) (tr-list*-macro (cdr args)))))

; XXXJOIN: (FN A1 (FN A2 ... (FN An-1 An))) for at least two ARGS.
(defun tr-xxxjoin (fn args)
  (if (cdr (cdr args))
      (list fn (car args) (tr-xxxjoin fn (cdr args)))
    (cons fn args)))

; The number that the form X is, when X is a number or the quotation of
; one; else X.
(defun tr-unquote-number (x)
  (if (and (consp x)
           (eq (car x) 'quote)
           (consp (cdr x))
           (acl2-numberp (car (cdr x)))
           (null (cdr (cdr x))))
      (car (cdr x))
    x))

(defun tr-cond-clausesp (clauses)
  (if (consp clauses)
      (if (and (consp (car clauses))
               (true-listp (car clauses))
               (< (len (car clauses)) 3))
          (tr-cond-clausesp (cdr clauses))
        nil)
    (null clauses)))

(defun tr-cond-macro (clauses)
  (if (consp clauses)
      (if (and (eq (car (car clauses)) t) (null (cdr clauses)))
          (if (cdr (car clauses))
              (car (cdr (car clauses)))
            (car (car clauses)))
        (if (cdr (car clauses))
            (list 'if (car (car clauses)) (car (cdr (car clauses)))
                  (tr-cond-macro (cdr clauses)))
          (list 'or (car (car clauses)) (tr-cond-macro (cdr clauses)))))
    nil))

(defun tr-let*-bindingsp (bindings)
  (if (consp bindings)
      (if (and (consp (car bindings)) (symbolp (car (car bindings))))
          (tr-let*-bindingsp (cdr bindings))
        nil)
    (null bindings)))

(defun tr-let*-macro (bindings body)
  (if (endp bindings)
      body
    (list 'let (list (car bindings)) (tr-let*-macro (cdr bindings) body))))

; The parts (OUTER . INNER) of a c[ad]r macro named NAME, CAAR to CDDDDR,
; whose expansion is (OUTER (INNER X)), or NIL.
(defun tr-cxr-letters-p (cs)
  (if (consp cs)
      (if (or (equal (car cs) #\A) (equal (car cs) #\D))
          (tr-cxr-letters-p (cdr cs))
        nil)
    t))

(defun tr-cxr-parts (f)
  (if (equal (symbol-package-name f) "COMMON-LISP")
      (let* ((name (symbol-name f))
             (n (length name)))
        (if (and (<= 4 n) (<= n 6)
                 (equal (char name 0) #\C)
                 (equal (char name (- n 1)) #\R)
                 (tr-cxr-letters-p (coerce (subseq name 1 (- n 1)) 'list)))
            (cons (intern-in-package-of-symbol
                   (coerce (list #\C (char name 1) #\R) 'string) 'car)
                  (intern-in-package-of-symbol
                   (concatenate 'string "C" (subseq name 2 n)) 'car))
          nil))
    nil))

; The expansion of the Nth of FIRST to NINTH, from 1, at X.
(defun tr-nth-expansion (n x)
  (cond ((equal n 1) (list 'car x))
        ((equal n 2) (list 'cadr x))
        ((equal n 3) (list 'caddr x))
        ((equal n 4) (list 'cadddr x))
        (t (let ((y (list 'cddddr x)))
             (cond ((equal n 5) (list 'car y))
                   ((equal n 6) (list 'cadr y))
                   ((equal n 7) (list 'caddr y))
                   ((equal n 8) (list 'cadddr y))
                   (t (list 'car (list 'cddddr y))))))))

; The position of F among FIRST to NINTH, from 1, or NIL.
(defun tr-nth-macro-index (f)
  (cond ((eq f 'first) 1) ((eq f 'second) 2) ((eq f 'third) 3)
        ((eq f 'fourth) 4) ((eq f 'fifth) 5) ((eq f 'sixth) 6)
        ((eq f 'seventh) 7) ((eq f 'eighth) 8) ((eq f 'ninth) 9)
        (t nil)))

; The error for a macro call X with the wrong arguments.
(defun tr-bad-args (x w)
  (tr-syntax w (concatenate 'string "the macro " (tr-symbol-text (car x))
                            " is given the wrong arguments")))

; The expansion of the macro call X, whose arguments are a true list:
; (MV HANDLED ERROR EXPANSION), HANDLED being NIL when the car of X names
; none of the macros.
(defun tr-expand (x w)
  (let ((f (car x))
        (args (cdr x))
        (n (len (cdr x))))
    (cond ((eq f 'and) (mv t nil (tr-and-macro args)))
          ((eq f 'or) (mv t nil (tr-or-macro args)))
          ((eq f 'list) (mv t nil (tr-list-macro args)))
          ((eq f 'list*)
           (if (consp args)
               (mv t nil (tr-list*-macro args))
             (mv t (tr-bad-args x w) nil)))
          ((eq f 'cond)
           (if (tr-cond-clausesp args)
               (mv t nil (tr-cond-macro args))
             (mv t (tr-bad-args x w) nil)))
          ((eq f 'let*)
           (if (and (equal n 2) (tr-let*-bindingsp (car args)))
               (mv t nil (tr-let*-macro (car args) (car (cdr args))))
             (mv t (tr-bad-args x w) nil)))
          ((eq f '+)
           (mv t nil (cond ((equal n 0) 0)
                           ((equal n 1) (list 'acl2::binary-+ 0 (car args)))
                           (t (tr-xxxjoin 'acl2::binary-+ args)))))
          ((eq f '*)
           (mv t nil (cond ((equal n 0) 1)
                           ((equal n 1) (list 'acl2::binary-* 1 (car args)))
                           (t (tr-xxxjoin 'acl2::binary-* args)))))
          ((eq f '-)
           (cond ((equal n 2)
                  (let ((y (tr-unquote-number (car (cdr args)))))
                    (mv t nil (if (acl2-numberp y)
                                  (list 'acl2::binary-+ (- y) (car args))
                                (list 'acl2::binary-+ (car args)
                                      (list 'acl2::unary-- y))))))
                 ((equal n 1)
                  (let ((a (tr-unquote-number (car args))))
                    (mv t nil (if (acl2-numberp a)
                                  (- a)
                                (list 'acl2::unary-- a)))))
                 (t (mv t (tr-bad-args x w) nil))))
          ((eq f '/)
           (cond ((equal n 2)
                  (mv t nil (list 'acl2::binary-* (car args)
                                  (list 'acl2::unary-/ (car (cdr args))))))
                 ((equal n 1) (mv t nil (list 'acl2::unary-/ (car args))))
                 (t (mv t (tr-bad-args x w) nil))))
          ((eq f '1+)
           (if (equal n 1)
               (mv t nil (list '+ 1 (car args)))
             (mv t (tr-bad-args x w) nil)))
          ((eq f '1-)
           (if (equal n 1)
               (mv t nil (list '- (car args) 1))
             (mv t (tr-bad-args x w) nil)))
          ((eq f '<=)
           (if (equal n 2)
               (mv t nil (list 'not (list '< (car (cdr args)) (car args))))
             (mv t (tr-bad-args x w) nil)))
          ((eq f '>)
           (if (equal n 2)
               (mv t nil (list '< (car (cdr args)) (car args)))
             (mv t (tr-bad-args x w) nil)))
          ((eq f '>=)
           (if (equal n 2)
               (mv t nil (list 'not (list '< (car args) (car (cdr args)))))
             (mv t (tr-bad-args x w) nil)))
          ((eq f 'append)
           (mv t nil (cond ((equal n 0) nil)
                           ((equal n 1) (car args))
                           (t (tr-xxxjoin 'acl2::binary-append args)))))
          ((eq f 'rest)
           (if (equal n 1)
               (mv t nil (list 'cdr (car args)))
             (mv t (tr-bad-args x w) nil)))
          (t
           (let ((k (tr-nth-macro-index f)))
             (if k
                 (if (equal n 1)
                     (mv t nil (tr-nth-expansion k (car args)))
                   (mv t (tr-bad-args x w) nil))
               (let ((parts (tr-cxr-parts f)))
                 (if parts
                     (if (equal n 1)
                         (mv t nil (list (car parts)
                                         (list (cdr parts) (car args))))
                       (mv t (tr-bad-args x w) nil))
                   (mv nil nil nil)))))))))

; Whether X is the reader's node (HEAD X . :END) for a backquote, comma
; or ,@ (read.lisp).
(defun tr-reader-node-p (x head)
  (and (consp x) (equal (car x) head) (consp (cdr x)) (equal (cddr x) :end)))

; Whether X is a template of FORMALS: no ,@, no backquote inside, and
; every comma before one of FORMALS.
(defun tr-template-p (x formals)
  (cond ((atom x) t)
        ((or (tr-reader-node-p x :backquote) (tr-reader-node-p x :comma-at)) nil)
        ((tr-reader-node-p x :comma) (if (member-eq (cadr x) formals) t nil))
        (t (and (tr-template-p (car x) formals) (tr-template-p (cdr x) formals)))))

; TEMPLATE with each comma node before a formal replaced by the formal's
; value in BINDINGS.
(defun tr-fill-template (x bindings)
  (cond ((atom x) x)
        ((tr-reader-node-p x :comma) (cdr (assoc-eq (cadr x) bindings)))
        (t (cons (tr-fill-template (car x) bindings)
                 (tr-fill-template (cdr x) bindings)))))

; The number of conses of X, counted up to LIMIT.
(defun tr-size (x acc limit)
  (cond ((< limit acc) acc)
        ((atom x) acc)
        (t (tr-size (cdr x) (tr-size (car x) (+ acc 1) limit) limit))))

; == Translation ==

; The translation of the symbol X in term position.
(defun tr-symbol (x w abbrevs world)
  (cond ((eq x t) (mv nil ''t))
        ((eq x nil) (mv nil ''nil))
        ((tr-keywordp x) (mv nil (list 'quote x)))
        (t (let ((a (assoc-equal x abbrevs)))
             (cond (a (mv nil (cdr a)))
                   ((and (tr-abbrev-name-p x)
                         (not (equal (k-symbol-name x) "?")))
                    (mv (err-make :name (tr-pos w)
                                  (concatenate 'string "no abbreviation named "
                                               (tr-symbol-text x)
                                               " is in scope")
                                  nil)
                        nil))
                   ((k-variable-p x world) (mv nil x))
                   (t (mv (tr-syntax w (concatenate 'string (tr-symbol-text x)
                                                    " is not a variable"))
                          nil)))))))

; Whether X is a list of lists (VAR FORM).
(defun tr-doublets-p (x)
  (if (consp x)
      (and (true-listp (car x))
           (equal (len (car x)) 2)
           (tr-doublets-p (cdr x)))
    (null x)))

; The first and second elements of each list of X.
(defun tr-strip-cars (x)
  (if (consp x) (cons (car (car x)) (tr-strip-cars (cdr x))) nil))

(defun tr-strip-cadrs (x)
  (if (consp x) (cons (car (cdr (car x))) (tr-strip-cadrs (cdr x))) nil))

; The doublets (V A) of the elements of VARS and ARGS.
(defun tr-doublets (vars args)
  (if (consp vars)
      (cons (list (car vars) (car args)) (tr-doublets (cdr vars) (cdr args)))
    nil))

(mutual-recursion

; The term of the form X, whose WHERE is W: (MV ERROR TERM). ABBREVS
; pairs abbreviation names with terms; EXTRA pairs the names of local
; definitions with their arities.
(defun tr-term (x w abbrevs extra world)
  (cond ((symbolp x) (tr-symbol x w abbrevs world))
        ((atom x) (mv nil (list 'quote x)))
        ((eq (car x) 'quote)
         (if (and (consp (cdr x)) (null (cdr (cdr x))))
             (mv nil x)
           (mv (tr-syntax w "the form of a quoted constant is (quote x)") nil)))
        ((not (true-listp x))
         (mv (tr-syntax w "a call must be a proper list") nil))
        ((symbolp (car x)) (tr-call x w abbrevs extra world))
        ((and (consp (car x)) (eq (car (car x)) 'lambda))
         (tr-lambda-application x w abbrevs extra world))
        (t (mv (tr-syntax w "a call must begin with a function name or a lambda expression")
               nil))))

; The terms of the forms XS, whose WHEREs are WS, else POS.
(defun tr-terms (xs ws pos abbrevs extra world)
  (if (consp xs)
      (mv-let (err first)
        (tr-term (car xs) (if (consp ws) (car ws) pos) abbrevs extra world)
        (if err
            (mv err nil)
          (mv-let (err rest)
            (tr-terms (cdr xs) (if (consp ws) (cdr ws) nil) pos
                      abbrevs extra world)
            (if err (mv err nil) (mv nil (cons first rest))))))
    (mv nil nil)))

; A call X whose car is a symbol: LET, a macro, or a function.
(defun tr-call (x w abbrevs extra world)
  (let ((f (car x)))
    (if (eq f 'let)
        (tr-let x w abbrevs extra world)
      (mv-let (handled err expansion)
        (tr-expand x w)
        (if handled
            (if err
                (mv err nil)
              (tr-term expansion (tr-pos w) abbrevs extra world))
          (let* ((local (assoc-equal f extra))
                 (arity (if local (cdr local) (k-arity f world))))
            (cond ((and (consp arity) (equal (car arity) :cyclic))
                   (mv (err-make :name (tr-pos w)
                                 (concatenate 'string "the macro " (tr-symbol-text f)
                                              " expands, through its templates, into a call of itself")
                                 nil)
                       nil))
                  ((and (consp arity) (equal (car arity) :macro))
                   (if (equal (len (cadr arity)) (len (cdr x)))
                       (let ((expansion (tr-fill-template (caddr arity)
                                                          (pairlis$ (cadr arity) (cdr x)))))
                         (if (< 100000 (tr-size expansion 0 100000))
                             (mv (err-make :bound (tr-pos w)
                                           (concatenate 'string "the expansion of the macro "
                                                        (tr-symbol-text f)
                                                        " exceeds 100,000 conses")
                                           nil)
                                 nil)
                           (tr-term expansion (tr-pos w) abbrevs extra world)))
                     (mv (tr-syntax w (concatenate
                                       'string "the macro " (tr-symbol-text f) " takes "
                                       (err-integer-text (len (cadr arity)))
                                       " arguments, not "
                                       (err-integer-text (len (cdr x)))))
                         nil)))
                  ((null arity)
                   (mv (err-make :name (tr-pos w)
                                 (concatenate 'string "no function is named "
                                              (tr-symbol-text f))
                                 nil)
                       nil))
                  ((not (equal arity (len (cdr x))))
                   (mv (tr-syntax w (concatenate
                                     'string (tr-symbol-text f) " takes "
                                     (err-integer-text arity)
                                     " arguments, not "
                                     (err-integer-text (len (cdr x)))))
                       nil))
                  (t (mv-let (err args)
                       (tr-terms (cdr x) (tr-wheres-from 1 w) (tr-pos w)
                                 abbrevs extra world)
                       (if err (mv err nil) (mv nil (cons f args))))))))))))

; ((LAMBDA FORMALS BODY) . ARGS), translated as
; (LET ((FORMAL ARG) ...) BODY), as ACL2 does.
(defun tr-lambda-application (x w abbrevs extra world)
  (let ((fn (car x)))
    (if (and (true-listp fn) (equal (len fn) 3) (true-listp (car (cdr fn))))
        (if (equal (len (car (cdr fn))) (len (cdr x)))
            (tr-let (list 'let (tr-doublets (car (cdr fn)) (cdr x))
                          (car (cdr (cdr fn))))
                    (tr-pos w) abbrevs extra world)
          (mv (tr-syntax w "a lambda expression is given the wrong number of arguments")
              nil))
      (mv (tr-syntax w "the form of a lambda expression is (lambda (formals) body)")
          nil))))

; (LET ((VAR FORM) ...) BODY): ACL2's closed lambda.
(defun tr-let (x w abbrevs extra world)
  (if (and (true-listp x)
           (equal (len x) 3)
           (true-listp (car (cdr x)))
           (tr-doublets-p (car (cdr x))))
      (let ((vars (tr-strip-cars (car (cdr x)))))
        (if (tr-variables-p vars world)
            (mv-let (err values)
              (tr-terms (tr-strip-cadrs (car (cdr x))) nil (tr-pos w)
                        abbrevs extra world)
              (if err
                  (mv err nil)
                (mv-let (err body)
                  (tr-term (car (cdr (cdr x))) (tr-nth-where 2 w)
                           abbrevs extra world)
                  (if err
                      (mv err nil)
                    (mv nil (tr-make-lambda-term vars values body))))))
          (mv (tr-syntax w "a let must bind distinct variables") nil)))
    (mv (tr-syntax w "the form of a let is (let ((var term) ...) body)") nil)))

)

; The term of the form X with no abbreviations and no local functions.
(defun tr-plain-term (x w world)
  (tr-term x w nil nil world))

; == Structured forms ==

; The WHERE of element N, from 0, of the elements whose WHEREs are WS,
; else POS.
(defun tr-ws-nth (n ws pos)
  (let ((tail (nthcdr n ws)))
    (if (consp tail) (car tail) pos)))

; The elements XS split at the keyword :BY: (MV BEFORE AFTER FOUND),
; BEFORE in order after the reversed BEFORE given.
(defun tr-split-by (xs before)
  (if (consp xs)
      (if (eq (car xs) :by)
          (mv (revappend before nil) (cdr xs) t)
        (tr-split-by (cdr xs) (cons (car xs) before)))
    (mv (revappend before nil) nil nil)))

; The keyword of a named procedure, or NIL.
(defun tr-procedure-p (x)
  (if (eq x :open) t
    (if (eq x :rewrite) t
      (if (eq x :rewrite*) t
        (if (eq x :eval) t
          (if (eq x :prop) t
            (eq x :congruence)))))))

; The calc relation that X names, as a string, or NIL.
(defun tr-relation (x)
  (cond ((tr-named-p x "=") "=")
        ((tr-named-p x "==>") "==>")
        ((tr-named-p x "<==") "<==")
        ((tr-named-p x "<") "<")
        ((tr-named-p x "<=") "<=")
        (t nil)))

; The bindings ((VAR . TERM) ...) of the forms (VAR TERM) XS of an
; instance: (MV ERROR BINDINGS).
(defun tr-bindings (xs ws pos abbrevs extra world)
  (if (consp xs)
      (let ((x (car xs))
            (w (tr-ws-nth 0 ws pos)))
        (if (and (true-listp x)
                 (equal (len x) 2)
                 (k-variable-p (car x) world))
            (mv-let (err term)
              (tr-term (car (cdr x)) (tr-nth-where 1 w) abbrevs extra world)
              (if err
                  (mv err nil)
                (mv-let (err rest)
                  (tr-bindings (cdr xs) (cdr ws) pos abbrevs extra world)
                  (if err
                      (mv err nil)
                    (mv nil (cons (cons (car x) term) rest))))))
          (mv (tr-syntax w "a binding of an instance is (variable term)") nil)))
    (mv nil nil)))

; The instance (:INSTANCE NAME ((VAR . TERM) ...)) of the form X. With
; no binding, (:INSTANCE NAME) is NAME itself, as in ACL2.
(defun tr-instance (x w abbrevs extra world)
  (if (and (true-listp x)
           (consp (cdr x))
           (or (tr-name-p (car (cdr x))) (stringp (car (cdr x)))))
      (if (atom (cdr (cdr x)))
          (mv nil (car (cdr x)))
      (mv-let (err bindings)
        (tr-bindings (cdr (cdr x)) (tr-wheres-from 2 w) (tr-pos w)
                     abbrevs extra world)
        (if err
            (mv err nil)
          (mv nil (list :instance (car (cdr x)) bindings)))))
    (mv (tr-syntax w "the form of an instance is (:instance name (variable term) ...)")
        nil)))

; The reference of the form X: a name, or an instance.
(defun tr-ref (x w abbrevs extra world)
  (cond ((or (tr-name-p x) (stringp x)) (mv nil x))
        ((and (consp x) (eq (car x) :instance))
         (tr-instance x w abbrevs extra world))
        (t (mv (tr-syntax w "a reference is a name, a string or (:instance name (variable term) ...)")
               nil))))

; The references of the forms XS.
(defun tr-refs (xs ws pos abbrevs extra world)
  (if (consp xs)
      (mv-let (err ref)
        (tr-ref (car xs) (tr-ws-nth 0 ws pos) abbrevs extra world)
        (if err
            (mv err nil)
          (mv-let (err rest)
            (tr-refs (cdr xs) (cdr ws) pos abbrevs extra world)
            (if err (mv err nil) (mv nil (cons ref rest))))))
    (mv nil nil)))

; The arguments XS of a named procedure: references, then after :THEN
; the references of the then-list; :ALL may appear anywhere.
; (MV ERROR REFS OPTIONS).
(defun tr-proc-args (xs ws pos in-then refs thens flags abbrevs extra world)
  (if (consp xs)
      (let ((x (car xs)))
        (cond ((eq x :then)
               (tr-proc-args (cdr xs) (cdr ws) pos t refs thens flags
                             abbrevs extra world))
              ((member-eq x '(:all :repeat))
               (tr-proc-args (cdr xs) (cdr ws) pos in-then refs thens
                             (cons (cons x t) flags) abbrevs extra world))
              (t (mv-let (err ref)
                   (tr-ref x (tr-ws-nth 0 ws pos) abbrevs extra world)
                   (cond (err (mv err nil nil))
                         (in-then
                          (tr-proc-args (cdr xs) (cdr ws) pos in-then refs
                                        (cons ref thens) flags abbrevs extra world))
                         (t
                          (tr-proc-args (cdr xs) (cdr ws) pos in-then
                                        (cons ref refs) thens flags
                                        abbrevs extra world)))))))
    (mv nil
        (revappend refs nil)
        (append (if thens (list (cons :then (revappend thens nil))) nil)
                (revappend flags nil)))))

(mutual-recursion

; The justification of the form X, after :BY or as a calc hint:
; (MV ERROR JUST).
(defun tr-just (x w abbrevs extra world)
  (cond ((null x) (mv nil (list :refs)))
        ((eq x :gap) (mv nil (list :gap)))
        ((or (tr-name-p x) (stringp x)) (mv nil (list :refs x)))
        ((not (true-listp x))
         (mv (tr-syntax w "a justification is a reference, a list of references, a procedure or :gap")
             nil))
        ((eq (car x) :instance)
         (mv-let (err ref)
           (tr-instance x w abbrevs extra world)
           (if err (mv err nil) (mv nil (list :refs ref)))))
        ((tr-procedure-p (car x))
         (mv-let (err refs options)
           (tr-proc-args (cdr x) (tr-wheres-from 1 w) (tr-pos w) nil nil nil nil
                         abbrevs extra world)
           (cond (err (mv err nil))
                 ((and (assoc-eq :repeat options) (not (eq (car x) :open)))
                  (mv (tr-syntax w ":repeat belongs only to :open") nil))
                 (t (mv nil (list :proc (car x) refs options))))))
        ((tr-keywordp (car x))
         (mv (tr-syntax w (concatenate 'string "no procedure is named "
                                       (tr-symbol-text (car x))))
             nil))
        ((tr-named-p (car x) "CALC")
         (mv-let (err calc)
           (tr-calc x w abbrevs extra world)
           (if err (mv err nil) (mv nil (cons :calc calc)))))
        (t (mv-let (err refs)
             (tr-refs x (tr-wheres-from 0 w) (tr-pos w) abbrevs extra world)
             (if err (mv err nil) (mv nil (cons :refs refs)))))))

; The chain (calc T0 R1 H1 T1 ...): (MV ERROR (T0 LINKS)).
(defun tr-calc (x w abbrevs extra world)
  (if (and (true-listp x) (consp (cdr x)))
      (mv-let (err t0)
        (tr-term (car (cdr x)) (tr-nth-where 1 w) abbrevs extra world)
        (if err
            (mv err nil)
          (mv-let (err links)
            (tr-links (cdr (cdr x)) (tr-wheres-from 2 w) (tr-pos w)
                      abbrevs extra world)
            (cond (err (mv err nil))
                  ((null links)
                   (mv (tr-syntax w "a calc needs at least one link") nil))
                  (t (mv nil (list t0 links)))))))
    (mv (tr-syntax w "the form of a calc is (calc term relation hint term ...)")
        nil)))

; The links of a calc from the elements XS: (MV ERROR LINKS).
(defun tr-links (xs ws pos abbrevs extra world)
  (if (consp xs)
      (let ((w0 (tr-ws-nth 0 ws pos)))
        (if (and (consp (cdr xs)) (consp (cdr (cdr xs))))
            (let ((rel (tr-relation (car xs))))
              (if rel
                  (mv-let (err just)
                    (tr-just (car (cdr xs)) (tr-ws-nth 1 ws pos)
                             abbrevs extra world)
                    (if err
                        (mv err nil)
                      (mv-let (err term)
                        (tr-term (car (cdr (cdr xs))) (tr-ws-nth 2 ws pos)
                                 abbrevs extra world)
                        (if err
                            (mv err nil)
                          (mv-let (err rest)
                            (tr-links (cdr (cdr (cdr xs))) (nthcdr 3 ws) pos
                                      abbrevs extra world)
                            (if err
                                (mv err nil)
                              (mv nil (cons (list rel just term (tr-pos w0))
                                            rest))))))))
                (mv (tr-syntax w0 "a calc link begins with a relation: =, ==>, <==, < or <=")
                    nil)))
          (mv (tr-syntax w0 "a calc link is a relation, a hint and a term")
              nil)))
    (mv nil nil)))
)

; The options :MEASURE TERM and :BY JUST of an induct, at the start of
; the elements XS: (MV ERROR MEASURE JUST XS2 WS2), XS2 and WS2 being the
; elements after the options and their WHEREs.
(defun tr-induct-options (xs ws pos measure just abbrevs extra world)
  (cond ((and (consp xs) (eq (car xs) :measure) (consp (cdr xs)) (null measure))
         (mv-let (err m)
           (tr-term (car (cdr xs)) (tr-ws-nth 1 ws pos) abbrevs extra world)
           (if err
               (mv err nil nil nil nil)
             (tr-induct-options (cdr (cdr xs)) (nthcdr 2 ws) pos m just
                                abbrevs extra world))))
        ((and (consp xs) (eq (car xs) :by) (consp (cdr xs)) (null just))
         (mv-let (err j)
           (tr-just (car (cdr xs)) (tr-ws-nth 1 ws pos) abbrevs extra world)
           (cond (err (mv err nil nil nil nil))
                 ((null j)
                  (mv (tr-syntax (tr-ws-nth 1 ws pos) ":by needs a justification")
                      nil nil nil nil))
                 (t (tr-induct-options (cdr (cdr xs)) (nthcdr 2 ws) pos measure j
                                       abbrevs extra world)))))
        ((and (consp xs) (tr-keywordp (car xs)))
         (mv (tr-syntax (tr-ws-nth 0 ws pos) "the options of induct are :measure and :by, each once")
             nil nil nil nil))
        (t (mv nil measure just xs ws))))

; The pairs (LABEL . FORMULA) of the elements XS of an assume.
(defun tr-labelled-formulas (xs ws pos abbrevs extra world)
  (if (consp xs)
      (if (and (consp (cdr xs))
               (tr-name-p (car xs))
               (not (tr-abbrev-name-p (car xs))))
          (mv-let (err f)
            (tr-term (car (cdr xs)) (tr-ws-nth 1 ws pos) abbrevs extra world)
            (if err
                (mv err nil)
              (mv-let (err rest)
                (tr-labelled-formulas (cdr (cdr xs)) (nthcdr 2 ws) pos
                                      abbrevs extra world)
                (if err (mv err nil) (mv nil (cons (cons (car xs) f) rest))))))
        (mv (tr-syntax (tr-ws-nth 0 ws pos) "an assumption is a label and a formula")
            nil))
    (mv nil nil)))

; Whether X may name an abbreviation: a name beginning with ? other
; than ? alone.
(defun tr-abbrev-binder-p (x)
  (if (tr-abbrev-name-p x)
      (< 1 (length (k-symbol-name x)))
    nil))

; The pairs (NAME . TERM) of the elements XS of an abbrev, each term
; translated with the abbreviations before it: (MV ERROR PAIRS ABBREVS).
(defun tr-abbrev-pairs (xs ws pos abbrevs extra world acc)
  (if (consp xs)
      (if (and (consp (cdr xs)) (tr-abbrev-binder-p (car xs)))
          (mv-let (err term)
            (tr-term (car (cdr xs)) (tr-ws-nth 1 ws pos) abbrevs extra world)
            (if err
                (mv err nil abbrevs)
              (tr-abbrev-pairs (cdr (cdr xs)) (nthcdr 2 ws) pos
                               (cons (cons (car xs) term) abbrevs)
                               extra world
                               (cons (cons (car xs) term) acc))))
        (mv (tr-syntax (tr-ws-nth 0 ws pos)
                       "an abbreviation is a name beginning with ? and a term")
            nil abbrevs))
    (mv nil (revappend acc nil) abbrevs)))

; The kind of a statement step whose head is named HEAD, or NIL.
(defun tr-statement-kind (head)
  (cond ((equal head "HAVE") :have)
        ((equal head "HENCE") :hence)
        ((equal head "SHOW") :show)
        ((equal head "THUS") :thus)
        (t nil)))

; The statement step X of KIND: (have [LABEL] FORMULA [:by JUST]) and
; the like; show and thus take no label. (MV ERRORS STEP).
(defun tr-statement-step (kind x w abbrevs extra world)
  (mv-let (before after found)
    (tr-split-by (cdr x) nil)
    (let* ((n (len before))
           (labelled (and (equal n 2)
                          (or (eq kind :have) (eq kind :hence)))))
      (cond ((not (or (equal n 1) labelled))
             (mv (list (tr-syntax w "the form is (have [label] formula [:by justification]); show and thus take no label"))
                 nil))
            ((and labelled
                  (not (and (tr-name-p (car before))
                            (not (tr-abbrev-name-p (car before))))))
             (mv (list (tr-syntax (tr-nth-where 1 w) "a label is a name")) nil))
            ((and found (not (equal (len after) 1)))
             (mv (list (tr-syntax w ":by is followed by one justification")) nil))
            (t
             (mv-let (err f)
               (tr-term (if labelled (car (cdr before)) (car before))
                        (tr-nth-where (if labelled 2 1) w)
                        abbrevs extra world)
               (if err
                   (mv (list err) nil)
                 (mv-let (err just)
                   (if found
                       (tr-just (car after) (tr-nth-where (+ n 2) w)
                                abbrevs extra world)
                     (mv nil nil))
                   (if err
                       (mv (list err) nil)
                     (mv nil (list :step (tr-pos w) kind
                                   (if labelled (car before) nil)
                                   f just)))))))))))

(mutual-recursion

; The steps of the forms XS: (MV ERRORS STEPS). Each abbreviation
; applies to the steps after it.
(defun tr-steps (xs ws pos abbrevs extra world)
  (if (consp xs)
      (mv-let (errs1 step abbrevs2)
        (tr-step (car xs) (tr-ws-nth 0 ws pos) abbrevs extra world)
        (mv-let (errs2 rest)
          (tr-steps (cdr xs) (cdr ws) pos abbrevs2 extra world)
          (mv (append errs1 errs2) (if step (cons step rest) rest))))
    (mv nil nil)))

; The step of the form X: (MV ERRORS STEP ABBREVS).
(defun tr-step (x w abbrevs extra world)
  (let ((head (tr-head x))
        (pos (tr-pos w)))
    (cond
     ((not (and (consp x) (true-listp x)))
      (mv (list (tr-syntax w "a step is a list such as (have label formula :by justification)"))
          nil abbrevs))
     ((equal head "ASSUME")
      (mv-let (err pairs)
        (tr-labelled-formulas (cdr x) (tr-wheres-from 1 w) pos
                              abbrevs extra world)
        (cond (err (mv (list err) nil abbrevs))
              ((null pairs)
               (mv (list (tr-syntax w "assume needs a label and a formula"))
                   nil abbrevs))
              (t (mv nil (list :assume pos pairs) abbrevs)))))
     ((equal head "ABBREV")
      (mv-let (err pairs abbrevs2)
        (tr-abbrev-pairs (cdr x) (tr-wheres-from 1 w) pos abbrevs extra world
                         nil)
        (cond (err (mv (list err) nil abbrevs))
              ((null pairs)
               (mv (list (tr-syntax w "abbrev needs a name and a term"))
                   nil abbrevs))
              (t (mv nil (list :abbrev pos pairs) abbrevs2)))))
     ((equal head "OBTAIN")
      (mv-let (err pairs abbrevs2)
        (tr-abbrev-pairs (cdr x) (tr-wheres-from 1 w) pos abbrevs extra world
                         nil)
        (cond (err (mv (list err) nil abbrevs))
              ((not (equal (len pairs) 1))
               (mv (list (tr-syntax w "the form is (obtain ?name term)"))
                   nil abbrevs))
              (t (mv nil (list :obtain pos (car (car pairs)) (cdr (car pairs)))
                     abbrevs2)))))
     ((tr-statement-kind head)
      (mv-let (errs step)
        (tr-statement-step (tr-statement-kind head) x w abbrevs extra world)
        (mv errs step abbrevs)))
     ((equal head "CALC")
      (mv-let (err calc)
        (tr-calc x w abbrevs extra world)
        (if err
            (mv (list err) nil abbrevs)
          (mv nil (list :calc pos calc) abbrevs))))
     ((equal head "CASES")
      (let* ((labelled (and (consp (cdr x)) (tr-name-p (car (cdr x)))))
             (k (if labelled 2 1)))
        (mv-let (errs cases)
          (tr-case-list (nthcdr k x) (tr-wheres-from k w) pos
                        abbrevs extra world)
          (cond (errs (mv errs nil abbrevs))
                ((< (len cases) 2)
                 (mv (list (tr-syntax w "cases needs at least two cases"))
                     nil abbrevs))
                (t (mv nil
                       (list :cases pos (if labelled (car (cdr x)) nil) cases)
                       abbrevs))))))
     ((equal head "INDUCT")
      (if (and (consp (cdr x))
               (consp (car (cdr x)))
               (tr-name-p (car (car (cdr x)))))
          (mv-let (err call)
            (tr-term (car (cdr x)) (tr-nth-where 1 w) abbrevs extra world)
            (mv-let (err2 measure just xs ws)
              (tr-induct-options (cdr (cdr x)) (tr-wheres-from 2 w) pos
                                 nil nil abbrevs extra world)
              (mv-let (errs cases)
                (tr-case-list xs ws pos abbrevs extra world)
                (let ((errs (if err (cons err errs)
                              (if err2 (cons err2 errs) errs))))
                  (cond (errs (mv errs nil abbrevs))
                        ((null cases)
                         (mv (list (tr-syntax w "induct needs its cases"))
                             nil abbrevs))
                        (t (mv nil (list :induct pos call measure just cases)
                               abbrevs)))))))
        (mv (list (tr-syntax w "the form is (induct (function variable ...) [:measure term] [:by justification] (case formula step ...) ...)"))
            nil abbrevs)))
     (t
      (mv (list (tr-syntax w "unknown step; a step is assume, abbrev, obtain, have, hence, show, thus, calc, cases or induct"))
          nil abbrevs)))))

; The cases (POS FORMULA STEPS) of the forms XS: (MV ERRORS CASES).
(defun tr-case-list (xs ws pos abbrevs extra world)
  (if (consp xs)
      (let ((x (car xs))
            (w (tr-ws-nth 0 ws pos)))
        (mv-let (errs1 case)
          (if (and (true-listp x)
                   (tr-named-p (car x) "CASE")
                   (consp (cdr x))
                   (consp (cdr (cdr x))))
              (mv-let (err f)
                (tr-term (car (cdr x)) (tr-nth-where 1 w) abbrevs extra world)
                (mv-let (errs steps)
                  (tr-steps (cdr (cdr x)) (tr-wheres-from 2 w) (tr-pos w)
                            abbrevs extra world)
                  (mv (if err (cons err errs) errs)
                      (list (tr-pos w) f steps))))
            (mv (list (tr-syntax w "the form of a case is (case formula step ...)"))
                nil))
          (mv-let (errs2 rest)
            (tr-case-list (cdr xs) (cdr ws) pos abbrevs extra world)
            (mv (append errs1 errs2) (if case (cons case rest) rest)))))
    (mv nil nil)))
)

; The body of a lemma, proof or termination form from its elements XS
; after the header: (:BY POS JUST) or (:STEPS STEP ...).
; (MV ERRORS BODY).
(defun tr-body (xs ws pos extra world)
  (cond ((endp xs)
         (mv (list (err-make :syntax pos "a proof needs steps, or :by and a justification" nil))
             nil))
        ((eq (car xs) :by)
         (if (and (consp (cdr xs)) (null (cdr (cdr xs))))
             (mv-let (err just)
               (tr-just (car (cdr xs)) (tr-ws-nth 1 ws pos) nil extra world)
               (if err
                   (mv (list err) nil)
                 (mv nil (list :by (tr-pos (tr-ws-nth 0 ws pos)) just))))
           (mv (list (tr-syntax (tr-ws-nth 0 ws pos) ":by is followed by one justification"))
               nil)))
        (t (mv-let (errs steps)
             (tr-steps xs ws pos nil extra world)
             (mv errs (cons :steps steps))))))

; == Top-level forms ==

(defun tr-define (d w extra world)
  (if (and (equal (len d) 4)
           (tr-name-p (car (cdr d)))
           (true-listp (car (cdr (cdr d))))
           (tr-variables-p (car (cdr (cdr d))) world))
      (mv-let (err body)
        (tr-term (car (cdr (cdr (cdr d)))) (tr-nth-where 3 w) nil extra world)
        (cond (err (mv (list err) nil))
              ((tr-set-difference (tr-all-vars body) (car (cdr (cdr d))))
               (mv (list (tr-syntax (tr-nth-where 3 w)
                                    "the body of a definition uses a variable that is not a formal"))
                   nil))
              (t (mv nil (list :define (tr-pos w) (car (cdr d))
                               (car (cdr (cdr d))) body)))))
    (mv (list (tr-syntax w "the form of a definition is (define name (formal ...) body)"))
        nil)))

(defun tr-lemma (d w extra world)
  (if (and (consp (cdr d))
           (tr-name-p (car (cdr d)))
           (consp (cdr (cdr d))))
      (mv-let (err f)
        (tr-term (car (cdr (cdr d))) (tr-nth-where 2 w) nil extra world)
        (mv-let (errs body)
          (tr-body (cdr (cdr (cdr d))) (tr-wheres-from 3 w) (tr-pos w)
                   extra world)
          (let ((errs (if err (cons err errs) errs)))
            (mv errs (if errs nil (list :lemma (tr-pos w) (car (cdr d)) f body))))))
    (mv (list (tr-syntax w "the form of a lemma is (lemma name formula step ...)"))
        nil)))

(defun tr-proof (d w extra world)
  (if (and (consp (cdr d)) (tr-name-p (car (cdr d))))
      (mv-let (errs body)
        (tr-body (cdr (cdr d)) (tr-wheres-from 2 w) (tr-pos w) extra world)
        (mv errs (if errs nil (list :proof (tr-pos w) (car (cdr d)) body))))
    (mv (list (tr-syntax w "the form of a proof is (proof name step ...)"))
        nil)))

(defun tr-termination (d w extra world)
  (if (and (<= 4 (len d))
           (tr-name-p (car (cdr d)))
           (eq (car (cdr (cdr d))) :measure))
      (mv-let (err m)
        (tr-term (car (cdr (cdr (cdr d)))) (tr-nth-where 3 w) nil extra world)
        (mv-let (errs body)
          (tr-body (nthcdr 4 d) (tr-wheres-from 4 w) (tr-pos w) extra world)
          (let ((errs (if err (cons err errs) errs)))
            (mv errs (if errs nil
                       (list :termination (tr-pos w) (car (cdr d)) m body))))))
    (mv (list (tr-syntax w "the form of a termination is (termination name :measure term step ...)"))
        nil)))

(defun tr-transitivity (d w)
  (if (and (equal (len d) 5)
           (tr-relation (nth 1 d))
           (tr-relation (nth 2 d))
           (tr-relation (nth 3 d))
           (tr-name-p (nth 4 d)))
      (mv nil (list :transitivity (tr-pos w) (tr-relation (nth 1 d))
                    (tr-relation (nth 2 d)) (tr-relation (nth 3 d)) (nth 4 d)))
    (mv (list (tr-syntax w "the form is (transitivity relation relation relation fact)"))
        nil)))

; The item of the top-level form D: (MV ERRORS ITEM), ITEM being NIL for
; an in-package form.
(defun tr-item (d w extra world)
  (let ((head (tr-head d)))
    (cond ((not (and (consp d) (true-listp d)))
           (mv (list (tr-syntax w "a top-level form is define, lemma, proof, termination or transitivity"))
               nil))
          ((equal head "IN-PACKAGE") (mv nil nil))
          ((equal head "DEFINE") (tr-define d w extra world))
          ((equal head "LEMMA") (tr-lemma d w extra world))
          ((equal head "PROOF") (tr-proof d w extra world))
          ((equal head "TERMINATION") (tr-termination d w extra world))
          ((equal head "TRANSITIVITY") (tr-transitivity d w))
          (t (mv (list (tr-syntax w "unknown form; a top-level form is define, lemma, proof, termination or transitivity"))
                 nil)))))

; The pairs (NAME . ARITY) of the definitions among the ENTRIES.
(defun tr-define-arities (entries)
  (if (consp entries)
      (let ((d (car (car entries))))
        (if (and (equal (tr-head d) "DEFINE")
                 (consp (cdr d))
                 (tr-name-p (car (cdr d)))
                 (consp (cdr (cdr d)))
                 (true-listp (car (cdr (cdr d)))))
            (cons (cons (car (cdr d)) (len (car (cdr (cdr d)))))
                  (tr-define-arities (cdr entries)))
          (tr-define-arities (cdr entries))))
    nil))

(defun tr-items (entries extra world)
  (if (consp entries)
      (mv-let (errs1 item)
        (tr-item (car (car entries)) (cdr (car entries)) extra world)
        (mv-let (errs2 rest)
          (tr-items (cdr entries) extra world)
          (mv (append errs1 errs2) (if item (cons item rest) rest))))
    (mv nil nil)))

; == Macros of the books ==
;
; A macro definition (DEFMACRO NAME (FORMAL ...) [DOC] BODY), read with
; backquote and comma, is a template macro when its formals are symbols
; other than the lambda-list keywords and BODY is `TEMPLATE in which
; every comma stands before a formal: its call is TEMPLATE with the
; arguments, untranslated, in place of the formals. Other definitions are
; not used (structured/SPEC.md, section 4.1).

; Whether FORMALS are symbols, none a lambda-list keyword such as
; &OPTIONAL, and none repeated.
(defun tr-macro-formals-p (formals)
  (cond ((atom formals) (null formals))
        ((not (tr-name-p (car formals))) nil)
        ((equal (char (k-symbol-name (car formals)) 0) #\&) nil)
        ((member-eq (car formals) (cdr formals)) nil)
        (t (tr-macro-formals-p (cdr formals)))))

; The body of the macro definition D, (DEFMACRO NAME FORMALS BODY) or
; (DEFMACRO NAME FORMALS DOC BODY) with DOC a string, or NIL.
(defun tr-macro-body (d)
  (cond ((not (true-listp d)) nil)
        ((equal (len d) 4) (cadddr d))
        ((and (equal (len d) 5) (stringp (cadddr d))) (car (cddddr d)))
        (t nil)))

; The template macros of the macro definitions ENTRIES: (NAME :MACRO
; FORMALS TEMPLATE) for each.
(defun tr-template-macros (entries)
  (if (consp entries)
      (let* ((d (car (car entries)))
             (body (tr-macro-body d)))
        (if (and (equal (tr-head d) "DEFMACRO")
                 (tr-name-p (cadr d))
                 (tr-macro-formals-p (caddr d))
                 (tr-reader-node-p body :backquote)
                 (tr-template-p (cadr body) (caddr d)))
            (cons (list (cadr d) :macro (caddr d) (cadr body))
                  (tr-template-macros (cdr entries)))
          (tr-template-macros (cdr entries))))
    nil))

; The names of TABLE's macros that the template X calls: those in the
; head of one of its lists outside quotations.
(defun tr-template-calls (x table)
  (cond ((atom x) nil)
        ((eq (car x) 'quote) nil)
        (t (append (if (and (symbolp (car x)) (assoc-eq (car x) table)) (list (car x)) nil)
                   (tr-template-calls (car x) table)
                   (tr-template-calls (cdr x) table)))))

; Whether the macro NAME of TABLE reaches the macro GOAL through the
; calls of the templates, without passing the macros SEEN again.
(mutual-recursion
 (defun tr-reaches-p (name goal table seen)
   (let ((calls (tr-template-calls (cadddr (assoc-eq name table)) table)))
     (if (member-eq goal calls)
         t
       (tr-reaches-any-p calls goal table (cons name seen)))))
 (defun tr-reaches-any-p (names goal table seen)
   (cond ((atom names) nil)
         ((member-eq (car names) seen) (tr-reaches-any-p (cdr names) goal table seen))
         ((tr-reaches-p (car names) goal table seen) t)
         (t (tr-reaches-any-p (cdr names) goal table seen)))))

; TABLE with each macro whose templates call it again marked (NAME
; :CYCLIC): its expansion would not end, and a call of it is an error.
(defun tr-mark-cycles (entries table)
  (if (consp entries)
      (cons (if (tr-reaches-p (car (car entries)) (car (car entries)) table nil)
                (list (car (car entries)) :cyclic)
              (car entries))
            (tr-mark-cycles (cdr entries) table))
    nil))

; The macro table of the macro definitions ENTRIES.
(defun tr-macro-table (entries)
  (let ((table (tr-template-macros entries)))
    (tr-mark-cycles table table)))

; The items of the entries that read.lisp gives, with the errors of every
; form: (MV ERRORS ITEMS). A form with an error gives no item. Local
; definitions may be called anywhere in the text; the macros of the macro
; definitions MACRO-ENTRIES are expanded.
(defun tr-text (entries macro-entries world)
  (tr-items entries
            (append (tr-define-arities entries) (tr-macro-table macro-entries))
            world))
