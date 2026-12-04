; The read-back check of the exporter.  ACL2 reads each file that
; export/export.lsp writes, with its own reader, and confirms that every
; form is what its world holds. The comparison reads ACL2 events and
; compares their contents with the properties of the names they introduce.
; It uses the printer only to write the results.
;
; The files are read through checks/acl2-read.lsp. The admission check in
; checks/ verifies the separate requirement that ACL2 admit the events.
;
; Load this file, from the root of the repository, into the session in
; which the world to be checked is in place, and only after the number of
; the last event of that world has been recorded, since loading the file
; adds events of its own:
;
;   (ld "export/readback.lsp")
;   (rb-readback PREFIX KIND LO HI GROUND-FNS state)
;
; PREFIX is the prefix of the files, such as "build/export/library"; KIND
; is :library or :book; the range is the events numbered above LO and at
; most HI; GROUND-FNS is the list of the functions that spec/ground.txt
; defines.  RB-READBACK reads PREFIX.statements and PREFIX.program, checks
; every form, and writes PREFIX.readback, whose forms are
;
;   (readback FILE FORMS CONFIRMED)   for "statements" and for "program";
;   (mismatch FILE N WHAT)            for each of the first 50 forms of a
;                                     file that are not confirmed: the
;                                     number of the form, counted from 1
;                                     as spec/formats.md, section 1,
;                                     counts forms, and why; N is 0 if the
;                                     file cannot be read;
;   (complete WHAT N M)               N of the M names of a kind that the
;                                     range introduces, or of its DEFPKG
;                                     events, are introduced by exactly
;                                     one statement, and that statement is
;                                     confirmed; and, for the library, of
;                                     the M functions that have an
;                                     attachment, the N that have an
;                                     attach form.
;
; It returns (value (list CONFIRMED MISMATCHES)): the number of statements
; confirmed, and the number of forms of both files that are not, a file
; that cannot be read counting as one.  A form that ACL2's reader cannot
; read is not confirmed, and nothing after it in its file is read.
;
; The library is ACL2's own world less the ground theory: for KIND
; :library, the functions of GROUND-FNS, ACL2's axioms and the constants T
; and NIL are not names of the range, except that the program text of the
; library begins with the definitions of the ground theory.

(in-package "ACL2")

(ld "../checks/acl2-read.lsp")

(program)
(set-state-ok t)

;;; 1. What the world holds

; ENV is (KIND LO HI GROUND TYPES PACKAGES): KIND, LO, HI and GROUND are
; the arguments of RB-READBACK; TYPES is a fast alist that maps each name
; introduced by an event of the range to the type of that event; PACKAGES
; is the list of the states (NAME HIDDEN IMPORTS) in which the DEFPKG
; events of the range left the packages they declare.

(defmacro rb-kind (env) `(nth 0 ,env))
(defmacro rb-lo (env) `(nth 1 ,env))
(defmacro rb-hi (env) `(nth 2 ,env))
(defmacro rb-ground (env) `(nth 3 ,env))
(defmacro rb-types (env) `(nth 4 ,env))
(defmacro rb-packages (env) `(nth 5 ,env))

(defun rb-name (sym)
  (concatenate 'string (symbol-package-name sym) "::" (symbol-name sym)))

(defun rb-msg (sym text)
  (concatenate 'string (rb-name sym) " " text))

; A function of no arguments has the formals NIL, so a function is a
; symbol that has the property FORMALS at all.

(defun rb-has (name prop wrld)
  (not (eq (getpropc name prop :none wrld) :none)))

(defun rb-function-p (f wrld)
  (and (symbolp f) (rb-has f 'formals wrld)))

(defun rb-program-p (f wrld)
  (eq (getpropc f 'symbol-class nil wrld) :program))

(defun rb-reserve-kind-p (name wrld)
  (or (rb-has name 'macro-body wrld)
      (rb-has name 'const wrld)
      (rb-has name 'label wrld)
      (rb-has name 'theory wrld)
      (rb-has name 'stobj wrld)
      (rb-has name 'stobj-live-var wrld)))

(defun rb-held-p (name wrld)
  (or (rb-function-p name wrld)
      (rb-has name 'theorem wrld)
      (rb-reserve-kind-p name wrld)))

(defun rb-event-type (name env)
  (cdr (hons-get name (rb-types env))))

; The names that the library leaves to the ground theory.

(defun rb-ground-name-p (name env)
  (or (member-eq name (rb-ground env))
      (member-eq name '(t nil))
      (eq (rb-event-type name env) 'defaxiom)))

; Why NAME is not a name of the range, or NIL if it is.

(defun rb-range-msg (name env wrld)
  (let ((n (getpropc name 'absolute-event-number nil wrld)))
    (cond ((not (and (integerp n) (< (rb-lo env) n) (<= n (rb-hi env))))
           (rb-msg name "is not introduced by an event of the range"))
          ((and (eq (rb-kind env) :library) (rb-ground-name-p name env))
           (rb-msg name "belongs to the ground theory, not to the library"))
          (t nil))))

; The ruler-extenders of the justification that ACL2 stores for F, or NIL
; if it stores none.

(defun rb-rulers (f wrld)
  (let ((just (getpropc f 'justification nil wrld)))
    (if just (access justification just :ruler-extenders) nil)))

; The name and the list of the constraint that F shares.

(defun rb-constrainer (f wrld)
  (mv-let (c lst origins)
    (constraint-info f wrld)
    (declare (ignore lst origins))
    c))

(defun rb-constraint (c wrld)
  (mv-let (c1 lst origins)
    (constraint-info c wrld)
    (declare (ignore c1 origins))
    lst))

; Whether F shares the constraint of an encapsulate: ACL2 holds such a
; constraint as the property CONSTRAINT-LST-ETC, a pair whose first element
; is T for a function that has none.

(defun rb-constrained-p (f wrld)
  (not (eq (car (getpropc f 'constraint-lst-etc '(t . nil) wrld)) t)))

;;; 2. The statements

; Each check returns NIL if the form is what the world holds, or a string
; that says why not.

; A definition (F FORMALS BODY) in logic mode, with the ruler-extenders
; RULERS of its form.  F may be a function of the ground theory when
; GROUND-OK.

; The identity lambda marks an inserted MV-LIST around a call whose
; ordinary result count is known. A source MV-LIST stays in the term.

(defun rb-mv-list-producer (term wrld)
  (and (consp term) (equal (car term) '(lambda (boymoo-mv-list-data) boymoo-mv-list-data))
       (consp (cdr term)) (endp (cddr term))
       (let ((arg (cadr term)))
         (case-match arg
           (('mv-list ('quote n) (fn . args))
            (and (symbolp fn) (integerp n) (<= 2 n)
                 (let ((results (getpropc fn 'stobjs-out nil wrld)))
                   (and (equal (len results) n) (subsetp-eq results '(nil))
                        (cons fn args)))))
           (& nil)))))

(mutual-recursion
 (defun rb-body-without-mv-list (term wrld)
   (cond ((or (variablep term) (fquotep term)) term)
         ((flambda-applicationp term)
          (let ((producer (rb-mv-list-producer term wrld)))
            (if producer
                (rb-body-without-mv-list producer wrld)
              (cons (list 'lambda (lambda-formals (ffn-symb term))
                          (rb-body-without-mv-list (lambda-body (ffn-symb term)) wrld))
                    (rb-args-without-mv-list (fargs term) wrld)))))
         (t (cons (ffn-symb term) (rb-args-without-mv-list (fargs term) wrld)))))
 (defun rb-args-without-mv-list (args wrld)
   (if (endp args)
       nil
     (cons (rb-body-without-mv-list (car args) wrld)
           (rb-args-without-mv-list (cdr args) wrld)))))

(defun rb-body-agrees-p (text body env wrld)
  (or (equal text body)
      (and (eq (rb-kind env) :book)
           (termp text wrld)
           (equal (rb-body-without-mv-list text wrld)
                  (rb-body-without-mv-list body wrld)))))

(defun rb-logic-def-msg (d rulers ground-ok env wrld)
  (let* ((f (car d))
         (range (if (and ground-ok (member-eq f (rb-ground env)))
                    nil
                  (rb-range-msg f env wrld)))
         (body (getpropc f 'unnormalized-body nil wrld)))
    (cond ((not (rb-function-p f wrld)) (rb-msg f "is not a function"))
          ((rb-program-p f wrld) (rb-msg f "is in program mode"))
          (range range)
          ((rb-constrained-p f wrld)
           (rb-msg f "is constrained"))
          ((not (equal (cadr d) (getpropc f 'formals nil wrld)))
           (rb-msg f "has other formals"))
          ((not (and body (rb-body-agrees-p (caddr d) body env wrld)))
           (rb-msg f "has another body"))
          ((not (equal rulers (rb-rulers f wrld)))
           (rb-msg f "has other ruler-extenders"))
          (t nil))))

; The program text of a function in program mode is the body ACL2 runs:
; its body with each mbe replaced by its executable half, that is, each
; call (return-last 'mbe1-raw EXEC LOGIC) by EXEC (spec/language.md,
; section 7).

(mutual-recursion

 (defun rb-exec (term)
   (cond ((variablep term) term)
         ((fquotep term) term)
         ((and (eq (ffn-symb term) 'return-last)
               (equal (fargn term 1) ''mbe1-raw))
          (rb-exec (fargn term 2)))
         ((flambda-applicationp term)
          (cons (list 'lambda (lambda-formals (ffn-symb term))
                      (rb-exec (lambda-body (ffn-symb term))))
                (rb-exec-lst (fargs term))))
         (t (cons (ffn-symb term) (rb-exec-lst (fargs term))))))

 (defun rb-exec-lst (terms)
   (cond ((endp terms) nil)
         (t (cons (rb-exec (car terms)) (rb-exec-lst (cdr terms)))))))

; A definition in program mode.  ACL2 stores no body for the functions in
; program mode that it starts with (spec/language.md, section 7), and the
; exporter translates the event that defined each: then the body must be a
; term of the world whose variables are formals, with no mbe left.

(defun rb-program-def-msg (d rulers env wrld)
  (let* ((f (car d))
         (range (rb-range-msg f env wrld))
         (body (getpropc f 'unnormalized-body nil wrld)))
    (cond ((not (rb-function-p f wrld)) (rb-msg f "is not a function"))
          ((not (rb-program-p f wrld)) (rb-msg f "is not in program mode"))
          (range range)
          ((not (equal (cadr d) (getpropc f 'formals nil wrld)))
           (rb-msg f "has other formals"))
          ((not (equal rulers (rb-rulers f wrld)))
           (rb-msg f "has other ruler-extenders"))
          (body (if (rb-body-agrees-p (caddr d) (rb-exec body) env wrld)
                    nil
                  (rb-msg f "has another body")))
          ((not (termp (caddr d) wrld))
           (rb-msg f "has a body that is not a term"))
          ((not (equal (caddr d) (rb-exec (caddr d))))
           (rb-msg f "has a body in which an mbe remains"))
          ((not (subsetp-eq (all-vars (caddr d)) (cadr d)))
           (rb-msg f "has a body with a variable that is not a formal"))
          (t nil))))

(defun rb-defs-msg (defs rulers mode ground-ok env wrld)
  (cond ((endp defs) nil)
        (t (or (if (eq mode :logic)
                   (rb-logic-def-msg (car defs) rulers ground-ok env wrld)
                 (rb-program-def-msg (car defs) rulers env wrld))
               (rb-defs-msg (cdr defs) rulers mode ground-ok env wrld)))))

; The functions of one form were introduced by one event, and if ACL2
; holds a clique of several functions for one of them, they are that
; clique.

(defun rb-same-number (fns n wrld)
  (or (endp fns)
      (and (eql (getpropc (car fns) 'absolute-event-number nil wrld) n)
           (rb-same-number (cdr fns) n wrld))))

(defun rb-clique (fns wrld)
  (cond ((endp fns) nil)
        ((consp (cdr (getpropc (car fns) 'recursivep nil wrld)))
         (getpropc (car fns) 'recursivep nil wrld))
        (t (rb-clique (cdr fns) wrld))))

(defun rb-set-equal (a b)
  (and (subsetp-eq a b) (subsetp-eq b a)))

(defun rb-clique-msg (fns wrld)
  (let ((clique (rb-clique fns wrld)))
    (cond ((not (no-duplicatesp-eq fns))
           "a function stands twice in the form")
          ((not (rb-same-number (cdr fns)
                                (getpropc (car fns) 'absolute-event-number nil wrld)
                                wrld))
           "the functions of the form were not introduced by one event")
          ((and clique (not (rb-set-equal fns clique)))
           "the functions of the form are not the clique that ACL2 holds")
          (t nil))))

; The names that the exporter makes for a formula of a constraint that
; ACL2 holds under no name of its own: "G definition" or "G choice" in the
; package of G, or "C constraint I", each possibly followed by a space and
; a positive number, which the exporter adds when the name is in use.

; The number written in decimal from I to J of the string S, added to V
; times a power of ten, or NIL if a character there is not a digit.

(defun rb-digits (s i j v)
  (cond ((<= j i) v)
        ((and (char<= #\0 (char s i)) (char<= (char s i) #\9))
         (rb-digits s (+ i 1) j (+ (* 10 v) (- (char-code (char s i)) 48))))
        (t nil)))

; A positive number from I to J: a digit from 1 to 9, then digits.

(defun rb-positive (s i j)
  (and (< i j)
       (not (eql (char s i) #\0))
       (rb-digits s i j 0)))

(defun rb-numbered-p (str base)
  (let ((m (length base))
        (n (length str)))
    (and (<= m n)
         (equal (subseq str 0 m) base)
         (or (= m n)
             (and (eql (char str m) #\Space)
                  (rb-positive str (+ m 1) n)
                  t)))))

(defun rb-space (str i n)
  (cond ((<= n i) n)
        ((eql (char str i) #\Space) i)
        (t (rb-space str (+ i 1) n))))

; The number I of a name "C constraint I", or NIL.

(defun rb-constraint-index (str c)
  (let* ((base (concatenate 'string (symbol-name c) " constraint "))
         (m (length base))
         (n (length str)))
    (and (< m n)
         (equal (subseq str 0 m) base)
         (let ((k (rb-space str m n)))
           (and (rb-numbered-p (subseq str k n) "")
                (rb-positive str m k))))))

; TERM is (equal (G . formals) X).  When the constraint L is known, TERM
; is a member of it; when L is unknown, X is the body of G.

(defun rb-definition-term-p (g term l wrld)
  (let ((body (getpropc g 'unnormalized-body nil wrld)))
    (and (true-listp term)
         (= (len term) 3)
         (eq (car term) 'equal)
         (equal (cadr term) (cons g (getpropc g 'formals nil wrld)))
         (if (unknown-constraints-p l)
             (and body (equal (caddr term) body))
           (member-equal term l)))))

(defun rb-made-for-fn-p (name str term fns l wrld)
  (and (consp fns)
       (or (let ((g (car fns)))
             (and (eq name (intern-in-package-of-symbol str g))
                  (or (and (rb-numbered-p str (concatenate 'string (symbol-name g)
                                                           " definition"))
                           (rb-definition-term-p g term l wrld))
                      (and (rb-numbered-p str (concatenate 'string (symbol-name g)
                                                           " choice"))
                           (getpropc g 'defchoose-axiom nil wrld)
                           (equal term (getpropc g 'defchoose-axiom nil wrld))))))
           (rb-made-for-fn-p name str term (cdr fns) l wrld))))

(defun rb-made-name-p (name term fns c l wrld)
  (let ((str (symbol-name name)))
    (or (rb-made-for-fn-p name str term fns l wrld)
        (and (not (unknown-constraints-p l))
             (eq name (intern-in-package-of-symbol str c))
             (let ((i (rb-constraint-index str c)))
               (and i
                    (<= i (len l))
                    (equal term (nth (- i 1) l))))))))

; A formula (NAME TERM) of a constraint: a theorem of the range, or a name
; that ACL2 does not hold and that the exporter made for it.

(defun rb-formula-msg (pair fns c l env wrld)
  (let* ((name (car pair))
         (term (cadr pair))
         (thm (getpropc name 'theorem nil wrld)))
    (cond ((and thm
                (null (rb-range-msg name env wrld))
                (or (equal term thm)
                    (equal term (remove-guard-holders thm wrld))))
           nil)
          ((rb-held-p name wrld)
           (rb-msg name "is held by ACL2 but is not a theorem of the range with this formula"))
          ((rb-made-name-p name term fns c l wrld) nil)
          (t (rb-msg name "is neither a theorem of the range nor a name made for this formula")))))

(defun rb-formulas-msg (formulas fns c l env wrld)
  (cond ((endp formulas) nil)
        (t (or (rb-formula-msg (car formulas) fns c l env wrld)
               (rb-formulas-msg (cdr formulas) fns c l env wrld)))))

; ACL2 holds a known constraint L as the conjuncts of the formulas of the
; events that make it (its function FLATTEN-ANDS-IN-LIT), each conjunct
; once.  So the conjuncts of each formula of the form, taken as it stands
; or with its guard holders removed, are members of L, and together they
; are all of L.  RB-CONJUNCTS gives those that are members of L, or :NONE.

(defun rb-conjuncts (term l wrld)
  (let ((a (flatten-ands-in-lit term))
        (b (flatten-ands-in-lit (remove-guard-holders term wrld))))
    (cond ((subsetp-equal a l) (if (subsetp-equal b l) (append a b) a))
          ((subsetp-equal b l) b)
          (t :none))))

(defun rb-cover-msg (formulas l wrld acc)
  (cond ((endp formulas)
         (if (subsetp-equal l acc)
             nil
           "the formulas of the form do not give every conjunct of the constraint that ACL2 holds"))
        (t (let ((c (rb-conjuncts (cadr (car formulas)) l wrld)))
             (if (eq c :none)
                 (rb-msg (car (car formulas))
                         "has a conjunct that is not in the constraint that ACL2 holds")
               (rb-cover-msg (cdr formulas) l wrld (append c acc)))))))

; A function (F N) of a constraint, before what it shares is compared.

(defun rb-constrained-fn-msg (pair env wrld)
  (let* ((f (car pair))
         (range (rb-range-msg f env wrld)))
    (cond ((not (rb-function-p f wrld)) (rb-msg f "is not a function"))
          ((rb-program-p f wrld) (rb-msg f "is in program mode"))
          (range range)
          ((not (eql (cadr pair) (len (getpropc f 'formals nil wrld))))
           (rb-msg f "has another number of formals"))
          (t nil))))

(defun rb-constrained-fns-msg (pairs env wrld)
  (cond ((endp pairs) nil)
        (t (or (rb-constrained-fn-msg (car pairs) env wrld)
               (rb-constrained-fns-msg (cdr pairs) env wrld)))))

(defun rb-sharing-msg (fns c wrld)
  (cond ((endp fns) nil)
        ((eq (rb-constrainer (car fns) wrld) c)
         (rb-sharing-msg (cdr fns) c wrld))
        (t (rb-msg (car fns) "does not share the constraint of the first function"))))

(defun rb-signature-msg (pairs env wrld)
  (let* ((fns (strip-cars pairs))
         (c (rb-constrainer (car fns) wrld))
         (sibs (and c (getpropc c 'siblings nil wrld))))
    (or (rb-constrained-fns-msg pairs env wrld)
        (and (null c) (rb-msg (car fns) "is not constrained"))
        (rb-sharing-msg (cdr fns) c wrld)
        (and (not (no-duplicatesp-eq fns))
             "a function stands twice in the form")
        (and sibs (not (rb-set-equal fns sibs))
             "the functions of the form are not those that share the constraint"))))

(defun rb-constrain-msg (pairs formulas env wrld)
  (let* ((fns (strip-cars pairs))
         (c (rb-constrainer (car fns) wrld))
         (l (and c (rb-constraint c wrld))))
    (or (rb-signature-msg pairs env wrld)
        (and (not (unknown-constraints-p l))
             (rb-cover-msg formulas l wrld nil))
        (and (not (no-duplicatesp-eq (strip-cars formulas)))
             "a formula name stands twice in the form")
        (rb-formulas-msg formulas fns c l env wrld))))

; The axiom of (choose F BOUND FREE BODY FREE2), as spec/logic.md,
; section 6, builds it.

(defun rb-mv-nths (call i k)
  (if (<= k i)
      nil
    (cons (list 'mv-nth (list 'quote i) call)
          (rb-mv-nths call (+ i 1) k))))

(defun rb-choice-axiom (f bound free body free2)
  (let* ((call (cons f free))
         (s (if (cdr bound) (rb-mv-nths call 0 (len bound)) (list call)))
         (body/s (subcor-var bound s body))
         (basic (if (cdr bound)
                    (list 'if (list 'true-listp call)
                          (list 'implies body body/s)
                          ''nil)
                  (list 'implies body body/s))))
    (if (null free2)
        basic
      (let* ((call2 (cons f free2))
             (s2 (if (cdr bound) (rb-mv-nths call2 0 (len bound)) (list call2)))
             (body2 (subcor-var free free2 body))
             (d1 (list 'equal call call2))
             (d2 (list 'if body/s (list 'not (subcor-var bound s body2)) ''nil))
             (d3 (list 'if (subcor-var bound s2 body2)
                       (list 'not (subcor-var bound s2 body))
                       ''nil)))
        (list 'if basic (list 'if d1 d1 (list 'if d2 d2 d3)) ''nil)))))

; A term with every lambda application replaced by its body, with the
; actuals put for the formals.

(mutual-recursion

 (defun rb-beta (term)
   (cond ((variablep term) term)
         ((fquotep term) term)
         ((flambdap (ffn-symb term))
          (rb-beta (subcor-var (lambda-formals (ffn-symb term))
                               (rb-beta-list (fargs term))
                               (lambda-body (ffn-symb term)))))
         (t (cons (ffn-symb term) (rb-beta-list (fargs term))))))

 (defun rb-beta-list (terms)
   (if (endp terms)
       nil
     (cons (rb-beta (car terms)) (rb-beta-list (cdr terms))))))

(defun rb-all-variables-p (vars)
  (or (endp vars)
      (and (legal-variablep (car vars))
           (rb-all-variables-p (cdr vars)))))

(defun rb-variables-p (vars)
  (and (rb-all-variables-p vars) (no-duplicatesp-eq vars)))

(defun rb-choose-msg (f bound free body free2 env wrld)
  (let ((axiom (getpropc f 'defchoose-axiom nil wrld))
        (range (rb-range-msg f env wrld)))
    (cond ((not (rb-function-p f wrld)) (rb-msg f "is not a function"))
          ((null axiom) (rb-msg f "has no axiom of choice"))
          ((rb-program-p f wrld) (rb-msg f "is in program mode"))
          (range range)
          ((rb-constrained-p f wrld)
           (rb-msg f "is constrained"))
          ((not (equal free (getpropc f 'formals nil wrld)))
           (rb-msg f "has other formals"))
          ((not (and (rb-variables-p bound)
                     (rb-variables-p free)
                     (not (intersectp-eq bound free))))
           "the bound and the free variables are not distinct variables")
          ((not (and (termp body wrld)
                     (subsetp-eq (all-vars body) (append bound free))))
           "the body is not a term whose variables are bound or free")
          ((not (or (null free2)
                    (and (rb-variables-p free2)
                         (= (len free2) (len free))
                         (not (intersectp-eq free2 (append bound free))))))
           "the second free variables are not distinct new variables, one for each free variable")
          ((not (equal (rb-beta axiom)
                       (rb-beta (rb-choice-axiom f bound free body free2))))
           (rb-msg f "has another axiom than the one built from the form"))
          (t nil))))

(defun rb-theorem-msg (name term type env wrld)
  (let ((range (rb-range-msg name env wrld)))
    (cond (range range)
          ((not (eq (rb-event-type name env) type))
           (rb-msg name (if (eq type 'defthm)
                            "was not introduced by a DEFTHM event"
                          "was not introduced by a DEFAXIOM event")))
          ((not (equal term (getpropc name 'theorem nil wrld)))
           (rb-msg name "has another formula"))
          (t nil))))

(defun rb-reserve-msg (name env wrld)
  (let ((range (rb-range-msg name env wrld)))
    (cond (range range)
          ((not (rb-reserve-kind-p name wrld))
           (rb-msg name "is not a macro, a constant, a label, a theory or a single-threaded object"))
          ((rb-function-p name wrld) (rb-msg name "is a function"))
          ((rb-has name 'theorem wrld) (rb-msg name "is a theorem"))
          (t nil))))

; A package statement: a DEFPKG event of the range declares the package.  An
; open package is not hidden in the world, and the axiom that ACL2 keeps
; under the name NAME-PACKAGE gives its imports.  A hidden package was left
; hidden, with these imports, by a DEFPKG event of the range.

(defun rb-package-why (name imports hidden env wrld)
  (let ((entry (find-package-entry name (global-val 'known-package-alist wrld)))
        (rule (intern-in-package-of-symbol (concatenate 'string name "-PACKAGE")
                                           'acl2::x)))
    (cond ((null entry) " is not known to ACL2")
          ((not (assoc-equal name (rb-packages env)))
           " is not declared by a DEFPKG event of the range")
          (hidden (if (member-equal (list name t imports) (rb-packages env))
                      nil
                    " was not left hidden with these imports by a DEFPKG event of the range"))
          ((package-entry-hidden-p entry) " is hidden")
          ((not (equal (getpropc rule 'theorem nil wrld)
                       (list 'equal
                             (list 'pkg-imports (list 'quote name))
                             (list 'quote imports))))
           " has another axiom of its imports")
          (t nil))))

(defun rb-package-msg (name imports hidden env wrld)
  (let ((why (rb-package-why name imports hidden env wrld)))
    (and why (concatenate 'string "the package " name why))))

; The shapes of the data of each kind of form, spec/formats.md, section 4.

(defun rb-defs-shape-p (defs)
  (if (atom defs)
      (null defs)
    (and (true-listp (car defs))
         (= (len (car defs)) 3)
         (symbolp (car (car defs)))
         (symbol-listp (cadr (car defs)))
         (rb-defs-shape-p (cdr defs)))))

(defun rb-define-shape-p (data)
  (and (consp (cdr data))
       (or (eq (car data) :all) (symbol-listp (car data)))
       (rb-defs-shape-p (cdr data))))

(defun rb-pairs-shape-p (x natp-second)
  (if (atom x)
      (null x)
    (and (true-listp (car x))
         (= (len (car x)) 2)
         (symbolp (car (car x)))
         (or (not natp-second) (natp (cadr (car x))))
         (rb-pairs-shape-p (cdr x) natp-second))))

; Checks a statement.  Returns (mv msg intros): MSG is NIL
; if the statement is confirmed, and INTROS is the names that it introduces,
; when its data have the shape of its kind.

(defun rb-upgrade-definitions (names wrld)
  (if (endp names)
      nil
    (let ((name (car names)))
      (cons (list name (formals name wrld)
                  (getpropc name 'unnormalized-body nil wrld))
            (rb-upgrade-definitions (cdr names) wrld)))))

(defun rb-upgrade-data (data env wrld)
  (let* ((name (car data))
         (event (and (symbolp name) (get-event name wrld)))
         (options (if (eq name 'cancel-dot-dots)
                      '((declare (xargs :verify-guards nil)))
                    nil))
         (names (case (car event)
                  (defun (list (cadr event)))
                  (defuns (strip-cars (cdr event)))
                  (otherwise nil))))
    (and (eq (rb-kind env) :book) (equal (cdr data) options)
         (consp names) (eq (car names) name)
         (getpropc name 'predefined nil wrld)
         (cons (rb-rulers name wrld) (rb-upgrade-definitions names wrld)))))

(defun rb-fieldless-stobj-p (name wrld)
  (and (symbolp name) (not (null name))
       (equal (get-event name wrld) (list 'defstobj name))))

(defun rb-check-statement (word data env wrld)
  (cond
   ((member-equal word '("package" "hidden-package"))
    (if (and (= (len data) 2) (stringp (car data)) (symbol-listp (cadr data)))
        (mv (rb-package-msg (car data) (cadr data)
                            (equal word "hidden-package") env wrld)
            (list (if (equal word "hidden-package")
                      (cons :hidden (car data))
                    (car data))))
      (mv "the data are not those of a package statement" nil)))
   ((equal word "defstobj")
    (let ((name (car data)))
      (if (and (null (cdr data)) (rb-fieldless-stobj-p name wrld))
          (let ((stobj (getpropc name 'stobj nil wrld)))
            (mv (rb-range-msg name env wrld)
                (list name (access stobj-property stobj :recognizer)
                      (access stobj-property stobj :creator)
                      (access stobj-property stobj :live-var))))
        (mv "the native single-threaded object differs from ACL2's declaration" nil))))
   ((member-equal word '("define" "verify-termination"))
    (let ((definition (if (equal word "verify-termination") (rb-upgrade-data data env wrld) data)))
      (if (rb-define-shape-p definition)
        (let ((fns (strip-cars (cdr definition))))
          (mv (or (rb-defs-msg (cdr definition) (car definition) :logic nil env wrld)
                  (rb-clique-msg fns wrld))
              fns))
        (mv "the data are not those of a definition or a reclassification" nil))))
   ((equal word "constrain")
    (if (and (= (len data) 2)
             (consp (car data))
             (rb-pairs-shape-p (car data) t)
             (rb-pairs-shape-p (cadr data) nil))
        (mv (rb-constrain-msg (car data) (cadr data) env wrld)
            (append (strip-cars (car data)) (strip-cars (cadr data))))
      (mv "the data are not those of a constrain statement" nil)))
   ((equal word "choose")
    (if (and (= (len data) 5)
             (symbolp (nth 0 data))
             (consp (nth 1 data))
             (symbol-listp (nth 1 data))
             (symbol-listp (nth 2 data))
             (symbol-listp (nth 4 data)))
        (mv (rb-choose-msg (nth 0 data) (nth 1 data) (nth 2 data) (nth 3 data)
                           (nth 4 data) env wrld)
            (list (nth 0 data)))
      (mv "the data are not those of a choose statement" nil)))
   ((member-equal word '("theorem" "axiom"))
    (if (and (= (len data) 2) (symbolp (car data)))
        (mv (rb-theorem-msg (car data) (cadr data)
                            (if (equal word "theorem") 'defthm 'defaxiom)
                            env wrld)
            (list (car data)))
      (mv "the data are not those of a theorem or an axiom statement" nil)))
   ((equal word "reserve")
    (if (and (= (len data) 1) (symbolp (car data)))
        (mv (rb-reserve-msg (car data) env wrld) (list (car data)))
      (mv "the data are not those of a reserve statement" nil)))
   (t (mv "the word may not stand in the statements" nil))))

;;; 3. The program text

(defun rb-all-program-p (fns wrld)
  (or (endp fns)
      (and (rb-program-p (car fns) wrld)
           (rb-all-program-p (cdr fns) wrld))))

(defun rb-check-program (word data env wrld)
  (cond
   ((equal word "define")
    (if (rb-define-shape-p data)
        (let ((fns (strip-cars (cdr data))))
          (or (and (intersectp-eq fns '(hard-error throw-nonexec-error))
                   "program text holds no definition of HARD-ERROR or THROW-NONEXEC-ERROR")
              (rb-defs-msg (cdr data) (car data)
                           (if (rb-all-program-p fns wrld) :program :logic)
                           (eq (rb-kind env) :library)
                           env wrld)
              (rb-clique-msg fns wrld)))
      "the data are not those of a define form"))
   ((equal word "attach")
    (if (and (= (len data) 2) (symbolp (car data)) (symbolp (cadr data)))
        (if (equal (attachment-pair (car data) wrld)
                   (cons (car data) (cadr data)))
            nil
          (rb-msg (car data) "does not have this attachment"))
      "the data are not those of an attach form"))
   ((and (equal word "constrain") (null (cadr data)))
    (if (and (= (len data) 2) (consp (car data)) (rb-pairs-shape-p (car data) t))
        (rb-signature-msg (car data) env wrld)
      "the data are not those of a constrained signature"))
   ((member-equal word '("package" "hidden-package" "constrain" "choose" "verify-termination"
                         "defstobj"))
    (mv-let (message introductions)
      (rb-check-statement word data env wrld)
      (declare (ignore introductions))
      message))
   (t "the word may not stand in program text")))

;;; 4. The files

; Recover a setting from the definition's declarations.

(defun rb-xarg-value (key args)
  (cond ((endp args) nil)
        ((eq key (car args)) (list (cadr args)))
        (t (rb-xarg-value key (cddr args)))))

(defun rb-xarg-items (key specs)
  (cond ((endp specs) nil)
        ((eq (caar specs) 'xargs)
         (or (rb-xarg-value key (cdar specs))
             (rb-xarg-items key (cdr specs))))
        (t (rb-xarg-items key (cdr specs)))))

(defun rb-definition-xarg (key body)
  (cond ((endp (cdr body)) nil)
        ((and (consp (car body)) (eq (caar body) 'declare))
         (or (rb-xarg-items key (cdar body))
             (rb-definition-xarg key (cdr body))))
        (t (rb-definition-xarg key (cdr body)))))

(defun rb-native-stobjs (places wrld)
  (cond ((endp places) nil)
        ((or (eq (car places) 'state) (rb-fieldless-stobj-p (car places) wrld))
         (cons (car places) (rb-native-stobjs (cdr places) wrld)))
        (t (rb-native-stobjs (cdr places) wrld))))

(defun rb-definition-execution-p (def wrld)
  (let* ((name (car def))
         (declarations (cddr def))
         (stobjs (car (rb-definition-xarg :stobjs declarations))))
    (and (eq (or (car (rb-definition-xarg :mode declarations)) :logic)
             (if (rb-program-p name wrld) :program :logic))
         (eq (car (rb-definition-xarg :non-executable declarations))
             (getpropc name 'non-executablep nil wrld))
         (equal (if (and stobjs (symbolp stobjs)) (list stobjs) stobjs)
                (rb-native-stobjs (getpropc name 'stobjs-in nil wrld) wrld)))))

(defun rb-clique-execution-p (defs wrld)
  (or (endp defs)
      (and (rb-definition-execution-p (cdar defs) wrld)
           (rb-clique-execution-p (cdr defs) wrld))))

; Recover the translated value list and binding lambdas from a native
; definition. ACL2 closes the lambdas with the body's extra variables.

(defun rb-cons-term (args)
  (if (endp args)
      ''nil
    (list 'cons (car args) (rb-cons-term (cdr args)))))

(defun rb-mv-let-term (names ignored value body)
  (let* ((extras (set-difference-eq (all-vars body) names))
         (mv-var (genvar 'genvar "MV" nil (all-vars1 value extras)))
         (projections (hide-ignored-actuals ignored names (mv-nth-list mv-var 0 (len names))))
         (inner (cons (make-lambda (append names extras) body) (append projections extras))))
    (cons (make-lambda (cons mv-var extras) inner) (cons value extras))))

(defun rb-mv-let-declarations (names declarations)
  (let ((ignored (and (alistp declarations) (cdr (assoc-eq 'ignore declarations)))))
    (mv (and (symbol-listp ignored) (no-duplicatesp-eq ignored) (subsetp-eq ignored names)
             (let ((ignorable (set-difference-eq names ignored)))
               (equal declarations
                      (append (and ignored (list (cons 'ignore ignored)))
                              (and ignorable (list (cons 'ignorable ignorable)))))))
        ignored)))

(mutual-recursion
 (defun rb-definition-term (term)
   (cond ((or (variablep term) (fquotep term)) term)
         ((and (eq (ffn-symb term) 'mv) (consp (cdr (fargs term))))
          (rb-cons-term (rb-definition-terms (fargs term))))
         ((eq (ffn-symb term) 'mv-let)
          (case-match term
            (('mv-let names value ('declare . declarations) body)
             (if (and (symbol-listp names) (consp (cdr names)) (no-duplicatesp-eq names))
                 (mv-let (ok ignored)
                   (rb-mv-let-declarations names declarations)
                   (if ok
                       (rb-mv-let-term names ignored (rb-definition-term value) (rb-definition-term body))
                     term))
               term))
            (& term)))
         ((eq (ffn-symb term) 'let)
          (case-match term
            (('let (('state value)) body)
             (make-lambda-term '(state) (list (rb-definition-term value))
                               (rb-definition-term body)))
            (& term)))
         ((flambda-applicationp term)
          (cons (list 'lambda (lambda-formals (ffn-symb term))
                      (rb-definition-term (lambda-body (ffn-symb term))))
                (rb-definition-terms (fargs term))))
         (t (cons (ffn-symb term) (rb-definition-terms (fargs term))))))
 (defun rb-definition-terms (terms)
   (if (endp terms)
       nil
     (cons (rb-definition-term (car terms)) (rb-definition-terms (cdr terms))))))

(defun rb-definition-data (args book-p)
  (let ((term (car (last args))))
    (list (car args) (cadr args) (if book-p (rb-definition-term term) term))))

(defun rb-clique-data (defs book-p)
  (if (endp defs)
      nil
    (cons (rb-definition-data (cdar defs) book-p)
          (rb-clique-data (cdr defs) book-p))))

(defun rb-signature-data (signatures)
  (if (endp signatures)
      nil
    (cons (list (caaar signatures) (len (cdaar signatures)))
          (rb-signature-data (cdr signatures)))))

(defun rb-signature-stobjs (places)
  (if (endp places)
      nil
    (cons (if (eq (car places) '*) nil (car places))
          (rb-signature-stobjs (cdr places)))))

(defun rb-native-signatures-match-p (signatures wrld)
  (if (endp signatures)
      t
    (let* ((name (caaar signatures))
           (inputs (getpropc name 'stobjs-in nil wrld))
           (outputs (getpropc name 'stobjs-out nil wrld))
           (result (caddar signatures))
           (options (cdddr (car signatures)))
           (in-places (rb-signature-stobjs (cdaar signatures)))
           (out-places (rb-signature-stobjs (if (and (consp result) (eq (car result) 'mv))
                                                (cdr result)
                                              (list result)))))
      (and (or (null options)
               (equal options (list :formals (formals name wrld)
                                    :guard (getpropc name 'guard ''t wrld))))
           (or (not (or (consp (cdr outputs)) (consp (cdr out-places))
                        (member-eq 'state inputs) (member-eq 'state outputs)
                        (member-eq 'state in-places) (member-eq 'state out-places)))
               (and (equal inputs in-places) (equal outputs out-places)))
           (rb-native-signatures-match-p (cdr signatures) wrld)))))

(defun rb-synp-argument (arg)
  (if (and (consp arg)
           (equal (car arg) '(lambda (boymoo-synp-data) boymoo-synp-data))
           (consp (cdr arg)) (endp (cddr arg)) (quotep (cadr arg)))
      (cadr arg)
    arg))

(mutual-recursion
 (defun rb-statement-term (term)
   (cond ((or (variablep term) (fquotep term)) term)
         ((and (eq (ffn-symb term) 'synp) (= (len (fargs term)) 3))
          (list 'synp (fargn term 1) (fargn term 2) (rb-synp-argument (fargn term 3))))
         ((flambda-applicationp term)
          (cons (list 'lambda (lambda-formals (ffn-symb term))
                      (rb-statement-term (lambda-body (ffn-symb term))))
                (rb-statement-terms (fargs term))))
         (t (cons (ffn-symb term) (rb-statement-terms (fargs term))))))
 (defun rb-statement-terms (terms)
   (if (endp terms)
       nil
     (cons (rb-statement-term (car terms)) (rb-statement-terms (cdr terms))))))

(defun rb-formula (args statements-p)
  (list (car args) (if statements-p (rb-statement-term (cadr args)) (cadr args))))

(defun rb-formula-data (events statements-p)
  (cond ((endp events) nil)
        ((eq (caar events) 'defthm)
         (cons (rb-formula (cdar events) statements-p)
               (rb-formula-data (cdr events) statements-p)))
        (t (rb-formula-data (cdr events) statements-p))))

(defun rb-warrant-formulas (events wrld)
  (cond ((endp events) nil)
        ((eq (caar events) 'defthm)
         (let ((name (cadar events)))
           (cons (list name (getpropc name 'theorem nil wrld))
                 (rb-warrant-formulas (cdr events) wrld))))
        (t (rb-warrant-formulas (cdr events) wrld))))

(defun rb-warrant-data (data wrld)
  (let* ((signatures (car data))
         (witness (caaar signatures))
         (warrant (caadr signatures)))
    (and witness warrant (symbolp warrant)
         (warrant-function-namep warrant wrld)
         (equal (get-event warrant wrld) (cons 'encapsulate data))
         (list "constrain"
               (list (list witness (arity witness wrld)) (list warrant (arity warrant wrld)))
               (rb-warrant-formulas (cdr data) wrld)))))

(defun rb-event-data (form book-p statements-p wrld)
  (let ((word (car form))
        (data (cdr form)))
    (cond ((equal word "defpkg")
           (list (if (nth 4 data) "hidden-package" "package")
                 (car data) (cadadr data)))
          ((equal word "defun")
           (if (or (not book-p) (rb-definition-execution-p data wrld))
               (list "define" (car (rb-definition-xarg :ruler-extenders (cddr data)))
                     (rb-definition-data data book-p))
             (list :error word "a definition differs from ACL2's mode, execution or STATE declaration")))
          ((equal word "mutual-recursion")
           (if (or (not book-p) (rb-clique-execution-p data wrld))
               (list* "define" (car (rb-definition-xarg :ruler-extenders (cdddar data)))
                      (rb-clique-data data book-p))
             (list :error word "a definition differs from ACL2's mode, execution or STATE declaration")))
          ((equal word "encapsulate")
           (or (and book-p (not statements-p) (rb-warrant-data data wrld))
               (if (rb-native-signatures-match-p (car data) wrld)
                   (list "constrain" (rb-signature-data (car data))
                         (rb-formula-data (cdr data) statements-p))
                 (list :error word "a signature differs from ACL2's stored arguments, results or guard"))))
          ((equal word "defchoose")
           (append (cons "choose" (take 4 data))
                   (list (and (cadr (cddddr data))
                              (generate-variable-lst-simple
                               (caddr data) (append (cadr data) (caddr data)))))))
          ((equal word "defthm") (cons "theorem" (rb-formula data statements-p)))
          ((equal word "defaxiom") (cons "axiom" (rb-formula data statements-p)))
          ((equal word "defmacro") (list "reserve" (car data)))
          ((equal word "defattach")
           (case-match data
             (((source target) :system-ok t) (list "attach" source target))
             (& (cons "attach" data))))
          (t form))))

(defun rb-warrant-table-p (form wrld)
  (and (equal (car form) "table")
       (let ((value (cadddr form)))
         (case-match value
           (('put-badge-userfn-structure-tuple-in-alist
             ('make-badge-userfn-structure-tuple ('quote fn) 't ('quote badge)) & &)
            (and (symbolp fn) (get-warrantp fn wrld) (equal badge (get-badge fn wrld))
                 (equal (cdr form)
                        `(badge-table :badge-userfn-structure
                          (put-badge-userfn-structure-tuple-in-alist
                           (make-badge-userfn-structure-tuple ',fn t ',badge)
                           (cdr (assoc :badge-userfn-structure (table-alist 'badge-table world)))
                           'defwarrant)
                          :put))))
           (& nil)))))

(defun rb-proof-context-p (form wrld)
  (or (rb-warrant-table-p form wrld)
      (and (consp (cdr form)) (endp (cddr form))
           (or (equal (car form) "in-theory")
               (and (equal (car form) "local") (consp (cadr form))
                    (let ((event (cadr form)))
                      (or (member-eq (car event) '(defthm in-theory))
                          (and (eq (car event) 'encapsulate) (null (cadr event))))))))))

; ITAB maps each name that a statement introduces, the name NAME of each
; package that a package statement declares, and (:HIDDEN . NAME) for each
; that a hidden-package statement declares, to (TOTAL . CONFIRMED): the
; number of statements that introduce it, and how many of those are
; confirmed.

(defun rb-note-intros (keys ok itab)
  (if (endp keys)
      itab
    (let ((old (or (cdr (hons-get (car keys) itab)) '(0 . 0))))
      (rb-note-intros (cdr keys) ok
                      (hons-acons (car keys)
                                  (cons (+ 1 (car old))
                                        (+ (if ok 1 0) (cdr old)))
                                  itab)))))

; Checks FORMS, the forms of a file as BM-ACL2-READ-TEXT gives them, from
; form number N on.  COUNT and OK count the forms and the confirmed forms,
; ATTACH the attach forms, and BAD holds (N . WHY) for the first 50 forms
; not confirmed, in reverse order.

(defun rb-forms (forms n file env wrld count ok attach bad itab)
  (if (endp forms)
      (mv count ok attach (reverse bad) itab)
    (let* ((book-p (eq (rb-kind env) :book))
           (form (rb-event-data (car forms) book-p (and book-p (eq file :statements)) wrld)))
      (if (or (and (member-equal (car form) '("set-ignore-ok" "set-irrelevant-formals-ok"
                                             "set-bogus-mutual-recursion-ok"))
                   (member-equal (cdr form) '((t) (nil) (:warn))))
              (and (eq file :program) (rb-proof-context-p form wrld)))
          (rb-forms (cdr forms) n file env wrld count ok attach bad itab)
        (mv-let (msg intros)
          (cond ((eq (car form) :error) (mv (caddr form) nil))
                ((eq file :statements)
                 (rb-check-statement (car form) (cdr form) env wrld))
                (t (mv (rb-check-program (car form) (cdr form) env wrld) nil)))
          (rb-forms (cdr forms) (+ n 1) file env wrld
                    (+ count 1)
                    (if msg ok (+ ok 1))
                    (if (equal (car form) "attach") (+ attach 1) attach)
                    (if (and msg (< (len bad) 50)) (cons (cons n msg) bad) bad)
                    (rb-note-intros intros (not msg) itab)))))))

; Returns (mv count ok attach bad itab) for the file NAME.  COUNT is NIL if
; the file cannot be read.

(defun rb-check-file (name file env itab state)
  (let ((forms (bm-acl2-read-text name)))
    (if (eq forms :missing)
        (mv nil 0 0 (list (cons 0 (concatenate 'string "cannot read " name))) itab)
      (rb-forms forms 1 file env (w state) 0 0 0 nil itab))))

;;; 5. Completeness

; The names that the events of the range introduce, with the type of the
; event: each name in the NAMEX of an event tuple whose number is the
; name's ABSOLUTE-EVENT-NUMBER, which ACL2 sets to the number of the last
; event that introduced the name (its function STORE-ABSOLUTE-EVENT-NUMBER).
; Returns (mv types packages).

(defun rb-namex-list (namex)
  (cond ((eql namex 0) nil)
        ((atom namex) (list namex))
        (t namex)))

(defun rb-add-types (names type n wrld tab)
  (cond ((endp names) tab)
        ((and (symbolp (car names))
              (eql (getpropc (car names) 'absolute-event-number nil wrld) n))
         (rb-add-types (cdr names) type n wrld (hons-acons (car names) type tab)))
        (t (rb-add-types (cdr names) type n wrld tab))))

; The state of each package that a DEFPKG event declares, as the event
; left it: (NAME HIDDEN IMPORTS).  A package that a book brings in hidden
; may be declared openly by a later event, so a hidden-package statement is
; compared with the list of known packages just after its event.  TAIL is
; the world as it stood just after that event.

(defun rb-package-states (names tail acc)
  (cond ((endp names) acc)
        ((stringp (car names))
         (let ((entry (find-package-entry (car names)
                                          (global-val 'known-package-alist tail))))
           (rb-package-states (cdr names) tail
                              (cons (list (car names)
                                          (and entry (package-entry-hidden-p entry) t)
                                          (and entry (package-entry-imports entry)))
                                    acc))))
        (t (rb-package-states (cdr names) tail acc))))

; TAIL runs through the world WRLD, from its last event back.

(defun rb-range-events (tail lo hi wrld tab pkgs)
  (cond ((endp tail) (mv tab pkgs))
        ((and (eq (car (car tail)) 'event-landmark)
              (eq (cadr (car tail)) 'global-value))
         (let* ((ev (cddr (car tail)))
                (n (access-event-tuple-number ev)))
           (cond ((not (integerp n)) (rb-range-events (cdr tail) lo hi wrld tab pkgs))
                 ((<= n lo) (mv tab pkgs))
                 ((< hi n) (rb-range-events (cdr tail) lo hi wrld tab pkgs))
                 (t (let ((type (access-event-tuple-type ev))
                          (names (rb-namex-list (access-event-tuple-namex ev))))
                      (rb-range-events (cdr tail) lo hi wrld
                                       (rb-add-types names type n wrld tab)
                                       (if (eq type 'defpkg)
                                           (rb-package-states names tail pkgs)
                                         pkgs)))))))
        (t (rb-range-events (cdr tail) lo hi wrld tab pkgs))))

; (N . M) counted once more, and N once more if HIT.

(defun rb-tally (pair hit)
  (cons (+ (car pair) (if hit 1 0)) (+ 1 (cdr pair))))

(defun rb-once-p (key itab)
  (equal (cdr (hons-get key itab)) '(1 . 1)))

; Walks the alist TYPES and returns (mv fns thms names seen): the tallies
; of the functions in logic mode, the theorems and axioms, and the
; reserved names of the range.

(defun rb-complete (types env itab wrld fns thms names seen)
  (if (endp types)
      (mv fns thms names seen)
    (let ((name (car (car types)))
          (type (cdr (car types))))
      (cond
       ((or (hons-get name seen)
            (and (eq (rb-kind env) :library) (rb-ground-name-p name env)))
        (rb-complete (cdr types) env itab wrld fns thms names seen))
       ((and (rb-function-p name wrld) (not (rb-program-p name wrld)))
        (rb-complete (cdr types) env itab wrld
                     (rb-tally fns (rb-once-p name itab)) thms names
                     (hons-acons name t seen)))
       ((and (member-eq type '(defthm defaxiom)) (rb-has name 'theorem wrld))
        (rb-complete (cdr types) env itab wrld
                     fns (rb-tally thms (rb-once-p name itab)) names
                     (hons-acons name t seen)))
       ((and (rb-reserve-kind-p name wrld)
             (not (rb-function-p name wrld))
             (not (rb-has name 'theorem wrld)))
        (rb-complete (cdr types) env itab wrld
                     fns thms (rb-tally names (rb-once-p name itab))
                     (hons-acons name t seen)))
       (t (rb-complete (cdr types) env itab wrld fns thms names seen))))))

; The tally of the DEFPKG events of the range, each with the state (NAME
; HIDDEN IMPORTS) in which it left its package.  The library leaves the
; packages of the ground theory out.

(defun rb-complete-packages (states kind itab tally)
  (cond ((endp states) tally)
        ((and (eq kind :library)
              (member-equal (car (car states)) *bx-ground-packages*))
         (rb-complete-packages (cdr states) kind itab tally))
        (t (rb-complete-packages
            (cdr states) kind itab
            (rb-tally tally (rb-once-p (if (cadr (car states))
                                           (cons :hidden (car (car states)))
                                         (car (car states)))
                                       itab))))))

;;; 6. Writing the results

; Each form of the results is printed by BM-FORM, the printer of the formats
; (checks/canon.lisp), which export/book.sh includes before this file.

(defun rb-mismatch-forms (file bad)
  (if (endp bad)
      nil
    (cons (bm-form "mismatch" (list file (car (car bad)) (cdr (car bad))))
          (rb-mismatch-forms file (cdr bad)))))

(defun rb-write-forms (forms chan state)
  (if (endp forms)
      state
    (pprogn (princ$ (car forms) chan state)
            (newline chan state)
            (rb-write-forms (cdr forms) chan state))))

(defun rb-write-file (name forms state)
  (mv-let (chan state)
    (open-output-channel name :character state)
    (if (null chan)
        (prog2$ (er hard? 'rb-readback "Cannot write ~x0." name) state)
      (pprogn (rb-write-forms forms chan state)
              (close-output-channel chan state)))))

;;; 7. The check

; For the library: of the functions to which an attachment is attached in
; the world, those for which the program text has an attach form (each
; such form is itself checked above).

(defun rb-attached (tail wrld seen acc)
  (cond ((endp tail) (prog2$ (fast-alist-free seen) acc))
        ((and (eq (cadar tail) 'formals)
              (not (hons-get (caar tail) seen)))
         (rb-attached (cdr tail) wrld (hons-acons (caar tail) t seen)
                      (if (attachment-pair (caar tail) wrld)
                          (cons (caar tail) acc)
                        acc)))
        (t (rb-attached (cdr tail) wrld seen acc))))

; The forms of a file that are not confirmed; a file that cannot be read
; counts as one.

(defun rb-missed (count ok)
  (if count (- count ok) 1))

(defun rb-readback (prefix kind lo hi ground-fns state)
  (let ((wrld (w state)))
    (mv-let (types packages)
      (rb-range-events wrld lo hi wrld nil nil)
      (let ((env (list kind lo hi ground-fns types packages)))
        (mv-let (s-count s-ok s-attach s-bad itab)
          (rb-check-file (concatenate 'string prefix ".statements")
                         :statements env nil state)
          (declare (ignore s-attach))
          (mv-let (p-count p-ok p-attach p-bad itab)
            (rb-check-file (concatenate 'string prefix ".program")
                           :program env itab state)
            (mv-let (fns thms names seen)
              (rb-complete types env itab wrld '(0 . 0) '(0 . 0) '(0 . 0) nil)
              (let* ((pk (rb-complete-packages packages kind itab '(0 . 0)))
                     (forms
                      (append
                       (list (bm-form "readback"
                                      (list "statements" (or s-count 0) s-ok))
                             (bm-form "readback"
                                      (list "program" (or p-count 0) p-ok)))
                       (rb-mismatch-forms "statements" s-bad)
                       (rb-mismatch-forms "program" p-bad)
                       (list
                        (bm-form "complete" (list "functions in logic mode"
                                                  (car fns) (cdr fns)))
                        (bm-form "complete" (list "theorems and axioms"
                                                  (car thms) (cdr thms)))
                        (bm-form "complete" (list "package declarations"
                                                  (car pk) (cdr pk)))
                        (bm-form "complete" (list "reserved names"
                                                  (car names) (cdr names))))
                       (if (eq kind :library)
                           (list (bm-form "complete"
                                          (list "attachments in force"
                                                p-attach
                                                (len (rb-attached wrld wrld nil nil)))))
                         nil))))
                (prog2$
                 (progn$ (fast-alist-free types)
                         (fast-alist-free itab)
                         (fast-alist-free seen))
                 (pprogn
                  (rb-write-file (concatenate 'string prefix ".readback") forms state)
                  (value (list s-ok (+ (rb-missed s-count s-ok)
                                       (rb-missed p-count p-ok))))))))))))))
