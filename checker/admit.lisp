; Boymoo, the checker: admitting statements (spec/logic.md, section 6), with
; the obligations of termination and of witnesses.

(in-package "BOYMOO")

(include-book "rules")

; ---------------------------------------------------------------------------
; Names (spec/language.md, section 6)

(defun new-name-p (s w)
  (declare (xargs :guard (true-listp w)))
  (and (symbolp s)
       (not (keyword-sym-p s))
       (not (name-entry s w))))

; BOOK is true after startup, when functions cannot be introduced in
; COMMON-LISP.
(defun new-fn-name-p (s book w)
  (declare (xargs :guard (true-listp w)))
  (and (new-name-p s w)
       (not (equal s '|COMMON-LISP::QUOTE|))
       (not (and book (cl-sym-p s)))))

(defconst *initial-name-record* '(nil nil (:initial-name)))

; Puts an entry for each of the names NAMES, with ARITIES, and with FORM
; on the first.
(defun put-entries (names arities facts form w)
  (declare (xargs :guard (and (symbol-listp names) (true-listp arities) (true-listp facts) (true-listp w))))
  (if (consp names)
      (put-entries (cdr names) (cdr arities) (cdr facts) nil
                   (put-entry (car names)
                              (list (car arities) (car facts) form)
                              w))
    w))

; Sets the arity of each function of FNS, an association list from
; functions to their numbers of arguments, so that it is in use, keeping
; the rest of its entry.
(defun guard-optional-clauses-p (facts)
  (declare (xargs :guard t))
  (if (consp facts)
      (and (or (not (car facts)) (guard-sized-clause-p (car facts)))
           (guard-optional-clauses-p (cdr facts)))
    (equal facts nil)))

(defun guard-function-arities-p (entries)
  (declare (xargs :guard t))
  (if (consp entries)
      (and (consp (car entries))
           (symbolp (caar entries))
           (natp (cdar entries))
           (guard-function-arities-p (cdr entries)))
    (equal entries nil)))

(defun enable-fns (fns w)
  (declare (xargs :guard (and (guard-function-arities-p fns)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (consp fns)
      (enable-fns (cdr fns)
                  (let ((e (name-entry (car (car fns)) w)))
                    (put-entry (car (car fns))
                               (list (cdr (car fns)) (entry-fact e) (entry-statement e))
                               w)))
    w))

; Sets the fact of each name of NAMES to the corresponding fact of FACTS,
; keeping the rest of its entry.
(defun add-facts (names facts w)
  (declare (xargs :guard (and (symbol-listp names)
                              (guard-optional-clauses-p facts)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (consp names)
      (add-facts (cdr names) (cdr facts)
                 (let ((e (name-entry (car names) w)))
                   (put-entry (car names)
                              (list (entry-arity e) (car facts) (entry-statement e))
                              w)))
    w))

(defun unit-fact (term)
  (declare (xargs :guard t))
  (cons (list term) (list (size term))))

; ---------------------------------------------------------------------------
; Packages

(defun symbol-names (l)
  (declare (xargs :guard (symbol-listp l)
                  :verify-guards nil))
  (if (consp l)
      (cons (sym-name (car l)) (symbol-names (cdr l)))
    nil))

; The characters A come before B by string<.
(defun chars-less-p (a b)
  (declare (xargs :guard (and (character-listp a) (character-listp b))))
  (if (consp a)
      (if (consp b)
          (let ((x (char-code (car a)))
                (y (char-code (car b))))
            (if (< x y)
                t
              (if (equal x y) (chars-less-p (cdr a) (cdr b)) nil)))
        nil)
    (consp b)))

; Each name before the next by string<, so that no two are the same.
(defun ascending-p (names)
  (declare (xargs :guard (guard-character-lists-p names)
                  :verify-guards nil))
  (if (and (consp names) (consp (cdr names)))
      (and (chars-less-p (car names) (car (cdr names)))
           (ascending-p (cdr names)))
    t))

(defun lower-case-in-p (cs)
  (declare (xargs :guard (character-listp cs)))
  (if (consp cs)
      (let ((n (char-code (car cs))))
        (or (and (<= 97 n) (<= n 122))
            (and (<= 224 n) (<= n 246))
            (and (<= 248 n) (<= n 255))
            (lower-case-in-p (cdr cs))))
    nil))

; The trie of IMPORTS by NAMES, their names.  The value of each name is the
; list of its import, never NIL, so that the import COMMON-LISP::NIL, which
; the checker holds as NIL, is found (read.lisp).
(defun import-trie (imports names node)
  (declare (xargs :guard (true-listp names)))
  (if (consp imports)
      (import-trie (cdr imports) (cdr names)
                   (trie-put (car names) (list (car imports)) node))
    node))

; Conditions 2 to 6 of a package statement, on the name as characters and
; the imports.
(defun package-conditions (name imports)
  (declare (xargs :guard (character-listp name)
                  :verify-guards nil))
  (and (symbol-listp imports)
       (let ((names (symbol-names imports)))
         (and (ascending-p names)
              (not (member-p (coerce "ACL2-PKG-WITNESS" 'list) names))))
       (not (lower-case-in-p name))
       (not (equal name (coerce "LISP" 'list)))
       (not (prefix-p (coerce "ACL2_*1*_" 'list) name))))

(defun declare-package (name imports hidden forms w)
  (declare (xargs :guard (and (symbol-listp imports) (true-listp w))
                  :verify-guards nil))
  (set-pkgs (trie-put name
                      (list imports
                            (import-trie imports (symbol-names imports) nil)
                            hidden
                            forms)
                      (w-pkgs w))
            w))

; The name of ACL2's rule for the package NAME, NAME-PACKAGE interned in
; ACL2.
(defun package-rule-name (name w)
  (declare (xargs :guard (and (character-listp name) (guard-world-p w))
                  :verify-guards nil))
  (intern-sym (app name (coerce "-PACKAGE" 'list)) *acl2-chars* w))

(defun package-fact (string imports)
  (declare (xargs :guard t))
  (unit-fact (list '|COMMON-LISP::EQUAL|
                   (list '|ACL2::PKG-IMPORTS| (list '|COMMON-LISP::QUOTE| string))
                   (list '|COMMON-LISP::QUOTE| imports))))

(defun admit-package (data form w)
  (declare (xargs :guard (guard-world-p w)
                  :verify-guards nil))
  (if (and (consp data) (consp (cdr data)) (equal (cdr (cdr data)) nil)
           (stringp (car data)) (not (equal (car data) "")))
      (let* ((string (car data))
             (name (coerce string 'list))
             (imports (car (cdr data)))
             (rec (trie-get name (w-pkgs w))))
        (if (and (package-conditions name imports)
                 (or (not rec)
                     (and (prec-hidden rec) (equal (prec-imports rec) imports))))
            (let ((rule (package-rule-name name w)))
              (if (new-name-p rule w)
                  (cons (put-entry rule (list nil (package-fact string imports) nil)
                                   (declare-package name imports nil
                                                    (cons form (prec-statements rec))
                                                    w))
                        nil)
                "the name of the package's rule is in use"))
          "a package that may not be declared"))
    "a package statement needs a name and imports"))

(defun admit-hidden-package (data form w)
  (declare (xargs :guard (guard-world-p w)
                  :verify-guards nil))
  (if (and (consp data) (consp (cdr data)) (equal (cdr (cdr data)) nil)
           (stringp (car data)) (not (equal (car data) "")))
      (let ((name (coerce (car data) 'list))
            (imports (car (cdr data))))
        (if (and (package-conditions name imports)
                 (not (trie-get name (w-pkgs w))))
            (cons (declare-package name imports t (list form) w) nil)
          "a hidden package that may not be declared"))
    "a hidden-package statement needs a name and imports"))

; ---------------------------------------------------------------------------
; Definitions

; Each element of DEFS is a list (F FORMALS BODY).
(defun defs-shape-p (defs)
  (declare (xargs :guard t))
  (if (consp defs)
      (let ((d (car defs)))
        (and (consp d) (consp (cdr d)) (consp (cdr (cdr d)))
             (equal (cdr (cdr (cdr d))) nil)
             (defs-shape-p (cdr defs))))
    (equal defs nil)))

(defun guard-definition-list-p (defs)
  (declare (xargs :guard t))
  (if (consp defs)
      (let ((d (car defs)))
        (and (consp d)
             (symbolp (car d))
             (consp (cdr d))
             (consp (cddr d))
             (equal (cdddr d) nil)
             (guard-definition-list-p (cdr defs))))
    (equal defs nil)))

(defun def-names (defs)
  (declare (xargs :guard (cons-list-p defs)
                  :verify-guards nil))
  (if (consp defs) (cons (car (car defs)) (def-names (cdr defs))) nil))

(defun def-arities (defs)
  (declare (xargs :guard (defs-shape-p defs)))
  (if (consp defs)
      (cons (cons (car (car defs)) (len (car (cdr (car defs)))))
            (def-arities (cdr defs)))
    nil))

(defun def-bodies (defs)
  (declare (xargs :guard (defs-shape-p defs)))
  (if (consp defs)
      (cons (car (cdr (cdr (car defs)))) (def-bodies (cdr defs)))
    nil))

(defun fn-names-p (names book w)
  (declare (xargs :guard (true-listp w)))
  (if (consp names)
      (and (new-fn-name-p (car names) book w) (fn-names-p (cdr names) book w))
    t))

(defun names-p (names w)
  (declare (xargs :guard (true-listp w)))
  (if (consp names)
      (and (new-name-p (car names) w) (names-p (cdr names) w))
    t))

(defun defs-terms-p (defs extra w)
  (declare (xargs :guard (and (defs-shape-p defs)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (consp defs)
      (let ((formals (car (cdr (car defs)))))
        (and (variable-list-p formals w)
             (distinct-p formals)
             (term-p (car (cdr (cdr (car defs)))) formals extra w)
             (defs-terms-p (cdr defs) extra w)))
    t))

(defun equation (f formals body)
  (declare (xargs :guard t))
  (unit-fact (list '|COMMON-LISP::EQUAL| (cons f formals) body)))

(defun equations (defs)
  (declare (xargs :guard (defs-shape-p defs)))
  (if (consp defs)
      (cons (equation (car (car defs)) (car (cdr (car defs)))
                      (car (cdr (cdr (car defs)))))
            (equations (cdr defs)))
    nil))

(defun arities-of (fns)
  (declare (xargs :guard (cons-list-p fns)
                  :verify-guards nil))
  (if (consp fns) (cons (cdr (car fns)) (arities-of (cdr fns))) nil))

; Puts the functions of DEFS in use, with their equations.
(defun add-definitions (defs w)
  (declare (xargs :guard (and (guard-definition-list-p defs)
                              (guard-world-p w))
                  :verify-guards nil))
  (add-facts (def-names defs) (equations defs)
             (enable-fns (def-arities defs) w)))

; The result of admitting a statement or entry is (W . PENDING), where
; PENDING is NIL or says what its entry in the proofs must show; or a
; string that says why it fails.
(defun admit-define (data form book w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (consp data)
      (let ((rulers (car data))
            (defs (cdr data)))
        (if (and (or (equal rulers '|KEYWORD::ALL|) (symbol-listp rulers))
                 (consp defs)
                 (defs-shape-p defs))
            (let ((names (def-names defs))
                  (extra (def-arities defs)))
              (if (and (fn-names-p names book w)
                       (distinct-p names)
                       (defs-terms-p defs extra w))
                  (let ((w (put-entries names nil nil form w)))
                    (if (calls-list-p (def-bodies defs) names)
                        (cons w (list :define rulers defs))
                      (cons (add-definitions defs w) nil)))
                "a definition that may not be admitted"))
          "a define form needs ruler-extenders and definitions"))
    "a define form needs ruler-extenders and definitions"))

; ---------------------------------------------------------------------------
; Constraints

; Each element of FNS is a list (F N), N an integer that is not negative.
(defun constrain-fns-p (fns)
  (declare (xargs :guard t))
  (if (consp fns)
      (let ((x (car fns)))
        (and (consp x) (symbolp (car x)) (consp (cdr x)) (natp (car (cdr x)))
             (equal (cdr (cdr x)) nil)
             (constrain-fns-p (cdr fns))))
    (equal fns nil)))

(defun constrain-arities (fns)
  (declare (xargs :guard (constrain-fns-p fns)))
  (if (consp fns)
      (cons (cons (car (car fns)) (car (cdr (car fns))))
            (constrain-arities (cdr fns)))
    nil))

; Each element of FORMULAS is a list (NAME TERM).
(defun formulas-shape-p (formulas)
  (declare (xargs :guard t))
  (if (consp formulas)
      (let ((x (car formulas)))
        (and (consp x) (consp (cdr x)) (equal (cdr (cdr x)) nil)
             (formulas-shape-p (cdr formulas))))
    (equal formulas nil)))

(defun formula-names (formulas)
  (declare (xargs :guard (formulas-shape-p formulas)))
  (if (consp formulas)
      (cons (car (car formulas)) (formula-names (cdr formulas)))
    nil))

(defun formula-terms (formulas)
  (declare (xargs :guard (formulas-shape-p formulas)))
  (if (consp formulas)
      (cons (car (cdr (car formulas))) (formula-terms (cdr formulas)))
    nil))

(defun unit-facts (terms)
  (declare (xargs :guard t))
  (if (consp terms) (cons (unit-fact (car terms)) (unit-facts (cdr terms))) nil))

(defun add-constraint (fns formulas w)
  (declare (xargs :guard (and (guard-function-arities-p fns)
                              (formulas-shape-p formulas)
                              (symbol-listp (formula-names formulas))
                              (guard-world-p w))
                  :verify-guards nil))
  (add-facts (formula-names formulas) (unit-facts (formula-terms formulas))
             (enable-fns fns w)))

(defun admit-constrain (data form book w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (and (consp data) (consp (cdr data)) (equal (cdr (cdr data)) nil)
           (consp (car data))
           (constrain-fns-p (car data))
           (formulas-shape-p (car (cdr data))))
      (let* ((fns (constrain-arities (car data)))
             (formulas (car (cdr data)))
             (fnames (def-names fns))
             (names (formula-names formulas)))
        (if (and (fn-names-p fnames book w)
                 (names-p names w)
                 (distinct-p (app fnames names))
                 (terms-p (formula-terms formulas) :any fns w))
            (let ((w (put-entries names nil nil nil
                                  (put-entries fnames nil nil form w))))
              (if (consp formulas)
                  (cons w (list :constrain fns formulas))
                (cons (add-constraint fns formulas w) nil)))
          "a constraint that may not be admitted"))
    "a constrain statement needs functions and formulas"))

; ---------------------------------------------------------------------------
; Choice (spec/logic.md, section 6)

(defun mv-nth-terms (n k call)
  (declare (xargs :guard (and (natp n) (natp k))))
  (if (zp k)
      nil
    (cons (list '|ACL2::MV-NTH| (list '|COMMON-LISP::QUOTE| n) call)
          (mv-nth-terms (+ 1 n) (+ -1 k) call))))

(defun choice-subst (bound call)
  (declare (xargs :guard (true-listp bound)))
  (if (consp (cdr bound))
      (pair-up bound (mv-nth-terms 0 (len bound) call))
    (list (cons (car bound) call))))

(defun choice-axiom (f bound free body free2 strengthen)
  (declare (xargs :guard (true-listp bound)))
  (let* ((call (cons f free))
         (s (choice-subst bound call))
         (implication (list '|ACL2::IMPLIES| body (subst-term body s)))
         (basic (if (consp (cdr bound))
                    (list '|COMMON-LISP::IF| (list '|ACL2::TRUE-LISTP| call)
                          implication *nil-term*)
                  implication)))
    (if (not strengthen)
        basic
      (let* ((call2 (cons f free2))
             (s2 (choice-subst bound call2))
             (ren (pair-up free free2))
             (d1 (list '|COMMON-LISP::EQUAL| call call2))
             (d2 (list '|COMMON-LISP::IF| (subst-term body s)
                       (list '|COMMON-LISP::NOT| (subst-term body (app s ren)))
                       *nil-term*))
             (d3 (list '|COMMON-LISP::IF| (subst-term body (app s2 ren))
                       (list '|COMMON-LISP::NOT| (subst-term body s2))
                       *nil-term*)))
        (list '|COMMON-LISP::IF| basic
              (list '|COMMON-LISP::IF| d1 d1 (list '|COMMON-LISP::IF| d2 d2 d3))
              *nil-term*)))))

(defun admit-choose (data form book w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (and (consp data) (consp (cdr data)) (consp (cdr (cdr data)))
           (consp (cdr (cdr (cdr data))))
           (consp (cdr (cdr (cdr (cdr data)))))
           (let ((tail (cdr (cdr (cdr (cdr (cdr data)))))))
             (or (equal tail nil) (equal tail '(t)))))
      (let ((f (car data))
            (bound (car (cdr data)))
            (free (car (cdr (cdr data))))
            (body (car (cdr (cdr (cdr data)))))
            (free2 (car (cdr (cdr (cdr (cdr data))))))
            (strong (cdr (cdr (cdr (cdr (cdr data)))))))
        (if (and (new-fn-name-p f book w)
                 (consp bound)
                 (variable-list-p bound w) (distinct-p bound)
                 (variable-list-p free w) (distinct-p free)
                 (disjoint-p bound free)
                 (term-p body (app bound free) nil w)
                 (or (equal free2 nil)
                     (and (variable-list-p free2 w) (distinct-p free2)
                          (equal (len free2) (len free))
                          (disjoint-p free2 (app bound free)))))
            (cons (put-entry f (list (len free)
                                     (unit-fact (choice-axiom f bound free body free2 (or strong free2)))
                                     form)
                             w)
                  nil)
          "a choice that may not be admitted"))
    "a choose form needs five data"))

; ---------------------------------------------------------------------------
; Theorems, axioms and reserved names

(defun admit-theorem (data form w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (and (consp data) (consp (cdr data)) (equal (cdr (cdr data)) nil))
      (let ((name (car data))
            (term (car (cdr data))))
        (if (and (new-name-p name w) (term-p term :any nil w))
            (cons (put-entry name (list nil nil form) w)
                  (list :theorem name term))
          "a theorem that may not be admitted"))
    "a theorem statement needs a name and a term"))

(defun admit-axiom (data form library w)
  (declare (xargs :guard (and (true-listp form)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (and (consp data) (consp (cdr data)) (equal (cdr (cdr data)) nil))
      (let ((name (car data))
            (term (car (cdr data))))
        (if (and (new-name-p name w) (term-p term :any nil w))
            (cons (count-one (if library 3 1)
                             (put-entry name (list nil (unit-fact term) form) w))
                  nil)
          "an axiom that may not be admitted"))
    "an axiom statement needs a name and a term"))

(defun admit-reserve (data form book w)
  (declare (xargs :guard (true-listp w)))
  (if (and (consp data) (equal (cdr data) nil))
      (if (new-fn-name-p (car data) book w)
          (cons (put-entry (car data) (list nil nil form) w) nil)
        "a name that may not be reserved")
    "a reserve statement needs one name"))

; ---------------------------------------------------------------------------
; A statement that repeats an earlier one
;
; A statement repeats an earlier statement of the library or of the
; statements when it has the same word and equal data, which is to say the
; same canonical text; how either is laid out, and whether it writes its
; symbols bare or with their packages, does not matter, since the reader
; gives the data.  A statement repeats an earlier one exactly when it
; repeats the statement that introduced its first name, or, for a package,
; one of the statements that declared it: an admitted statement's first
; name was new when it was read.

(defun first-name (form)
  (declare (xargs :guard (true-listp form)
                  :verify-guards nil))
  (let ((word (car form))
        (data (cdr form)))
    (cond ((equal word :define) (total-car (car (cdr data))))
          ((equal word :constrain) (total-car (total-car (car data))))
          (t (car data)))))

(defun repeat-p (form original w)
  (declare (xargs :guard
                  (and (true-listp form)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((word (car form)))
    (if (or (equal word :package) (equal word :hidden-package))
        (and (stringp (car (cdr form)))
             (member-p original
                       (prec-statements (trie-get (coerce (car (cdr form)) 'list)
                                                  (w-pkgs w)))))
      (let ((name (first-name form)))
        (and (symbolp name)
             (equal (entry-statement (name-entry name w)) original))))))

; ---------------------------------------------------------------------------
(defun initial-statement-names (word data)
  (declare (xargs :guard t :verify-guards nil))
  (case word
    (:define
     (let ((defs (total-cdr data)))
       (and (consp defs) (defs-shape-p defs) (list (def-names defs)))))
    (:constrain
     (let ((fns (total-car data)) (formulas (total-car (total-cdr data))))
       (and (constrain-fns-p fns) (formulas-shape-p formulas)
            (cons (def-names fns) (formula-names formulas)))))
    ((:theorem :axiom :reserve :choose)
     (and (consp data) (list (list (car data)))))
    (otherwise nil)))

; An unnamed startup constraint can have a fresh name in the certificate.
(defun release-initial-names (names required w)
  (declare (xargs :guard (true-listp w) :verify-guards nil))
  (if (consp names)
      (let* ((name (car names)) (entry (and (symbolp name) (name-entry name w))))
        (cond ((equal entry *initial-name-record*)
               (release-initial-names (cdr names) required (put-entry name nil w)))
              ((and (not required) (symbolp name) (not entry))
               (release-initial-names (cdr names) required w))
              (t nil)))
    w))

(defun initial-package-statement-p (word data w)
  (declare (xargs :guard (guard-world-p w) :verify-guards nil))
  (let ((name (total-car data)))
    (and (stringp name)
         (let ((entry (trie-get (coerce name 'list) (w-pkgs w))))
           (and (consp entry)
                (equal (prec-hidden entry) (equal word :hidden-package))
                (equal (prec-imports entry) (total-car (total-cdr data))))))))

(defun admit-upgrade (data original w)
  (declare (xargs :guard (and (true-listp data) (true-listp original) (guard-world-p w))
                  :verify-guards nil))
  (let* ((name (car data))
         (entry (and (symbolp name) (entry-statement (name-entry name w))))
         (upgrade (and (equal (total-car entry) :initial-definition) (total-cdr entry))))
    (if (and (consp upgrade) (equal (car upgrade) data)
             (consp (cdr upgrade)) (guard-definition-list-p (cddr upgrade)))
        (let* ((definition (cdr upgrade))
               (names (def-names (cdr definition)))
               (world (release-initial-names (cdr names) t (put-entry name nil w))))
          (if world
              (admit-define definition original t world)
            "the functions of a reclassification must be initial-world program functions"))
      "the reclassification does not match an initial-world program definition")))

(defun admit-fieldless-stobj (name original w)
  (declare (xargs :guard (and (true-listp original) (guard-world-p w))
                  :verify-guards nil))
  (cond ((not (and (variable-p name w) (new-name-p name w)
                   (not (equal name '|ACL2::STATE|))))
         "a single-threaded object needs a new, legal variable name")
        (t (let* ((parts (sym-parts name))
                  (pkg (car parts))
                  (root (cdr parts))
                  (recognizer (intern-sym (app root '(#\P)) pkg w))
                  (creator (intern-sym (app (coerce "CREATE-" 'list) root) pkg w))
                  (live (intern-sym (app (coerce "*THE-LIVE-" 'list)
                                        (app root '(#\*))) pkg w)))
             (if (and (not (prefix-p (coerce "{WGS}" 'list) root))
                      (new-name-p live w) (not (equal name live)))
                 (admit-define
                  (list nil
                        (list recognizer (list name)
                              (list '|COMMON-LISP::IF| (list '|ACL2::TRUE-LISTP| name)
                                    (list '|COMMON-LISP::IF|
                                          (list '|COMMON-LISP::=| (list '|COMMON-LISP::LENGTH| name)
                                                '(|COMMON-LISP::QUOTE| 0))
                                          '(|COMMON-LISP::QUOTE| t)
                                          '(|COMMON-LISP::QUOTE| nil))
                                    '(|COMMON-LISP::QUOTE| nil)))
                        (list creator nil '(|COMMON-LISP::QUOTE| nil)))
                  original t (put-entries (list name live) nil nil original w))
               "a generated name of the single-threaded object is already in use")))))

(defun prepare-new-statement (word data original input w)
  (declare (xargs :guard (and (true-listp data) (true-listp original) (guard-world-p w))
                  :verify-guards nil))
  (let ((book (not (equal input :initial-library)))
        (library (member-p input '(:library :initial-library))))
    (cond ((equal word :bogus-mutual-recursion)
           (cons (set-bogus (if (car data) t nil) w) nil))
          ((equal word :verify-termination)
           (admit-upgrade data original w))
          ((equal word :defstobj)
           (admit-fieldless-stobj (car data) original w))
          ((equal word :package) (admit-package data original w))
          ((equal word :hidden-package) (admit-hidden-package data original w))
          ((equal word :define) (admit-define data original book w))
          ((equal word :constrain) (admit-constrain data original book w))
          ((equal word :choose)
           (if (and (equal input :proofs) (not (equal (len data) 5)))
               "a choice entry needs five data"
             (admit-choose data original book w)))
          ((equal word :theorem) (admit-theorem data original w))
          ((equal word :axiom) (admit-axiom data original library w))
          ((equal word :reserve) (admit-reserve data original book w))
          (t "a word that may not stand here"))))

; Reserve names for a statement with obligations. ORIGINAL is the parsed
; ACL2 event for detecting repetitions and is NIL for a proof entry.
; An audit introduces startup events into the prefix already checked.
(defun prepare-statement (form original input w)
  (declare (xargs :guard (and (true-listp form)
                              (true-listp original)
                              (guard-world-p w))
                  :verify-guards nil))
  (let ((word (car form))
        (data (cdr form)))
    (cond ((and original (repeat-p form original w)) (cons w nil))
          ((not (equal input :initial-library))
           (prepare-new-statement word data original input w))
          ((member-p word '(:package :hidden-package))
           (if (initial-package-statement-p word data w)
               (cons w nil)
             "a package outside the initial world"))
          (t (let* ((names (initial-statement-names word data))
                    (prefix (and (consp names) (release-initial-names (car names) t w)))
                    (prefix (and prefix (release-initial-names (total-cdr names) nil prefix))))
               (if prefix
                   (prepare-new-statement word data original input prefix)
                 "a name outside the initial world or already installed"))))))

; ---------------------------------------------------------------------------
; The obligations of termination (spec/logic.md, section 6)
;
; The walk goes through a body with the rulers so far, as the literals they
; give, reversed, with their sizes; and with the substitution of that
; moment, as an association list from variables to terms, ST, and one from
; variables to the sizes of those terms, SS.  The substituted terms share
; structure, so building them costs no more than the terms walked; their
; sizes, which may be far larger, are counted.  CTX is (FNS EXT MI MI-SIZE):
; FNS associates each function of the definition with its formals and its
; measure, EXT is the ruler-extenders, and MI is the measure of the
; function whose body is walked.  Each call recorded gives its clause,
; pushed on ACC.
;
; To record the calls in a lambda application, the walk records those in
; its actuals and then those in its body under the substitution that puts
; the actuals for the formals.  Taking the body with the formals replaced
; by the actuals would record the calls in an actual once more for each
; occurrence of its formal, under the same rulers and substitution: the
; same clauses, which are left out.

(defun extends-p (g ext)
  (declare (xargs :guard t))
  (if (equal ext '|KEYWORD::ALL|) t (member-p g ext)))

(defun lambdas-extend-p (ext)
  (declare (xargs :guard t))
  (if (equal ext '|KEYWORD::ALL|) t (member-p '|KEYWORD::LAMBDAS| ext)))


; The context holds the table of formal lists and measures and the size
; of the current function's measure.
(defun call-context-p (ctx)
  (declare (xargs :guard t))
  (and (true-listp ctx)
       (defs-shape-p (car ctx))
       (integerp (cadddr ctx))))

(defun call-clause (x rl rs st ss ctx)
  (declare (xargs :guard (and (or (consp x) (equal x nil))
                              (true-listp rl)
                              (size-list-p rs)
                              (size-bindings-p ss)
                              (call-context-p ctx))
                  :verify-guards nil))
  (let* ((fn (cdr (pair-of (car x) (car ctx))))
         (formals (car fn))
         (mj (car (cdr fn)))
         (mj2 (subst-term mj (pair-up formals (subst-terms (cdr x) st))))
         (size (subst-size mj (pair-up formals (subst-sizes (cdr x) ss)))))
    (cons (rev-onto rl (list (list '|ACL2::O<| mj2 (car (cdr (cdr ctx))))))
          (rev-onto rs (list (mbe :logic (+ 5 size (car (cdr (cdr (cdr ctx)))))
                                    :exec (+ 5 (fix size) (car (cdr (cdr (cdr ctx)))))))))))

(defun record-call-if (x rl rs st ss ctx acc)
  (declare (xargs :guard (and (or (consp x) (equal x nil))
                              (true-listp rl)
                              (size-list-p rs)
                              (size-bindings-p ss)
                              (call-context-p ctx)
                              (proof-clauses-p acc))
                  :verify-guards nil))
  (if (pair-of (car x) (car ctx))
      (cons (call-clause x rl rs st ss ctx) acc)
    acc))

; The walk may record the calls in the very term it was given, so its
; measure is one more than that of recording them.
(mutual-recursion
 (defun walk (x rl rs st ss ctx acc)
   (declare (xargs :guard (and (true-listp rl)
                               (size-list-p rs)
                               (size-bindings-p ss)
                               (call-context-p ctx)
                               (proof-clauses-p acc))
                   :verify-guards nil
                   :measure (+ 1 (* 2 (acl2-count x)))))
   (if (consp x)
       (let ((ext (car (cdr ctx))))
         (if (equal (car x) '|COMMON-LISP::QUOTE|)
             acc
           (if (consp (car x))
               (let ((acc (if (lambdas-extend-p ext)
                              (walk-list (cdr x) rl rs st ss ctx acc)
                            (record-list (cdr x) rl rs st ss ctx acc)))
                     (formals (total-car (cdr (car x)))))
                 (walk (total-car (total-cdr (cdr (car x)))) rl rs
                       (pair-up formals (subst-terms (cdr x) st))
                       (pair-up formals (subst-sizes (cdr x) ss))
                       ctx acc))
             (if (equal (car x) '|COMMON-LISP::IF|)
                 (let* ((a (total-car (cdr x)))
                        (acc (if (extends-p '|COMMON-LISP::IF| ext)
                                 (walk a rl rs st ss ctx acc)
                               (record a rl rs st ss ctx acc)))
                        (a2 (subst-term a st))
                        (n (subst-size a ss)))
                   (walk (total-car (total-cdr (total-cdr (cdr x))))
                         (cons a2 rl) (cons n rs) st ss ctx
                         (walk (total-car (total-cdr (cdr x)))
                               (cons (list '|COMMON-LISP::NOT| a2) rl)
                               (cons (total-add 4 n) rs) st ss ctx acc)))
               (if (mbe-p x)
                   (walk (total-car (total-cdr (total-cdr (cdr x)))) rl rs st ss ctx acc)
                 (if (extends-p (car x) ext)
                     (walk-list (cdr x) rl rs st ss ctx
                                (record-call-if x rl rs st ss ctx acc))
                   (record x rl rs st ss ctx acc)))))))
     acc))
 (defun walk-list (xs rl rs st ss ctx acc)
   (declare (xargs :guard (and (true-listp rl)
                               (size-list-p rs)
                               (size-bindings-p ss)
                               (call-context-p ctx)
                               (proof-clauses-p acc))
                   :verify-guards nil
                   :measure (+ 1 (* 2 (acl2-count xs)))))
   (if (consp xs)
       (walk-list (cdr xs) rl rs st ss ctx (walk (car xs) rl rs st ss ctx acc))
     acc))
 (defun record (x rl rs st ss ctx acc)
   (declare (xargs :guard (and (true-listp rl)
                               (size-list-p rs)
                               (size-bindings-p ss)
                               (call-context-p ctx)
                               (proof-clauses-p acc))
                   :verify-guards nil
                   :measure (* 2 (acl2-count x))))
   (if (consp x)
       (if (equal (car x) '|COMMON-LISP::QUOTE|)
           acc
         (if (consp (car x))
             (let ((formals (total-car (cdr (car x)))))
               (record (total-car (total-cdr (cdr (car x)))) rl rs
                       (pair-up formals (subst-terms (cdr x) st))
                       (pair-up formals (subst-sizes (cdr x) ss))
                       ctx
                       (record-list (cdr x) rl rs st ss ctx acc)))
           (if (mbe-p x)
               (record (total-car (total-cdr (total-cdr (cdr x)))) rl rs st ss ctx acc)
             (record-list (cdr x) rl rs st ss ctx
                          (record-call-if x rl rs st ss ctx acc)))))
     acc))
 (defun record-list (xs rl rs st ss ctx acc)
   (declare (xargs :guard (and (true-listp rl)
                               (size-list-p rs)
                               (size-bindings-p ss)
                               (call-context-p ctx)
                               (proof-clauses-p acc))
                   :verify-guards nil
                   :measure (* 2 (acl2-count xs))))
   (if (consp xs)
       (record-list (cdr xs) rl rs st ss ctx (record (car xs) rl rs st ss ctx acc))
     acc)))

; The association list from each function of DEFS to its formals and its
; measure, from MEASURES.
(defun measure-table (defs measures)
  (declare (xargs :guard (and (defs-shape-p defs) (true-listp measures))))
  (if (consp defs)
      (cons (list (car (car defs)) (car (cdr (car defs))) (car measures))
            (measure-table (cdr defs) (cdr measures)))
    nil))

; The clauses ((o-p Mi)), reversed onto ACC.
(defun o-p-clauses (measures acc)
  (declare (xargs :guard (true-listp measures)))
  (if (consp measures)
      (o-p-clauses (cdr measures)
                   (cons (cons (list (list '|ACL2::O-P| (car measures)))
                               (list (+ 4 (size (car measures)))))
                         acc))
    acc))

; The clauses of the calls in each body, reversed onto ACC.
(defun call-clauses (defs measures fns ext acc)
  (declare (xargs :guard (and (defs-shape-p defs)
                              (true-listp measures)
                              (defs-shape-p fns)
                              (proof-clauses-p acc))
                  :verify-guards nil))
  (if (consp defs)
      (call-clauses (cdr defs) (cdr measures) fns ext
                    (walk (car (cdr (cdr (car defs)))) nil nil nil nil
                          (list fns ext (car measures) (size (car measures)))
                          acc))
    acc))

(defun kept-clauses-p (kept)
  (declare (xargs :guard t))
  (if (consp kept)
      (and (consp (car kept))
           (proof-clause-p (cdar kept))
           (kept-clauses-p (cdr kept)))
    (equal kept nil)))

; A clause of KEPT, a list of (SIZE LITS . SIZES), has the size N and the
; literals LITS.
(defun kept-p (n lits kept)
  (declare (xargs :guard (kept-clauses-p kept)
                  :verify-guards nil))
  (if (consp kept)
      (if (and (equal n (car (car kept))) (equal lits (car (cdr (car kept)))))
          t
        (kept-p n lits (cdr kept)))
    nil))

; The clauses CANDS without those that repeat an earlier one, reversed
; onto KEPT, or :OVER if their sizes sum to more than the budget.  Only a
; clause whose size is that of a clause kept can repeat it.
(defun keep-clauses (cands kept total)
  (declare (xargs :guard (and (proof-clauses-p cands)
                              (kept-clauses-p kept)
                              (integerp total))
                  :verify-guards nil))
  (if (consp cands)
      (let* ((c (car cands))
             (n (sum (cdr c))))
        (if (kept-p n (car c) kept)
            (keep-clauses (cdr cands) kept total)
          (if (< (- *budget* total) n)
              :over
            (keep-clauses (cdr cands) (cons (cons n c) kept) (+ total n)))))
    kept))

(defun kept-lits (kept acc)
  (declare (xargs :guard (kept-clauses-p kept)
                  :verify-guards nil))
  (if (consp kept)
      (kept-lits (cdr kept) (cons (car (cdr (car kept))) acc))
    acc))

; The obligations of termination of DEFS under the measures MEASURES and
; the ruler-extenders EXT, as a list of clauses, or :OVER.
(defun termination-obligations (defs measures ext)
  (declare (xargs :guard (and (defs-shape-p defs) (true-listp measures))
                  :verify-guards nil))
  (let* ((fns (measure-table defs measures))
         (cands (rev (call-clauses defs measures fns ext
                                   (o-p-clauses measures nil))))
         (kept (keep-clauses cands nil 0)))
    (if (equal kept :over) :over (kept-lits kept nil))))

; The measures of a measure entry: one term for each definition, whose
; variables are among its formals, and which calls only functions in use.
(defun measures-p (measures defs w)
  (declare (xargs :guard (and (defs-shape-p defs)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (consp defs)
      (and (consp measures)
           (term-p (car measures) (car (cdr (car defs))) nil w)
           (measures-p (cdr measures) (cdr defs) w))
    (equal measures nil)))

; The witnesses of a witness entry: for each function (F . N), a function
; in use with N arguments.
(defun witnesses-p (gs fns w)
  (declare (xargs :guard (and (guard-function-arities-p fns)
                              (guard-world-p w))
                  :verify-guards nil))
  (if (consp fns)
      (and (consp gs)
           (symbolp (car gs))
           (equal (entry-arity (name-entry (car gs) w)) (cdr (car fns)))
           (witnesses-p (cdr gs) (cdr fns) w))
    (equal gs nil)))

(defun witness-obligations (terms ren)
  (declare (xargs :guard t
                  :verify-guards nil))
  (if (consp terms)
      (cons (list (rename-calls (car terms) ren))
            (witness-obligations (cdr terms) ren))
    nil))
