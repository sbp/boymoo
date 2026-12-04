; This script writes build/ground.txt, the ground theory of spec/logic.md,
; from what ACL2 itself holds, so that it can be compared with
; spec/ground.txt: checks/run.sh, which runs it from the root of the
; repository, compares the canonical texts of the two.
;
; What it takes from ACL2's world:
;   - the declared packages and the names that ACL2 already holds;
;   - the primitive functions and their arities;
;   - the symbols of the package COMMON-LISP that ACL2 refuses as
;     variables, its constant *COMMON-LISP-SPECIALS-AND-CONSTANTS*;
;   - every axiom ACL2 has (each defaxiom event of its world);
;   - ACL2's built-in clauses, the value of its constant
;     *INITIAL-BUILT-IN-CLAUSES*: the clauses about ACL2-COUNT that its
;     prover holds as true with no proof;
;   - ACL2's definition of every function that an axiom, a built-in
;     clause, or a fact below, mentions, of O-P, O< and NOT, of
;     TRUE-LISTP and MV-NTH,
;     which the axiom of a function introduced by choice may mention,
;     of ACL2-COUNT, the measure of the size of an object, and of every
;     function those definitions call.  Each definition is written with
;     the ruler-extenders ACL2 stores for it, or NIL if it stores none
;     because the function does not call itself.
;
; What it asks ACL2 to prove: each fact stated below with BM-CLAUSE, and
; each built-in clause.  These are the facts that ACL2 has no axiom for,
; because they are part of its prover.  A fact reaches the output only
; if ACL2 proves it.  That ACL2 proves a built-in clause here shows only
; that ACL2 holds the clause as true: its prover has these clauses built
; in, with no proof, and what else it knows of ACL2-COUNT rests on a
; definition that it admitted with the proof of termination skipped.

(in-package "ACL2")

(ld "checks/version.lsp")
(assign bm-initial-world (w state))
(ld "checks/canon.lsp")

; (bm-clause "name" lit ...) asks ACL2 to prove (or lit ...), and then
; records the clause.  Each literal is written as a translated term.

(defmacro bm-clause (name &rest lits)
  (let ((thm (intern (string-append "BM-CLAUSE-" (string-upcase name))
                     "ACL2")))
    `(progn (defthm ,thm (or ,@lits) :rule-classes nil)
            (table bm-clauses ,name '(,thm ,@lits)))))

; The meaning of IF and EQUAL, and of a term used as a formula.

(bm-clause "if-nil" (equal (if 'nil y z) z))
(bm-clause "if-non-nil" (equal x 'nil) (equal (if x y z) y))
(bm-clause "equal-same" (equal (equal x x) 't))
(bm-clause "equal-different" (equal x y) (equal (equal x y) 'nil))
(bm-clause "non-nil-true" (equal x 'nil) x)

; Each recognizer gives T or NIL, and so does <.

(bm-clause "booleanp-consp" (booleanp (consp x)))
(bm-clause "booleanp-integerp" (booleanp (integerp x)))
(bm-clause "booleanp-rationalp" (booleanp (rationalp x)))
(bm-clause "booleanp-complex-rationalp" (booleanp (complex-rationalp x)))
(bm-clause "booleanp-acl2-numberp" (booleanp (acl2-numberp x)))
(bm-clause "booleanp-stringp" (booleanp (stringp x)))
(bm-clause "booleanp-symbolp" (booleanp (symbolp x)))
(bm-clause "booleanp-<" (booleanp (< x y)))

; The kinds of object are disjoint.

(bm-clause "consp-not-acl2-numberp" (implies (consp x) (not (acl2-numberp x))))
(bm-clause "consp-not-characterp" (implies (consp x) (not (characterp x))))
(bm-clause "consp-not-stringp" (implies (consp x) (not (stringp x))))
(bm-clause "consp-not-symbolp" (implies (consp x) (not (symbolp x))))
(bm-clause "acl2-numberp-not-characterp"
           (implies (acl2-numberp x) (not (characterp x))))
(bm-clause "acl2-numberp-not-stringp"
           (implies (acl2-numberp x) (not (stringp x))))
(bm-clause "acl2-numberp-not-symbolp"
           (implies (acl2-numberp x) (not (symbolp x))))
(bm-clause "characterp-not-stringp" (implies (characterp x) (not (stringp x))))
(bm-clause "characterp-not-symbolp" (implies (characterp x) (not (symbolp x))))
(bm-clause "stringp-not-symbolp" (implies (stringp x) (not (symbolp x))))

; The numbers are the rationals and the complex rationals.

(bm-clause "rationalp-acl2-numberp" (implies (rationalp x) (acl2-numberp x)))
(bm-clause "complex-rationalp-acl2-numberp"
           (implies (complex-rationalp x) (acl2-numberp x)))
(bm-clause "acl2-numberp-cases"
           (implies (acl2-numberp x)
                    (if (rationalp x) 't (complex-rationalp x))))
(bm-clause "complex-rationalp-not-rationalp"
           (implies (complex-rationalp x) (not (rationalp x))))
(bm-clause "imagpart-rationalp" (implies (rationalp x) (equal (imagpart x) '0)))

; What the arithmetic functions give on integers and on rationals.

(bm-clause "integerp-binary-+"
           (implies (if (integerp x) (integerp y) 'nil)
                    (integerp (binary-+ x y))))
(bm-clause "integerp-binary-*"
           (implies (if (integerp x) (integerp y) 'nil)
                    (integerp (binary-* x y))))
(bm-clause "integerp-unary--" (implies (integerp x) (integerp (unary-- x))))
(bm-clause "rationalp-binary-+"
           (implies (if (rationalp x) (rationalp y) 'nil)
                    (rationalp (binary-+ x y))))
(bm-clause "rationalp-binary-*"
           (implies (if (rationalp x) (rationalp y) 'nil)
                    (rationalp (binary-* x y))))
(bm-clause "rationalp-unary--" (implies (rationalp x) (rationalp (unary-- x))))
(bm-clause "rationalp-unary-/" (implies (rationalp x) (rationalp (unary-/ x))))
(bm-clause "integer-discrete"
           (implies (if (integerp x) (< '0 x) 'nil) (not (< x '1))))

; What the other primitives give.

(bm-clause "consp-cons" (consp (cons x y)))
(bm-clause "stringp-symbol-name" (stringp (symbol-name x)))
(bm-clause "integerp-char-code" (integerp (char-code x)))
(bm-clause "char-code-non-negative" (not (< (char-code x) '0)))
(bm-clause "stringp-coerce"
           (implies (not (equal y 'list)) (stringp (coerce x y))))

; ACL2's built-in clauses.  They are taken from ACL2's constant as this
; script runs, in ACL2's order, with the literals of each in ACL2's
; order.  ACL2 gives them no names.  Here the clause at place N of the
; constant, counting from 1, is named "built-in-clause-N".

(defun bm-built-in-events (records n)
  (declare (xargs :mode :program))
  (cond ((endp records) nil)
        (t (cons (list* 'bm-clause
                        (string-append
                         "built-in-clause-"
                         (coerce (explode-nonnegative-integer n 10 nil)
                                 'string))
                        (access built-in-clause (car records) :clause))
                 (bm-built-in-events (cdr records) (+ 1 n))))))

(make-event
 (cons 'progn (bm-built-in-events *initial-built-in-clauses* 1)))

(program)

; The names of ACL2's axioms, oldest first.

(defun bm-axiom-names (wrld acc)
  (cond ((endp wrld) acc)
        ((and (eq (caar wrld) 'event-landmark)
              (eq (cadar wrld) 'global-value)
              (consp (access-event-tuple-form (cddar wrld)))
              (eq (car (access-event-tuple-form (cddar wrld))) 'defaxiom))
         (bm-axiom-names
          (cdr wrld)
          (cons (cadr (access-event-tuple-form (cddar wrld))) acc)))
        (t (bm-axiom-names (cdr wrld) acc))))

(defun bm-formulas (names wrld)
  (cond ((endp names) nil)
        (t (cons (getpropc (car names) 'theorem nil wrld)
                 (bm-formulas (cdr names) wrld)))))

(defun bm-table-lits (alist)
  (cond ((endp alist) nil)
        (t (append (cddr (car alist)) (bm-table-lits (cdr alist))))))

; Every function reached from TODO through ACL2's definitions, the
; primitives left out.

(defun bm-closure (todo seen prims wrld)
  (cond ((endp todo) seen)
        ((or (member-eq (car todo) seen) (member-eq (car todo) prims))
         (bm-closure (cdr todo) seen prims wrld))
        (t (let ((body (getpropc (car todo) 'unnormalized-body nil wrld)))
             (if (null body)
                 (er hard 'bm-closure "~x0 has no definition" (car todo))
               (bm-closure (append (all-fnnames body) (cdr todo))
                           (cons (car todo) seen) prims wrld))))))

(defun bm-insert (fn fns wrld)
  (cond ((endp fns) (list fn))
        ((< (getpropc fn 'absolute-event-number 0 wrld)
            (getpropc (car fns) 'absolute-event-number 0 wrld))
         (cons fn fns))
        (t (cons (car fns) (bm-insert fn (cdr fns) wrld)))))

(defun bm-sort (fns acc wrld)
  (cond ((endp fns) acc)
        (t (bm-sort (cdr fns) (bm-insert (car fns) acc wrld) wrld))))

(defun bm-or (lits)
  (cond ((endp (cdr lits)) (car lits))
        (t (list 'if (car lits) (car lits) (bm-or (cdr lits))))))

(defun bm-ground-package-forms (packages)
  (if (endp packages)
      nil
    (let ((entry (car packages)))
      (cons (bm-form "defpkg"
                     (append (list (package-entry-name entry)
                                   (kwote (package-entry-imports entry)))
                             (and (package-entry-hidden-p entry) (list nil nil t))))
            (bm-ground-package-forms (cdr packages))))))

; NEW-NAMEP governs name admission in ACL2. Every name it refuses has a
; property in the initial world. Visit each such property name once.

(defun bm-initial-names (tail wrld seen occupied)
  (if (endp tail)
      (prog2$ (fast-alist-free seen) (merge-sort-symbol< occupied))
    (let ((name (caar tail)))
      (if (hons-get name seen)
          (bm-initial-names (cdr tail) wrld seen occupied)
        (bm-initial-names (cdr tail) wrld (hons-acons name t seen)
                          (if (new-namep name wrld) occupied (cons name occupied)))))))

(defun bm-primitive-arities (alist)
  (cond ((endp alist) nil)
        (t (cons (list (caar alist) (len (cadar alist)))
                 (bm-primitive-arities (cdr alist))))))

(defun bm-rulers (fn wrld)
  (let ((just (getpropc fn 'justification nil wrld)))
    (and just (access justification just :ruler-extenders))))

(defun bm-define-forms (fns wrld)
  (cond ((endp fns) nil)
        (t (let ((fn (car fns)))
             (cons (bm-form "defun"
                            (list fn (formals fn wrld)
                                  (list 'declare (list 'xargs :ruler-extenders (bm-rulers fn wrld)))
                                  (getpropc fn 'unnormalized-body nil wrld)))
                   (bm-define-forms (cdr fns) wrld))))))

; A clause of the table is written only if ACL2 holds the theorem that
; BM-CLAUSE stated for it and every literal is a term.

(defun bm-clause-forms (alist wrld)
  (cond ((endp alist) nil)
        (t (let ((name (car (car alist)))
                 (thm (cadr (car alist)))
                 (lits (cddr (car alist))))
             (cons (if (and (term-listp lits wrld)
                            (equal (getpropc thm 'theorem nil wrld)
                                   (bm-or lits)))
                       (bm-form "defthm"
                                (list thm (if (endp (cdr lits)) (car lits) (cons 'or lits))
                                      :rule-classes nil))
                     (string-append "NOT PROVED: " name))
                   (bm-clause-forms (cdr alist) wrld))))))

(defun bm-axiom-forms (names wrld)
  (cond ((endp names) nil)
        (t (let ((rest (bm-axiom-forms (cdr names) wrld))
                 (formula (getpropc (car names) 'theorem nil wrld)))
             (case-match formula
               (('equal ('pkg-imports ('quote &)) ('quote &)) rest)
               (& (cons (bm-form "defaxiom" (list (car names) formula :rule-classes nil))
                        rest)))))))

(defun bm-ground-forms (state)
  (declare (xargs :stobjs state))
  (let* ((wrld (w state))
         (initial (@ bm-initial-world))
         (prims (strip-cars *primitive-formals-and-guards*))
         (axioms (bm-axiom-names wrld nil))
         (table (reverse (table-alist 'bm-clauses wrld)))
         (seeds (append '(not o-p o< true-listp mv-nth acl2-count)
                        (all-fnnames-lst (append (bm-table-lits table)
                                                 (bm-formulas axioms wrld)))))
         (fns (bm-sort (bm-closure seeds nil prims wrld) nil wrld)))
    (append (bm-ground-package-forms
             (reverse (getpropc 'known-package-alist 'global-value nil initial)))
            (list (bm-form "defconst" (list '*boymoo-initial-names*
                                           (kwote (bm-initial-names initial initial nil nil))))
                  (bm-form "defconst" (list '*common-lisp-specials-and-constants*
                                           (kwote *common-lisp-specials-and-constants*)))
                  (bm-form "defconst" (list '*boymoo-primitive-arities*
                                           (kwote (bm-primitive-arities *primitive-formals-and-guards*)))))
            (bm-define-forms fns wrld)
            (bm-clause-forms table wrld)
            (bm-axiom-forms axioms wrld))))

(assign bm-ground-output (bm-ground-forms state))

; These books admit selected initial-world functions in logic mode.
; Store their translated definitions and ruler extenders for proof checking
; when a document uses the same native verify-termination form.
(include-book "system/extend-pathname" :dir :system :uncertified-okp nil)
(include-book "system/kestrel" :dir :system :uncertified-okp nil)

(defun bm-upgrade-definitions (names wrld)
  (declare (xargs :mode :program))
  (if (endp names)
      nil
    (let ((name (car names)))
      (cons (list name (formals name wrld)
                  (getpropc name 'unnormalized-body nil wrld))
            (bm-upgrade-definitions (cdr names) wrld)))))

(defun bm-upgrade-records (forms initial wrld)
  (declare (xargs :mode :program))
  (if (endp forms)
      nil
    (let* ((args (car forms))
           (name (car args))
           (clique (or (getpropc name 'recursivep nil wrld) (list name))))
      (if (and (eq (getpropc name 'symbol-class nil initial) :program)
               (not (eq (getpropc name 'symbol-class nil wrld) :program))
               (eq (car clique) name))
          (cons (list* args (bm-rulers name wrld) (bm-upgrade-definitions clique wrld))
                (bm-upgrade-records (cdr forms) initial wrld))
        (er hard 'bm-upgrade-records "The initial-world program function ~x0 was not reclassified." name)))))

(assign bm-upgrades
        (bm-upgrade-records
         '((body) (signature-fns) (access-event-tuple-namex) (compute-stobj-flags)
           (get-brr-local) (ens-maybe-brr)
           (cancel-dot-dots (declare (xargs :verify-guards nil)))
           (our-merge-pathnames) (directory-of-absolute-pathname)
           (expand-tilde-to-user-home-dir) (extend-pathname+) (extend-pathname))
         (@ bm-initial-world) (w state)))

(assign bm-ground-output
        (append (@ bm-ground-output)
                (list (bm-form "defconst" (list '*boymoo-initial-upgrades*
                                                (kwote (@ bm-upgrades)))))))
(bm-write-file (@ bm-ground-output) "build/ground.txt" state)

(cw "ground: ~x0 axioms, ~x1 facts and ~x2 built-in clauses proved, ~x3 forms~%"
    (len (bm-axiom-names (w state) nil))
    (- (len (table-alist 'bm-clauses (w state)))
       (len *initial-built-in-clauses*))
    (len *initial-built-in-clauses*)
    (len (@ bm-ground-output)))

(good-bye)
