; induct.lisp: induction by a function's recursion (structured/SPEC.md,
; sections 9 and 11.4). The scheme of a call (F . ACTUALS) comes from F's
; definition: the IF tests that rule its recursive calls, and for each
; call the substitution of the induction variables by the call's
; arguments. Each case's induction hypotheses are made from the
; measure's decrease, the cases are merged on their tests, and rule 8
; concludes the formula.

(in-package "BOYMOO-STRUCTURED")

(program)

; == The scheme ==
;
; The scheme follows the checker's termination walk (spec/logic.md,
; section 6), which records each recursive call with the tests that
; rule it. A tree is (:IF TEST TRUE FALSE) or (:LEAF CALLS); each leaf
; holds the calls that its path rules, each call once, in the order of
; the walk. The walk goes through a term under a substitution ENV of
; the formals of the lambdas it has entered, which it applies to the
; tests and calls it records; a variable records nothing, so that a call
; in a lambda's actual is recorded once, from the actual.

; Whether the function F, or KEYWORD::LAMBDAS for a lambda, extends the
; rulers under the ruler-extenders EXTENDERS.
(defun induct-extends-p (f extenders)
  (if (equal extenders :all)
      t
    (if (member-equal f extenders) t nil)))

; Whether TERM is (RETURN-LAST 'MBE1-RAW EXEC LOGIC), whose recursion is
; that of LOGIC alone.
(defun induct-mbe-p (term)
  (and (k-call-p term 'acl2::return-last 3)
       (equal (cadr term) ''acl2::mbe1-raw)))

; TERMS under the substitution ENV.
(defun induct-subst-list (terms env)
  (if (consp terms)
      (cons (k-subst (car terms) env) (induct-subst-list (cdr terms) env))
    nil))

; The substitution under which the walk enters the body of the lambda
; application whose function is FN and whose actuals are ACTUALS.
(defun induct-lambda-env (fn actuals env)
  (pairlis$ (cadr fn) (induct-subst-list actuals env)))

; CALLS without repetitions, each at its first place.
(defun induct-unique (calls seen)
  (cond ((atom calls) (reverse seen))
        ((member-equal (car calls) seen) (induct-unique (cdr calls) seen))
        (t (induct-unique (cdr calls) (cons (car calls) seen)))))

(defun induct-leaf (calls)
  (list :leaf (induct-unique calls nil)))

; TREE with CALLS added before the calls of each of its leaves.
(defun induct-add-calls (calls tree)
  (if (equal (car tree) :leaf)
      (induct-leaf (append calls (cadr tree)))
    (list :if (cadr tree)
          (induct-add-calls calls (caddr tree))
          (induct-add-calls calls (cadddr tree)))))

(defun induct-empty-leaf-p (tree)
  (and (equal (car tree) :leaf) (atom (cadr tree))))

; TREE with each IF whose test PATH decides replaced by the branch the
; test takes there. PATH lists (TEST . T) for a test taken true and
; (TEST . NIL) for one taken false on the way to TREE, so that no case
; repeats a test or holds a test and its negation.
(defun induct-prune (tree path)
  (if (equal (car tree) :leaf)
      tree
    (let ((test (cadr tree)))
      (cond ((member-equal (cons test t) path) (induct-prune (caddr tree) path))
            ((member-equal (cons test nil) path) (induct-prune (cadddr tree) path))
            (t (let ((true (induct-prune (caddr tree) (cons (cons test t) path)))
                     (false (induct-prune (cadddr tree) (cons (cons test nil) path))))
                 (if (and (induct-empty-leaf-p true) (induct-empty-leaf-p false))
                     (induct-leaf nil)
                   (list :if test true false))))))))

; The tree of FIRST followed by SECOND, under PATH: SECOND, with the calls
; of each leaf of FIRST added to it, and pruned by the tests on the way
; to that leaf, in place of the leaf.
(defun induct-then-under (first second path)
  (if (equal (car first) :leaf)
      (induct-add-calls (cadr first) (induct-prune second path))
    (let ((test (cadr first)))
      (list :if test
            (induct-then-under (caddr first) second (cons (cons test t) path))
            (induct-then-under (cadddr first) second (cons (cons test nil) path))))))

(defun induct-then (first second)
  (induct-then-under first second nil))

; The tree of an IF whose test, under the substitution, is TEST and
; whose branches have the trees TRUE and FALSE, each pruned by the test.
(defun induct-branch (test true false)
  (induct-prune (list :if test true false) nil))

; The calls of F that the walk records in TERM with no test added (to
; record the calls, spec/logic.md, section 6): a call before the calls
; in its arguments, the arguments in order; for a lambda application,
; the calls in its actuals and then those in its body; for an MBE, those
; of its logical half.
(mutual-recursion
 (defun induct-record (term f env)
   (cond ((or (atom term) (k-quoted-p term)) nil)
         ((consp (car term))
          (append (induct-record-list (cdr term) f env)
                  (induct-record (caddr (car term)) f
                                 (induct-lambda-env (car term) (cdr term) env))))
         ((induct-mbe-p term) (induct-record (cadddr term) f env))
         (t (append (if (equal (car term) f) (list (k-subst term env)) nil)
                    (induct-record-list (cdr term) f env)))))
 (defun induct-record-list (terms f env)
   (if (consp terms)
       (append (induct-record (car terms) f env) (induct-record-list (cdr terms) f env))
     nil)))

; The tree of TERM, a body in F's formals, by the walk with the
; ruler-extenders EXTENDERS: an IF's test is walked, when IF extends the
; rulers, or its calls are recorded, and its branches are walked under
; the test and its negation; a lambda's actuals are walked, when lambdas
; extend the rulers, or their calls recorded, and then its body; another
; call is recorded, when it calls F, and its arguments are walked, when
; its function extends the rulers, or their calls recorded.
(mutual-recursion
 (defun induct-walk (term f env extenders)
   (cond ((or (atom term) (k-quoted-p term)) (induct-leaf nil))
         ((consp (car term))
          (induct-then (if (induct-extends-p :lambdas extenders)
                           (induct-walk-list (cdr term) f env extenders)
                         (induct-leaf (induct-record-list (cdr term) f env)))
                       (induct-walk (caddr (car term)) f
                                    (induct-lambda-env (car term) (cdr term) env)
                                    extenders)))
         ((induct-mbe-p term) (induct-walk (cadddr term) f env extenders))
         ((k-call-p term 'if 3)
          (induct-then (if (induct-extends-p 'if extenders)
                           (induct-walk (cadr term) f env extenders)
                         (induct-leaf (induct-record (cadr term) f env)))
                       (induct-branch (k-subst (cadr term) env)
                                      (induct-walk (caddr term) f env extenders)
                                      (induct-walk (cadddr term) f env extenders))))
         (t (induct-then (induct-leaf (if (equal (car term) f) (list (k-subst term env)) nil))
                         (if (induct-extends-p (car term) extenders)
                             (induct-walk-list (cdr term) f env extenders)
                           (induct-leaf (induct-record-list (cdr term) f env)))))))
 (defun induct-walk-list (terms f env extenders)
   (if (consp terms)
       (induct-then (induct-walk (car terms) f env extenders)
                    (induct-walk-list (cdr terms) f env extenders))
     (induct-leaf nil))))

; The substitution of the induction variables for the call's ARGUMENTS:
; for each formal that the call changes, its actual, which must be a
; variable, bound to the argument with the formals replaced by the
; actuals. :BAD when an actual that changes is not a variable.
; SIGMA is the whole substitution of the actuals for the formals, which
; the arguments are put under.
(defun induct-substitution (formals actuals arguments sigma bindings world)
  (cond ((atom formals) (reverse bindings))
        ((equal (car arguments) (car formals))
         (induct-substitution (cdr formals) (cdr actuals) (cdr arguments) sigma bindings
                              world))
        ((and (k-variable-p (car actuals) world)
              (not (assoc-equal (car actuals) bindings)))
         (induct-substitution (cdr formals) (cdr actuals) (cdr arguments) sigma
                              (cons (cons (car actuals) (k-subst (car arguments) sigma))
                                    bindings)
                              world))
        (t :bad)))

(defun induct-substitutions (calls formals actuals world)
  (if (consp calls)
      (let ((first (induct-substitution formals actuals (cdr (car calls))
                                        (pairlis$ formals actuals) nil world))
            (rest (induct-substitutions (cdr calls) formals actuals world)))
        (if (or (equal first :bad) (equal rest :bad))
            :bad
          (cons first rest)))
    nil))

; TREE in the induction's variables: tests with the formals replaced by
; the actuals, and calls replaced by their substitutions; :BAD when a
; substitution cannot be formed.
(defun induct-instantiate-tree (tree formals actuals world)
  (if (equal (car tree) :leaf)
      (let ((substitutions (induct-substitutions (cadr tree) formals actuals world)))
        (if (equal substitutions :bad)
            :bad
          (list :leaf substitutions)))
    (let ((true (induct-instantiate-tree (caddr tree) formals actuals world))
          (false (induct-instantiate-tree (cadddr tree) formals actuals world)))
      (if (or (equal true :bad) (equal false :bad))
          :bad
        (list :if (k-subst (cadr tree) (pairlis$ formals actuals)) true false)))))

; The substitutions of TREE's leaves, in order.
(defun induct-all-substitutions (tree)
  (if (equal (car tree) :leaf)
      (cadr tree)
    (append (induct-all-substitutions (caddr tree))
            (induct-all-substitutions (cadddr tree)))))

; The first variable that a substitution of SUBSTITUTIONS changes.
(defun induct-first-changed (substitutions)
  (cond ((atom substitutions) nil)
        ((consp (car substitutions)) (car (car (car substitutions))))
        (t (induct-first-changed (cdr substitutions)))))

; The value of the keyword KEY in the XARGS of the definition of F, as
; the checker reads a definition (NATIVE-XARGS, checker/src/admission.core):
; the DEFUN of F, alone or in a MUTUAL-RECURSION, and its DECLARE forms
; before the body. FOUND is NIL when no XARGS gives KEY: (MV FOUND VALUE).
(defun induct-plist-value (args key)
  (cond ((or (atom args) (atom (cdr args))) (mv nil nil))
        ((equal (car args) key) (mv t (cadr args)))
        (t (induct-plist-value (cddr args) key))))

(defun induct-xargs-value (clauses key)
  (cond ((atom clauses) (mv nil nil))
        ((and (consp (car clauses))
              (symbolp (car (car clauses)))
              (equal (k-symbol-name (car (car clauses))) "XARGS"))
         (mv-let (found value) (induct-plist-value (cdr (car clauses)) key)
           (if found (mv found value) (induct-xargs-value (cdr clauses) key))))
        (t (induct-xargs-value (cdr clauses) key))))

(defun induct-declare-value (forms key)
  (cond ((atom forms) (mv nil nil))
        ((and (consp (car forms))
              (symbolp (car (car forms)))
              (equal (k-symbol-name (car (car forms))) "DECLARE"))
         (mv-let (found value) (induct-xargs-value (cdr (car forms)) key)
           (if found (mv found value) (induct-declare-value (cdr forms) key))))
        ((stringp (car forms)) (induct-declare-value (cdr forms) key))
        (t (mv nil nil))))

; The DEFUN of F in the origin form FORM, or NIL.
(mutual-recursion
 (defun induct-defun-of (f form)
   (cond ((atom form) nil)
         ((and (symbolp (car form)) (equal (k-symbol-name (car form)) "DEFUN")
               (consp (cdr form)) (equal (cadr form) f))
          form)
         ((and (symbolp (car form)) (equal (k-symbol-name (car form)) "MUTUAL-RECURSION"))
          (induct-defun-in f (cdr form)))
         (t nil)))
 (defun induct-defun-in (f forms)
   (if (consp forms)
       (or (induct-defun-of f (car forms)) (induct-defun-in f (cdr forms)))
     nil)))

; The value after the keyword KEY anywhere in X: for an origin form that
; is not a DEFUN, such as a record of the ground theory.
(defun induct-find-key (x key)
  (cond ((atom x) (mv nil nil))
        ((and (equal (car x) key) (consp (cdr x))) (mv t (cadr x)))
        (t (mv-let (found value) (induct-find-key (car x) key)
             (if found (mv found value) (induct-find-key (cdr x) key))))))

(defun induct-declared (f key world)
  (let* ((form (boymoo-checker::name-origin-form f world))
         (d (induct-defun-of f form)))
    (cond ((and (consp d) (consp (cddr d))) (induct-declare-value (cdddr d) key))
          (d (mv nil nil))
          (t (induct-find-key form key)))))

; The measure declared for F, in F's formals, or NIL.
(defun induct-declared-measure (f world)
  (mv-let (found value) (induct-declared f :measure world)
    (if found value nil)))

; The ruler-extenders declared for F, or NIL, as the checker reads them
; when none is declared.
(defun induct-declared-extenders (f world)
  (mv-let (found value) (induct-declared f :ruler-extenders world)
    (if found value nil)))

; The scheme of the call (F . ACTUALS): (MEASURE2 TREE), or a failure.
; MEASURE, in the call's variables, is the author's; when it is NIL the
; measure is F's declared one with the formals replaced by the actuals,
; or else (ACL2-COUNT V) for the first variable that a call changes.
(defun induct-scheme (f actuals measure world)
  (let ((definition (k-definition f world)))
    (if (not definition)
        (b-fail "no definition for an induction scheme" (list f))
      (let ((formals (car definition)))
        (if (not (equal (len formals) (len actuals)))
            (b-fail "the induction call has the wrong number of arguments"
                    (list (cons f actuals)))
          (let ((tree (induct-instantiate-tree (induct-walk (cadr definition) f nil
                                                            (induct-declared-extenders f world))
                                               formals actuals world)))
            (cond ((equal tree :bad)
                   (b-fail "an argument that the recursion changes is not a distinct variable"
                           (list (cons f actuals))))
                  ((atom (induct-all-substitutions tree))
                   (b-fail "the function does not call itself" (list f)))
                  (t
                   (let* ((declared (induct-declared-measure f world))
                          (measure
                           (cond (measure measure)
                                 (declared (k-subst declared (pairlis$ formals actuals)))
                                 (t (list 'acl2::acl2-count
                                          (induct-first-changed
                                           (induct-all-substitutions tree)))))))
                     (list measure tree))))))))))

; The cases of TREE in order, each (RULERS . SUBSTITUTIONS); RULERS are
; the literals that hold in the case, the tests and the negations of the
; tests on its path, outermost first.
(defun induct-cases-under (tree rulers)
  (if (equal (car tree) :leaf)
      (list (cons (reverse rulers) (cadr tree)))
    (append (induct-cases-under (caddr tree) (cons (cadr tree) rulers))
            (induct-cases-under (cadddr tree) (cons (k-negate (cadr tree)) rulers)))))

(defun induct-cases (tree)
  (induct-cases-under tree nil))

; == Facts by instance ==

; BINDINGS extended so that each literal of PATTERNS matches some literal
; of TARGET, the first that matches under the bindings so far, or
; :NO-MATCH.
(defun induct-match-literal (pattern targets bindings)
  (if (consp targets)
      (let ((extended (k-match pattern (car targets) bindings)))
        (if (equal extended :no-match)
            (induct-match-literal pattern (cdr targets) bindings)
          extended))
    :no-match))

(defun induct-match-clause (patterns target bindings)
  (cond ((equal bindings :no-match) :no-match)
        ((atom patterns) bindings)
        ((equal (car patterns) ''nil) (induct-match-clause (cdr patterns) target bindings))
        (t (induct-match-clause (cdr patterns) target
                                (induct-match-literal (car patterns) target bindings)))))

; The first of the proofs CANDIDATES whose instance, by matching its
; literals in order, is included in TARGET, so instantiated; or NIL.
(defun induct-instance-of (candidates target world)
  (if (consp candidates)
      (let* ((candidate (car candidates))
             (bindings (if (pf-p candidate)
                           (induct-match-clause (pf-clause candidate) target nil)
                         :no-match)))
        (if (equal bindings :no-match)
            (induct-instance-of (cdr candidates) target world)
          (let ((instance (b-instance candidate bindings world)))
            (if (and (pf-p instance) (k-included-p (pf-clause instance) target))
                instance
              (induct-instance-of (cdr candidates) target world)))))
    nil))

; The proofs of the facts named REFS, or, when REFS is NIL, of every
; ground clause.
(defun induct-ground-candidates (k count world)
  (if (< count k)
      nil
    (cons (b-ground k world) (induct-ground-candidates (+ k 1) count world))))

(defun induct-candidates (refs world)
  (if (consp refs)
      (cons (b-cite (car refs) world)
            (induct-candidates (cdr refs) world))
    (if refs
        nil
      (induct-ground-candidates 1 (len (k-ground-facts world)) world))))

; == Induction hypotheses ==

; The decrease (O< m/s m) of MEASURE under the substitution SUBSTITUTION.
(defun induct-decrease-term (measure substitution)
  (list 'acl2::o< (k-subst measure substitution) measure))

; A proof of the clause TARGET, an instance of one of the facts named
; REFS, or of a ground clause; or NIL.
; PF, the proof of a theorem (IMPLIES A C) as cited, in its clause form,
; by the elimination bridge, as every reference is (SPEC.md, section 7.1).
(defun induct-clause-form (pf world)
  (if (and (pf-p pf)
           (consp (pf-clause pf))
           (null (cdr (pf-clause pf)))
           (k-call-p (car (pf-clause pf)) 'acl2::implies 2))
      (bridge-out pf world)
    pf))

; The proofs of the facts named REFS in clause form.
(defun induct-clause-candidates (refs world)
  (if (consp refs)
      (cons (induct-clause-form (b-cite (car refs) world) world)
            (induct-clause-candidates (cdr refs) world))
    nil))

; The facts are tried as cited, then the ground clauses, then the facts
; in clause form.
(defun induct-decrease-instance (target refs world)
  (or (induct-instance-of (induct-candidates refs world) target world)
      (and refs
           (induct-instance-of (induct-candidates nil world) target world))
      (and refs
           (induct-instance-of (induct-clause-candidates refs world) target world))))

; The conjuncts of the rulers RULERS, each conjunction (IF A B 'NIL)
; split into its conjuncts.
(defun induct-ruler-conjuncts (rulers)
  (if (consp rulers)
      (append (k-conjuncts (car rulers)) (induct-ruler-conjuncts (cdr rulers)))
    nil))

; PF, whose clause holds the negations of the conjuncts of RULERS, with
; the negation of each ruler that is a conjunction made from them by the
; introduction bridge's cuts (BRIDGE-HYPOTHESIS).
(defun induct-join-rulers (pf rulers world)
  (if (and (consp rulers) (pf-p pf))
      (induct-join-rulers (if (k-and-p (car rulers))
                              (bridge-hypothesis pf (car rulers) world)
                            pf)
                          (cdr rulers) world)
    pf))

; A proof of ((O< m/s m) ¬RULERS...), an instance of one of the facts
; named REFS or, when REFS is NIL, of a ground clause; or a failure. A
; ruler that is a conjunction may be given by its conjuncts: the fact's
; clause may then hold the negations of some of them in its place, each
; ruler whole or by its conjuncts (SPEC.md, section 9.2).
(defun induct-decrease (measure substitution rulers refs world)
  (let* ((d (induct-decrease-term measure substitution))
         (target (cons d (k-negate-all rulers)))
         (found (induct-decrease-instance target refs world)))
    (or found
        (let* ((split (cons d (append (k-negate-all rulers)
                                      (k-negate-all (induct-ruler-conjuncts rulers)))))
               (found (and (not (equal split target))
                           (induct-decrease-instance split refs world)))
               (joined (and found (induct-join-rulers found rulers world))))
          (and (pf-p joined)
               (k-included-p (pf-clause joined) target)
               joined))
        (b-fail "no fact proves the measure's decrease" target))))

; From DECREASE, a proof of ((O< m/s m) ¬RULERS...), a proof of
; ((NOT IC) IH ¬RULERS...), with IH the formula PHI under the
; substitution and IC = (IF (O< m/s m) IH 'T): the cut of DECREASE
; against ((EQUAL IC IH) (NOT (O< m/s m))), an instance of SP-IFT, gives
; the equation (EQUAL IC IH), which rewrites IC in ((NOT IC) IC) to IH.
(defun induct-hypothesis (phi measure substitution decrease world)
  (let* ((d (induct-decrease-term measure substitution))
         (ih (k-subst phi substitution))
         (ic (k-if d ih ''t))
         (ift (b-instance (b-prelude 'acl2::sp-ift world)
                          (list (cons 'acl2::x d) (cons 'acl2::y ih) (cons 'acl2::z ''t))
                          world))
         (equation (b-resolve decrease d ift (k-not d) world)))
    (b-rewrite-to equation (b-hyp-equation ic world) '(2) ih world)))

; The proof that the label of an induction hypothesis stands for
; (structured/SPEC.md, sections 7.1 and 9.2): when PHI is an implication
; (IMPLIES A C), the clause form of IH = PHI/s with (NOT IC) in place of
; the hypothesis's negation, in this order: C/s, (NOT IC), the ruler
; literals, then the negated conjuncts of A/s; its use by modus ponens
; cuts the last away. Otherwise the equation form of induct-hypothesis,
; ((NOT IC) IH ¬RULERS...).
(defun induct-hypothesis-form (phi measure substitution decrease world)
  (let ((pf (induct-hypothesis phi measure substitution decrease world)))
    (if (k-call-p phi 'acl2::implies 2)
        (bridge-unfold pf (k-subst phi substitution) world)
      pf)))

; == Finishing ==

; (PROOF . REST): the proof of TREE from the leaf proofs PFS, merged on
; the tests of TREE, and the proofs left over.
(defun induct-merge (tree pfs world)
  (if (equal (car tree) :leaf)
      (cons (car pfs) (cdr pfs))
    (let* ((true (induct-merge (caddr tree) pfs world))
           (false (induct-merge (cadddr tree) (cdr true) world)))
      (cons (b-case-merge (car true) (car false) (cadr tree) world)
            (cdr false)))))

; A proof of ((O-P MEASURE)), an instance of a fact named REFS or of a
; ground clause.
(defun induct-ordinal (measure refs world)
  (let* ((target (list (list 'acl2::o-p measure)))
         (found (or (induct-instance-of (induct-candidates refs world) target world)
                    (induct-instance-of (induct-candidates nil world) target world))))
    (or found
        (b-fail "no fact proves that the measure is an ordinal" target))))

; PF, a case's proof whose clause holds literals of the clause form of
; PHI, (NOT IC) literals and ruler literals, with the literal PHI made
; from those of its clause form by the introduction bridge, the other
; literals kept (structured/SPEC.md, sections 9.1 and 11.4). A proof
; that already holds PHI is returned as it is.
(defun induct-case-bridge (pf phi world)
  (bridge-literal pf phi world))

(defun induct-case-bridges (pfs phi world)
  (if (consp pfs)
      (cons (induct-case-bridge (car pfs) phi world)
            (induct-case-bridges (cdr pfs) phi world))
    nil))

; From one proof per case of TREE, in the order of induct-cases, each
; included in (PHI ¬IC... ¬RULERS...) or, before its bridge, in the
; clause form of PHI with those literals, a proof of ((PHI)) by rule 8:
; each case is bridged to PHI, the cases are merged on their rulers,
; and rule 8 concludes.
(defun induct-finish (phi measure tree case-pfs refs world)
  (let ((failure (b-first-failure case-pfs)))
    (cond (failure failure)
          ((not (equal (len case-pfs) (len (induct-cases tree))))
           (b-fail "the number of case proofs is not the number of cases"
                   (list (len case-pfs) (len (induct-cases tree)))))
          (t
           (b-induct (induct-ordinal measure refs world)
                     (car (induct-merge tree (induct-case-bridges case-pfs phi world)
                                        world))
                     phi measure (induct-all-substitutions tree) world)))))

; For a draft whose case proofs CASE-PFS hold holes (structured/SPEC.md,
; section 12.3): the cases bridged to PHI and merged on their rulers,
; every case kept, without rule 8, whose step premise cannot
; carry the holes' literals. The statement is skipped; the merged proof
; carries the cases' finished steps, which are written as lemmas and
; checked. When the merge fails, the hole ((NOT PHI) PHI) stands for the
; whole induction.
; PF with the literal L added to its clause, by weakening, when it does
; not hold it.
(defun induct-with-literal (pf l world)
  (if (or (not (pf-p pf)) (k-position l (pf-clause pf)))
      pf
    (b-weaken pf (append (pf-clause pf) (list l)) world)))

; INDUCT-MERGE for a draft: each proof is first weakened to hold its
; ruler literal, so that the merge keeps every case and the steps of
; each are written.
(defun induct-merge-all (tree pfs world)
  (if (equal (car tree) :leaf)
      (cons (car pfs) (cdr pfs))
    (let* ((true (induct-merge-all (caddr tree) pfs world))
           (false (induct-merge-all (cadddr tree) (cdr true) world))
           (test (cadr tree)))
      (cons (b-case-merge (induct-with-literal (car true) (k-negate test) world)
                          (induct-with-literal (car false) test world)
                          test world)
            (cdr false)))))

(defun induct-finish-with-holes (phi tree case-pfs world)
  (let ((merged (if (and (not (b-first-failure case-pfs))
                         (equal (len case-pfs) (len (induct-cases tree))))
                    (car (induct-merge-all tree (induct-case-bridges case-pfs phi world)
                                           world))
                  nil)))
    (if (pf-p merged)
        merged
      (b-hyp-equation phi world))))

; == Termination by count certificates ==

; The one-based position of the formal V in FORMALS when MEASURE is
; (ACL2-COUNT V), otherwise NIL.
(defun induct-measure-index (measure formals)
  (if (and (k-call-p measure 'acl2::acl2-count 1)
           (member-equal (cadr measure) formals))
      (k-position (cadr measure) formals)
    nil))

; The indices K of REFS, the names of ground facts, or of every ground
; clause when REFS is NIL; NIL for a name that is not a ground fact.
(defun induct-ground-indices (refs world)
  (if (consp refs)
      (cons (k-ground-index (car refs) world)
            (induct-ground-indices (cdr refs) world))
    nil))

(defun induct-numbers (k count)
  (if (< count k) nil (cons k (induct-numbers (+ k 1) count))))

; The first index of INDICES whose ground clause, with ACL2::X replaced
; by FORMAL, is included in GOAL; or NIL.
(defun induct-certificate (indices formal goal world)
  (cond ((atom indices) nil)
        ((and (car indices)
              (k-included-p (k-subst-clause (car (k-ground-clause (car indices) world))
                                            (list (cons 'acl2::x formal)))
                            goal))
         (car indices))
        (t (induct-certificate (cdr indices) formal goal world))))

(defun induct-certificates (indices formal goals world)
  (if (consp goals)
      (let ((k (induct-certificate indices formal (car goals) world)))
        (if k
            (let ((rest (induct-certificates indices formal (cdr goals) world)))
              (if (pf-fail-p rest) rest (cons k rest)))
          (b-fail "no ground clause proves this termination obligation" (car goals))))
    nil))

; KS without the repetitions of its last element at its end, which a
; count certificate reuses.
(defun induct-trim-last (ks)
  (let ((reversed (reverse ks)))
    (if (and (consp reversed) (consp (cdr reversed)) (equal (car reversed) (cadr reversed)))
        (induct-trim-last (reverse (cdr reversed)))
      ks)))

(defun induct-negate-all (ks)
  (if (consp ks) (cons (- 0 (car ks)) (induct-negate-all (cdr ks))) nil))

; The text of the count certificate (c G... INDEX) for PENDING, a
; recursive definition of one function whose measure is the ACL2-COUNT of
; its formal at position INDEX: for each termination obligation in
; order, the first fact of REFS (ground facts; every ground clause when
; REFS is NIL) whose clause, with ACL2::X replaced by the formal, is
; included in it. A failure names the first obligation that no fact
; proves.
(defun induct-count-certificate (pending index refs world)
  (let* ((definitions (k-pending-definitions pending))
         (formal (nth (- index 1) (cadr (car definitions))))
         (prepared (if (and formal (atom (cdr definitions)))
                       (k-obligations pending (list index) world)
                     nil)))
    (if (not prepared)
        (b-fail "a count certificate needs one function and the ACL2-COUNT of a formal"
                (list (k-pending-name pending) index))
      (let ((ks (induct-certificates
                 (if refs
                     (induct-ground-indices refs world)
                   (induct-numbers 1 (len (k-ground-facts world))))
                 formal (cdr prepared) world)))
        (if (pf-fail-p ks)
            ks
          (emit-count-entry (induct-negate-all (induct-trim-last ks)) (list index)))))))
