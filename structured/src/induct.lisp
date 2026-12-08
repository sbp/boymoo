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

; The calls of F in TERM, outside quotations, left to right, with the
; formals of a lambda's body replaced by its actuals.
(mutual-recursion
 (defun induct-calls (term f)
   (cond ((or (atom term) (k-quoted-p term)) nil)
         ((consp (car term))
          (append (induct-calls-list (cdr term) f)
                  (induct-calls (k-subst (caddr (car term))
                                         (pairlis$ (cadr (car term)) (cdr term)))
                                f)))
         (t (append (induct-calls-list (cdr term) f)
                    (if (equal (car term) f) (list term) nil)))))
 (defun induct-calls-list (terms f)
   (if (consp terms)
       (append (induct-calls (car terms) f) (induct-calls-list (cdr terms) f))
     nil)))

; TREE with CALLS added to each of its leaves.
(defun induct-add-calls (calls tree)
  (if (equal (car tree) :leaf)
      (list :leaf (append calls (cadr tree)))
    (list :if (cadr tree)
          (induct-add-calls calls (caddr tree))
          (induct-add-calls calls (cadddr tree)))))

(defun induct-empty-leaf-p (tree)
  (and (equal (car tree) :leaf) (atom (cadr tree))))

; The tree of TERM, a body in F's formals: (:IF TEST TRUE FALSE) for an
; IF whose branches hold a recursive call, otherwise (:LEAF CALLS). Calls
; in a test belong to both branches; a lambda application is entered
; with its formals replaced.
(defun induct-tree (term f)
  (cond ((k-call-p term 'if 3)
         (let ((tests (induct-calls (cadr term) f))
               (true (induct-tree (caddr term) f))
               (false (induct-tree (cadddr term) f)))
           (if (and (induct-empty-leaf-p true) (induct-empty-leaf-p false))
               (list :leaf tests)
             (list :if (cadr term)
                   (induct-add-calls tests true)
                   (induct-add-calls tests false)))))
        ((and (consp term) (consp (car term)))
         (induct-add-calls (induct-calls-list (cdr term) f)
                           (induct-tree (k-subst (caddr (car term))
                                                 (pairlis$ (cadr (car term)) (cdr term)))
                                        f)))
        (t (list :leaf (induct-calls term f)))))

; The substitution of the induction variables for the call's ARGUMENTS:
; for each formal that the call changes, its actual, which must be a
; variable, bound to the argument with the formals replaced by the
; actuals. :BAD when an actual that changes is not a variable.
(defun induct-substitution (formals actuals arguments bindings world)
  (cond ((atom formals) (reverse bindings))
        ((equal (car arguments) (car formals))
         (induct-substitution (cdr formals) (cdr actuals) (cdr arguments) bindings world))
        ((and (k-variable-p (car actuals) world)
              (not (assoc-equal (car actuals) bindings)))
         (induct-substitution (cdr formals) (cdr actuals) (cdr arguments)
                              (cons (cons (car actuals)
                                          (k-subst (car arguments)
                                                   (pairlis$ formals actuals)))
                                    bindings)
                              world))
        (t :bad)))

(defun induct-substitutions (calls formals actuals world)
  (if (consp calls)
      (let ((first (induct-substitution formals actuals (cdr (car calls)) nil world))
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

; The measure declared for F in its statement's XARGS, in F's formals,
; or NIL. The statement is searched for KEYWORD::MEASURE.
(defun induct-find-measure (x)
  (cond ((atom x) nil)
        ((and (equal (car x) :measure) (consp (cdr x))) (cadr x))
        (t (or (induct-find-measure (car x)) (induct-find-measure (cdr x))))))

(defun induct-declared-measure (f world)
  (induct-find-measure (boymoo-checker::name-origin-form f world)))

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
          (let ((tree (induct-instantiate-tree (induct-tree (cadr definition) f)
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
      (cons (b-cite (car refs) world) (induct-candidates (cdr refs) world))
    (if refs
        nil
      (induct-ground-candidates 1 (len (k-ground-facts world)) world))))

; == Induction hypotheses ==

; The decrease (O< m/s m) of MEASURE under the substitution SUBSTITUTION.
(defun induct-decrease-term (measure substitution)
  (list 'acl2::o< (k-subst measure substitution) measure))

; A proof of ((O< m/s m) ¬RULERS...), an instance of one of the facts
; named REFS or, when REFS is NIL, of a ground clause; or a failure.
(defun induct-decrease (measure substitution rulers refs world)
  (let* ((target (cons (induct-decrease-term measure substitution)
                       (k-negate-all rulers)))
         (found (or (induct-instance-of (induct-candidates refs world) target world)
                    (and refs
                         (induct-instance-of (induct-candidates nil world) target world)))))
    (or found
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
