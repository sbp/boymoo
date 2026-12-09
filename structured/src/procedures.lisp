; procedures.lisp: the named procedures of structured proofs
; (structured/SPEC.md, sections 7.1, 7.2 and 7.5): :rewrite, :rewrite*,
; :open, :eval, :prop and :congruence, with the discharge of conditions
; and the decision of IF tests that they share.
;
; Every deduction is made by a builder of builders.lisp, so every
; conclusion is the one the checker's APPLY-RULE computes. The procedures
; decide what to build: where to rewrite and with what. A procedure
; first finds a rewrite on terms, with K-MATCH and K-SUBST, and builds it
; only when it applies, so no failed attempt reaches the output. Proofs
; are values: an opening that is not kept is dropped by returning the
; proof from before it.
;
; Each procedure counts its attempts to match a pattern against a term,
; and for each rewrite the size of the term it builds, and stops with an
; error of class :BOUND past PROC-BOUND (SPEC.md, section 7.5, "The
; bound"); no timer is used. Functions that
; match take the count and return it as the last of their values. An
; error is a record of errors.lisp with no WHERE; the caller sets it.

(in-package "BOYMOO-STRUCTURED")

(program)

; == The bound and errors ==

; The most match attempts one step may make.
(defun proc-bound ()
  100000)

(defun proc-over-bound-p (count)
  (< (proc-bound) count))

(defun proc-error (class message details)
  (err-make class nil message details))

(defun proc-bound-error ()
  (proc-error :bound
              "the step needs more than 100000 units of work (match attempts and the sizes of the terms it builds); split it or name a procedure"
              nil))

; The error for a builder's failure F where the procedure had computed
; that the rule applies: a fault of the compiler, reported with the
; builder's message and data.
(defun proc-builder-error (f)
  (proc-error :justification
              (concatenate 'string "a kernel rule did not apply as computed: "
                           (cadr f))
              nil))

; RESULT, or its error when it is a builder's failure.
(defun proc-checked (result)
  (if (pf-fail-p result) (proc-builder-error result) result))

; Whether X stops a procedure: an error or a builder's failure.
(defun proc-stop-p (x)
  (if (err-p x) t (pf-fail-p x)))

; The number of conses of X, counted until it passes LIMIT, added to
; ACC.
(defun proc-size (x acc limit)
  (cond ((< limit acc) acc)
        ((atom x) acc)
        (t (proc-size (cdr x) (proc-size (car x) (+ acc 1) limit) limit))))

; COUNT with the size of the term at PATH of PF and the length of PATH
; added: a rewrite counts the term it builds and the path it writes, so
; that rewriting that grows a term at each step, as an equation does
; that contains its own left side, meets the bound long before the terms
; it builds exhaust memory.
(defun proc-charge (pf path count)
  (if (proc-stop-p pf)
      count
    (proc-size (k-at (pf-clause pf) path) (+ count (len path)) (+ (proc-bound) 1))))

; == The context of a step ==
;
; A context is (WORLD HYPS PREV COVERED RIGID EXTENDED). HYPS are the hypotheses
; in scope, as formulas; PREV is the proof of the previous fact or NIL;
; COVERED are the literals that may stay in a step's clause: the
; negation of each hypothesis and of each of its conjuncts (SPEC.md,
; section 2). RIGID are the proofs whose variables are the step's own,
; not variables of a general fact: the previous fact and the proofs of
; labels and hypotheses. A rigid proof matches only as it stands, so
; that a hypothesis (EQUAL A B) rewrites A and not every term. EXTENDED
; is true in the second attempt at a step that failed (SPEC.md, section
; 7.9): its normal forms also rewrite variables and open equality tests.

(defun proc-covered-literals (hyps)
  (if (consp hyps)
      (cons (k-negate (car hyps))
            (append (k-negate-all (k-conjuncts (car hyps)))
                    (proc-covered-literals (cdr hyps))))
    nil))

(defun proc-ctx (world hyps prev rigid extended)
  (list world hyps prev (proc-covered-literals hyps) (cons prev rigid) extended))

(defun proc-ctx-world (ctx) (car ctx))
(defun proc-ctx-hyps (ctx) (cadr ctx))
(defun proc-ctx-prev (ctx) (caddr ctx))
(defun proc-ctx-covered (ctx) (cadddr ctx))
(defun proc-ctx-rigid (ctx) (car (cddddr ctx)))
(defun proc-ctx-extended (ctx) (nth 5 ctx))

(defun proc-identity-bindings (vars)
  (if (consp vars)
      (cons (cons (car vars) (car vars)) (proc-identity-bindings (cdr vars)))
    nil))

; The bindings to start a match of a pattern of the proof REF with: each
; variable bound to itself when REF is rigid, none otherwise.
(defun proc-initial-bindings (ref ctx)
  (if (member-equal ref (proc-ctx-rigid ctx))
      (proc-identity-bindings (k-clause-variables (pf-clause ref)))
    nil))

; Whether the literal L may stay in a step's clause: 'NIL, which the
; inclusion test ignores, or a covered literal.
(defun proc-covered-p (l ctx)
  (if (equal l ''nil)
      t
    (if (member-equal l (proc-ctx-covered ctx)) t nil)))

; == Terms and paths ==

(defun proc-path (path n)
  (append path (list n)))

(defun proc-lambda-application-p (term)
  (if (consp term) (consp (car term)) nil))

; Whether TERM calls the function F, inside lambda bodies too.
(mutual-recursion
 (defun proc-calls-p (f term)
   (cond ((atom term) nil)
         ((k-quoted-p term) nil)
         ((consp (car term))
          (if (proc-calls-p f (caddr (car term)))
              t
            (proc-calls-in-list-p f (cdr term))))
         ((equal (car term) f) t)
         (t (proc-calls-in-list-p f (cdr term)))))
 (defun proc-calls-in-list-p (f terms)
   (if (consp terms)
       (if (proc-calls-p f (car terms))
           t
         (proc-calls-in-list-p f (cdr terms)))
     nil)))

; Whether TERM is a call of IF, NOT or IMPLIES: the connectives that
; propositional closure looks into (SPEC.md, section 7.5).
(defun proc-connective-p (term)
  (if (k-call-p term 'if 3)
      t
    (if (k-call-p term 'not 1)
        t
      (k-call-p term 'acl2::implies 2))))

; Whether every term of TERMS is a quoted constant.
(defun proc-all-quoted-p (terms)
  (if (consp terms)
      (if (k-quoted-p (car terms)) (proc-all-quoted-p (cdr terms)) nil)
    t))

; Whether X and Y are calls of the same function, or applications of the
; same lambda, with as many arguments (SPEC.md, section 7.2, step 3).
(defun proc-same-call-p (x y)
  (if (and (consp x) (consp y)
           (not (k-quoted-p x)) (not (k-quoted-p y))
           (true-listp x) (true-listp y))
      (if (equal (car x) (car y))
          (equal (len x) (len y))
        nil)
    nil))

; Whether every variable of VARS is bound in BINDINGS.
(defun proc-bound-vars-p (vars bindings)
  (if (consp vars)
      (if (assoc-equal (car vars) bindings)
          (proc-bound-vars-p (cdr vars) bindings)
        nil)
    t))

; CLAUSE without its literal at the one-based position I.
(defun proc-remove-at (i clause)
  (if (consp clause)
      (if (equal i 1)
          (cdr clause)
        (cons (car clause) (proc-remove-at (- i 1) (cdr clause))))
    nil))

; The position of the first literal of CLAUSE of the form (EQUAL L R),
; from N, or NIL: the equation of a reference (SPEC.md, section 7.1).
(defun proc-equation-index (clause n)
  (if (consp clause)
      (if (k-call-p (car clause) 'equal 2)
          n
        (proc-equation-index (cdr clause) (+ n 1)))
    nil))

; The details of an error that two terms X and Y do not meet: the two
; terms at the first place where they differ, labelled LX and LY.
(defun proc-difference-details (lx x ly y)
  (let ((places (k-differences x y)))
    (if (consp places)
        (list (cons lx (k-subterm x (car places)))
              (cons ly (k-subterm y (car places))))
      (list (cons lx x) (cons ly y)))))

; == Covered literals and evidence ==

; BINDINGS extended so that each literal of LITERALS, instantiated, is
; covered at the step: either it is covered as it stands, or the first
; covered literal it matches binds its free variables. Return
; (MV BINDINGS COUNT), BINDINGS :NO-MATCH when a literal is not covered.
(defun proc-cover-with (literal candidates bindings count)
  (if (consp candidates)
      (let ((extended (k-match literal (car candidates) bindings)))
        (if (equal extended :no-match)
            (proc-cover-with literal (cdr candidates) bindings (+ count 1))
          (mv extended (+ count 1))))
    (mv :no-match count)))

(defun proc-cover (literals bindings ctx count)
  (cond ((equal bindings :no-match) (mv bindings count))
        ((atom literals) (mv bindings count))
        ((proc-covered-p (k-subst (car literals) bindings) ctx)
         (proc-cover (cdr literals) bindings ctx count))
        (t
         (mv-let (extended count)
           (proc-cover-with (car literals) (proc-ctx-covered ctx) bindings count)
           (proc-cover (cdr literals) extended ctx count)))))

; The conjuncts of the literal L, each with the list of sides (:L or
; :R) that leads to it through the nested conjunctions (IF A B 'NIL).
(defun proc-conjunct-paths (l sides)
  (if (k-and-p l)
      (append (proc-conjunct-paths (cadr l) (append sides (list :l)))
              (proc-conjunct-paths (caddr l) (append sides (list :r))))
    (list (cons l sides))))

; From PF, whose literal I is a conjunction, a proof whose first literal
; is the conjunct that SIDES lead to, by cuts with SP-AND-L and SP-AND-R;
; PF's other literals follow it.
(defun proc-extract-conjunct (pf i sides world)
  (if (consp sides)
      (proc-extract-conjunct
       (b-cut (b-prelude (if (equal (car sides) :l) 'acl2::sp-and-l 'acl2::sp-and-r)
                         world)
              1 pf i world)
       1 (cdr sides) world)
    pf))

; Evidence for the term C from the literal at position I of PF, which is
; LITERAL, or from one of its conjuncts in CONJUNCTS: a proof whose
; clause holds C and otherwise covered literals. Return (MV PROOF COUNT),
; PROOF NIL when there is none.
(defun proc-evidence-conjuncts (c pf i conjuncts others ctx count)
  (if (consp conjuncts)
      (let ((bindings (k-match (car (car conjuncts)) c (proc-initial-bindings pf ctx))))
        (if (equal bindings :no-match)
            (proc-evidence-conjuncts c pf i (cdr conjuncts) others ctx (+ count 1))
          (mv-let (bindings count) (proc-cover others bindings ctx (+ count 1))
            (if (equal bindings :no-match)
                (proc-evidence-conjuncts c pf i (cdr conjuncts) others ctx count)
              (let ((world (proc-ctx-world ctx)))
                (mv (proc-extract-conjunct (b-instance pf bindings world)
                                           i (cdr (car conjuncts)) world)
                    count))))))
    (mv nil count)))

(defun proc-evidence-literals (c pf literals i ctx count)
  (if (consp literals)
      (let ((others (proc-remove-at i (pf-clause pf)))
            (bindings (k-match (car literals) c (proc-initial-bindings pf ctx))))
        (if (equal bindings :no-match)
            (mv-let (found count)
              (if (k-and-p (car literals))
                  (proc-evidence-conjuncts c pf i
                                           (proc-conjunct-paths (car literals) nil)
                                           others ctx (+ count 1))
                (mv nil (+ count 1)))
              (if found
                  (mv found count)
                (proc-evidence-literals c pf (cdr literals) (+ i 1) ctx count)))
          (mv-let (bindings count) (proc-cover others bindings ctx (+ count 1))
            (if (equal bindings :no-match)
                (proc-evidence-literals c pf (cdr literals) (+ i 1) ctx count)
              (mv (b-instance pf bindings (proc-ctx-world ctx)) count)))))
    (mv nil count)))

; Evidence for C from the first of the proofs SOURCES that gives it.
(defun proc-evidence (c sources ctx count)
  (if (consp sources)
      (if (car sources)
          (mv-let (found count)
            (proc-evidence-literals c (car sources) (pf-clause (car sources)) 1
                                    ctx count)
            (if found
                (mv found count)
              (proc-evidence c (cdr sources) ctx count)))
        (proc-evidence c (cdr sources) ctx count))
    (mv nil count)))

; == Deciding a test ==

; Whether the test C of an IF is decided (SPEC.md, section 7.5): return
; (MV VALUE EVIDENCE COUNT), VALUE :TRUE, :FALSE or NIL. EVIDENCE is NIL
; when the side literal that deciding leaves is covered (or the test is
; a constant), otherwise a proof whose clause holds the negation of that
; side literal and covered literals, for B-DECIDE-IF to cut. A test is
; decided true when it is a constant other than 'NIL, a hypothesis in
; scope (or a conjunct of one), the previous fact's literal, or an
; instance of a literal of REFS or of a conjunct of one; decided false
; when it is 'NIL, its negation is a hypothesis in scope, or the previous
; fact or REFS give its negation in the same way. With ONLY-CONSTANTS,
; only constant tests are decided (evaluation).
(defun proc-decide (c only-constants ctx refs count)
  (cond ((k-quoted-p c)
         (mv (if (equal c ''nil) :false :true) nil count))
        (only-constants (mv nil nil count))
        ((proc-covered-p (k-negate c) ctx)
         (mv :true
             (if (k-not-p c) (b-hyp-equation (cadr c) (proc-ctx-world ctx)) nil)
             count))
        ((proc-covered-p c ctx)
         (mv :false nil count))
        (t
         (let ((sources (cons (proc-ctx-prev ctx) refs)))
           (mv-let (evidence count) (proc-evidence c sources ctx count)
             (if evidence
                 (mv :true evidence count)
               (mv-let (evidence count) (proc-evidence (k-negate c) sources ctx count)
                 (if evidence
                     (mv :false evidence count)
                   (mv nil nil count)))))))))

; PF with the IF at PATH decided to VALUE, and the side literal that
; this leaves cut away by EVIDENCE when there is evidence. The cut takes
; PF as its first premise, so PF's literals keep their places: EVIDENCE
; is always an instance whose literal is the side literal's negation as
; it stands.
(defun proc-decide-if (pf path value evidence world)
  (let ((c (cadr (k-at (pf-clause pf) path)))
        (decided (b-decide-if pf path value nil world)))
    (if (or (not evidence) (pf-fail-p decided) (k-quoted-p c))
        decided
      (let ((side (if value (k-not c) c)))
        (b-resolve decided side evidence (k-negate side) world)))))

; == Conditions ==

; Plan the discharge of the conditions of a rewrite (SPEC.md, section
; 7.1): OTHERS are the equation's other literals, BINDINGS the rewrite's
; substitution, SOURCES the previous fact and the references after the
; equation's own. Each other literal, instantiated, must be covered (a
; condition that is a hypothesis in scope), or be cut away by evidence
; for its negation from SOURCES. Return (MV BINDINGS EVIDENCES COUNT),
; EVIDENCES a list of ((C . LITERAL) . PROOF), LITERAL the instantiated
; condition literal and C its negation, BINDINGS :NO-MATCH when a
; condition is not discharged.
(defun proc-discharge-plan (others bindings sources ctx evidences count)
  (cond ((equal bindings :no-match) (mv bindings nil count))
        ((atom others) (mv bindings (reverse evidences) count))
        (t
         (let ((literal (k-subst (car others) bindings)))
           (if (proc-covered-p literal ctx)
               (proc-discharge-plan (cdr others) bindings sources ctx evidences count)
             (mv-let (covered count)
               (proc-cover (list (car others)) bindings ctx count)
               (if (not (equal covered :no-match))
                   (proc-discharge-plan (cdr others) covered sources ctx evidences count)
                 (let ((c (k-negate literal)))
                   (mv-let (evidence count) (proc-evidence c sources ctx count)
                     (if evidence
                         (proc-discharge-plan (cdr others) bindings sources ctx
                                              (cons (cons (cons c literal) evidence)
                                                    evidences)
                                              count)
                       (mv :no-match nil count)))))))))))

; The literal that the evidence for the condition C cuts away, for the
; condition literal LITERAL of the rewrite: the negation of C, as the
; first attempt at a step takes it; in an extended context (SPEC.md,
; section 7.9), LITERAL itself, which differs from it when C is a
; negation (NOT X) whose literal stands as (NOT (NOT X)).
(defun proc-cut-literal (c literal extended)
  (if extended literal (k-negate c)))

; SUBJECT with each condition literal whose evidence is in EVIDENCES, a
; list of ((C . LITERAL) . PROOF), cut away; the subject's literals keep
; their order. EXTENDED is the context's (PROC-CUT-LITERAL).
(defun proc-cut-evidences (subject evidences world extended)
  (if (consp evidences)
      (let ((c (car (car (car evidences))))
            (literal (cdr (car (car evidences)))))
        (proc-cut-evidences
         (b-resolve subject (proc-cut-literal c literal extended)
                    (cdr (car evidences)) c world)
         (cdr evidences) world extended))
    subject))

; SUBJECT rewritten at PATH with the equality literal I of REF, under
; BINDINGS, in the direction REVERSE, its conditions then cut away by
; EVIDENCES.
(defun proc-apply-equation (ref i reverse bindings evidences subject path world extended)
  (proc-cut-evidences
   (b-rewrite (b-instance ref bindings world) i subject path reverse world)
   evidences world extended))

; == Joining two terms (:rewrite) ==

; PF with every lambda application in the term at PATH reduced, the
; arguments first (rule 6): its beta normal form. Each reduction is
; charged to COUNT, as a rewrite is (PROC-CHARGE); past the bound the
; result is the bound's error. Return (MV PROOF COUNT).
(mutual-recursion
 (defun proc-beta-norm (pf path world count)
   (let ((term (if (pf-p pf) (k-at (pf-clause pf) path) nil)))
     (cond ((or (not (pf-p pf)) (atom term) (k-quoted-p term)) (mv pf count))
           ((proc-over-bound-p count) (mv (proc-bound-error) count))
           (t (mv-let (pf count) (proc-beta-args pf path 1 (len (cdr term)) world count)
                (if (and (pf-p pf) (proc-lambda-application-p (k-at (pf-clause pf) path)))
                    (let ((reduced (b-beta-at pf path world)))
                      (if (pf-p reduced)
                          (proc-beta-norm reduced path world (proc-charge reduced path count))
                        (mv reduced count)))
                  (mv pf count)))))))
 (defun proc-beta-args (pf path i n world count)
   (if (or (< n i) (not (pf-p pf)))
       (mv pf count)
     (mv-let (pf count) (proc-beta-norm pf (proc-path path i) world count)
       (proc-beta-args pf path (+ i 1) n world count)))))

; PROC-BETA-NORM with a count of its own.
(defun proc-beta-all (pf path world)
  (mv-let (pf count) (proc-beta-norm pf path world 0)
    (declare (ignore count))
    pf))

; The references REFS with the two sides of each one's equation in beta
; normal form.
(defun proc-beta-refs (refs world)
  (if (consp refs)
      (cons (let ((i (and (pf-p (car refs)) (proc-equation-index (pf-clause (car refs)) 1))))
              (if i
                  (let ((pf (proc-beta-all (proc-beta-all (car refs) (list i 1) world)
                                           (list i 2) world)))
                    (if (pf-p pf) pf (car refs)))
                (car refs)))
            (proc-beta-refs (cdr refs) world))
    nil))

; The reduced references of REFS2 whose originals in REFS are rigid in
; CTX: they stay rigid.
(defun proc-beta-rigid (refs refs2 ctx)
  (cond ((atom refs) nil)
        ((and (member-equal (car refs) (proc-ctx-rigid ctx))
              (not (equal (car refs) (car refs2))))
         (cons (car refs2) (proc-beta-rigid (cdr refs) (cdr refs2) ctx)))
        (t (proc-beta-rigid (cdr refs) (cdr refs2) ctx))))

; CTX with the proofs RIGID rigid too.
(defun proc-ctx-with-rigid (rigid ctx)
  (list (proc-ctx-world ctx) (proc-ctx-hyps ctx) (proc-ctx-prev ctx)
        (proc-ctx-covered ctx) (append rigid (proc-ctx-rigid ctx))
        (proc-ctx-extended ctx)))

; In an extended context (SPEC.md, section 7.9): SUBJECT, whose term at
; PATH is X, with B in its place when X and B have the same beta normal
; form: X is reduced, and the reductions of B, reversed, put B there.
; Return (MV RESULT COUNT), RESULT NIL when the normal forms differ.
(defun proc-beta-join (subject path b ctx count)
  (let ((world (proc-ctx-world ctx)))
    (mv-let (left count) (proc-beta-norm subject path world count)
      (mv-let (right count) (proc-beta-norm (b-refl b world) '(1 2) world count)
        (if (and (pf-p left) (pf-p right)
                 (equal (k-at (pf-clause left) path) (k-at (pf-clause right) '(1 2))))
            (mv (if (equal (k-at (pf-clause right) '(1 2)) b)
                    left
                  (proc-checked (b-rewrite right 1 left path t world)))
                count)
          (mv nil (+ count 1)))))))

; The first one-step rewrite by the equations of REFS that turns A, the
; term at PATH of SUBJECT, into B (SPEC.md, section 7.2, step 2):
; forward before backward, in the order of the references. Return
; (MV RESULT COUNT): the rewritten proof, NIL when no rewrite turns A
; into B, or an error of class :CONDITION.
(defun proc-one-step-direction (ref i reverse refs-after subject path a b ctx count)
  (let* ((equation (nth (- i 1) (pf-clause ref)))
         (source (if reverse (caddr equation) (cadr equation)))
         (target (if reverse (cadr equation) (caddr equation)))
         (first (k-match source a (proc-initial-bindings ref ctx))))
    (if (equal first :no-match)
        (mv nil (+ count 1))
      (let ((second (k-match target b first)))
        (if (equal second :no-match)
            (if (and (proc-ctx-extended ctx)
                     (proc-bound-vars-p (k-variables target) first))
                ; An extended context compares the instance of the
                ; equation's other side with B by their beta normal forms.
                (mv-let (bindings evidences count)
                  (proc-discharge-plan (proc-remove-at i (pf-clause ref)) first
                                       (cons (proc-ctx-prev ctx) refs-after)
                                       ctx nil (+ count 2))
                  (if (equal bindings :no-match)
                      (mv nil count)
                    (let ((applied (proc-apply-equation ref i reverse bindings evidences
                                                        subject path (proc-ctx-world ctx)
                                                        (proc-ctx-extended ctx))))
                      (if (pf-p applied)
                          (proc-beta-join applied path b ctx count)
                        (mv nil count)))))
              (mv nil (+ count 2)))
          (mv-let (bindings evidences count)
            (proc-discharge-plan (proc-remove-at i (pf-clause ref)) second
                                 (cons (proc-ctx-prev ctx) refs-after)
                                 ctx nil (+ count 2))
            (if (equal bindings :no-match)
                (mv (proc-error :condition
                                "a condition of the rewrite is not discharged"
                                (list (cons "equation" equation)
                                      (cons "before" a)
                                      (cons "after" b)))
                    count)
              (mv (proc-checked
                   (proc-apply-equation ref i reverse bindings evidences
                                        subject path (proc-ctx-world ctx)
                                        (proc-ctx-extended ctx)))
                  count))))))))

(defun proc-one-step (refs subject path a b ctx count)
  (if (consp refs)
      (let ((i (proc-equation-index (pf-clause (car refs)) 1)))
        (if (not i)
            (proc-one-step (cdr refs) subject path a b ctx count)
          (mv-let (result count)
            (proc-one-step-direction (car refs) i nil (cdr refs) subject path a b
                                     ctx count)
            (if result
                (mv result count)
              (mv-let (result count)
                (proc-one-step-direction (car refs) i t (cdr refs) subject path a b
                                         ctx count)
                (if result
                    (mv result count)
                  (proc-one-step (cdr refs) subject path a b ctx count)))))))
    (mv nil count)))

; SUBJECT with the term A at PATH joined to B by one-step rewrites with
; the equations of REFS (SPEC.md, section 7.2). Return (MV RESULT COUNT).
(mutual-recursion
 (defun proc-join (subject path b refs ctx count)
   (let ((a (k-at (pf-clause subject) path)))
     (cond ((equal a b) (mv subject count))
           ((proc-over-bound-p count) (mv (proc-bound-error) count))
           (t
            (mv-let (result count) (proc-one-step refs subject path a b ctx count)
              (cond (result (mv result count))
                    ((proc-same-call-p a b)
                     (mv-let (joined count2)
                       (proc-join-arguments subject path (cdr b) 1 refs ctx count)
                       (if (and (proc-ctx-extended ctx)
                                (err-p joined)
                                (equal (err-class joined) :justification)
                                (proc-lambda-application-p a))
                           ; Lambda applications whose arguments do not
                           ; join may still have equal reductions.
                           (proc-join-beta subject path a b refs ctx count)
                         (mv joined count2))))
                    ((proc-ctx-extended ctx)
                     (proc-join-beta subject path a b refs ctx count))
                    (t (mv (proc-error :justification
                                       "the rewrites do not join the two terms"
                                       (list (cons "before" a) (cons "after" b)))
                           count))))))))
 ; In an extended context, A and B joined through their beta normal
 ; forms: A is reduced, the reduced terms are joined with the equations of
 ; REFS whose sides are reduced too, and the reductions of B, reversed,
 ; put B in place.
 (defun proc-join-beta (subject path a b refs ctx count)
   (mv-let (left count) (proc-beta-norm subject path (proc-ctx-world ctx) count)
     (mv-let (right count) (proc-beta-norm (b-refl b (proc-ctx-world ctx)) '(1 2)
                                           (proc-ctx-world ctx) count)
       (proc-join-beta-reduced path a b left right refs ctx count))))
 (defun proc-join-beta-reduced (path a b left right refs ctx count)
   (let* ((world (proc-ctx-world ctx))
          (an (if (pf-p left) (k-at (pf-clause left) path) a))
          (bn (if (pf-p right) (k-at (pf-clause right) '(1 2)) b))
          (refs2 (proc-beta-refs refs world))
          (ctx2 (proc-ctx-with-rigid (proc-beta-rigid refs refs2 ctx) ctx)))
     (if (and (pf-p left) (pf-p right) (or (not (equal an a)) (not (equal bn b))))
         (mv-let (joined count)
           (proc-join left path bn refs2 ctx2 count)
           (cond ((proc-stop-p joined) (mv joined count))
                 ((equal bn b) (mv joined count))
                 (t (mv (proc-checked (b-rewrite right 1 joined path t world)) count))))
       (mv (proc-error :justification
                       "the rewrites do not join the two terms"
                       (list (cons "before" a) (cons "after" b)))
           count))))
 (defun proc-join-arguments (subject path bs n refs ctx count)
   (if (consp bs)
       (mv-let (subject count)
         (proc-join subject (proc-path path n) (car bs) refs ctx count)
         (if (proc-stop-p subject)
             (mv subject count)
           (proc-join-arguments subject path (cdr bs) (+ n 1) refs ctx count)))
     (mv subject count))))

; == Normal forms (:rewrite*, :open, :eval) ==
;
; One walker serves the three normal forms. It rewrites the term at a
; path of a proof in place, innermost first, and carries a skeleton
; (S OPENABLE BROUGHT) that says where the term came from. S is :ORIG
; for the original term, or a term of which the term at the path is an
; instance: a definition's body, a lambda's body or an equation's right
; side. A variable of S stands for a subterm that is already normal,
; which the walker does not visit again. OPENABLE says whether calls of
; S may be opened (they may in the original term and in the body of a
; nonrecursive definition); BROUGHT says whether an IF of S was brought
; in by the opening being normalized, which is kept only if every such
; IF is decided (SPEC.md, section 7.5).
;
; EXCLUDED, the fourth element of a skeleton, lists the positions in the
; mode's references of the equations whose right sides the term at the
; path came from: such an equation is not applied again inside its own
; right side, so that an equation that contains its own left side, as
; ACL2's completion axioms do, or two that undo each other, as
; commutativity does, cannot loop. :REWRITE* excludes nothing: it
; rewrites to a fixed point, within the bound.
;
; A mode is (KIND DEFS REFS): KIND :REWRITE*, :OPEN, :EVAL, :PRIMITIVES
; (evaluation of primitives alone, which the default justification
; uses) or :PROP (propositional closure's), DEFS the
; definitions that :OPEN may open, REFS the references whose equations
; apply. The walker returns (MV PROOF FLAG COUNT), FLAG true when an IF
; that the current opening brought in stays undecided.

(defun proc-skel (s openable brought excluded)
  (list s openable brought excluded))

(defun proc-orig ()
  (list :orig t nil nil))

(defun proc-skel-excluded (skel) (cadddr skel))

(defun proc-skel-arg (skel i)
  (if (equal (car skel) :orig)
      skel
    (list (nth i (car skel)) (cadr skel) (caddr skel) (cadddr skel))))

(defun proc-mode (kind defs refs)
  (list kind defs refs))

(defun proc-mode-kind (mode) (car mode))
(defun proc-mode-defs (mode) (cadr mode))
(defun proc-mode-refs (mode) (caddr mode))

; Whether MODE keeps every opening, decided or not.
(defun proc-mode-unconditional-p (mode) (cadddr mode))

; Whether MODE is extended (SPEC.md, section 7.9): its opening and
; rewrite normal forms also rewrite a variable with the equations of
; rigid references whose left side is that variable, and open equality
; tests.
(defun proc-mode-extended-p (mode) (nth 4 mode))

; Whether MODE opens again (:OPEN with :REPEAT, SPEC.md, section 7.5):
; a call of a listed definition is opened wherever it arises.
(defun proc-mode-repeat-p (mode) (nth 5 mode))

; MODE with its element N, counted from 0, set to VALUE.
(defun proc-mode-set (mode n value)
  (if (zp n)
      (cons value (cdr mode))
    (cons (if (consp mode) (car mode) nil)
          (proc-mode-set (if (consp mode) (cdr mode) nil) (- n 1) value))))

; MODE with every opening kept.
(defun proc-unconditional (mode)
  (proc-mode-set mode 3 t))

; MODE, extended.
(defun proc-extended (mode)
  (proc-mode-set mode 4 t))

; Whether the variable TERM is rewritten in MODE.
(defun proc-variable-rewrite-p (term mode)
  (and term
       (symbolp term)
       (proc-mode-extended-p mode)
       (or (equal (proc-mode-kind mode) :open)
           (equal (proc-mode-kind mode) :rewrite*))))

; The references whose equations rewrite TERM in MODE: the mode's, and
; for a variable in an extended mode the previous fact's too, after them.
(defun proc-variable-refs (term mode ctx)
  (if (and (atom term) (proc-mode-extended-p mode) (proc-ctx-prev ctx)
           (not (member-equal (proc-ctx-prev ctx) (proc-mode-refs mode))))
      (append (proc-mode-refs mode) (list (proc-ctx-prev ctx)))
    (proc-mode-refs mode)))

; Whether F is an equality test: a defined function of two formals whose
; body is the EQUAL of them, such as EQ, EQL and =.
(defun proc-equality-test-p (f world)
  (let ((definition (and (symbolp f) (k-definition f world))))
    (and definition
         (equal (len (car definition)) 2)
         (equal (cadr definition) (cons 'equal (car definition))))))

; The equation of the definition of F with the lambda applications at
; the top of its body reduced: ((EQUAL (F X ...) BODY)).
(defun proc-opened-definition (f world)
  (b-beta-all-at (b-cite f world) '(1 2) world))

; The first equation of REFS, from position N and not at a position in
; EXCLUDED, whose left side matches TERM, whose right side has no other
; variable, and whose conditions are discharged. Return
; (MV REF I BINDINGS EVIDENCES N COUNT), REF NIL when none applies, N
; the position of REF.
(defun proc-find-equation (refs n excluded term ctx count)
  (if (consp refs)
      (let ((i (if (or (member n excluded)
                       (and (atom term)
                            (not (member-equal (car refs) (proc-ctx-rigid ctx)))))
                   nil
                 (proc-equation-index (pf-clause (car refs)) 1))))
        (if (not i)
            (proc-find-equation (cdr refs) (+ n 1) excluded term ctx count)
          (let* ((equation (nth (- i 1) (pf-clause (car refs))))
                 (bindings (k-match (cadr equation) term
                                    (proc-initial-bindings (car refs) ctx))))
            (if (or (equal bindings :no-match)
                    (not (proc-bound-vars-p (k-variables (caddr equation)) bindings)))
                (proc-find-equation (cdr refs) (+ n 1) excluded term ctx (+ count 1))
              (mv-let (bindings evidences count)
                (proc-discharge-plan (proc-remove-at i (pf-clause (car refs)))
                                     bindings
                                     (cons (proc-ctx-prev ctx) (cdr refs))
                                     ctx nil (+ count 1))
                (if (equal bindings :no-match)
                    (proc-find-equation (cdr refs) (+ n 1) excluded term ctx count)
                  (mv (car refs) i bindings evidences n count)))))))
    (mv nil nil nil nil nil count)))

(mutual-recursion
 (defun proc-nf (pf path skel mode ctx count)
   (cond ((proc-stop-p pf) (mv pf nil count))
         ((proc-over-bound-p count) (mv (proc-bound-error) nil count))
         (t
          (let ((term (k-at (pf-clause pf) path))
                (s (car skel))
                (kind (proc-mode-kind mode)))
            (cond ((atom term)
                   (if (proc-variable-rewrite-p term mode)
                       (proc-nf-equations pf path skel mode ctx count)
                     (mv pf nil count)))
                  ((k-quoted-p term) (mv pf nil count))
                  ((if (equal s :orig) nil (atom s)) (mv pf nil count))
                  ((if (equal kind :prop) (not (proc-connective-p term)) nil)
                   (mv pf nil count))
                  ((and (k-call-p term 'if 3) (not (equal kind :rewrite*)))
                   (proc-nf-if pf path skel mode ctx count))
                  ((and (proc-lambda-application-p term) (not (equal kind :rewrite*)))
                   (proc-nf-lambda pf path skel mode ctx count))
                  (t (proc-nf-call pf path skel mode ctx count)))))))

 ; The arguments from position I to N of the term at PATH, in order.
 (defun proc-nf-args (pf path i n skel mode ctx count)
   (if (< n i)
       (mv pf nil count)
     (mv-let (pf flag count)
       (proc-nf pf (proc-path path i) (proc-skel-arg skel i) mode ctx count)
       (if (proc-stop-p pf)
           (mv pf nil count)
         (mv-let (pf flag2 count)
           (proc-nf-args pf path (+ i 1) n skel mode ctx count)
           (mv pf (if flag t flag2) count))))))

 ; An IF: its test first; when the test is decided, the branch it
 ; selects; otherwise both branches, and when they are equal, the one
 ; branch (SP-IF-SAME).
 (defun proc-nf-if (pf path skel mode ctx count)
   (mv-let (pf flag count)
     (proc-nf pf (proc-path path 1) (proc-skel-arg skel 1) mode ctx count)
     (if (proc-stop-p pf)
         (mv pf nil count)
       (mv-let (value evidence count)
         (proc-decide (k-at (pf-clause pf) (proc-path path 1))
                      (if (equal (proc-mode-kind mode) :eval)
                          t
                        (equal (proc-mode-kind mode) :primitives))
                      ctx (proc-mode-refs mode) count)
         (if value
             (let ((decided (proc-checked
                             (proc-decide-if pf path (equal value :true) evidence
                                             (proc-ctx-world ctx)))))
               (mv-let (pf flag2 count)
                 (proc-nf decided path
                          (proc-skel-arg skel (if (equal value :true) 2 3))
                          mode ctx count)
                 (mv pf (if flag t flag2) count)))
           (mv-let (pf flag2 count)
             (proc-nf-args pf path 2 3 skel mode ctx count)
             (let ((term (if (proc-stop-p pf) nil (k-at (pf-clause pf) path))))
               (if (and term (equal (caddr term) (cadddr term)))
                   (mv (proc-checked
                        (b-rewrite (b-prelude 'acl2::sp-if-same (proc-ctx-world ctx))
                                   1 pf path nil (proc-ctx-world ctx)))
                       (if flag t flag2)
                       (+ count 1))
                 (mv pf (if flag t (if flag2 t (caddr skel))) count)))))))))

 ; A lambda application: its arguments, then its reduction, whose body
 ; is the new skeleton.
 (defun proc-nf-lambda (pf path skel mode ctx count)
   (let ((term (k-at (pf-clause pf) path)))
     (mv-let (pf flag count)
       (proc-nf-args pf path 1 (len (cdr term)) skel mode ctx count)
       (if (proc-stop-p pf)
           (mv pf nil count)
         (mv-let (pf flag2 count)
           (let ((reduced (proc-checked (b-beta-at pf path (proc-ctx-world ctx)))))
             (proc-nf reduced
                    path
                    (proc-skel (caddr (car term))
                               (if (equal (car skel) :orig) t (cadr skel))
                               (caddr skel)
                               (proc-skel-excluded skel))
                    mode ctx (proc-charge reduced path count)))
           (mv pf (if flag t flag2) count))))))

 ; A call: its arguments, then the call itself.
 (defun proc-nf-call (pf path skel mode ctx count)
   (mv-let (pf flag count)
     (proc-nf-args pf path 1 (len (cdr (k-at (pf-clause pf) path))) skel mode ctx count)
     (if (proc-stop-p pf)
         (mv pf nil count)
       (mv-let (pf flag2 count)
         (proc-nf-node pf path skel mode ctx count)
         (mv pf (if flag t flag2) count)))))

 ; The call at PATH, whose arguments are normal: computed or opened
 ; (:EVAL), computed when a primitive on constants, else opened, else
 ; rewritten with the first equation that applies (:OPEN), or rewritten
 ; (:REWRITE*).
 (defun proc-nf-node (pf path skel mode ctx count)
   (let* ((term (k-at (pf-clause pf) path))
          (world (proc-ctx-world ctx))
          (kind (proc-mode-kind mode)))
     (cond ((and (equal kind :open)
                 (proc-mode-extended-p mode)
                 (k-call-p term 'equal 2)
                 (equal (cadr term) (caddr term))
                 (not (k-quoted-p (cadr term))))
            ; An extended context decides a reflexive equation, which
            ; rewriting variables can make (SPEC.md, section 7.9).
            (mv (proc-checked
                 (b-rewrite (b-instance (b-cite "equal-same" world)
                                        (list (cons 'acl2::x (cadr term))) world)
                            1 pf path nil world))
                nil (+ count 1)))
           ((and (equal kind :open)
                 (symbolp (car term))
                 (proc-all-quoted-p (cdr term))
                 (k-primitive-p (car term) world))
            (let ((computed (b-compute-at pf path world)))
              (if (pf-p computed)
                  (mv computed nil (+ count 1))
                (proc-nf-equations pf path skel mode ctx (+ count 1)))))
           ((if (equal kind :eval) t (equal kind :primitives))
            (cond ((not (proc-all-quoted-p (cdr term))) (mv pf nil count))
                  ((not (symbolp (car term))) (mv pf nil count))
                  ((k-primitive-p (car term) world)
                   (let ((computed (b-compute-at pf path world)))
                     (mv (if (pf-p computed) computed pf) nil (+ count 1))))
                  ((and (equal kind :eval) (k-definition (car term) world))
                   (let* ((definition (proc-opened-definition (car term) world))
                          (opened (proc-checked (b-rewrite definition 1 pf path nil world))))
                     (mv-let (pf flag count)
                       (proc-nf opened
                                path
                                (proc-skel (caddr (car (pf-clause definition))) t nil
                                           (proc-skel-excluded skel))
                                mode ctx (proc-charge opened path (+ count 1)))
                       (declare (ignore flag))
                       (mv pf nil count))))
                  (t (mv pf nil count))))
           ((and (if (equal kind :open) t (equal kind :prop))
                 (symbolp (car term))
                 (or (and (member-equal (car term) (proc-mode-defs mode))
                          (if (equal (car skel) :orig)
                              t
                            (if (cadr skel) t (proc-mode-repeat-p mode))))
                     (and (equal kind :open)
                          (proc-mode-extended-p mode)
                          (proc-equality-test-p (car term) world))))
            (mv-let (opened kept count)
              (proc-nf-open pf path (car term) (proc-skel-excluded skel) mode ctx count)
              (if kept
                  (mv opened nil count)
                (proc-nf-equations opened path skel mode ctx count))))
           (t (proc-nf-equations pf path skel mode ctx count)))))

 ; Open the call of F at PATH and normalize the body; keep the opening
 ; only if every IF it brought in is decided. Return
 ; (MV PROOF KEPT COUNT), PROOF unchanged when the opening is dropped.
 (defun proc-nf-open (pf path f excluded mode ctx count)
   (let* ((world (proc-ctx-world ctx))
          (definition (proc-opened-definition f world))
          (body (caddr (car (pf-clause definition))))
          (rewritten (proc-checked (b-rewrite definition 1 pf path nil world))))
     (mv-let (opened flag count)
       (proc-nf rewritten
                path
                (proc-skel body (not (proc-calls-p f body)) t excluded)
                mode ctx (proc-charge rewritten path (+ count 1)))
       (cond ((proc-stop-p opened) (mv opened t count))
             ((and flag (not (proc-mode-unconditional-p mode))) (mv pf nil count))
             (t (mv opened t count))))))

 ; The first equation of the mode's references that applies at PATH,
 ; and that SKEL does not exclude, then the normal form of its result,
 ; whose skeleton is the equation's right side, which excludes it.
 (defun proc-nf-equations (pf path skel mode ctx count)
   (mv-let (ref i bindings evidences n count)
     (proc-find-equation (proc-variable-refs (k-at (pf-clause pf) path) mode ctx)
                         1 (proc-skel-excluded skel)
                         (k-at (pf-clause pf) path) ctx count)
     (if (not ref)
         (mv pf nil count)
       (mv-let (pf flag count)
         (let ((rewritten (proc-checked
                           (proc-apply-equation ref i nil bindings evidences pf path
                                                (proc-ctx-world ctx)
                                                (proc-ctx-extended ctx)))))
           (proc-nf rewritten
                    path
                    (proc-skel (caddr (nth (- i 1) (pf-clause ref))) nil nil
                               (if (equal (proc-mode-kind mode) :rewrite*)
                                   nil
                                 (cons n (proc-skel-excluded skel))))
                    mode ctx (proc-charge rewritten path count)))
         (declare (ignore flag))
         (mv pf nil count))))))

; == The entry ==

; The rewrites (EQ I PATH) that took a proof of (EQUAL B B) to PF, last
; first, when PF is made of rule-5 rewrites of the right side alone;
; otherwise :NONE.
(defun proc-plain-steps (pf)
  (let ((d (pf-deduction pf)))
    (cond ((atom d) :none)
          ((not (equal (car d) :rule)) :none)
          ((equal (cadr d) 1) nil)
          ((and (equal (cadr d) 5)
                (consp (car (cadddr d)))
                (equal (car (car (cadddr d))) 1)
                (equal (cadr (car (cadddr d))) 2))
           (let ((rest (proc-plain-steps (cadr (caddr d)))))
             (if (equal rest :none)
                 :none
               (cons (list (car (caddr d)) (cadr (cadddr d)) (car (cadddr d)))
                     rest))))
          (t :none))))

; LEFT with each of STEPS applied right to left at the place AT.
(defun proc-reverse-steps (steps left at world)
  (if (consp steps)
      (proc-reverse-steps (cdr steps)
                          (b-rewrite (car (car steps)) (cadr (car steps)) left
                                     (append at (cddr (caddr (car steps)))) t world)
                          at world)
    left))

; Whether every literal of CLAUSE other than the one at position L that
; is not in OLD is covered.
(defun proc-new-literals-covered-p (clause old l n ctx)
  (cond ((atom clause) t)
        ((if (equal n l) t (if (member-equal (car clause) old) t
                             (proc-covered-p (car clause) ctx)))
         (proc-new-literals-covered-p (cdr clause) old l (+ n 1) ctx))
        (t nil)))

; LEFT, whose term at AT is the normal form N, with B-PLACE put back at
; AT, given RIGHT, a proof of (EQUAL B-PLACE N). When RIGHT is a chain
; of plain rewrites whose reversal gives B-PLACE exactly, with no new
; literal that is not covered, the rewrites are applied right to left
; to LEFT; otherwise RIGHT itself, right to left: the first is shorter by
; the reflexivity and one rewrite.
(defun proc-meet (left at right b-place ctx)
  (let* ((world (proc-ctx-world ctx))
         (steps (proc-plain-steps right))
         (reversed (if (equal steps :none)
                       nil
                     (proc-reverse-steps steps left at world))))
    (if (and reversed
             (pf-p reversed)
             (equal (k-at (pf-clause reversed) at) b-place)
             (proc-new-literals-covered-p (pf-clause reversed) (pf-clause left)
                                          (car at) 1 ctx))
        reversed
      (b-rewrite right 1 left at t world))))

(defun proc-meet-at (subject path b place mode ctx count)
  (let* ((world (proc-ctx-world ctx))
         (at (append path place))
         (b-place (k-subterm b place)))
    (mv-let (left flag count) (proc-nf subject at (proc-orig) mode ctx count)
      (declare (ignore flag))
      (if (proc-stop-p left)
          (mv left count)
        (mv-let (right flag count)
          (proc-nf (b-refl b-place world) '(1 2) (proc-orig) mode ctx count)
          (declare (ignore flag))
          (if (proc-stop-p right)
              (mv right count)
            (let ((n1 (k-at (pf-clause left) at))
                  (n2 (k-at (pf-clause right) '(1 2))))
              (cond ((not (equal n1 n2))
                     (mv (proc-error :justification
                                     "the two sides have different normal forms"
                                     (proc-difference-details
                                      "before reaches" n1 "after reaches" n2))
                         count))
                    ((equal n2 b-place) (mv left count))
                    (t (mv (proc-checked (proc-meet left at right b-place ctx))
                           count))))))))))

; PROC-MEET-AT with MODE and, for opening normal forms that do not meet,
; again with every opening kept, decided or not: an opening that brings
; in an undecided IF may still be what makes the two sides meet, as when
; a defun-sk's body is compared with its choice axiom.
(defun proc-meet-at-both (subject path b place mode ctx count)
  (mv-let (result count) (proc-meet-at subject path b place mode ctx count)
    (if (and (err-p result)
             (equal (err-class result) :justification)
             (equal (proc-mode-kind mode) :open)
             (proc-mode-defs mode)
             (not (proc-mode-unconditional-p mode)))
        (mv-let (again count)
          (proc-meet-at subject path b place (proc-unconditional mode) ctx count)
          (if (err-p again) (mv result count) (mv again count)))
      (mv result count))))

; SUBJECT, whose term at PATH is A, with A replaced by B, by the normal
; forms of MODE compared at the argument path PLACE of A and B, and then
; at each enclosing place up to the whole terms, until they meet
; (SPEC.md, section 7.5, "Where normal forms are compared"). The error
; reports the deepest place.
(defun proc-transform-at (subject path b place mode ctx count)
  (mv-let (result count) (proc-meet-at-both subject path b place mode ctx count)
    (if (and (err-p result)
             (equal (err-class result) :justification)
             (consp place))
        (mv-let (outer count)
          (proc-transform-at subject path b (butlast place 1) mode ctx count)
          (if (err-p outer) (mv result count) (mv outer count)))
      (mv result count))))

; SUBJECT, whose term at PATH is A, with A replaced by B by the
; procedure KIND (SPEC.md, section 7.5): :REWRITE joins A and B with the
; equations of REFS; :REWRITE*, :OPEN (opening DEFS) and :EVAL take the
; normal forms of A and B at the deepest place that holds every
; difference, A in SUBJECT itself and B in a proof of (EQUAL B B), and
; when they meet, one rewrite with (EQUAL B N), right to left, puts B in
; place. The result's clause is SUBJECT's with B at PATH and covered
; literals added. Return (MV RESULT COUNT); RESULT is a proof or an
; error of class :JUSTIFICATION, :CONDITION or :BOUND.
(defun proc-transform-mode (subject path b mode ctx count)
  (let ((a (k-at (pf-clause subject) path)))
    (cond ((equal (proc-mode-kind mode) :rewrite)
           (proc-join subject path b (proc-mode-refs mode) ctx count))
          ((equal a b) (mv subject count))
          (t (proc-transform-at subject path b (k-common-path a b)
                                (if (proc-ctx-extended ctx) (proc-extended mode) mode)
                                ctx count)))))

(defun proc-transform (subject path b kind defs refs ctx count)
  (proc-transform-mode subject path b (proc-mode kind defs refs) ctx count))

; == Opening a fact at its top (SPEC.md, section 7.4, way 3) ==

; PF with its literal at position I opened while that literal is a call
; of one of DEFS: the call is replaced by the definition's body,
; unconditionally, and the body is put in opening normal form with DEFS
; and the references REFS, so that its lambda applications are reduced
; and its decided tests decided. The conjuncts of the literal that
; results are then taken by PROC-EVIDENCE or PROC-EXTRACT-CONJUNCT.
; Return (MV RESULT COUNT).
(defun proc-open-top (pf i defs refs ctx count)
  (let ((l (if (pf-p pf) (nth (- i 1) (pf-clause pf)) nil)))
    (cond ((proc-stop-p pf) (mv pf count))
          ((proc-over-bound-p count) (mv (proc-bound-error) count))
          ((and (consp l) (symbolp (car l)) (member-equal (car l) defs))
           (let* ((world (proc-ctx-world ctx))
                  (definition (proc-opened-definition (car l) world))
                  (body (caddr (car (pf-clause definition)))))
             (mv-let (opened flag count)
               (proc-nf (proc-checked (b-rewrite definition 1 pf (list i) nil world))
                        (list i)
                        (proc-skel body (not (proc-calls-p (car l) body)) t nil)
                        (proc-mode :open defs refs) ctx (+ count 1))
               (declare (ignore flag))
               (proc-open-top opened i defs refs ctx count))))
          (t (mv pf count)))))

; == Drafts: the term a procedure reaches ==

; The argument paths of the subterms of TERM outside quotations, below
; PATH, innermost first and from left to right.
(mutual-recursion
 (defun proc-subterm-paths (term path)
   (if (and (consp term) (not (k-quoted-p term)))
       (append (proc-subterm-paths-list (cdr term) path 1) (list path))
     (list path)))
 (defun proc-subterm-paths-list (terms path n)
   (if (consp terms)
       (append (proc-subterm-paths (car terms) (append path (list n)))
               (proc-subterm-paths-list (cdr terms) path (+ n 1)))
     nil)))

; The places among the argument paths PATHS of TERM where an equation of
; REFS applies (SPEC.md, section 7.5, "Ambiguity"). Return
; (MV PLACES COUNT), PLACES a list of argument paths.
(defun proc-equation-places (paths term refs ctx count)
  (if (consp paths)
      (mv-let (ref i bindings evidences n count)
        (proc-find-equation refs 1 nil (k-subterm term (car paths)) ctx count)
        (declare (ignore i bindings evidences n))
        (mv-let (places count) (proc-equation-places (cdr paths) term refs ctx count)
          (mv (if ref (cons (car paths) places) places) count)))
    (mv nil count)))

(defun proc-place-details (places term)
  (if (consp places)
      (cons (cons "place" (k-subterm term (car places)))
            (proc-place-details (cdr places) term))
    nil))

; SUBJECT with the equation of REFS that applies first at each of
; PLACES, below PATH, applied; a place where none applies any more is
; left as it is.
(defun proc-rewrite-places (places subject path refs ctx count)
  (if (consp places)
      (let ((at (append path (car places))))
        (mv-let (ref i bindings evidences n count)
          (proc-find-equation refs 1 nil (k-at (pf-clause subject) at) ctx count)
          (declare (ignore n))
          (proc-rewrite-places
           (cdr places)
           (if ref
               (proc-checked (proc-apply-equation ref i nil bindings evidences
                                                  subject at (proc-ctx-world ctx)
                                                  (proc-ctx-extended ctx)))
             subject)
           path refs ctx count)))
    (mv subject count)))

; For a draft, whose term after a step is written ?: SUBJECT with the
; term at PATH taken as far as the procedure KIND goes (SPEC.md, section
; 12.3). :REWRITE rewrites the one place where an equation of REFS
; applies, or every such place when ALL; several places without ALL are
; an error of class :AMBIGUOUS. The other procedures give the normal
; form. Return (MV RESULT COUNT); the caller reads the term at PATH.
(defun proc-forward (subject path kind defs refs all ctx count)
  (if (equal kind :rewrite)
      (let ((a (k-at (pf-clause subject) path)))
        (mv-let (places count)
          (proc-equation-places (proc-subterm-paths a nil) a refs ctx count)
          (cond ((atom places)
                 (mv (proc-error :justification
                                 "no equation of the references applies to the term"
                                 (list (cons "term" a)))
                     count))
                ((and (consp (cdr places)) (not all))
                 (mv (proc-error :ambiguous
                                 "the equations apply at several places; write the term or add :all"
                                 (proc-place-details places a))
                     count))
                (t (proc-rewrite-places places subject path refs ctx count)))))
    (mv-let (pf flag count)
      (proc-nf subject path (proc-orig) (proc-mode kind defs refs) ctx count)
      (declare (ignore flag))
      (mv pf count))))

; == Propositional closure (:prop) ==
;
; The atoms of a formula are its maximal subterms that are not calls of
; IF, NOT or IMPLIES nor quoted constants (SPEC.md, section 7.5). An
; assignment is an association list from atoms to :T or :F. Under an
; assignment a formula has the value :T or :F, or NIL while it is not
; known; the value is computed as the kernel proof computes it: NOT and
; IMPLIES are opened into IF, and an IF is decided by its test alone.
; The case literal of an atom A is (NOT A) when A is assigned :T, and A
; when it is assigned :F.

(mutual-recursion
 (defun proc-prop-atoms (term atoms)
   (cond ((k-quoted-p term) atoms)
         ((proc-connective-p term) (proc-prop-atoms-list (cdr term) atoms))
         ((member-equal term atoms) atoms)
         (t (append atoms (list term)))))
 (defun proc-prop-atoms-list (terms atoms)
   (if (consp terms)
       (proc-prop-atoms-list (cdr terms) (proc-prop-atoms (car terms) atoms))
     atoms)))

(defun proc-prop-atoms-refs (refs atoms)
  (if (consp refs)
      (proc-prop-atoms-refs (cdr refs) (proc-prop-atoms-list (pf-clause (car refs)) atoms))
    atoms))

(defun proc-prop-not (v)
  (cond ((equal v :t) :f)
        ((equal v :f) :t)
        (t nil)))

(defun proc-prop-value (term assignment)
  (cond ((k-quoted-p term) (if (equal term ''nil) :f :t))
        ((k-call-p term 'not 1)
         (proc-prop-not (proc-prop-value (cadr term) assignment)))
        ((k-call-p term 'if 3)
         (let ((c (proc-prop-value (cadr term) assignment)))
           (cond ((equal c :t) (proc-prop-value (caddr term) assignment))
                 ((equal c :f) (proc-prop-value (cadddr term) assignment))
                 (t nil))))
        ((k-call-p term 'acl2::implies 2)
         (let ((p (proc-prop-value (cadr term) assignment)))
           (cond ((equal p :f) :t)
                 ((equal p :t) (proc-prop-value (caddr term) assignment))
                 (t nil))))
        (t (cdr (assoc-equal term assignment)))))

(defun proc-prop-case-literals (assignment)
  (if (consp assignment)
      (cons (if (equal (cdr (car assignment)) :t)
                (k-not (car (car assignment)))
              (car (car assignment)))
            (proc-prop-case-literals (cdr assignment)))
    nil))

; PF with the formula at PATH reduced under ASSIGNMENT: NOT and IMPLIES
; opened, IFs decided by constant tests and by the case literals.
(defun proc-prop-normalize (pf path world assignment count)
  (mv-let (pf flag count)
    (proc-nf pf path (proc-orig) (proc-mode :prop '(not acl2::implies) nil)
             (list world nil nil (proc-prop-case-literals assignment) nil)
             count)
    (declare (ignore flag))
    (mv pf count)))

; A proof of (L . case literals) for a literal L whose value is :T.
(defun proc-prop-true (l world assignment count)
  (if (assoc-equal l assignment)
      (mv (b-hyp-equation l world) count)
    (mv-let (e count) (proc-prop-normalize (b-refl l world) '(1 2) world assignment count)
      (if (proc-stop-p e)
          (mv e count)
        (let ((n (k-at (pf-clause e) '(1 2))))
          (cond ((equal n ''t)
                 (mv (proc-checked
                      (b-rewrite e 1 (b-prelude 'acl2::sp-true world) '(1) t world))
                     count))
                ((k-quoted-p n)
                 (mv (proc-checked
                      (b-rewrite e 1
                                 (b-compute-at (b-instance (b-cite "non-nil-true" world)
                                                           (list (cons 'acl2::x n))
                                                           world)
                                               '(1) world)
                                 '(2) t world))
                     count))
                ((assoc-equal n assignment)
                 (mv (proc-checked (b-rewrite e 1 (b-hyp-equation n world) '(2) t world))
                     count))
                (t (mv (proc-error :justification
                                   "a literal that is true under the cases did not reduce"
                                   (list (cons "literal" l) (cons "reached" n)))
                       count))))))))

; PF, a reference whose literals LITERALS are all false under
; ASSIGNMENT, with each literal rewritten to 'NIL or to a false atom,
; which is a case literal.
(defun proc-prop-false (pf literals world assignment count)
  (if (consp literals)
      (let ((l (car literals)))
        (if (if (equal l ''nil) t (assoc-equal l assignment))
            (proc-prop-false pf (cdr literals) world assignment count)
          (mv-let (e count)
            (proc-prop-normalize (b-refl l world) '(1 2) world assignment count)
            (if (proc-stop-p e)
                (mv e count)
              (let ((position (k-position l (pf-clause pf))))
                (proc-prop-false (if position
                                     (proc-checked (b-rewrite e 1 pf (list position) nil world))
                                   pf)
                                 (cdr literals) world assignment count))))))
    (mv pf count)))

(defun proc-prop-first-true (literals assignment)
  (cond ((atom literals) nil)
        ((equal (proc-prop-value (car literals) assignment) :t) (car literals))
        (t (proc-prop-first-true (cdr literals) assignment))))

(defun proc-prop-all-false-p (literals assignment)
  (cond ((atom literals) t)
        ((equal (proc-prop-value (car literals) assignment) :f)
         (proc-prop-all-false-p (cdr literals) assignment))
        (t nil)))

(defun proc-prop-first-false-ref (refs assignment)
  (cond ((atom refs) nil)
        ((proc-prop-all-false-p (pf-clause (car refs)) assignment) (car refs))
        (t (proc-prop-first-false-ref (cdr refs) assignment))))

(defun proc-prop-next-atom (atoms assignment)
  (cond ((atom atoms) nil)
        ((assoc-equal (car atoms) assignment)
         (proc-prop-next-atom (cdr atoms) assignment))
        (t (car atoms))))

; A proof of CLAUSE with the case literals of ASSIGNMENT, by splitting on
; ATOMS in order until a literal of CLAUSE is true or a reference is
; false. Return (MV RESULT COUNT), RESULT NIL when some assignment of all
; the atoms makes CLAUSE false and every reference true.
(defun proc-prop-split (clause refs atoms assignment world count)
  (if (proc-over-bound-p count)
      (mv (proc-bound-error) count)
    (let ((l (proc-prop-first-true clause assignment)))
      (if l
          (proc-prop-true l world assignment (+ count 1))
        (let ((r (proc-prop-first-false-ref refs assignment)))
          (if r
              (proc-prop-false r (pf-clause r) world assignment (+ count 1))
            (let ((a (proc-prop-next-atom atoms assignment)))
              (if (not a)
                  (mv nil count)
                (mv-let (pt count)
                  (proc-prop-split clause refs atoms (cons (cons a :t) assignment)
                                   world count)
                  (if (if (not pt) t (proc-stop-p pt))
                      (mv pt count)
                    (mv-let (pf count)
                      (proc-prop-split clause refs atoms (cons (cons a :f) assignment)
                                       world count)
                      (if (if (not pf) t (proc-stop-p pf))
                          (mv pf count)
                        (mv (proc-checked (b-case-merge pt pf a world)) count)))))))))))))

; Whether the lists of atoms XS and YS share an atom.
(defun proc-prop-share-p (xs ys)
  (if (consp xs)
      (if (member-equal (car xs) ys) t (proc-prop-share-p (cdr xs) ys))
    nil))

; The literals of LITERALS whose atoms meet ATOMS, and ATOMS with theirs
; added: (MV KEPT ATOMS).
(defun proc-prop-meet-literals (literals atoms kept)
  (if (consp literals)
      (let ((own (proc-prop-atoms (car literals) nil)))
        (if (or (member-equal (car literals) kept) (not (proc-prop-share-p own atoms)))
            (proc-prop-meet-literals (cdr literals) atoms kept)
          (proc-prop-meet-literals (cdr literals) (proc-prop-atoms-list own atoms)
                                   (append kept (list (car literals))))))
    (mv kept atoms)))

; The references of REFS whose clauses' atoms meet ATOMS, in the same way.
(defun proc-prop-meet-refs (refs atoms kept)
  (if (consp refs)
      (let ((own (proc-prop-atoms-list (pf-clause (car refs)) nil)))
        (if (or (member-equal (car refs) kept) (not (proc-prop-share-p own atoms)))
            (proc-prop-meet-refs (cdr refs) atoms kept)
          (proc-prop-meet-refs (cdr refs) (proc-prop-atoms-list own atoms)
                               (append kept (list (car refs))))))
    (mv kept atoms)))

; The part of the problem that the stated formula, the first literal of
; CLAUSE, reaches through shared atoms: the literals of CLAUSE and the
; references of REFS connected to it, (MV LITERALS REFS ATOMS), found
; again until nothing is added.
(defun proc-prop-reach (clause refs lits krefs atoms n)
  (mv-let (lits2 atoms2) (proc-prop-meet-literals clause atoms lits)
    (mv-let (krefs2 atoms3) (proc-prop-meet-refs refs atoms2 krefs)
      (if (or (zp n) (< 8 (len atoms3)) (and (equal lits2 lits) (equal krefs2 krefs)))
          (mv lits2 krefs2 atoms3)
        (proc-prop-reach clause refs lits2 krefs2 atoms3 (- n 1))))))

; The members of XS that are members of KEPT, in the order of XS.
(defun proc-prop-in-order (xs kept)
  (cond ((atom xs) nil)
        ((member-equal (car xs) kept) (cons (car xs) (proc-prop-in-order (cdr xs) kept)))
        (t (proc-prop-in-order (cdr xs) kept))))

; For a problem of more than 8 atoms: the closure on the part of it that
; the stated formula, the first literal of CLAUSE, reaches through shared
; atoms, from the formula's conclusion when it is an implication, whose
; clause form then stands in its place and is bridged back to it.
; Return (MV RESULT COUNT).
(defun proc-prop-reached (clause refs ctx count)
  (let* ((world (proc-ctx-world ctx))
         (f (car clause))
         (implies-p (k-call-p f 'acl2::implies 2))
         (expanded (if implies-p (append (k-clause-form f) (cdr clause)) clause)))
    (mv-let (lits krefs reached)
      (proc-prop-reach expanded refs (list (car expanded)) nil
                       (proc-prop-atoms (car expanded) nil)
                       (+ (len expanded) (len refs)))
      (if (and (consp clause) (<= (len reached) 8))
          (mv-let (pf count)
            (let* ((lits (proc-prop-in-order expanded lits))
                   (krefs (proc-prop-in-order refs krefs))
                   (atoms (proc-prop-atoms-refs krefs (proc-prop-atoms-list lits nil))))
              (proc-prop-split lits krefs atoms nil world
                               (+ count (len expanded) (len refs))))
            (let ((pf (if (and implies-p pf (not (proc-stop-p pf)))
                          (bridge-literal pf f world)
                        pf)))
              (if (and pf (pf-p pf) (k-included-p (pf-clause pf) clause))
                  (mv pf count)
                (mv (proc-error :bound
                                "propositional closure takes at most 8 atoms; split the step"
                                nil)
                    count))))
        (mv (proc-error :bound
                        "propositional closure takes at most 8 atoms; split the step"
                        nil)
            count)))))

; A proof whose clause is included in CLAUSE, the step's meaning, by
; propositional closure with the clauses of REFS (SPEC.md, section 7.5).
; With more than 8 atoms, the closure is tried, in an extended context
; (SPEC.md, section 7.9), on the part of the problem that the stated
; formula reaches through shared atoms. Return (MV RESULT COUNT).
(defun proc-prop (clause refs ctx count)
  (let ((atoms (proc-prop-atoms-refs refs (proc-prop-atoms-list clause nil))))
    (if (< 8 (len atoms))
        (if (proc-ctx-extended ctx)
            (proc-prop-reached clause refs ctx count)
          (mv (proc-error :bound
                          "propositional closure takes at most 8 atoms; split the step"
                          nil)
              count))
      (mv-let (pf count)
        (proc-prop-split clause refs atoms nil (proc-ctx-world ctx) count)
        (if pf
            (mv pf count)
          (mv (proc-error :justification
                          "the step does not follow propositionally from its references and hypotheses"
                          nil)
              count))))))

; == Congruence (:congruence) ==

; For a ==> link from TI, (EQUAL A B), to TI1, (EQUAL U V): a proof of
; (TI1 (NOT TI)), joining U to V with the rewrite of A into B
; (SPEC.md, section 7.5). Return (MV RESULT COUNT).
(defun proc-congruence (ti ti1 ctx count)
  (if (and (k-call-p ti 'equal 2) (k-call-p ti1 'equal 2))
      (let* ((world (proc-ctx-world ctx))
             (equation (b-hyp-equation ti world)))
        (proc-join (b-refl (cadr ti1) world) '(1 2) (caddr ti1) (list equation)
                   (proc-ctx world (cons ti (proc-ctx-hyps ctx)) (proc-ctx-prev ctx)
                             (cons equation (proc-ctx-rigid ctx))
                             (proc-ctx-extended ctx))
                   count))
    (mv (proc-error :justification ":congruence joins two equations"
                    (list (cons "before" ti) (cons "after" ti1)))
        count)))
