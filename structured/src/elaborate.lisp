; elaborate.lisp: the elaboration of steps and blocks into proofs
; (structured/SPEC.md, sections 6 to 9). Each step's justification is
; run through the builders and the procedures; the step's computed
; clause must be included in its meaning, the clause of its sequent;
; and each block must conclude with its goal. Every failing step is
; reported, after which its stated result is assumed and elaboration
; goes on (SPEC.md, section 13.2).
;
; == Environments ==
;
; An environment is (WORLD HYPS LABELS ASSUMED PREV PROOF PATH):
;
;   WORLD    the world at the statement or local entry being proved;
;   HYPS     the hypotheses in scope, as the procedures take them: the
;            formula of each assume and case, and for an induction
;            hypothesis IH the term IC whose negation (NOT IC) its
;            clause carries (structured/SPEC.md, section 11.4);
;   LABELS   lists (LABEL PROOF FORMULA): a hypothesis's label with a
;            proof of (H ¬H) and H, a step's label with its proof and
;            its stated formula;
;   ASSUMED  the formulas of the assume steps in scope, which a block's
;            conclusion must account for;
;   PREV     the proof of the previous step of the block, or NIL;
;   PROOF    the name of the proof, lemma or termination form;
;   PATH     the reversed list of the step numbers of the enclosing
;            blocks, for reports;
;   SETTINGS (TRACE . TRANSITIVITIES): whether the option trace is on,
;            and the transitivity declarations (R1 R2 R FACT) of the
;            text (structured/SPEC.md, section 8).
;
; A proof that stands for an assumed result, after a failure, is the
; builders' failure (:FAIL "assumed"): builders pass it through, and a
; step whose result is that failure is not reported again.

(in-package "BOYMOO-STRUCTURED")

(program)

(defun el-env (world hyps labels assumed prev proof path settings extended)
  (list world hyps labels assumed prev proof path settings extended))

(defun el-world (env) (nth 0 env))
(defun el-hyps (env) (nth 1 env))
(defun el-labels (env) (nth 2 env))
(defun el-assumed (env) (nth 3 env))
(defun el-prev (env) (nth 4 env))
(defun el-proof (env) (nth 5 env))
(defun el-path (env) (nth 6 env))
(defun el-settings (env) (nth 7 env))
(defun el-trace-p (env) (car (nth 7 env)))
(defun el-transitivities (env) (cdr (nth 7 env)))
(defun el-extended (env) (nth 8 env))

; ENV for the second attempt at a step that failed (SPEC.md, section
; 7.9).
(defun el-with-extended (env)
  (el-env (el-world env) (el-hyps env) (el-labels env) (el-assumed env)
          (el-prev env) (el-proof env) (el-path env) (el-settings env) t))

(defun el-with-prev (env prev)
  (el-env (el-world env) (el-hyps env) (el-labels env) (el-assumed env)
          prev (el-proof env) (el-path env) (el-settings env) (el-extended env)))

(defun el-with-label (env label pf formula)
  (if label
      (el-env (el-world env) (el-hyps env)
              (cons (list label pf formula) (el-labels env))
              (el-assumed env) (el-prev env) (el-proof env) (el-path env)
              (el-settings env) (el-extended env))
    env))

(defun el-with-hyp (env h assumed-p)
  (el-env (el-world env) (append (el-hyps env) (list h)) (el-labels env)
          (if assumed-p (append (el-assumed env) (list h)) (el-assumed env))
          (el-prev env) (el-proof env) (el-path env) (el-settings env)
          (el-extended env)))

(defun el-with-path (env path)
  (el-env (el-world env) (el-hyps env) (el-labels env) (el-assumed env)
          (el-prev env) (el-proof env) path (el-settings env) (el-extended env)))

; The proofs of the labels LABELS, whose variables are the statement's
; own and are never instantiated.
(defun el-label-proofs (labels)
  (if (consp labels)
      (cons (cadr (car labels)) (el-label-proofs (cdr labels)))
    nil))

; The procedures' context, with the previous fact when THEN-P.
(defun el-ctx (env then-p)
  (proc-ctx (el-world env) (el-hyps env) (if then-p (el-prev env) nil)
            (el-label-proofs (el-labels env)) (el-extended env)))

; == Paths and errors ==

; The text of the path PATH, a reversed list of step numbers, joined
; with dots, followed by SUFFIX.
(defun el-path-text (path suffix)
  (if (consp path)
      (concatenate 'string
                   (el-path-text (cdr path) (if (consp (cdr path)) "." ""))
                   (err-integer-text (car path))
                   suffix)
    suffix))

(defun el-label-names (labels)
  (if (consp labels)
      (cons (car (car labels)) (el-label-names (cdr labels)))
    nil))

; The error E, not yet placed, with the step's scope added to its
; details (structured/SPEC.md, section 13.2): the hypotheses in scope
; and the labels in scope. Holes and traces are left as they are.
(defun el-with-scope (e env)
  (if (or (err-context e) (member-eq (err-class e) '(:hole :trace :syntax :name)))
      e
    (list :error (err-class e) (err-where e) (err-message e)
          (append (err-details e)
                  (if (el-hyps env) (list (cons "hypotheses" (el-hyps env))) nil)
                  (if (el-labels env)
                      (list (cons "labels" (reverse (el-label-names (el-labels env)))))
                    nil))
          nil)))

(defun el-all-with-scope (es env)
  (if (consp es)
      (cons (el-with-scope (car es) env) (el-all-with-scope (cdr es) env))
    nil))

; The error E at WHERE in the step of ENV's path, with LABEL.
(defun el-error (e where env label)
  (err-in (err-at (el-with-scope e env) where) (el-proof env)
          (el-path-text (el-path env) "") label))

; The error E of link K of a calc.
(defun el-link-error (e where env k)
  (err-in (err-at (el-with-scope e env) where) (el-proof env)
          (el-path-text (el-path env)
                        (concatenate 'string "/" (err-integer-text k)))
          nil))

; The proof that stands for an assumed result.
(defun el-assumed-proof ()
  (b-fail "assumed" nil))

; Whether X is the proof of an assumed result, or a failure it caused.
(defun el-assumed-p (x)
  (if (pf-fail-p x) (equal (car (cdr x)) "assumed") nil))

; The default's error E, with the details of the error E2 of the
; references used directly when E2 says that a condition was not
; discharged (structured/SPEC.md, section 7.7): the report then names
; the condition's equation and the terms.
(defun el-with-condition (e e2)
  (if (and (err-p e) (err-p e2) (equal (err-class e2) :condition))
      (list :error (err-class e) (err-where e)
            (concatenate 'string (err-message e) "; " (err-message e2))
            (append (err-details e) (err-details e2))
            (err-context e))
    e))

; The result of a procedure or builder as (MV ERROR PROOF): an error is
; passed on; a builder's failure is an internal error, unless it stands
; for an assumed result.
(defun el-result (x)
  (cond ((err-p x) (mv x nil))
        ((el-assumed-p x) (mv nil x))
        ((pf-fail-p x)
         (mv (err-make :justification nil
                       (concatenate 'string "a construction failed: "
                                    (if (stringp (car (cdr x))) (car (cdr x)) ""))
                       (list (cons "data" (cdr (cdr x)))))
             nil))
        (t (mv nil x))))

; == Formulas and clauses ==

; The meaning of the formula F at a step: the clause (F ¬H...) of its
; sequent with the hypotheses in scope.
(defun el-meaning (f env)
  (cons f (k-negate-all (el-hyps env))))

; Whether F is (EQUAL A B).
(defun el-equation-p (f)
  (k-call-p f 'equal 2))

; == References ==

; Whether X is a one-literal clause whose literal is (IMPLIES A C).
(defun el-implies-clause-p (clause)
  (and (consp clause) (null (cdr clause))
       (k-call-p (car clause) 'acl2::implies 2)))

; The key under which the world holds the fact NAME, a symbol or, for
; a ground clause, its lower-case string name (structured/SPEC.md,
; section 7.1), or NIL.
(defun el-fact-key (name world)
  (if (and (or (symbolp name) (stringp name)) (k-fact name world)) name nil))

; Whether NAME names a fact of the world.
(defun el-fact-p (name world)
  (if (el-fact-key name world) t nil))

; The proof of the fact NAME as cited: the clause of its formula.
(defun el-cite (name world)
  (b-cite (el-fact-key name world) world))

; The proof of the fact NAME in clause form: a formula (IMPLIES A C)
; becomes its clause form by the elimination bridge.
(defun el-fact-clause-proof (pf world)
  (if (and (pf-p pf) (el-implies-clause-p (pf-clause pf)))
      (bridge-out pf world)
    pf))

; The single literal of a one-literal clause, or NIL.
(defun el-only-literal (clause)
  (if (and (consp clause) (null (cdr clause))) (car clause) nil))

; The reference REF: (MV ERROR PROOF FPF FORMULA LABEL-P). PROOF proves
; its clause. FPF is a proof whose clause holds FORMULA, the reference's
; formula, among covered literals: for a fact, the fact as cited and its
; one literal; for a label, its proof and the stated formula or
; hypothesis. LABEL-P says whether REF is a label, whose clause is never
; instantiated.
(defun el-ref (ref env)
  (let ((world (el-world env)))
    (cond ((or (symbolp ref) (stringp ref))
           (let ((label (assoc-equal ref (el-labels env))))
             (cond (label (mv nil (cadr label) (cadr label) (caddr label) t))
                   ((el-fact-p ref world)
                    (let ((pf (el-cite ref world)))
                      (mv nil (el-fact-clause-proof pf world) pf
                          (if (pf-p pf) (el-only-literal (pf-clause pf)) nil)
                          nil)))
                   (t (mv (err-make :name nil
                                    (concatenate 'string "no fact or label is named "
                                                 (err-datum-text ref))
                                    nil)
                          nil nil nil nil)))))
          (t
           (let ((name (cadr ref))
                 (bindings (caddr ref)))
             (cond ((assoc-equal name (el-labels env))
                    (mv (err-make :name nil
                                  (concatenate 'string "the label "
                                               (err-symbol-text name)
                                               " cannot be instantiated")
                                  nil)
                        nil nil nil nil))
                   ((el-fact-p name world)
                    (let* ((pf (el-cite name world))
                           (fpf (b-instance pf bindings world)))
                      (mv nil
                          (b-instance (el-fact-clause-proof pf world) bindings world)
                          fpf
                          (if (pf-p fpf) (el-only-literal (pf-clause fpf)) nil)
                          nil)))
                   (t (mv (err-make :name nil
                                    (concatenate 'string "no fact is named "
                                                 (err-datum-text name))
                                    nil)
                          nil nil nil nil))))))))

; The proofs of the references REFS in clause form: (MV ERROR PROOFS).
(defun el-refs (refs env)
  (if (consp refs)
      (mv-let (err pf fpf formula label-p)
        (el-ref (car refs) env)
        (declare (ignore fpf formula label-p))
        (if err
            (mv err nil)
          (mv-let (err rest)
            (el-refs (cdr refs) env)
            (if err (mv err nil) (mv nil (cons pf rest))))))
    (mv nil nil)))

; The proofs of the references REFS as cited: a fact's formula, not its
; clause form (MV ERROR PROOFS).
(defun el-refs-cited (refs env)
  (if (consp refs)
      (mv-let (err pf fpf formula label-p)
        (el-ref (car refs) env)
        (declare (ignore pf formula label-p))
        (if err
            (mv err nil)
          (mv-let (err rest)
            (el-refs-cited (cdr refs) env)
            (if err (mv err nil) (mv nil (cons fpf rest))))))
    (mv nil nil)))

; Whether one of the proofs PFS stands for an assumed result: a step
; that uses it is not reported again.
(defun el-some-assumed-p (pfs)
  (if (consp pfs)
      (if (el-assumed-p (car pfs)) t (el-some-assumed-p (cdr pfs)))
    nil))

; The name of a reference, a symbol or the name of an instance.
(defun el-ref-name (ref)
  (if (consp ref) (cadr ref) ref))

; The references among REFS that name definitions, and the others:
; (MV DEFINITIONS OTHERS).
(defun el-split-definitions (refs world labels)
  (if (consp refs)
      (mv-let (defs others)
        (el-split-definitions (cdr refs) world labels)
        (if (and (symbolp (car refs))
                 (not (assoc-equal (car refs) labels))
                 (k-definition (car refs) world))
            (mv (cons (car refs) defs) others)
          (mv defs (cons (car refs) others))))
    (mv nil nil)))

; == Hypotheses ==

; A proof of (H ¬H) for the hypothesis H: an instance of SP-XM.
; For an implication H, the clause form of H followed by ¬H
; (structured/SPEC.md, section 7.1).
(defun el-hyp-proof (h world)
  (cond ((k-not-p h)
         (b-instance (b-prelude 'acl2::sp-xm world) (list (cons 'acl2::x (cadr h)))
                     world))
        ((k-call-p h 'acl2::implies 2)
         (bridge-unfold (b-hyp-equation h world) h world))
        (t (b-hyp-equation h world))))

; Whether NAME is a reserved word of the language (structured/SPEC.md,
; section 3).
(defun el-reserved-p (name)
  (if (member-equal name '("IN-PACKAGE" "DEFINE" "LEMMA" "PROOF" "TERMINATION"
                           "TRANSITIVITY" "ASSUME" "ABBREV" "OBTAIN" "HAVE"
                           "HENCE" "SHOW" "THUS" "CALC" "CASES" "CASE" "INDUCT"
                           "=" "==>" "<==" "<" "<="))
      t
    nil))

; The error, or NIL, for LABEL as a new label in ENV: a label may not
; be a reserved word or repeat a label in scope. A label that is also
; the name of a fact hides the fact in its scope (SPEC.md, section 3).
(defun el-check-label (label env)
  (cond ((null label) nil)
        ((el-reserved-p (k-symbol-name label))
         (err-make :name nil
                   (concatenate 'string "the label " (err-symbol-text label)
                                " is a reserved word")
                   nil))
        ((assoc-equal label (el-labels env))
         (err-make :name nil
                   (concatenate 'string "the label " (err-symbol-text label)
                                " is already in scope")
                   nil))
        (t nil)))

; == Equation steps and procedures ==

; The arguments of a procedure that transforms one term into another,
; for the justification JUST: (MV ERROR KIND DEFINITIONS REFS).
(defun el-transform-args (just env)
  (cond ((null just)
         (mv (err-make :justification nil
                       "the step has no :by; a default justification is not part of this version of the language"
                       nil)
             nil nil nil))
        ((equal (car just) :refs)
         (mv-let (err refs)
           (el-refs (cdr just) env)
           (mv err :rewrite nil refs)))
        ((equal (car just) :proc)
         (let ((name (cadr just))
               (options (cadddr just)))
           (cond ((member-eq name '(:rewrite :rewrite* :eval))
                  (mv-let (err refs)
                    (el-refs (caddr just) env)
                    (mv err name nil refs)))
                 ((equal name :open)
                  (mv-let (err refs)
                    (el-refs (cdr (assoc-eq :then options)) env)
                    (mv err :open (caddr just) refs)))
                 (t (mv (err-make :justification nil
                                  (concatenate 'string "the procedure "
                                               (err-symbol-text name)
                                               " does not join two terms")
                                  nil)
                        nil nil nil)))))
        (t (mv (err-make :justification nil
                         "this justification does not join two terms" nil)
               nil nil nil))))

; The mode of the procedure KIND with the definitions DEFS and the
; references REFS, opening again when JUST is (:OPEN ... :REPEAT).
(defun el-mode (kind defs refs just)
  (let ((mode (proc-mode kind defs refs)))
    (if (and (equal (car just) :proc)
             (equal kind :open)
             (cdr (assoc-eq :repeat (cadddr just))))
        (proc-mode-set mode 5 t)
      mode)))

; SUBJECT with the term at PATH turned into B by the justification
; JUST: (MV ERROR PROOF). With no hint, or references only, the default
; justification of a chain link (structured/SPEC.md, section 7.7);
; with a named procedure, that procedure.
(defun el-transform-once (subject path b just env then-p)
  (if (or (null just) (equal (car just) :refs))
      (mv-let (err refs)
        (el-refs (if just (cdr just) nil) env)
        (cond (err (mv err nil))
              ((or (el-some-assumed-p refs)
                   (and then-p (el-assumed-p (el-prev env))))
               (mv nil (el-assumed-proof)))
              (t (mv-let (result procedure count)
                   (dflt-link subject path b refs 5 (el-ctx env then-p) 0)
                   (declare (ignore procedure count))
                   (mv-let (err pf)
                     (el-result result)
                     (if (and err (consp refs) (not (equal (err-class err) :bound)))
                         ; The reference rule of structured/SPEC.md,
                         ; section 7.3, which the default must not weaken.
                         (mv-let (result count)
                           (proc-transform subject path b :rewrite nil refs
                                           (el-ctx env then-p) 0)
                           (declare (ignore count))
                           (mv-let (err2 pf2)
                             (el-result result)
                             (if err2 (mv (el-with-condition err err2) nil) (mv nil pf2))))
                       (mv err pf)))))))
    (mv-let (err kind defs refs)
      (el-transform-args just env)
      (cond (err (mv err nil))
            ((or (el-some-assumed-p refs)
                 (and then-p (el-assumed-p (el-prev env))))
             (mv nil (el-assumed-proof)))
            (t (mv-let (result count)
                 (proc-transform-mode subject path b (el-mode kind defs refs just)
                                      (el-ctx env then-p) 0)
                 (declare (ignore count))
                 (el-result result)))))))

; Whether a step or link that failed with the error ERR is attempted
; again, extended (structured/SPEC.md, section 7.9).
(defun el-retry-p (err env)
  (and err
       (not (el-extended env))
       (member-eq (err-class err) '(:justification :condition :bound :fit))))

(defun el-transform (subject path b just env then-p)
  (mv-let (err pf) (el-transform-once subject path b just env then-p)
    (if (el-retry-p err env)
        (mv-let (err2 pf2)
          (el-transform-once subject path b just (el-with-extended env) then-p)
          (if err2 (mv err pf) (mv nil pf2)))
      (mv err pf))))

; The step that states F by the default justification with the
; references REFS (structured/SPEC.md, section 7.7): (MV ERRORS PROOF).
(defun el-default-step (f refs env then-p)
  (mv-let (err pfs)
    (el-refs refs env)
    (cond (err (mv (list err) nil))
          ((or (el-some-assumed-p pfs)
               (and then-p (el-assumed-p (el-prev env))))
           (mv nil (el-assumed-proof)))
          (t (mv-let (result procedure count)
               (dflt-justify f (el-meaning f env) pfs 5 (el-ctx env then-p) 0)
               (declare (ignore procedure count))
               (mv-let (err pf)
                 (el-result result)
                 (if (and err (not (equal (err-class err) :bound)))
                     ; A fact stated as an implication is used in clause
                     ; form above; a rewritten fact needs its formula.
                     (mv-let (ferr fpfs)
                       (el-refs-cited refs env)
                       (if (or ferr (equal fpfs pfs))
                           (mv (list err) nil)
                         (mv-let (result procedure count)
                           (dflt-justify f (el-meaning f env) fpfs 5
                                         (el-ctx env then-p) 0)
                           (declare (ignore procedure count))
                           (mv-let (err2 pf2)
                             (el-result result)
                             (if err2 (mv (list err) nil) (mv nil pf2))))))
                   (mv (if err (list err) nil) pf))))))))

; == Steps by references (SPEC.md, section 7.4) ==

; BINDINGS extended so that each literal of LITS matches the first
; literal of TARGET that it matches under the bindings so far, or
; :NO-MATCH.
(defun el-match-first (lit target bindings)
  (if (consp target)
      (let ((b (k-match lit (car target) bindings)))
        (if (equal b :no-match)
            (el-match-first lit (cdr target) bindings)
          b))
    :no-match))

(defun el-match-literals (lits target bindings)
  (if (consp lits)
      (if (equal (car lits) ''nil)
          (el-match-literals (cdr lits) target bindings)
        (let ((b (el-match-first (car lits) target bindings)))
          (if (equal b :no-match)
              :no-match
            (el-match-literals (cdr lits) target b))))
    bindings))

; Way 1, instance: the base BASE instantiated by matching its literals
; against the meaning M, or NIL.
(defun el-way-instance (base label-p m world)
  (if label-p
      (if (k-included-p (pf-clause base) m) base nil)
    (let ((bindings (el-match-literals (pf-clause base) m nil)))
      (if (equal bindings :no-match)
          nil
        (let ((pf (b-instance base bindings world)))
          (if (and (pf-p pf) (k-included-p (pf-clause pf) m)) pf nil))))))

; The literals of CLAUSE other than the one at position I.
(defun el-remove-at (i clause)
  (if (consp clause)
      (if (equal i 1)
          (cdr clause)
        (cons (car clause) (el-remove-at (- i 1) (cdr clause))))
    nil))

; Way 2, modus ponens: the first literal of BASE that matches F gives a
; substitution; the other literals must be covered or cut away by
; SOURCES, the other references and the previous fact. Return the proof
; or NIL.
(defun el-way-mp-from (base label-p lits i f sources ctx world)
  (if (consp lits)
      (let ((bindings (k-match (car lits) f nil)))
        (if (or (equal bindings :no-match)
                (and label-p
                     (not (equal (k-subst-clause (pf-clause base) bindings)
                                 (pf-clause base)))))
            (el-way-mp-from base label-p (cdr lits) (+ i 1) f sources ctx world)
          (mv-let (bindings evidences count)
            (proc-discharge-plan (el-remove-at i (pf-clause base)) bindings
                                 sources ctx nil 0)
            (declare (ignore count))
            (if (equal bindings :no-match)
                nil
              (let ((pf (proc-cut-evidences (b-instance base bindings world)
                                            evidences world (proc-ctx-extended ctx))))
                (if (pf-p pf) pf nil))))))
    nil))

; PF with its literal I opened while it is a call of one of the
; definitions DEFS, at most LEFT times (each listed definition once,
; as the opening normal form allows), so that the loop always ends.
(defun el-open-top (pf i defs left world)
  (let ((f1 (nth (- i 1) (pf-clause pf))))
    (if (and (< 0 left) (consp f1) (symbolp (car f1)) (member-equal (car f1) defs))
        (let ((opened (b-open pf (list i) world)))
          (if (pf-p opened)
              (el-open-top opened i (remove-equal (car f1) defs) (- left 1) world)
            pf))
      pf)))

; PF with its literal L, a conjunction holding the conjunct F, reduced
; to F by cuts with SP-AND-L and SP-AND-R; NIL when F is no conjunct.
(defun el-extract-conjunct (pf l f world)
  (cond ((equal l f) pf)
        ((k-and-p l)
         (let ((a (cadr l))
               (b (caddr l)))
           (let ((left (el-extract-conjunct
                        (b-resolve pf l
                                   (b-instance (b-prelude 'acl2::sp-and-l world)
                                               (list (cons 'acl2::x a)
                                                     (cons 'acl2::y b))
                                               world)
                                   (k-not l) world)
                        a f world)))
             (if (and left (pf-p left))
                 left
               (let ((right (el-extract-conjunct
                             (b-resolve pf l
                                        (b-instance (b-prelude 'acl2::sp-and-r world)
                                                    (list (cons 'acl2::x a)
                                                          (cons 'acl2::y b))
                                                    world)
                                        (k-not l) world)
                             b f world)))
                 (if (and right (pf-p right)) right nil))))))
        (t nil)))

; Way 3, conjunct: F is a conjunct of FORMULA, the literal of FPF, after
; opening the definitions DEFS at its top and putting the result in
; opening normal form, which reduces its LAMBDA applications and decides
; its decided IF tests (structured/SPEC.md, section 7.4). Return the
; proof or NIL.
(defun el-way-conjunct (fpf formula f defs ctx world)
  (if (and formula (pf-p fpf))
      (let ((i (k-position formula (pf-clause fpf))))
        (cond ((not i) nil)
              ((consp defs)
               (let ((opened (el-open-top fpf i defs (len defs) world)))
                 (if (pf-p opened)
                     (mv-let (normal flag count)
                       (proc-nf opened (list i) (proc-orig) (proc-mode :open nil nil)
                                ctx 0)
                       (declare (ignore flag count))
                       (let ((pf (if (pf-p normal) normal opened)))
                         (el-extract-conjunct pf (nth (- i 1) (pf-clause pf)) f
                                              world)))
                   nil)))
              (t (el-extract-conjunct fpf formula f world))))
    nil))

; Way 4, rewritten fact: FORMULA, the literal of FPF, and F have equal
; opening normal forms with the definitions DEFS and the references
; OTHERS. Return (MV ERROR PROOF).
(defun el-way-rewritten (fpf formula f defs others env then-p)
  (if (and formula (pf-p fpf))
      (let ((i (k-position formula (pf-clause fpf))))
        (mv-let (err refs)
          (el-refs others env)
          (if err
              (mv err nil)
            (mv-let (result count)
              (proc-transform fpf (list i) f :open defs refs (el-ctx env then-p) 0)
              (declare (ignore count))
              (el-result result)))))
    (mv (err-make :justification nil
                  "no way of instance, modus ponens, conjunct or rewritten fact justifies the step"
                  nil)
        nil)))

; A step that states F justified by the references REFS, a nonempty
; list, as SPEC.md, section 7.4, prescribes: (MV ERROR PROOF).
(defun el-reference-step (f refs env then-p)
  (mv-let (err base fpf formula label-p)
    (el-ref (car refs) env)
    (cond
     (err (mv err nil))
     ((el-assumed-p base) (mv nil base))
     ((pf-fail-p base) (el-result base))
     (t
      (let* ((world (el-world env))
             (m (el-meaning f env))
             (ctx (el-ctx env then-p))
             (pf (el-way-instance base label-p m world)))
        (if pf
            (mv nil pf)
          (mv-let (err rest)
            (el-refs (cdr refs) env)
            (if (or err (el-some-assumed-p rest) (and then-p (el-assumed-p (el-prev env))))
                (mv err (if err nil (el-assumed-proof)))
              (let ((pf (el-way-mp-from base label-p (pf-clause base) 1 f
                                        (append rest
                                                (list (if then-p (el-prev env) nil)))
                                        ctx world)))
                (if pf
                    (mv nil pf)
                  (mv-let (defs others)
                    (el-split-definitions (cdr refs) world (el-labels env))
                    (let ((pf (el-way-conjunct fpf formula f defs ctx world)))
                      (if pf
                          (mv nil pf)
                        (el-way-rewritten fpf formula f defs others env
                                          then-p))))))))))))))

; == The fit of a step ==

; PF with the negation of each conjunction among the hypotheses made
; from the negations of its conjuncts that PF holds.
(defun el-lift-conjuncts (pf hyps world)
  (if (consp hyps)
      (el-lift-conjuncts (if (k-and-p (car hyps))
                             (bridge-hypothesis pf (car hyps) world)
                           pf)
                         (cdr hyps) world)
    pf))

; PF made to fit the clause CLAUSE with the negated hypotheses in scope:
; (MV ERRORS PROOF), the error of class :FIT when its clause has a
; literal outside that meaning.
(defun el-fit-clause (pf clause env)
  (if (or (el-assumed-p pf) (not (pf-p pf)))
      (mv nil pf)
    (let ((m (append clause (k-negate-all (el-hyps env)))))
      (if (k-included-p (pf-clause pf) m)
          (mv nil pf)
        (let ((lifted (el-lift-conjuncts pf (el-hyps env) (el-world env))))
          (if (and (pf-p lifted) (k-included-p (pf-clause lifted) m))
              (mv nil lifted)
            (mv (list (err-make :fit nil
                                "the step's clause has a literal outside its meaning"
                                (list (cons "clause" (pf-clause pf))
                                      (cons "meaning" m))))
                nil)))))))

; PF made to fit the meaning of the stated formula F.
(defun el-fit (pf f env)
  (el-fit-clause pf (list f) env))

; == Chains (SPEC.md, section 8) ==

; The relation of a chain whose links are LINKS: "=" when all are "=",
; else the first other relation.
(defun el-chain-relation (links)
  (cond ((atom links) "=")
        ((equal (car (car links)) "=") (el-chain-relation (cdr links)))
        (t (car (car links)))))

; == Drafts: the term ? after a chain relation (SPEC.md, section 12.3) ==

; Whether TERM is the hole ? of a draft.
(defun el-hole-term-p (term)
  (and (symbolp term) term (equal (k-symbol-name term) "?")))

(mutual-recursion
; The argument paths of the subterms of TERM, outside quoted constants
; and lambda bodies, in pre-order, onto ACC in reverse; PATH reversed.
(defun el-subterm-paths (term path acc)
  (let ((acc (cons (reverse path) acc)))
    (if (or (atom term) (k-quoted-p term))
        acc
      (el-subterm-paths-args (cdr term) 1 path acc))))

(defun el-subterm-paths-args (args n path acc)
  (if (consp args)
      (el-subterm-paths-args (cdr args) (+ n 1) path
                             (el-subterm-paths (car args) (cons n path) acc))
    acc))
)

; The position, from N, of the first literal (EQUAL L R) of CLAUSE.
(defun el-first-equation (clause n)
  (if (consp clause)
      (if (k-call-p (car clause) 'equal 2) n (el-first-equation (cdr clause) (+ n 1)))
    nil))

; The first equation (PROOF . INDEX) of the proofs PFS, each its first
; literal (EQUAL L R), whose left side L matches TERM, or NIL.
(defun el-matching-equation (term pfs)
  (if (consp pfs)
      (let* ((clause (if (pf-p (car pfs)) (pf-clause (car pfs)) nil))
             (i (el-first-equation clause 1)))
        (if (and i (not (equal (k-match (cadr (nth (- i 1) clause)) term nil)
                               :no-match)))
            (cons (car pfs) i)
          (el-matching-equation term (cdr pfs))))
    nil))

; The paths among PATHS of TERM's subterms that an equation of PFS
; matches.
(defun el-matching-places (term paths pfs)
  (if (consp paths)
      (if (el-matching-equation (k-subterm term (car paths)) pfs)
          (cons (car paths) (el-matching-places term (cdr paths) pfs))
        (el-matching-places term (cdr paths) pfs))
    nil))

; SUBJECT rewritten at each argument path PLACES under (1 2), from the
; last: each with the equation of PFS that matches there.
(defun el-rewrite-places (subject places pfs world)
  (if (consp places)
      (let* ((path (append '(1 2) (car places)))
             (eq (el-matching-equation (k-at (pf-clause subject) path) pfs)))
        (el-rewrite-places (if eq
                               (b-rewrite (car eq) (cdr eq) subject path nil world)
                             subject)
                           (cdr places) pfs world))
    subject))

(defun el-subterms-at (term paths)
  (if (consp paths)
      (cons (k-subterm term (car paths)) (el-subterms-at term (cdr paths)))
    nil))

; The draft link from the proof SUBJECT of (EQUAL T0 TI) by JUST with the
; term after it written ?: (MV ERROR PROOF), PROOF holding the term the
; justification reaches. A rewrite applies at every place of TI that an
; equation's left side matches; more than one place is ambiguous unless
; the justification says :all. The normal-form procedures give the
; normal form of TI.
(defun el-draft-link (subject ti just env then-p)
  (mv-let (err kind defs refs)
    (el-transform-args just env)
    (cond
     (err (mv err nil))
     ((equal kind :rewrite)
      (let* ((places (el-matching-places ti (reverse (el-subterm-paths ti nil nil)) refs))
             (all (and (equal (car just) :proc)
                       (assoc-eq :all (cadddr just)))))
        (cond ((null places)
               (mv (err-make :justification nil
                             "no equation of the references matches a subterm"
                             (list (cons "term" ti)))
                   nil))
              ((and (consp (cdr places)) (not all))
               (mv (err-make :ambiguous nil
                             "the equations match several places; write the term, or end the hint with :all"
                             (list (cons "places" (el-subterms-at ti places))))
                   nil))
              (t (el-result (el-rewrite-places subject (reverse places) refs
                                               (el-world env)))))))
     (t (mv-let (pf flag count)
          (proc-nf subject '(1 2) (proc-orig) (el-mode kind defs refs just)
                   (el-ctx env then-p) 0)
          (declare (ignore flag count))
          (el-result pf))))))

; The links of an equality chain from the proof SUBJECT of (EQUAL T0 TI)
; and the term TI: (MV ERRORS PROOF). After a failed link the chain's
; result is assumed, and each later link is checked from its own term.
; A link whose term is ? is a hole: it is reported with the term its
; justification reaches, from which the next link goes on.
(defun el-calc-equal (subject ti links k env then-p errs)
  (if (consp links)
      (let* ((link (car links))
             (just (cadr link))
             (term (caddr link))
             (pos (cadddr link))
             (broken (el-assumed-p subject))
             (start (if broken (b-refl ti (el-world env)) subject)))
        (if (el-hole-term-p term)
            (mv-let (err pf)
              (el-draft-link start ti just env then-p)
              (let ((reached (if err nil (k-at (pf-clause pf) '(1 2)))))
                (el-calc-equal (el-assumed-proof)
                               (if err ti reached)
                               (cdr links) (+ k 1) env then-p
                               (cons (el-link-error
                                      (or err
                                          (err-make :hole nil
                                                    "the draft's term ? is the term below"
                                                    (list (cons "term" reached))))
                                      pos env k)
                                     errs))))
          (mv-let (err pf)
            ; The previous fact of a link (structured/SPEC.md, 7.7): for
            ; the first, the block's previous step; for the others, the
            ; chain so far; never a result assumed after a failure.
            (let* ((prev (if (equal k 1) (el-prev env) (if broken nil subject)))
                   (prev (if (el-assumed-p prev) nil prev)))
              (el-transform start '(1 2) term just (el-with-prev env prev)
                            (if prev t nil)))
            (el-calc-equal (cond (broken subject)
                                 (err (el-assumed-proof))
                                 (t pf))
                           term (cdr links) (+ k 1) env then-p
                           (if err (cons (el-link-error err pos env k) errs) errs)))))
    (mv (reverse errs) subject)))

; Whether every link of LINKS has the relation "=" or REL.
(defun el-links-only-p (links rel)
  (if (consp links)
      (if (member-equal (car (car links)) (list "=" rel))
          (el-links-only-p (cdr links) rel)
        nil)
    t))

; The proof of the link from the formula TI to TI1 of relation REL,
; "==>" or "<==", justified by JUST: for "==>" a proof of
; (TI1 ¬TI), by :congruence or by references with TI as one more
; hypothesis (structured/SPEC.md, section 8); for "<==" a proof of
; (TI ¬TI1) in the same way. (MV ERROR PROOF).
(defun el-implication-link (ti ti1 rel just env)
  (let ((from (if (equal rel "==>") ti ti1))
        (to (if (equal rel "==>") ti1 ti)))
    (cond ((and (consp just) (equal (car just) :proc) (equal (cadr just) :congruence))
           (mv-let (result count)
             (proc-congruence from to (el-ctx env nil) 0)
             (declare (ignore count))
             (el-result result)))
          ((and (consp just) (equal (car just) :refs) (consp (cdr just)))
           (el-reference-step to (cdr just) (el-with-hyp env from nil) nil))
          (t (mv (err-make :justification nil
                           "an implication link is justified by references or (:congruence)"
                           nil)
                 nil)))))

; The links of an implication chain of direction REL from the proof
; SUBJECT, whose clause holds the literal CUR for the chain's last
; formula TI (TI itself for "==>", its negation for "<=="):
; (MV ERRORS PROOF). An "=" link rewrites TI; an implication link is
; cut against the proof so far.
(defun el-calc-implies (subject cur ti links k rel env errs)
  (if (consp links)
      (let* ((link (car links))
             (lrel (car link))
             (just (cadr link))
             (term (caddr link))
             (pos (cadddr link))
             (world (el-world env))
             (broken (el-assumed-p subject))
             (next (if (equal rel "==>") term (k-negate term))))
        (mv-let (err pf)
          (cond (broken (mv nil subject))
                ((equal lrel "=")
                 (let ((i (k-position cur (pf-clause subject))))
                   (if (equal rel "==>")
                       (el-transform subject (list i) term just env nil)
                     (if (k-not-p cur)
                         (el-transform subject (list i 1) term just env nil)
                       (mv (err-make :justification nil
                                     "an = link after a negated formula in a <== chain is not supported"
                                     nil)
                           nil)))))
                (t (mv-let (err lp)
                     (el-implication-link ti term lrel just env)
                     (cond (err (mv err nil))
                           ((el-assumed-p lp) (mv nil lp))
                           (t (el-result
                               (if (equal rel "==>")
                                   (b-resolve subject cur lp (k-negate ti) world)
                                 (b-resolve subject cur lp ti world))))))))
          (el-calc-implies (if err (el-assumed-proof) pf) next term (cdr links)
                           (+ k 1) rel env
                           (if err (cons (el-link-error err pos env k) errs) errs))))
    (mv (reverse errs) subject)))

; == Order chains ==

; Whether every link of LINKS has the relation "=", "<" or "<=".
(defun el-order-links-p (links)
  (if (consp links)
      (if (member-equal (car (car links)) '("=" "<" "<="))
          (el-order-links-p (cdr links))
        nil)
    t))

; The formula (REL A B) as the language translates it: (EQUAL A B),
; (< A B), and for "<=" (NOT (< B A)).
(defun el-relation-formula (rel a b)
  (cond ((equal rel "=") (k-equal a b))
        ((equal rel "<") (list '< a b))
        (t (k-not (list '< b a)))))

; The argument path of A (SIDE 1) or B (SIDE 2) in (REL A B).
(defun el-relation-path (rel side)
  (if (equal rel "<=")
      (if (equal side 1) '(1 2) '(1 1))
    (list side)))

; The declaration (R1 R2 R FACT) of TRANSITIVITIES for R1 and R2, or NIL.
(defun el-find-transitivity (r1 r2 transitivities)
  (if (consp transitivities)
      (if (and (equal (car (car transitivities)) r1)
               (equal (cadr (car transitivities)) r2))
          (car transitivities)
        (el-find-transitivity r1 r2 (cdr transitivities)))
    nil))

; The links of an order chain from SUBJECT, whose clause holds
; (REL T0 TI): (MV ERRORS PROOF REL2), REL2 the relation of the whole
; chain. An "=" link rewrites TI in place; an order link R is proved as
; a step stating (R TI TI+1) by the default justification with its
; references, then composed with the chain: after an "=" chain, by
; rewriting TI to T0 in the link; after an order chain, by the fact of
; the transitivity declaration for the two relations, whose clause form
; is ((R' X Z) ¬(REL X Y) ¬(R Y Z)) (structured/SPEC.md, section 8).
(defun el-calc-order (subject rel first-term ti links k env errs)
  (if (consp links)
      (let* ((link (car links))
             (lrel (car link))
             (just (cadr link))
             (term (caddr link))
             (pos (cadddr link))
             (world (el-world env))
             (broken (el-assumed-p subject))
             (lit (el-relation-formula rel first-term ti))
             (i (if broken nil (k-position lit (pf-clause subject))))
             (prev (if (or broken (equal k 1)) nil subject)))
        (mv-let (err pf rel2)
          (cond
           (broken (mv nil subject rel))
           ((equal lrel "=")
            (mv-let (err pf)
              (el-transform subject (cons i (el-relation-path rel 2)) term just
                            (el-with-prev env prev) (if prev t nil))
              (mv err pf rel)))
           ((not (or (null just) (equal (car just) :refs)))
            (mv (err-make :justification nil
                          "an order link is justified by references" nil)
                nil rel))
           (t
            (mv-let (lerrs lp)
              (el-default-step (el-relation-formula lrel ti term)
                               (if just (cdr just) nil)
                               (el-with-prev env prev) (if prev t nil))
              (let ((j (if (and (not lerrs) (pf-p lp))
                           (k-position (el-relation-formula lrel ti term) (pf-clause lp))
                         nil)))
                (cond
                 (lerrs (mv (car lerrs) nil rel))
                 ((el-assumed-p lp) (mv nil lp lrel))
                 ((equal rel "=")
                  (if (equal first-term ti)
                      (mv nil lp lrel)
                    (mv-let (err pf)
                      (el-result (b-rewrite subject i lp
                                            (cons j (el-relation-path lrel 1)) t world))
                      (mv err pf lrel))))
                 (t
                  (let ((decl (el-find-transitivity rel lrel (el-transitivities env))))
                    (if (not decl)
                        (mv (err-make :justification nil
                                      (concatenate 'string "no transitivity declaration composes "
                                                   rel " with " lrel)
                                      nil)
                            nil rel)
                      (mv-let (err fact fpf formula label-p)
                        (el-ref (cadddr decl) env)
                        (declare (ignore fpf formula label-p))
                        (if err
                            (mv err nil rel)
                          (mv-let (err pf)
                            (el-result (b-cut (b-cut fact 2 subject i world) 2 lp j world))
                            (mv err pf (caddr decl)))))))))))))
          (el-calc-order (if err (el-assumed-proof) pf)
                         (if err rel rel2) first-term term (cdr links) (+ k 1) env
                         (if err (cons (el-link-error err pos env k) errs) errs))))
    (mv (reverse errs) subject rel)))

; The chain (T0 LINKS): (MV ERRORS PROOF FORMULA CLAUSE), FORMULA being
; the formula the chain states and CLAUSE its clause: ((EQUAL T0 TN))
; for "=", (TN ¬T0) for "==>" and (T0 ¬TN) for "<==", ((R T0 TN)) for
; an order chain of relation R.
(defun el-calc (t0 links env then-p)
  (let ((rel (el-chain-relation links))
        (tn (caddr (car (last links))))
        (world (el-world env)))
    (cond
     ((equal rel "=")
      (mv-let (errs pf)
        (el-calc-equal (b-refl t0 world) t0 links 1 env then-p nil)
        (mv errs pf (k-equal t0 tn) (list (k-equal t0 tn)))))
     ((and (member-equal rel '("==>" "<==")) (el-links-only-p links rel))
      (mv-let (errs pf)
        (el-calc-implies (el-hyp-proof t0 world)
                         (if (equal rel "==>") t0 (k-negate t0))
                         t0 links 1 rel env nil)
        (if (equal rel "==>")
            (mv errs pf (k-implies t0 tn) (list tn (k-negate t0)))
          (mv errs pf (k-implies tn t0) (list t0 (k-negate tn))))))
     ((el-order-links-p links)
      (mv-let (errs pf rel2)
        (el-calc-order (b-refl t0 world) "=" t0 t0 links 1 env nil)
        (let ((formula (el-relation-formula rel2 t0 tn)))
          (mv errs pf formula (list formula)))))
     (t (mv (list (err-make :justification nil
                            "a chain mixes ==> or <== with other relations"
                            nil))
            nil nil nil)))))

; The result of a builder as (MV ERRORS PROOF), ERRORS a list.
(defun el-result-list (x)
  (mv-let (err pf)
    (el-result x)
    (mv (if err (list err) nil) pf)))

; From PF, whose clause holds (EQUAL F C) for a quoted constant C other
; than 'NIL, a proof with F in its place: (EQUAL F C) rewrites C, right
; to left, in a clause that holds C: SP-TRUE, ('T), for C = 'T, and
; otherwise the ground clause "non-nil-true", ((EQUAL X 'NIL) X), with X
; the constant, whose first literal rule 7 computes to 'NIL, which
; inclusion ignores (structured/SPEC.md, section 7).
(defun el-from-constant-equation (pf f c world)
  (let* ((base (if (equal c ''t)
                   (b-prelude 'acl2::sp-true world)
                 (b-compute-at (b-instance (b-cite "non-nil-true" world)
                                           (list (cons 'acl2::x c)) world)
                               '(1) world)))
         (i (k-position (k-equal f c) (pf-clause pf)))
         (j (if (pf-p base) (k-position c (pf-clause base)) nil)))
    (if (and i j)
        (b-rewrite pf i base (list j) t world)
      (b-fail "the chain's equation with a constant is absent" (list f c)))))

; Whether every reference of REFS is an :instance.
(defun el-all-instances-p (refs)
  (if (consp refs)
      (if (consp (car refs)) (el-all-instances-p (cdr refs)) nil)
    t))

; The step that states F justified by the instances REFS: for an
; equation, (:rewrite REFS) first; otherwise, or when that fails, the
; ways of structured/SPEC.md, section 7.4. (MV ERRORS PROOF).
(defun el-instance-step (f refs env then-p)
  (mv-let (err pfs)
    (el-refs refs env)
    (cond
     (err (mv (list err) nil))
     ((el-equation-p f)
      (mv-let (result count)
        (proc-transform (b-refl (cadr f) (el-world env)) '(1 2) (caddr f)
                        :rewrite nil pfs (el-ctx env then-p) 0)
        (declare (ignore count))
        (mv-let (err pf)
          (el-result result)
          (if err
              (mv-let (err2 pf2)
                (el-reference-step f refs env then-p)
                (if err2 (mv (list err) nil) (mv nil pf2)))
            (mv nil pf)))))
     (t (mv-let (err pf)
          (el-reference-step f refs env then-p)
          (mv (if err (list err) nil) pf))))))

; == Justifying a stated formula ==

; The step that states F justified by JUST: (MV ERRORS PROOF).
(defun el-justify-once (f just env then-p)
  (cond
   ((and just (equal (car just) :refs) (consp (cdr just))
         (el-all-instances-p (cdr just)))
    ; Instances only: the reference rule of structured/SPEC.md, sections
    ; 7.3 and 7.4.
    (el-instance-step f (cdr just) env then-p))
   ((or (null just) (equal (car just) :refs))
    ; No :by, or references only: the default justification
    ; (structured/SPEC.md, section 7.7); when it fails, the reference
    ; rule of sections 7.3 and 7.4, which the default must not weaken.
    (mv-let (errs pf)
      (el-default-step f (if just (cdr just) nil) env then-p)
      (if (and errs (consp (cdr just))
               (not (member-eq (err-class (car errs)) '(:bound :name))))
          (mv-let (errs2 pf2)
            (el-instance-step f (cdr just) env then-p)
            (if errs2
                (mv (cons (el-with-condition (car errs) (car errs2)) (cdr errs)) pf)
              (mv nil pf2)))
        (mv errs pf))))
   ((equal (car just) :gap)
    ; A hole's proof is ((NOT F) F), from SP-XM; the steps after it carry
    ; (NOT F), and the statement is skipped (structured/SPEC.md, 12.3).
    (mv (list (err-make :hole nil "a hole; the clause to prove is below"
                        (list (cons "clause" (el-meaning f env)))))
        (b-hyp-equation f (el-world env))))
   ((equal (car just) :calc)
    (mv-let (errs pf formula clause)
      (el-calc (cadr just) (caddr just) env then-p)
      (declare (ignore clause))
      (cond (errs (mv errs nil))
            ((el-assumed-p pf) (mv nil pf))
            ((equal formula f)
             (if (k-call-p f 'acl2::implies 2)
                 (el-result-list (bridge-literal pf f (el-world env)))
               (mv nil pf)))
            ((and (k-call-p formula 'equal 2)
                  (equal (cadr formula) f)
                  (k-quoted-p (caddr formula))
                  (not (equal (caddr formula) ''nil)))
             (el-result-list (el-from-constant-equation pf f (caddr formula)
                                                        (el-world env))))
            (t (mv (list (err-make :fit nil "the chain does not state the step's formula"
                                   (list (cons "chain" formula) (cons "step" f))))
                   nil)))))
   ((and (el-equation-p f)
         (member-eq (cadr just) '(:rewrite :rewrite* :open :eval)))
    ; EL-JUSTIFY gives the step its second attempt.
    (mv-let (err pf)
      (el-transform-once (b-refl (cadr f) (el-world env)) '(1 2) (caddr f) just env
                         then-p)
      (mv (if err (list err) nil) pf)))
   ((and (equal (car just) :proc) (equal (cadr just) :prop))
    (mv-let (err refs)
      (el-refs (caddr just) env)
      (if (or err (el-some-assumed-p refs) (and then-p (el-assumed-p (el-prev env))))
          (mv (if err (list err) nil) (if err nil (el-assumed-proof)))
        (mv-let (result count)
          (proc-prop (el-meaning f env) refs (el-ctx env then-p) 0)
          (declare (ignore count))
          (mv-let (err pf)
            (el-result result)
            (mv (if err (list err) nil) pf))))))
   (t (mv (list (err-make :justification nil
                          "this procedure applies only to equations and chain links"
                          nil))
          nil))))

; Whether the reports ERRS of a step's justification are failures that
; an extended second attempt may remove (structured/SPEC.md, section
; 7.9): every one of class :JUSTIFICATION, :CONDITION, :BOUND or :FIT.
(defun el-retry-all-p (errs)
  (if (consp errs)
      (and (member-eq (err-class (car errs)) '(:justification :condition :bound :fit))
           (el-retry-all-p (cdr errs)))
    t))

; The step that states F justified by JUST: (MV ERRORS PROOF). A step
; that fails is attempted again, extended; when that fails too, the
; first attempt's reports stand.
(defun el-justify (f just env then-p)
  (mv-let (errs pf) (el-justify-once f just env then-p)
    (if (and errs (not (el-extended env)) (el-retry-all-p errs))
        (mv-let (errs2 pf2) (el-justify-once f just (el-with-extended env) then-p)
          (if errs2 (mv errs pf) (mv nil pf2)))
      (mv errs pf))))

; == Steps ==

; Reports of the classes :HOLE and :TRACE are not failures: a hole
; leaves its statement skipped, and a trace (the option trace) prints a
; step's clause.

; Whether the reports ES are all holes or traces.
(defun el-holes-only-p (es)
  (if (consp es)
      (if (member-eq (err-class (car es)) '(:hole :trace))
          (el-holes-only-p (cdr es))
        nil)
    t))

; Whether the reports ES include a failure.
(defun el-failures-p (es)
  (not (el-holes-only-p es)))

; Whether the reports ES include a hole.
(defun el-hole-p (es)
  (if (consp es)
      (if (equal (err-class (car es)) :hole) t (el-hole-p (cdr es)))
    nil))

; Whether the reports ES are all traces.
(defun el-traces-only-p (es)
  (if (consp es)
      (if (equal (err-class (car es)) :trace) (el-traces-only-p (cdr es)) nil)
    t))

; With the option trace, the report of the clause of the step at POS
; proved by PF, as a list; otherwise NIL.
(defun el-trace (pf pos env label)
  (if (and (el-trace-p env) (pf-p pf))
      (list (el-error (err-make :trace nil "the step's clause"
                                (list (cons "clause" (pf-clause pf))))
                      pos env label))
    nil))

; PF marked as the step of ENV's path, for the step mode
; (structured/SPEC.md, section 12.2): its lemma is named PROOF/PATH in
; the package of the proof's name. In the normal mode the mark changes
; nothing in the output.
(defun el-mark (pf env)
  (let ((proof (el-proof env)))
    (if (and (pf-p pf) (symbolp proof) proof)
        (b-share (list :step
                       (k-intern (concatenate 'string (k-symbol-name proof) "/"
                                              (el-path-text (el-path env) ""))
                                 (k-symbol-package proof) (el-world env)))
                 pf)
      pf)))

; The statement step (:STEP POS KIND LABEL F JUST): (MV ERRORS ENV2
; PROOF), ENV2 holding the step as the previous fact and under its label.
(defun el-statement-step (step env)
  (let* ((pos (nth 1 step))
         (kind (nth 2 step))
         (label (nth 3 step))
         (f (nth 4 step))
         (just (nth 5 step))
         (then-p (if (member-eq kind '(:hence :thus)) t nil))
         (lerr (el-check-label label env)))
    (mv-let (errs pf)
      (if lerr (mv (list lerr) nil) (el-justify f just env then-p))
      (if (and (consp errs) (el-holes-only-p errs) (pf-p pf))
          ; A hole: its stated formula F joins the hypotheses, so that
          ; the literal (NOT F) that later steps carry is covered.
          (let ((pf (el-mark pf env)))
            (mv (err-all-in errs pos (el-proof env) (el-path-text (el-path env) "")
                            label)
                (el-with-label (el-with-prev (el-with-hyp env f nil) pf) label pf f)
                pf))
        (mv-let (ferrs pf)
          (if errs (mv nil nil) (el-fit pf f env))
          (let* ((errs (append errs ferrs))
                 (pf (if errs (el-assumed-proof) (el-mark pf env))))
            (mv (append (err-all-in (el-all-with-scope errs env) pos (el-proof env)
                                    (el-path-text (el-path env) "") label)
                        (if errs nil (el-trace pf pos env label)))
                (el-with-label (el-with-prev env pf) label pf f)
                pf)))))))

; The calc step (:CALC POS (T0 LINKS)): (MV ERRORS ENV2 PROOF FORMULA
; CLAUSE), as EL-CALC gives them.
; The chain CALC as a step in ENV, its proof fitted to its meaning:
; (MV ERRORS PROOF FORMULA CLAUSE).
(defun el-calc-fit (calc env)
  (mv-let (errs pf formula clause)
    (el-calc (car calc) (cadr calc) env nil)
    (mv-let (ferrs pf)
      (if errs (mv nil nil) (el-fit-clause pf clause env))
      (mv (append errs ferrs) pf formula clause))))

; A chain step that fails is attempted again, extended, as a whole, so
; that each of its links, of every relation, and its fit have the second
; attempt (structured/SPEC.md, section 7.9).
(defun el-calc-step (step env)
  (let ((pos (nth 1 step))
        (calc (nth 2 step)))
    (mv-let (errs pf formula clause)
      (mv-let (errs pf formula clause) (el-calc-fit calc env)
        (if (and errs (not (el-extended env)) (el-retry-all-p errs))
            (mv-let (errs2 pf2 formula2 clause2) (el-calc-fit calc (el-with-extended env))
              (if errs2 (mv errs pf formula clause) (mv nil pf2 formula2 clause2)))
          (mv errs pf formula clause)))
      (let ((pf (if errs (el-assumed-proof) (el-mark pf env))))
        (mv (append (err-all-in (el-all-with-scope errs env) pos (el-proof env)
                                (el-path-text (el-path env) "") nil)
                    (if errs nil (el-trace pf pos env nil)))
            (el-with-prev env pf)
            pf formula clause)))))

; The literals of CLAUSE with each (NOT (IF A B 'NIL)) replaced by the
; negations of the conjuncts of the conjunction, and each
; (NOT (NOT X)) by X (structured/SPEC.md, section 6.2).
(mutual-recursion
(defun el-expand-literal (l)
  (cond ((and (k-not-p l) (k-and-p (cadr l)))
         (append (el-expand-literal (k-negate (cadr (cadr l))))
                 (el-expand-literal (k-negate (caddr (cadr l))))))
        ((and (k-not-p l) (k-not-p (cadr l)))
         (el-expand-literal (cadr (cadr l))))
        (t (list l))))

(defun el-expand-clause (clause)
  (if (consp clause)
      (append (el-expand-literal (car clause)) (el-expand-clause (cdr clause)))
    nil))
)

; Whether F is a hypothesis of the statement whose goal is GOAL: its
; negation, its conjunctions split, is among the goal's literals.
(defun el-statement-hyp-p (f goal)
  (k-included-p (el-expand-literal (k-negate f)) (el-expand-clause goal)))

; The assumptions PAIRS ((LABEL . F) ...) at POS: (MV ERRORS ENV2 IHS2).
; Outside an induction case IHS is NIL. In a case of an induct, IHS is
; (:INDUCT-CASE . HYPOTHESES), HYPOTHESES the induction hypotheses not
; yet assumed, each (IH IC PROOF), and each assumption must state either
; the next of them or a hypothesis of the statement, whose goal is GOAL
; (structured/SPEC.md, section 9.2). An induction hypothesis's label
; names its proof, and IC joins the hypotheses in scope.
; Whether the formula F is a hypothesis of HYPS, or a conjunction each
; of whose conjuncts is one.
(defun el-conjuncts-in-p (fs hyps)
  (if (consp fs)
      (and (member-equal (car fs) hyps) (el-conjuncts-in-p (cdr fs) hyps))
    t))

(defun el-in-scope-p (f hyps)
  (or (member-equal f hyps)
      (and (k-and-p f) (el-conjuncts-in-p (k-conjuncts f) hyps))))

; The proof that labels F, in scope by EL-IN-SCOPE-P: the hypothesis's
; own proof (H ¬H); for a conjunction of hypotheses, that proof with ¬H
; split into the negations of the conjuncts, which are covered.
(defun el-scope-proof (f hyps world)
  (if (member-equal f hyps)
      (el-hyp-proof f world)
    (bridge-split (el-hyp-proof f world) (k-negate f) nil world)))

(defun el-assume (pairs pos env ihs goal errs)
  (if (consp pairs)
      (let* ((label (car (car pairs)))
             (f (cdr (car pairs)))
             (lerr (el-check-label label env))
             (world (el-world env))
             (next (if (consp ihs) (car (cdr ihs)) nil)))
        (cond
         (lerr (el-assume (cdr pairs) pos
                          (el-with-hyp env f (not (consp ihs)))
                          ihs goal (cons lerr errs)))
         ((and next (equal f (car next)))
          (el-assume (cdr pairs) pos
                     (el-with-label (el-with-hyp env (cadr next) nil)
                                    label (caddr next) f)
                     (cons :induct-case (cdr (cdr ihs))) goal errs))
         ((el-in-scope-p f (el-hyps env))
          ; A hypothesis already in scope, such as a case's formula, or a
          ; conjunction of hypotheses in scope: the assumption only labels
          ; it (structured/SPEC.md, section 6.1).
          (el-assume (cdr pairs) pos
                     (el-with-label env label (el-scope-proof f (el-hyps env) world) f)
                     ihs goal errs))
         ((or (not (consp ihs)) (el-statement-hyp-p f goal))
          (el-assume (cdr pairs) pos
                     (el-with-label (el-with-hyp env f t) label
                                    (el-hyp-proof f world) f)
                     ihs goal errs))
         (t (el-assume (cdr pairs) pos
                       (el-with-label (el-with-hyp env f nil) label
                                      (el-assumed-proof) f)
                       ; A wrong assumption stands for the next induction
                       ; hypothesis, which is then not reported as missing.
                       (if next (cons :induct-case (cdr (cdr ihs))) ihs)
                       goal
                       (cons (err-make :induction nil
                                       "an induction case may assume only its next induction hypothesis or a hypothesis of the statement"
                                       (list (cons "stated" f)
                                             (cons "next induction hypothesis"
                                                   (if next (car next) nil))))
                             errs)))))
    (mv (err-all-in (reverse errs) pos (el-proof env)
                    (el-path-text (el-path env) "") nil)
        env ihs)))

; == Blocks ==

; The conjunction of the formulas FS, as AND translates it.
(defun el-conjoin (fs)
  (cond ((atom fs) ''t)
        ((atom (cdr fs)) (car fs))
        (t (k-if (car fs) (el-conjoin (cdr fs)) ''nil))))

; Whether the conclusion F of a block, with the assumptions in scope,
; is the goal GOAL, or F is the statement's FORMULA with no assumption.
(defun el-concludes-p (f env goal formula)
  (or (k-included-p (el-expand-clause (cons f (k-negate-all (el-assumed env))))
                    (el-expand-clause goal))
      (and formula (equal f formula) (null (el-assumed env)))))

; Whether the clause CLAUSE that a chain states, with the assumptions in
; scope, is the goal GOAL.
(defun el-concludes-clause-p (clause env goal)
  (k-included-p (el-expand-clause (append clause (k-negate-all (el-assumed env))))
                (el-expand-clause goal)))

; The beta normal form of TERM: its lambda applications reduced.
(defun el-beta-term (term world)
  (let ((pf (proc-beta-all (b-refl term world) '(1 2) world)))
    (if (pf-p pf) (k-at (pf-clause pf) '(1 2)) term)))

; The first of LITERALS other than F that has the beta normal form N of F
; and with which, in place of F, the block concludes its goal, or NIL.
(defun el-beta-match (literals f n env goal formula)
  (cond ((atom literals) nil)
        ((and (not (equal (car literals) f))
              (equal (el-beta-term (car literals) (el-world env)) n)
              (el-concludes-p (car literals) env goal formula))
         (car literals))
        (t (el-beta-match (cdr literals) f n env goal formula))))

; For a block whose last step's formula F does not conclude its goal: PF,
; the step's proof, with F turned into the literal of the goal, or the
; formula, that has the same beta normal form, such as a LET written
; with its bindings inlined; PF itself when its clause does not hold F;
; or NIL (structured/SPEC.md, section 6.2).
(defun el-beta-conclusion (f pf env goal formula)
  (let* ((world (el-world env))
         (g (el-beta-match (if formula (cons formula goal) goal) f
                           (el-beta-term f world) env goal formula))
         (i (and g (pf-p pf) (k-position f (pf-clause pf)))))
    (cond (i (mv-let (result count)
               (proc-beta-join pf (list i) g (el-ctx env nil) 0)
               (declare (ignore count))
               (if (pf-p result) result nil)))
          ; A proof of a stronger clause, without F, needs no change.
          ((and g (pf-p pf)) pf)
          (t nil))))

; The error for a block whose conclusion F is not its goal.
(defun el-conclusion-error (f env goal)
  (err-make :fit nil "the block's conclusion with its assumptions is not its goal"
            (list (cons "sequent" (cons f (k-negate-all (el-assumed env))))
                  (cons "goal" goal))))

(defun el-case-path (env n c)
  (cons c (cons n (el-path env))))

; The leaves of LEAVES, each (RULERS . SUBSTITUTIONS), paired with their
; positions from N: (POSITION . LEAF) for those with substitutions when
; STEP-P, else for those without.
(defun el-number-leaves (leaves n step-p)
  (if (consp leaves)
      (if (equal (if (cdr (car leaves)) t nil) step-p)
          (cons (cons n (car leaves)) (el-number-leaves (cdr leaves) (+ n 1) step-p))
        (el-number-leaves (cdr leaves) (+ n 1) step-p))
    nil))

(defun el-cdrs (pairs)
  (if (consp pairs) (cons (cdr (car pairs)) (el-cdrs (cdr pairs))) nil))

; Whether every element of PFS is a proof.
(defun el-all-proofs-p (pfs)
  (if (consp pfs) (if (pf-p (car pfs)) (el-all-proofs-p (cdr pfs)) nil) t))

; The leaves of an induction scheme in the order in which the cases are
; written (structured/SPEC.md, section 9.1): the base cases, without
; induction hypotheses, first, then the step cases, each group in the
; order of the scheme; each (POSITION . LEAF).
(defun el-ordered-leaves (leaves)
  (append (el-number-leaves leaves 1 nil) (el-number-leaves leaves 1 t)))

; The leaf that case C, from 1, must state, if its formula is F:
; (MV LEAF POSITION), or (MV NIL NIL) when the scheme's case C is not F.
(defun el-find-leaf (f c leaves)
  (let ((entry (nth (- c 1) (el-ordered-leaves leaves))))
    (if (and entry (equal (el-conjoin (car (cdr entry))) f))
        (mv (cdr entry) (car entry))
      (mv nil nil))))

; The induction hypotheses (IH IC PROOF) of the substitutions SUBSTS
; under RULERS.
(defun el-ihs (phi measure substs rulers refs world)
  (if (consp substs)
      (let* ((s (car substs))
             (ih (k-subst phi s))
             (ic (k-if (induct-decrease-term measure s) ih ''t))
             (decrease (induct-decrease measure s rulers refs world)))
        (cons (list ih ic
                    (let ((pf (induct-hypothesis phi measure s decrease world)))
                      (if (k-call-p ih 'acl2::implies 2)
                          (bridge-unfold pf ih world)
                        pf)))
              (el-ihs phi measure (cdr substs) rulers refs world)))
    nil))

; ENV with each formula of FS as a hypothesis in scope, not assumed.
(defun el-with-hyps (env fs)
  (if (consp fs) (el-with-hyps (el-with-hyp env (car fs) nil) (cdr fs)) env))

(defun el-ref-names (refs)
  (if (consp refs) (cons (el-ref-name (car refs)) (el-ref-names (cdr refs))) nil))

; The names of the references of the justification JUST, for induction.
(defun el-just-names (just)
  (if (and (consp just) (equal (car just) :refs))
      (el-ref-names (cdr just))
    nil))

; The case formulas of the leaves of an induction scheme.
(defun el-leaf-formulas (leaves)
  (if (consp leaves)
      (cons (el-conjoin (car (car leaves))) (el-leaf-formulas (cdr leaves)))
    nil))

; The first failure among the proofs of the induction hypotheses IHS
; that is not an assumed result, or NIL.
(defun el-ih-failure (ihs)
  (if (consp ihs)
      (let ((pf (caddr (car ihs))))
        (if (and (pf-fail-p pf) (not (el-assumed-p pf)))
            pf
          (el-ih-failure (cdr ihs))))
    nil))

; The proofs PFS put in the order of the leaves: PAIRS holds
; (POSITION . PROOF) for each stated case.
(defun el-order-cases (n count pairs)
  (if (< count n)
      nil
    (cons (let ((pair (assoc-equal n pairs)))
            (if pair (cdr pair) (el-assumed-proof)))
          (el-order-cases (+ n 1) count pairs))))

(mutual-recursion

; The block of STEPS, step N on, toward GOAL: (MV ERRORS PROOF). IHS are
; the induction hypotheses the block must assume first. FORMULA is the
; statement's formula for the outermost block of a statement, else NIL.
(defun el-block (steps env goal ihs n formula)
  (if (atom steps)
      (mv (list (el-error (err-make :fit nil "the block has no conclusion" nil)
                          nil env nil))
          (el-assumed-proof))
    (let* ((step (car steps))
           (kind (car step))
           (pos (cadr step))
           (last-p (atom (cdr steps)))
           (senv (el-with-path env (cons n (el-path env)))))
      (cond
       ((equal kind :assume)
        (mv-let (errs env2 ihs2)
          (el-assume (caddr step) pos senv ihs goal nil)
          (mv-let (errs2 pf)
            (if last-p
                (mv (list (el-error (err-make :fit nil "the block ends without a conclusion" nil)
                                    pos senv nil))
                    (el-assumed-proof))
              (el-block (cdr steps) (el-with-path env2 (el-path env)) goal ihs2
                        (+ n 1) formula))
            (mv (append errs errs2) pf))))
       ((and (consp ihs) (consp (cdr ihs)))
        (el-block-ih-error steps env goal n formula pos senv))
       ((member-eq kind '(:abbrev :obtain))
        (if last-p
            (mv (list (el-error (err-make :fit nil "the block ends without a conclusion" nil)
                                pos senv nil))
                (el-assumed-proof))
          (el-block (cdr steps) env goal ihs (+ n 1) formula)))
       ((equal kind :step)
        (mv-let (errs env2 pf)
          (el-statement-step step senv)
          (if last-p
              (let ((f (nth 4 step)))
                (if (or (el-failures-p errs) (el-concludes-p f senv goal formula))
                    (mv errs pf)
                  (let ((converted (el-beta-conclusion f pf senv goal formula)))
                    (if converted
                        (mv errs converted)
                      (mv (list (el-error (el-conclusion-error f senv goal) pos senv
                                          (nth 3 step)))
                          (el-assumed-proof))))))
            (mv-let (errs2 pf2)
              (el-block (cdr steps) (el-with-path env2 (el-path env)) goal ihs
                        (+ n 1) formula)
              (mv (append errs errs2) (b-carry pf2 (list pf)))))))
       ((equal kind :calc)
        (mv-let (errs env2 pf f clause)
          (el-calc-step step senv)
          (if last-p
              (if (or (el-failures-p errs) (el-concludes-p f senv goal formula)
                      (el-concludes-clause-p clause senv goal))
                  (mv errs pf)
                (mv (list (el-error (el-conclusion-error f senv goal) pos senv nil))
                    (el-assumed-proof)))
            (mv-let (errs2 pf2)
              (el-block (cdr steps) (el-with-path env2 (el-path env)) goal ihs
                        (+ n 1) formula)
              (mv (append errs errs2) (b-carry pf2 (list pf)))))))
       ((member-eq kind '(:cases :induct))
        (mv-let (errs pf)
          (if (equal kind :cases)
              (el-cases step senv goal)
            (el-induct step senv goal formula))
          (if last-p
              (mv errs pf)
            (mv (append errs
                        (list (el-error (err-make :fit nil
                                                  "cases and induct conclude their block; no step may follow"
                                                  nil)
                                        pos senv nil)))
                (el-assumed-proof)))))
       (t (mv (list (el-error (err-make :syntax nil "unknown step" nil) pos senv nil))
              (el-assumed-proof)))))))

; The error for a step case whose induction hypotheses are not assumed
; before its other steps; the block is still elaborated.
(defun el-block-ih-error (steps env goal n formula pos senv)
  (mv-let (errs pf)
    (el-block steps env goal nil n formula)
    (mv (cons (el-error (err-make :induction nil
                                  "a step case must first assume its induction hypotheses"
                                  nil)
                        pos senv nil)
              errs)
        pf)))

; The step (:CASES POS LABEL ((POS F STEPS) (POS F STEPS))) toward GOAL.
(defun el-cases (step env goal)
  (let* ((pos (nth 1 step))
         (label (nth 2 step))
         (cases (nth 3 step))
         (n (car (el-path env)))
         (outer (el-with-path env (cdr (el-path env)))))
    (if (not (equal (len cases) 2))
        (mv (list (el-error (err-make :justification nil
                                      "cases takes exactly two cases, a formula and its negation"
                                      nil)
                            pos env label))
            (el-assumed-proof))
      (let* ((c1 (car cases))
             (c2 (cadr cases))
             (f1 (cadr c1))
             (f2 (cadr c2)))
        (cond
         ((not (or (equal f2 (k-not f1)) (equal f1 (k-not f2))))
          (mv (list (el-error (err-make :justification nil
                                        "the two cases must be a formula and its negation"
                                        (list (cons "first" f1) (cons "second" f2)))
                              pos env label))
              (el-assumed-proof)))
         (t
          (let ((lerr (el-check-label label env)))
            (mv-let (errs1 pf1)
              (el-block (caddr c1)
                        (el-with-path (el-with-label (el-with-hyp outer f1 nil) label
                                                     (el-hyp-proof f1 (el-world env)) f1)
                                      (el-case-path outer n 1))
                        goal nil 1 nil)
              (mv-let (errs2 pf2)
                (el-block (caddr c2)
                          (el-with-path (el-with-label (el-with-hyp outer f2 nil) label
                                                       (el-hyp-proof f2 (el-world env)) f2)
                                        (el-case-path outer n 2))
                          goal nil 1 nil)
                (let* ((test (if (equal f2 (k-not f1)) f1 f2))
                       (pt (if (equal test f1) pf1 pf2))
                       (pn (if (equal test f1) pf2 pf1))
                       (errs (append (if lerr (list (el-error lerr pos env label)) nil)
                                     errs1 errs2)))
                  (if (and errs (not (and (el-holes-only-p errs) (pf-p pt) (pf-p pn))))
                      (mv errs (el-assumed-proof))
                    (mv-let (err pf)
                      (el-result (b-case-merge pt pn test (el-world env)))
                      (if err
                          (mv (append errs (list (el-error err pos env label))) (el-assumed-proof))
                        (mv errs pf))))))))))))))

; The cases of an induct: each (POS F STEPS) of CASES, from number C,
; elaborated under its leaf: (MV ERRORS PAIRS), PAIRS holding
; (LEAF-POSITION . PROOF).
(defun el-induct-cases (cases c leaves phi measure refs env outer n goal)
  (if (consp cases)
      (let* ((case (car cases))
             (cpos (car case))
             (f (cadr case))
             (world (el-world env)))
        (mv-let (leaf position)
          (el-find-leaf f c leaves)
          (mv-let (errs pairs)
            (if leaf
                (el-induct-cases (cdr cases) (+ c 1) leaves phi measure refs env
                                 outer n goal)
              (mv nil nil))
            (if (not leaf)
                (mv (list (el-error (err-make :induction nil
                                              "the case is not the scheme's case at this place; the cases are, in order, below"
                                              (list (cons "case" f)
                                                    (cons "cases"
                                                          (el-leaf-formulas
                                                           (el-cdrs (el-ordered-leaves leaves))))))
                                    cpos env nil))
                    nil)
              (let* ((rulers (car leaf))
                     (ihs (el-ihs phi measure (cdr leaf) rulers refs world))
                     (failure (el-ih-failure ihs)))
                (if failure
                    (mv (cons (el-error (err-make :induction nil
                                                  "the measure's decrease is not proved for this case; give a fact for it with :by"
                                                  (list (cons "failure" (cdr failure))))
                                        cpos (el-with-path outer (el-case-path outer n c))
                                        nil)
                              errs)
                        pairs)
                  (mv-let (cerrs pf)
                    (el-block (caddr case)
                              (el-with-path (el-with-hyps outer rulers)
                                            (el-case-path outer n c))
                              goal (cons :induct-case ihs) 1 nil)
                    (mv (append cerrs errs)
                        (cons (cons position
                                    (if (el-assumed-p pf)
                                        pf
                                      (bridge-literal pf phi world)))
                              pairs)))))))))
    (mv nil nil)))

; The step (:INDUCT POS CALL MEASURE JUST CASES) toward GOAL, the only
; step of the block of the statement or lemma whose formula FORMULA is
; the induction's formula PHI (structured/SPEC.md, section 9.1). Each
; case's proof is bridged to PHI before the cases are merged.
(defun el-induct (step env goal formula)
  (let* ((pos (nth 1 step))
         (call (nth 2 step))
         (measure (nth 3 step))
         (just (nth 4 step))
         (cases (nth 5 step))
         (world (el-world env))
         (refs (el-just-names just))
         (n (car (el-path env)))
         (outer (el-with-path env (cdr (el-path env)))))
    (if (not (and formula (equal n 1) (null (el-assumed env))))
        (mv (list (el-error (err-make :induction nil
                                      "induct must be the only step of a proof or lemma"
                                      nil)
                            pos env nil))
            (el-assumed-proof))
      (let* ((phi formula)
             (scheme (induct-scheme (car call) (cdr call) measure world)))
        (if (pf-fail-p scheme)
            (mv (list (el-error (err-make :induction nil (cadr scheme)
                                          (list (cons "data" (cddr scheme))))
                                pos env nil))
                (el-assumed-proof))
          (let* ((measure2 (car scheme))
                 (tree (cadr scheme))
                 (leaves (induct-cases tree)))
            (mv-let (errs pairs)
              (el-induct-cases cases 1 leaves phi measure2 refs env outer n goal)
              (cond
               ((and errs (not (and (el-holes-only-p errs) (el-all-proofs-p (el-cdrs pairs)))))
                (mv errs (el-assumed-proof)))
               ((not (equal (len pairs) (len leaves)))
                (mv (list (el-error (err-make :induction nil
                                              "the cases are not those of the induction scheme"
                                              (list (cons "scheme" (el-leaf-formulas leaves))))
                                    pos env nil))
                    (el-assumed-proof)))
               ((el-hole-p errs)
                ; Holes only: the statement is skipped, and the cases'
                ; finished steps are kept (structured/SPEC.md, section 12.3).
                (mv errs (induct-finish-with-holes phi tree
                                                   (el-order-cases 1 (len leaves) pairs)
                                                   world)))
               (t
                (mv-let (err pf)
                  (el-result (induct-finish phi measure2 tree
                                            (el-order-cases 1 (len leaves) pairs)
                                            refs world))
                  (if err
                      (mv (append errs
                                  (list (el-error (err-make :induction nil (err-message err)
                                                            (err-details err))
                                                  pos env nil)))
                          (el-assumed-proof))
                    (mv errs pf))))))))))))
)

; == Statements and local entries ==

; PF with each of its literals LITS outside TARGET that is the negation
; of a conjunction split into the negations of the conjuncts, by the
; cuts of the elimination bridge.
(defun el-split-literals (pf lits target world)
  (if (consp lits)
      (el-split-literals (if (and (not (member-equal (car lits) target))
                                  (k-not-p (car lits))
                                  (k-and-p (cadr (car lits))))
                             (bridge-split pf (car lits) nil world)
                           pf)
                         (cdr lits) target world)
    pf))

; PF carried to the clause TARGET of a statement or lemma whose formula
; is FORMULA: by the introduction bridge for a theorem, whose target is
; (FORMULA), and by the elimination bridge for a lemma proved as its
; formula.
(defun el-to-target (pf formula target world)
  (cond ((el-assumed-p pf) pf)
        ((not (pf-p pf)) pf)
        ((k-included-p (pf-clause pf) target) pf)
        ((equal target (list formula)) (bridge-in pf formula world))
        ((k-included-p (pf-clause pf) (list formula))
         (bridge-out (if (equal (pf-clause pf) (list formula))
                         pf
                       (b-weaken pf (list formula) world))
                     world))
        (t (let ((split (el-split-literals pf (pf-clause pf) target world)))
             (if (and (pf-p split) (k-included-p (pf-clause split) target))
                 split
               (b-fail "the proof does not reach the statement"
                       (list (pf-clause pf) target)))))))

; The one-step body (:BY POS JUST): a show of the whole FORMULA, whose
; clause may be the formula itself or its clause form GOAL.
(defun el-by-body (body formula goal env)
  (let ((senv (el-with-path env (list 1))))
    (mv-let (errs pf)
      (el-justify formula (caddr body) senv nil)
      (let ((errs (if (or errs (el-assumed-p pf)
                          (k-included-p (pf-clause pf) (list formula))
                          (k-included-p (pf-clause pf) goal))
                      errs
                    (list (err-make :fit nil
                                    "the step's clause is neither the formula nor its clause form"
                                    (list (cons "clause" (pf-clause pf))
                                          (cons "formula" formula)))))))
        (mv (err-all-in errs (cadr body) (el-proof env) "1" nil)
            (if (and errs (not (and (el-holes-only-p errs) (pf-p pf))))
                (el-assumed-proof)
              (el-mark pf senv)))))))

; The proof of FORMULA by BODY, a parsed body, toward the clause TARGET,
; in the proof, lemma or termination form NAME: (MV ERRORS PROOF).
; SETTINGS are those of the environment (TRACE . TRANSITIVITIES); with
; TRACE the reports include each step's clause (class :TRACE).
(defun el-body (body formula target name world settings)
  (let ((env (el-env world nil nil nil nil name nil settings nil))
        (goal (k-clause-form formula)))
    (mv-let (errs pf)
      (if (equal (car body) :by)
          (el-by-body body formula goal env)
        (el-block (cdr body) env goal nil 1 formula))
      (if (not (el-traces-only-p errs))
          (mv errs pf)
        (mv-let (err pf)
          (el-result (el-to-target pf formula target world))
          (if err
              (mv (append errs (list (err-in err name "0" nil))) (el-assumed-proof))
            (mv errs pf)))))))

; The count certificate of a termination form ITEM for the pending
; definition with DEFINITIONS ((F FORMALS BODY)): (MV ERRORS TEXT). The
; measure must be (ACL2-COUNT V) for a formal V and the body :by ground
; facts (structured/SPEC.md, section 9.3).
(defun el-ground-citations (names world)
  (if (consp names)
      (let ((k (and (el-fact-key (car names) world)
                    (k-ground-index (el-fact-key (car names) world) world))))
        (if k
            (let ((rest (el-ground-citations (cdr names) world)))
              (if (equal rest :bad) :bad (cons (- k) rest)))
          :bad))
    nil))

(defun el-count-entry (item definitions world)
  (let* ((name (nth 2 item))
         (pos (nth 1 item))
         (measure (nth 3 item))
         (body (nth 4 item))
         (formals (cadr (car definitions)))
         (v (and (k-call-p measure 'acl2::acl2-count 1) (cadr measure)))
         (selector (and v (k-position v formals)))
         (citations (if (and (equal (car body) :by) (consp (caddr body))
                             (equal (car (caddr body)) :refs))
                        (el-ground-citations (cdr (caddr body)) world)
                      :bad)))
    (cond ((not (equal (len definitions) 1))
           (mv (list (err-in (err-make :induction pos "a termination form proves one recursive definition" nil)
                             name "0" nil))
               nil))
          ((or (not selector) (equal citations :bad) (null citations)) (mv nil nil))
          (t (mv nil (emit-count-entry citations (list selector)))))))

; The positions of the conclusions of the block STEPS, from N: the
; show, thus and calc steps, each of which proves one obligation.
(defun el-conclusion-indexes (steps n)
  (if (consp steps)
      (if (or (equal (car (car steps)) :calc)
              (and (equal (car (car steps)) :step)
                   (member-eq (nth 2 (car steps)) '(:show :thus))))
          (cons n (el-conclusion-indexes (cdr steps) (+ n 1)))
        (el-conclusion-indexes (cdr steps) (+ n 1)))
    nil))

; The elements of LIST before position N, from 0, and the one at N.
(defun el-prefix (list n)
  (if (and (consp list) (<= 0 n))
      (cons (car list) (el-prefix (cdr list) (- n 1)))
    nil))

; ES without the reports that occur earlier in ES.
(defun el-unique (es seen)
  (if (consp es)
      (if (member-equal (car es) seen)
          (el-unique (cdr es) seen)
        (cons (car es) (el-unique (cdr es) (cons (car es) seen))))
    nil))

; The proofs of the obligations GOALS of a termination form by its BODY
; in WORLD: by :by, each goal by the justification; by steps, the goal
; I by the block's steps up to its I-th show, thus or calc
; (structured/SPEC.md, section 9.3). (MV ERRORS PROOFS).
(defun el-obligations (goals body indexes name world settings)
  (if (consp goals)
      (let* ((g (car goals))
             (env (el-env world (k-negate-all (cdr g)) nil nil nil name nil settings nil)))
        (mv-let (errs pf)
          (if (equal (car body) :by)
              (let ((senv (el-with-path env (list 1))))
                (mv-let (errs pf)
                  (el-justify (car g) (caddr body) senv nil)
                  (mv (err-all-in errs (cadr body) name "1" nil) pf)))
            (if (consp indexes)
                (el-block (el-prefix (cdr body) (car indexes)) env g nil 1 nil)
              (mv (list (err-in (err-make :justification nil
                                          "the termination form has fewer show steps than the definition has obligations"
                                          (list (cons "obligation" g)))
                                name "0" nil))
                  nil)))
          (mv-let (errs2 pfs)
            (el-obligations (cdr goals) body (if (consp indexes) (cdr indexes) nil)
                            name world settings)
            (mv (append errs errs2) (cons pf pfs)))))
    (mv nil nil)))

; The proof data of the proofs PFS for their goals GOALS.
(defun el-emit-proofs (pfs goals world)
  (if (consp pfs)
      (cons (emit-proof (car pfs) (car goals) world)
            (el-emit-proofs (cdr pfs) (cdr goals) world))
    nil))

; Whether the count certificate of ITEM, its ground citations
; CITATIONS with the measured formal V, fits the obligations GOALS as the
; checker requires (spec/formats.md, section 6): each obligation
; includes its citation's clause, X replaced by V, the last citation
; serving the remaining obligations, and every citation is used.
(defun el-citations-fit-p (citations goals v world)
  (if (consp goals)
      (let* ((k (- (car citations)))
             (fact (k-ground-clause k world))
             (clause (if fact (k-subst-clause (car fact) (list (cons 'acl2::x v))) nil)))
        (and fact
             (k-included-p clause (car goals))
             (el-citations-fit-p (if (consp (cdr citations)) (cdr citations) citations)
                                 (cdr goals) v world)))
    t))

(defun el-count-fits-p (item pending world)
  (let* ((measure (nth 3 item))
         (body (nth 4 item))
         (citations (el-ground-citations (cdr (caddr body)) world))
         (prepared (k-obligations pending (list measure) world)))
    (and prepared
         (consp citations)
         (<= (len citations) (len (cdr prepared)))
         (el-citations-fit-p citations (cdr prepared) (cadr measure) world))))

; The entry of the termination form ITEM for the pending definition
; PENDING with DEFINITIONS, admitted in WORLD: a count certificate when
; it can be one, otherwise (by M PROOF ...). (MV ERRORS TEXT).
(defun el-termination-entry (item pending definitions world settings)
  (mv-let (errs text)
    (el-count-entry item definitions world)
    (cond (errs (mv errs nil))
          ((and text (el-count-fits-p item pending world)) (mv nil text))
          (t
           (let* ((name (nth 2 item))
                  (pos (nth 1 item))
                  (measure (nth 3 item))
                  (body (nth 4 item))
                  (prepared (k-obligations pending (list measure) world)))
             (if (not prepared)
                 (mv (list (err-in (err-make :justification pos
                                             "the checker does not accept the measure"
                                             (list (cons "measure" measure)))
                                   name "0" nil))
                     nil)
               (let ((pworld (car prepared))
                     (goals (cdr prepared)))
                 (mv-let (errs pfs)
                   (el-obligations goals body
                                   (if (equal (car body) :steps)
                                       (el-conclusion-indexes (cdr body) 0)
                                     nil)
                                   name pworld settings)
                   (let ((errs (el-unique errs nil)))
                     (if (el-failures-p errs)
                         (mv errs nil)
                       (mv errs (emit-by (cons measure (el-emit-proofs pfs goals pworld))
                                         "ACL2" pworld))))))))))))
