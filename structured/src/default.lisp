; default.lisp: the default justification of a step (structured/SPEC.md,
; section 7.7): a fixed sequence of procedures, tried in order, the
; first that succeeds giving the step's proof. None of them introduces a
; term that is not in the step, its hypotheses or its listed facts, and
; each instantiates a listed fact only by matching it against terms
; already present. The procedures are those of procedures.lisp; this
; file chooses among them.
;
; The procedures, in order:
;
;   1. instance        the step's clause is an instance of a listed fact
;   2. normal forms    for an equation, the join of its two sides by
;                      one-step rewrites, then their opening normal
;                      forms, then their forms by the evaluation of
;                      primitives on constants; for another formula, a
;                      listed fact whose literal, or a conjunct of it, has
;                      the formula's opening normal form
;   3. modus ponens    a literal of a listed fact matches the formula and
;                      its other literals are covered or cut away
;   4. conjunct        the formula is a conjunct of a hypothesis, of the
;                      previous fact or of a listed fact opened at its top
;   5. propositional closure, with at most 8 atoms
;
; The definitions among the listed facts are opened by the normal forms;
; the other facts are their equations and the evidence for tests and
; conditions. One count of work, PROC-BOUND's, serves the whole step:
; match attempts and the terms that rewrites build; past it the step is
; an error of class :BOUND.

(in-package "BOYMOO-STRUCTURED")

(program)

; == The listed facts ==

; The function whose definition PF proves, when PF's clause is exactly
; that definition's equation, otherwise NIL.
(defun dflt-definition-name (pf world)
  (let ((clause (pf-clause pf)))
    (if (and (consp clause)
             (atom (cdr clause))
             (k-call-p (car clause) 'equal 2)
             (consp (cadr (car clause)))
             (symbolp (car (cadr (car clause)))))
        (let* ((f (car (cadr (car clause))))
               (definition (k-definition f world)))
          (if (and definition
                   (equal (car definition) (cdr (cadr (car clause))))
                   (equal (cadr definition) (caddr (car clause))))
              f
            nil))
      nil)))

; The functions whose definitions are among REFS, in order.
(defun dflt-definitions (refs world)
  (if (consp refs)
      (let ((f (dflt-definition-name (car refs) world)))
        (if f
            (cons f (dflt-definitions (cdr refs) world))
          (dflt-definitions (cdr refs) world)))
    nil))

; REFS without the definitions.
(defun dflt-others (refs world)
  (if (consp refs)
      (if (dflt-definition-name (car refs) world)
          (dflt-others (cdr refs) world)
        (cons (car refs) (dflt-others (cdr refs) world)))
    nil))

; Whether RESULT is a proof: neither a builder's failure nor an error.
(defun dflt-proof-p (result)
  (and (pf-p result) (not (err-p result))))

; Whether RESULT is a proof whose clause is included in CLAUSE.
(defun dflt-fits-p (result clause)
  (and (dflt-proof-p result) (k-included-p (pf-clause result) clause)))

; == 1. Instance ==

; The step literals of TARGET that LITERAL matches under BINDINGS, as a
; list of the extended bindings, at most two.
(defun dflt-matches (literal target bindings found count)
  (cond ((atom target) (mv (reverse found) count))
        ((consp (cdr found)) (mv (reverse found) count))
        (t
         (let ((b (k-match literal (car target) bindings)))
           (dflt-matches literal (cdr target) bindings
                         (if (or (equal b :no-match) (member-equal b found))
                             found
                           (cons b found))
                         (+ count 1))))))

; BINDINGS extended so that each of LITERALS matches the first literal of
; TARGET that it matches, or :NO-MATCH, or :AMBIGUOUS when a literal
; matches two literals under different bindings.
(defun dflt-match-literals (literals target bindings count)
  (cond ((atom literals) (mv bindings count))
        ((equal (car literals) ''nil)
         (dflt-match-literals (cdr literals) target bindings count))
        (t
         (mv-let (found count) (dflt-matches (car literals) target bindings nil count)
           (cond ((atom found) (mv :no-match count))
                 ((consp (cdr found)) (mv :ambiguous count))
                 (t (dflt-match-literals (cdr literals) target (car found) count)))))))

; The first of REFS of which the step's clause is an instance. Return
; (MV RESULT COUNT), RESULT a proof, an error or NIL.
(defun dflt-instance (refs clause ctx count)
  (if (consp refs)
      (mv-let (bindings count)
        (dflt-match-literals (pf-clause (car refs)) clause
                             (proc-initial-bindings (car refs) ctx) count)
        (cond ((equal bindings :ambiguous)
               (mv (proc-error :ambiguous
                               "a literal of a listed fact matches two literals of the step"
                               (list (cons "fact" (car (pf-clause (car refs))))))
                   count))
              ((equal bindings :no-match)
               (dflt-instance (cdr refs) clause ctx count))
              (t
               (let ((pf (b-instance (car refs) bindings (proc-ctx-world ctx))))
                 (if (dflt-fits-p pf clause)
                     (mv pf count)
                   (dflt-instance (cdr refs) clause ctx count))))))
    (mv nil count)))

; == 2. Normal forms ==

; RESULT when it is a proof, otherwise NIL; an error of class :BOUND is
; kept, since it ends the step.
(defun dflt-keep (result)
  (cond ((dflt-proof-p result) result)
        ((and (err-p result) (equal (err-class result) :bound)) result)
        (t nil)))

; SUBJECT with the term at PATH turned into B: by one-step rewrites with
; REFS, then by opening normal forms with the definitions among REFS and
; the others. Return (MV RESULT PROCEDURE COUNT).
(defun dflt-join (subject path b refs ctx count)
  (mv-let (result count) (proc-transform subject path b :rewrite nil refs ctx count)
    (let ((kept (dflt-keep result)))
      (if kept
          (mv kept :rewrite count)
        (let ((world (proc-ctx-world ctx)))
          (mv-let (result count)
            (proc-transform subject path b :open (dflt-definitions refs world)
                            (dflt-others refs world) ctx count)
            (let ((kept (dflt-keep result)))
              (if kept
                  (mv kept :normal-form count)
                (mv-let (result count)
                  (proc-transform subject path b :primitives nil nil ctx count)
                  (mv (dflt-keep result) :primitives count))))))))))

; A listed fact of REFS with a literal, or a conjunct of a literal,
; that calls F's function, turned into F by opening normal forms. Return
; (MV RESULT COUNT).
; The same for the conjuncts CONJUNCTS of the literal at position I of
; PF, each extracted to its own literal first.
(defun dflt-rewritten-conjuncts (pf i conjuncts f refs clause ctx count)
  (if (consp conjuncts)
      (if (and (consp (car (car conjuncts))) (consp f)
               (equal (car (car (car conjuncts))) (car f)))
          (mv-let (result count)
            (let ((world (proc-ctx-world ctx)))
              (proc-transform (proc-extract-conjunct pf i (cdr (car conjuncts)) world)
                              '(1) f :open (dflt-definitions refs world)
                              (dflt-others refs world) ctx count))
            (let ((kept (dflt-keep result)))
              (if (or (err-p kept) (dflt-fits-p kept clause))
                  (mv kept count)
                (dflt-rewritten-conjuncts pf i (cdr conjuncts) f refs clause ctx count))))
        (dflt-rewritten-conjuncts pf i (cdr conjuncts) f refs clause ctx count))
    (mv nil count)))

(defun dflt-rewritten-literals (pf literals i f refs clause ctx count)
  (if (consp literals)
      (if (k-and-p (car literals))
          (mv-let (result count)
            (dflt-rewritten-conjuncts pf i (proc-conjunct-paths (car literals) nil) f refs
                                      clause ctx count)
            (if result
                (mv result count)
              (dflt-rewritten-literals pf (cdr literals) (+ i 1) f refs clause ctx count)))
      (if (and (consp (car literals)) (consp f) (equal (car (car literals)) (car f)))
          (mv-let (result count)
            (let ((world (proc-ctx-world ctx)))
              (proc-transform pf (list i) f :open (dflt-definitions refs world)
                              (dflt-others refs world) ctx count))
            (let ((kept (dflt-keep result)))
              (if (or (err-p kept) (dflt-fits-p kept clause))
                  (mv kept count)
                (dflt-rewritten-literals pf (cdr literals) (+ i 1) f refs clause
                                         ctx count))))
        (dflt-rewritten-literals pf (cdr literals) (+ i 1) f refs clause ctx count)))
    (mv nil count)))

(defun dflt-rewritten (facts f refs clause ctx count)
  (if (consp facts)
      (mv-let (result count)
        (dflt-rewritten-literals (car facts) (pf-clause (car facts)) 1 f refs clause
                                 ctx count)
        (if result
            (mv result count)
          (dflt-rewritten (cdr facts) f refs clause ctx count)))
    (mv nil count)))

; == 3. Modus ponens and cut ==

; From the listed fact PF, whose literal at position I among LITERALS
; matches F: the instance with its other literals covered or cut away by
; the previous fact and the other listed facts. Return (MV RESULT COUNT).
(defun dflt-modus-ponens-literals (pf literals i f sources clause ctx count)
  (if (consp literals)
      (let ((bindings (k-match (car literals) f (proc-initial-bindings pf ctx))))
        (if (equal bindings :no-match)
            (dflt-modus-ponens-literals pf (cdr literals) (+ i 1) f sources clause
                                        ctx (+ count 1))
          (mv-let (bindings evidences count)
            (proc-discharge-plan (proc-remove-at i (pf-clause pf)) bindings sources
                                 ctx nil (+ count 1))
            (if (equal bindings :no-match)
                (dflt-modus-ponens-literals pf (cdr literals) (+ i 1) f sources clause
                                            ctx count)
              (let* ((world (proc-ctx-world ctx))
                     (result (proc-cut-evidences (b-instance pf bindings world)
                                                 evidences world (proc-ctx-extended ctx))))
                (if (dflt-fits-p result clause)
                    (mv result count)
                  (dflt-modus-ponens-literals pf (cdr literals) (+ i 1) f sources
                                              clause ctx count)))))))
    (mv nil count)))

(defun dflt-remove-equal (x xs)
  (cond ((atom xs) nil)
        ((equal x (car xs)) (cdr xs))
        (t (cons (car xs) (dflt-remove-equal x (cdr xs))))))

(defun dflt-modus-ponens (facts refs f clause ctx count)
  (if (consp facts)
      (mv-let (result count)
        (dflt-modus-ponens-literals (car facts) (pf-clause (car facts)) 1 f
                                    (cons (proc-ctx-prev ctx)
                                          (dflt-remove-equal (car facts) refs))
                                    clause ctx count)
        (if result
            (mv result count)
          (dflt-modus-ponens (cdr facts) refs f clause ctx count)))
    (mv nil count)))

; == 4. Conjunct ==

; FACTS, the proofs among them, each with every literal opened at its
; top by the listed definitions DEFS (PROC-OPEN-TOP). Return
; (MV PROOFS COUNT).
(defun dflt-opened-literals (pf i n defs refs ctx count)
  (if (< n i)
      (mv pf count)
    (mv-let (pf count) (proc-open-top pf i defs refs ctx count)
      (dflt-opened-literals pf (+ i 1) n defs refs ctx count))))

(defun dflt-opened-facts (facts defs refs ctx count)
  (cond ((atom facts) (mv nil count))
        ((not (car facts)) (dflt-opened-facts (cdr facts) defs refs ctx count))
        (t
         (mv-let (pf count)
           (dflt-opened-literals (car facts) 1 (len (pf-clause (car facts))) defs refs
                                 ctx count)
           (mv-let (rest count) (dflt-opened-facts (cdr facts) defs refs ctx count)
             (mv (if (dflt-proof-p pf) (cons pf rest) rest) count))))))

; The proofs (H ¬H) of the hypotheses HYPS.
(defun dflt-hypothesis-proofs (hyps world)
  (if (consp hyps)
      (cons (b-hyp-equation (if (k-not-p (car hyps)) (cadr (car hyps)) (car hyps)) world)
            (dflt-hypothesis-proofs (cdr hyps) world))
    nil))

; F as a conjunct of a hypothesis, of the previous fact, or of a listed
; fact opened at its top. Return (MV RESULT COUNT).
(defun dflt-conjunct (refs f clause ctx count)
  (let* ((world (proc-ctx-world ctx))
         (defs (dflt-definitions refs world))
         (others (dflt-others refs world)))
    (mv-let (hyps count)
      (dflt-opened-facts (dflt-hypothesis-proofs (proc-ctx-hyps ctx) world)
                         defs others ctx count)
      (mv-let (facts count)
        (dflt-opened-facts (cons (proc-ctx-prev ctx) others) defs others ctx count)
        (mv-let (result count)
          (proc-evidence f (append hyps facts)
                         (list world (proc-ctx-hyps ctx) (proc-ctx-prev ctx)
                               (proc-ctx-covered ctx)
                               (append hyps (proc-ctx-rigid ctx)))
                         count)
          (if (dflt-fits-p result clause)
              (mv result count)
            (mv nil count)))))))

; == The sequence ==

; The procedures in order, up to LIMIT (1 to 5), for a step that states
; F, whose meaning is CLAUSE, with the listed facts REFS (proofs). When F
; is an equation (EQUAL U V), procedure 2 joins U to V in (EQUAL U U).
; Return (MV RESULT PROCEDURE COUNT): RESULT a proof whose clause is
; included in CLAUSE, PROCEDURE the keyword of the procedure that gave
; it; or RESULT an error, of class :JUSTIFICATION when none applies.
(defun dflt-step (f clause refs limit ctx count)
  (let ((world (proc-ctx-world ctx)))
    (mv-let (result count) (dflt-instance refs clause ctx count)
      (cond
       ((err-p result) (mv result nil count))
       (result (mv result :instance count))
       ((< limit 2) (mv nil nil count))
       (t
        (mv-let (result procedure count)
          (if (k-call-p f 'equal 2)
              (dflt-join (b-refl (cadr f) world) '(1 2) (caddr f) refs ctx count)
            (mv-let (result count)
              (dflt-rewritten (cons (proc-ctx-prev ctx) (dflt-others refs world))
                              f refs clause ctx count)
              (mv result :rewritten-fact count)))
          (cond
           ((err-p result) (mv result nil count))
           ((dflt-fits-p result clause) (mv result procedure count))
           ((< limit 3) (mv nil nil count))
           (t
            (mv-let (result count) (dflt-modus-ponens refs refs f clause ctx count)
              (cond
               (result (mv result :modus-ponens count))
               ((< limit 4) (mv nil nil count))
               (t
                (mv-let (result count) (dflt-conjunct refs f clause ctx count)
                  (cond
                   (result (mv result :conjunct count))
                   ((< limit 5) (mv nil nil count))
                   (t
                    (mv-let (result count)
                      (proc-prop clause (if (proc-ctx-prev ctx)
                                            (cons (proc-ctx-prev ctx) refs)
                                          refs)
                                 ctx count)
                      (cond ((dflt-proof-p result) (mv result :prop count))
                            ((and (err-p result) (equal (err-class result) :bound)
                                  (proc-over-bound-p count))
                             (mv result nil count))
                            (t (mv nil nil count))))))))))))))))))

; The step's proof by the default justification, or an error that says
; why none applies. Return (MV RESULT PROCEDURE COUNT).
(defun dflt-justify (f clause refs limit ctx count)
  (mv-let (result procedure count) (dflt-step f clause refs limit ctx count)
    (cond ((proc-over-bound-p count) (mv (proc-bound-error) nil count))
          (result (mv result procedure count))
          (t (mv (proc-error :justification
                             "no procedure of the default justification proves the step"
                             (list (cons "stated" f)))
                 nil count)))))

; A link Ti = Ti+1 of a chain: SUBJECT, whose term at PATH is Ti, with
; Ti+1 there. Procedure 2 works on SUBJECT itself; otherwise the link's
; equation is proved as a step and rewrites SUBJECT. Return
; (MV RESULT PROCEDURE COUNT).
(defun dflt-link (subject path b refs limit ctx count)
  (let ((a (k-at (pf-clause subject) path))
        (world (proc-ctx-world ctx)))
    (mv-let (result procedure count)
      (if (< limit 2) (mv nil nil count) (dflt-join subject path b refs ctx count))
      (cond ((err-p result) (mv result nil count))
            ((dflt-proof-p result) (mv result procedure count))
            (t
             (let ((equation (k-equal a b)))
               (mv-let (result procedure count)
                 (dflt-justify equation (cons equation (proc-ctx-covered ctx)) refs limit
                               ctx count)
                 (if (dflt-proof-p result)
                     (mv (proc-checked (b-rewrite result
                                                  (k-position equation (pf-clause result))
                                                  subject path nil world))
                         procedure count)
                   (mv result nil count)))))))))
