; bridges.lisp: between clauses and formulas (structured/SPEC.md,
; section 11.3). A structured proof establishes a clause: its conclusion
; and the negations of its hypotheses. The introduction bridge turns
; such a clause into the one literal (IMPLIES H C) that a theorem
; states; the elimination bridge turns a cited formula
; (IMPLIES H C) into its clause form. Both are fixed cuts with the
; prelude's clause lemmas.

(in-package "BOYMOO-STRUCTURED")

(program)

; == In: from the clause form to the formula ==

; PF with the literal (NOT H) in its clause for the hypothesis H, made
; from the literals that the conjuncts of H contribute, when PF holds
; them. For a conjunction (IF L R 'NIL), the literals (NOT L) and
; (NOT R) are first made, innermost first, and each is cut against an
; instance of SP-AND-L or SP-AND-R, which leaves (NOT (IF L R 'NIL)). For
; a hypothesis (NOT X), whose clause literal is X, X becomes
; (NOT (NOT X)). A hypothesis whose literals PF does not hold is left
; as it is: the proof did not use it.
(defun bridge-hypothesis (pf h world)
  (cond ((pf-fail-p pf) pf)
        ((k-and-p h)
         (let* ((l (cadr h))
                (r (caddr h))
                (pf (bridge-hypothesis (bridge-hypothesis pf l world) r world))
                (pf (if (and (pf-p pf) (k-position (k-not l) (pf-clause pf)))
                        (b-resolve (b-instance (b-prelude 'acl2::sp-and-l world)
                                               (list (cons 'acl2::x l) (cons 'acl2::y r))
                                               world)
                                   l pf (k-not l) world)
                      pf)))
           (if (and (pf-p pf) (k-position (k-not r) (pf-clause pf)))
               (b-resolve (b-instance (b-prelude 'acl2::sp-and-r world)
                                      (list (cons 'acl2::x l) (cons 'acl2::y r))
                                      world)
                          r pf (k-not r) world)
             pf)))
        ((and (k-not-p h) (k-position (cadr h) (pf-clause pf)))
         (b-not-not pf (cadr h) world))
        (t pf)))

; PF with the literal FORMULA in its clause, from the literals of the
; clause form of FORMULA (k-clause-form). For (IMPLIES H C): first C
; from its own clause form, then (NOT H); then a cut of
; ((IMPLIES H C) (NOT C)), an instance of SP-IMPL-2, against C, and of
; ((IMPLIES H C) H), an instance of SP-IMPL-1, against (NOT H). A cut
; whose literal PF does not hold is left out. For (NOT (NOT X)), the
; literal X, made from its own clause form, becomes (NOT (NOT X)).
(defun bridge-literal (pf formula world)
  (cond ((pf-fail-p pf) pf)
        ((k-position formula (pf-clause pf)) pf)
        ((k-call-p formula 'acl2::implies 2)
         (let* ((h (cadr formula))
                (c (caddr formula))
                (bindings (list (cons 'acl2::p h) (cons 'acl2::q c)))
                (pf (bridge-hypothesis (bridge-literal pf c world) h world))
                (pf (if (and (pf-p pf) (k-position c (pf-clause pf)))
                        (b-resolve (b-instance (b-prelude 'acl2::sp-impl-2 world)
                                               bindings world)
                                   (k-not c) pf c world)
                      pf)))
           (if (and (pf-p pf) (k-position (k-not h) (pf-clause pf)))
               (b-resolve (b-instance (b-prelude 'acl2::sp-impl-1 world)
                                      (list (cons 'acl2::x h) (cons 'acl2::q c))
                                      world)
                          h pf (k-not h) world)
             pf)))
        ((and (k-not-p formula) (k-not-p (cadr formula)))
         (let* ((x (cadr (cadr formula)))
                (pf (bridge-literal pf x world)))
           (if (and (pf-p pf) (k-position x (pf-clause pf)))
               (b-not-not pf x world)
             pf)))
        (t pf)))

; From PF, whose clause is included in the clause form of FORMULA, a
; proof whose clause is included in ((FORMULA)).
(defun bridge-in (pf formula world)
  (let ((result (bridge-literal pf formula world)))
    (cond ((pf-fail-p result) result)
          ((k-included-p (pf-clause result) (list formula)) result)
          (t (b-fail "the clause does not bridge to the formula"
                     (list (pf-clause result) formula))))))


; == Out: from a formula to its clause form ==
;
; Each cut below has the clause being changed as its first premise, so
; that its other literals keep their order and the new literals are
; appended at its end.

; PF with its literal LIT, (NOT G), replaced at the end by the negations
; of the conjuncts of G, in order: for a conjunction, a cut against an
; instance of SP-AND-I, ((IF L R 'NIL) (NOT L) (NOT R)), then the same
; for (NOT L) and (NOT R); for G = (NOT Y), a cut against an instance
; of SP-XM, ((NOT Y) Y), which leaves Y. A literal (NOT G) for another G
; is moved to the end, by a cut against ((NOT G) G), only when TOP.
(defun bridge-split (pf lit top world)
  (let ((g (cadr lit)))
    (cond ((pf-fail-p pf) pf)
          ((not (k-position lit (pf-clause pf))) pf)
          ((k-and-p g)
           (let ((pf (b-resolve pf lit
                                (b-instance (b-prelude 'acl2::sp-and-i world)
                                            (list (cons 'acl2::x (cadr g))
                                                  (cons 'acl2::y (caddr g)))
                                            world)
                                g world)))
             (bridge-split (bridge-split pf (k-not (cadr g)) nil world)
                           (k-not (caddr g)) nil world)))
          ((k-not-p g)
           (b-resolve pf lit
                      (b-instance (b-prelude 'acl2::sp-xm world)
                                  (list (cons 'acl2::x (cadr g))) world)
                      g world))
          (top
           (b-resolve pf lit
                      (b-instance (b-prelude 'acl2::sp-xm world)
                                  (list (cons 'acl2::x g)) world)
                      g world))
          (t pf))))

; PF with its literal F replaced by the clause form of F, the other
; literals kept: for (IMPLIES H C), the cut of an instance of SP-MP,
; ((NOT (IMPLIES H C)) (NOT H) C), against F gives (NOT H) and C in
; front, then (NOT H) is split into the negated conjuncts of H at the
; end, and C is put in clause form; for (NOT (NOT X)), a cut against
; ((NOT X) X), an instance of SP-XM, leaves X at the end, in clause form.
(defun bridge-unfold (pf f world)
  (cond ((pf-fail-p pf) pf)
        ((not (k-position f (pf-clause pf))) pf)
        ((k-call-p f 'acl2::implies 2)
         (let* ((h (cadr f))
                (c (caddr f))
                (pf (b-resolve (b-instance (b-prelude 'acl2::sp-mp world)
                                           (list (cons 'acl2::p h) (cons 'acl2::q c))
                                           world)
                               (k-not f) pf f world)))
           (bridge-unfold (bridge-split pf (k-not h) t world) c world)))
        ((and (k-not-p f) (k-not-p (cadr f)))
         (bridge-unfold (b-resolve pf f
                                   (b-instance (b-prelude 'acl2::sp-xm world)
                                               (list (cons 'acl2::x (cadr (cadr f)))) world)
                                   (cadr f) world)
                        (cadr (cadr f)) world))
        (t pf)))

; From PF of a one-literal clause (F), a proof of the clause form of F in
; its order, conclusion first (k-clause-form); a formula whose clause
; form the cuts leave in another order (a nested implication) is
; weakened to that order.
(defun bridge-out (pf world)
  (if (and (pf-p pf) (consp (pf-clause pf)) (atom (cdr (pf-clause pf))))
      (let* ((f (car (pf-clause pf)))
             (form (k-clause-form f))
             (result (bridge-unfold pf f world)))
        (if (and (pf-p result)
                 (not (equal (pf-clause result) form))
                 (k-included-p (pf-clause result) form))
            (b-weaken result form world)
          result))
    pf))
