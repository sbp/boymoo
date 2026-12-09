; builders.lisp: one builder per kernel construction
; (structured/src/INTERFACE.md, section 3). A builder takes proofs and
; terms and returns a proof, the record (CONCLUSION . DEDUCTION) whose
; conclusion the checker's own APPLY-RULE computed, or a failure
; (:FAIL MESSAGE . DATA). A builder given a failure returns it unchanged,
; so that builders compose without tests between them. No other part of
; the compiler writes a deduction.

(in-package "BOYMOO-STRUCTURED")

(program)

; == Proofs and failures ==

(defun pf-make (conclusion deduction)
  (cons conclusion deduction))

(defun pf-fail-p (x)
  (and (consp x) (equal (car x) :fail)))

(defun pf-p (x)
  (and (consp x) (not (pf-fail-p x))))

(defun pf-conclusion (pf)
  (car pf))

(defun pf-clause (pf)
  (car (car pf)))

(defun pf-deduction (pf)
  (cdr pf))

(defun b-fail (message data)
  (cons :fail (cons message data)))

; The first failure among PFS, or NIL when there is none.
(defun b-first-failure (pfs)
  (cond ((atom pfs) nil)
        ((pf-fail-p (car pfs)) (car pfs))
        (t (b-first-failure (cdr pfs)))))

(defun b-conclusions (pfs)
  (if (consp pfs)
      (cons (pf-conclusion (car pfs)) (b-conclusions (cdr pfs)))
    nil))

(defun b-clauses (pfs)
  (if (consp pfs)
      (cons (pf-clause (car pfs)) (b-clauses (cdr pfs)))
    nil))

; The proof of rule TAG on PREMISES with the resolved OPERANDS, its
; conclusion computed by the checker's APPLY-RULE; GOAL serves rule 0
; only. A failure carries the rule, the premises' clauses and the
; operands.
(defun b-apply (tag premises operands goal world)
  (or (b-first-failure premises)
      (let ((conclusion (boymoo-checker::apply-rule
                         tag (b-conclusions premises) operands goal world
                         (boymoo-checker::proof-limit))))
        (if conclusion
            (pf-make conclusion (list :rule tag premises operands))
          (b-fail "the checker's rule does not apply"
                  (list tag (b-clauses premises) operands))))))

; == The rules ==

; The fact named by the symbol or string NAME. A ground fact is
; recorded by its index, which the emitter writes as -K.
(defun b-cite (name world)
  (let ((fact (k-fact name world)))
    (if fact
        (let ((k (k-ground-index name world)))
          (pf-make fact (if k (list :ground k) (list :cite name))))
      (b-fail "no fact of this name" (list name)))))

; The K-th ground clause.
(defun b-ground (k world)
  (let ((fact (k-ground-clause k world)))
    (if fact
        (pf-make fact (list :ground k))
      (b-fail "no ground clause of this index" (list k)))))

; PF carrying the proofs OTHERS, the finished steps of its block: its
; deduction is PF's, and OTHERS only bring their steps to the step mode
; and to a proof with holes (structured/SPEC.md, sections 12.2 and 12.3),
; which write every finished step as a lemma. Emission drops them.
(defun b-carry-proofs (others)
  (cond ((atom others) nil)
        ((pf-p (car others)) (cons (car others) (b-carry-proofs (cdr others))))
        (t (b-carry-proofs (cdr others)))))

(defun b-carry (pf others)
  (let ((others (b-carry-proofs others)))
    (if (or (not (pf-p pf)) (atom others))
        pf
      (pf-make (pf-conclusion pf) (list :carry pf others)))))

; PF, marked as the candidate outer deduction ID.
(defun b-share (id pf)
  (if (pf-fail-p pf)
      pf
    (pf-make (pf-conclusion pf) (list :shared id pf))))

; ((EQUAL TERM TERM)), rule 1.
(defun b-refl (term world)
  (b-apply 1 nil (list term) nil world))

; The flat operands (V1 T1 ...) of rule 2 for BINDINGS, without the
; pairs that bind a variable to itself.
(defun b-flat-bindings (bindings)
  (cond ((atom bindings) nil)
        ((equal (car (car bindings)) (cdr (car bindings)))
         (b-flat-bindings (cdr bindings)))
        (t (cons (car (car bindings))
                 (cons (cdr (car bindings))
                       (b-flat-bindings (cdr bindings)))))))

; PF instantiated by the binding list BINDINGS, rule 2 (the emitter
; writes rule 12 when that is shorter); PF itself when nothing changes.
(defun b-instance (pf bindings world)
  (let ((flat (b-flat-bindings bindings)))
    (if (or (pf-fail-p pf) (atom flat))
        pf
      (b-apply 2 (list pf) flat nil world))))

; The clause LITERALS, which must include PF's clause, rule 3.
(defun b-weaken (pf literals world)
  (b-apply 3 (list pf) literals nil world))

; The goal clause GOAL by rule 0, matching the literals of PF to the
; goal literals at POSITIONS.
(defun b-close (pf positions goal world)
  (b-apply 0 (list pf) positions goal world))

; The cut of literal I of P against literal J of Q: rule 4 when literal
; J of Q is (NOT B) and literal I of P matches B, otherwise rule 10, when
; literal I of P is (NOT A) and A matches literal J of Q.
(defun b-cut (p i q j world)
  (or (b-first-failure (list p q))
      (let ((four (b-apply 4 (list p q) (list i j) nil world)))
        (if (pf-p four)
            four
          (let ((ten (b-apply 10 (list p q) (list i j) nil world)))
            (if (pf-p ten)
                ten
              (b-fail "no cut of these literals"
                      (list (pf-clause p) i (pf-clause q) j))))))))

; The cut of the literal LP of P against the literal LQ of Q, their
; positions found by EQUAL.
(defun b-resolve (p lp q lq world)
  (or (b-first-failure (list p q))
      (let ((i (k-position lp (pf-clause p)))
            (j (k-position lq (pf-clause q))))
        (if (and i j)
            (b-cut p i q j world)
          (b-fail "a literal to cut is absent"
                  (list lp (pf-clause p) lq (pf-clause q)))))))

; The first cut of literal I of PF against a literal of EVIDENCE from
; position J on, EVIDENCE first: its literals are patterns that the cut
; instantiates.
(defun b-discharge-at (pf i evidence j count world)
  (if (> j count)
      nil
    (let ((cut (b-cut evidence j pf i world)))
      (if (pf-p cut)
          cut
        (b-discharge-at pf i evidence (+ j 1) count world)))))

; The first cut, PF first, of literal I of PF against an instance of
; EVIDENCE whose literal at position J or after is the complement C of
; that literal: EVIDENCE is first instantiated by matching its literal
; to C, so that the cut's own match leaves PF unchanged, and PF's other
; literals keep their places, the evidence's coming after them.
(defun b-discharge-instance-at (pf i c evidence j count world)
  (if (> j count)
      nil
    (let ((bindings (k-match (nth (- j 1) (pf-clause evidence)) c nil)))
      (or (and (not (equal bindings :no-match))
               (let ((cut (b-cut pf i (b-instance evidence bindings world) j world)))
                 (and (pf-p cut) cut)))
          (b-discharge-instance-at pf i c evidence (+ j 1) count world)))))

; PF without its literal L, cut against a literal of EVIDENCE that is
; its complement once EVIDENCE is instantiated: a fact that proves the
; condition L denies, or a hypothesis. PF's other literals keep their
; order and come first; the evidence's other literals follow them.
(defun b-discharge (pf l evidence world)
  (or (b-first-failure (list pf evidence))
      (let ((i (k-position l (pf-clause pf))))
        (if (not i)
            (b-fail "the literal to discharge is absent" (list l (pf-clause pf)))
          (or (b-discharge-instance-at pf i (k-negate l) evidence 1
                                       (len (pf-clause evidence)) world)
              (b-discharge-at pf i evidence 1 (len (pf-clause evidence)) world)
              (let ((j (k-position (k-negate l) (pf-clause evidence))))
                (and j (let ((cut (b-cut pf i evidence j world)))
                         (and (pf-p cut) cut))))
              (b-fail "the evidence does not discharge the literal"
                      (list l (pf-clause evidence))))))))

; SUBJECT rewritten at PATH with the equality literal I of EQ, left to
; right (rule 5) or, when REVERSE, right to left (rule 9).
(defun b-rewrite (eq i subject path reverse world)
  (b-apply (if reverse 9 5) (list eq subject) (list path i) nil world))

; ((EQUAL TERM REDUCT)), rule 6.
(defun b-beta (term world)
  (b-apply 6 nil (list term) nil world))

; ((EQUAL TERM 'VALUE)) for a primitive call on constants, rule 7.
(defun b-compute (term world)
  (b-apply 7 nil (list term) nil world))

; The written substitutions of rule 8: ((V T) ...) for each binding list.
(defun b-pair-bindings (bindings)
  (cond ((atom bindings) nil)
        ((equal (car (car bindings)) (cdr (car bindings)))
         (b-pair-bindings (cdr bindings)))
        (t (cons (list (car (car bindings)) (cdr (car bindings)))
                 (b-pair-bindings (cdr bindings))))))

(defun b-pair-substitutions (substitutions)
  (if (consp substitutions)
      (cons (b-pair-bindings (car substitutions))
            (b-pair-substitutions (cdr substitutions)))
    nil))

; ((PHI)) by rule 8 from P, the ordinal premise, and Q, the step premise,
; with the measure MEASURE and SUBSTITUTIONS, a list of binding lists.
(defun b-induct (p q phi measure substitutions world)
  (b-apply 8 (list p q)
           (list phi measure (b-pair-substitutions substitutions))
           nil world))

; == Rewriting with a stated result ==

; The positions of the literals of CLAUSE that are equalities, from N.
(defun b-equality-positions (clause n)
  (cond ((atom clause) nil)
        ((k-call-p (car clause) 'equal 2)
         (cons n (b-equality-positions (cdr clause) (+ n 1))))
        (t (b-equality-positions (cdr clause) (+ n 1)))))

; The bindings of NEW that are absent from OLD.
(defun b-new-bindings (new old)
  (cond ((atom new) nil)
        ((assoc-equal (car (car new)) old)
         (b-new-bindings (cdr new) old))
        (t (cons (car new) (b-new-bindings (cdr new) old)))))

; Rewrite with the equality literal I of EQ in the direction REVERSE so
; that the term OLD at PATH becomes NEW, or return NIL when its source
; side does not match OLD or its other side does not then match NEW.
(defun b-rewrite-to-literal (eq i reverse subject path old new world)
  (let* ((equation (nth (- i 1) (pf-clause eq)))
         (source (if reverse (caddr equation) (cadr equation)))
         (target (if reverse (cadr equation) (caddr equation)))
         (first (k-match source old nil)))
    (if (equal first :no-match)
        nil
      (let ((second (k-match target new first)))
        (if (equal second :no-match)
            nil
          ; All the bindings at once: a partial instance could capture a
          ; variable of the equation that also occurs in a bound term.
          (let ((result (b-rewrite (if (b-new-bindings second first)
                                       (b-instance eq second world)
                                     eq)
                                   i subject path reverse world)))
            (if (and (pf-p result)
                     (equal (k-at (pf-clause result) path) new))
                result
              nil)))))))

; The first rewrite, over the equality positions POSITIONS, left to right
; before right to left at each, that turns OLD at PATH into NEW.
(defun b-rewrite-to-positions (eq positions subject path old new world)
  (if (consp positions)
      (or (b-rewrite-to-literal eq (car positions) nil subject path old new world)
          (b-rewrite-to-literal eq (car positions) t subject path old new world)
          (b-rewrite-to-positions eq (cdr positions) subject path old new world))
    nil))

; SUBJECT with the term at PATH replaced by NEW, rewritten with an
; equality literal of EQ: the literal and direction are the first whose
; source side matches the old term and whose other side then matches
; NEW; variables bound only by the second match are bound first by an
; instance of EQ.
(defun b-rewrite-to (eq subject path new world)
  (or (b-first-failure (list eq subject))
      (let ((old (k-at (pf-clause subject) path)))
        (cond ((not old)
               (b-fail "no term at this path" (list (pf-clause subject) path)))
              ((equal old new)
               subject)
              (t
               (or (b-rewrite-to-positions
                    eq (b-equality-positions (pf-clause eq) 1)
                    subject path old new world)
                   (b-fail "no equality rewrites the term to the stated one"
                           (list (pf-clause eq) old new))))))))

; Rewrite with the equality literal I of EQ in the direction REVERSE
; when its source side matches OLD, else NIL.
(defun b-rewrite-with-literal (eq i reverse subject path old world)
  (let* ((equation (nth (- i 1) (pf-clause eq)))
         (source (if reverse (caddr equation) (cadr equation))))
    (if (equal (k-match source old nil) :no-match)
        nil
      (let ((result (b-rewrite eq i subject path reverse world)))
        (if (pf-p result) result nil)))))

(defun b-rewrite-with-positions (eq positions subject path old world)
  (if (consp positions)
      (or (b-rewrite-with-literal eq (car positions) nil subject path old world)
          (b-rewrite-with-literal eq (car positions) t subject path old world)
          (b-rewrite-with-positions eq (cdr positions) subject path old world))
    nil))

; SUBJECT rewritten at PATH with the first equality literal of EQ, left
; to right before right to left, whose source side matches the term
; there.
(defun b-rewrite-with (eq subject path world)
  (or (b-first-failure (list eq subject))
      (let ((old (k-at (pf-clause subject) path)))
        (if (not old)
            (b-fail "no term at this path" (list (pf-clause subject) path))
          (or (b-rewrite-with-positions
               eq (b-equality-positions (pf-clause eq) 1)
               subject path old world)
              (b-fail "no side of an equality matches the term"
                      (list (pf-clause eq) old)))))))

; == Beta, computation and opening ==

; SUBJECT with the lambda application at PATH reduced.
(defun b-beta-at (subject path world)
  (if (pf-fail-p subject)
      subject
    (b-rewrite (b-beta (k-at (pf-clause subject) path) world)
               1 subject path nil world)))

; SUBJECT with the primitive call on constants at PATH replaced by its
; value.
(defun b-compute-at (subject path world)
  (if (pf-fail-p subject)
      subject
    (b-rewrite (b-compute (k-at (pf-clause subject) path) world)
               1 subject path nil world)))

; Whether TERM is a lambda application.
(defun b-lambda-application-p (term)
  (and (consp term) (consp (car term))))

; SUBJECT reduced at PATH while a lambda application stands there.
(defun b-beta-all-at (subject path world)
  (if (and (pf-p subject)
           (b-lambda-application-p (k-at (pf-clause subject) path)))
      (b-beta-all-at (b-beta-at subject path world) path world)
    subject))

; SUBJECT with the call at PATH opened by its function's definition,
; then reduced while a lambda application stands at PATH.
(defun b-open (subject path world)
  (if (pf-fail-p subject)
      subject
    (let ((term (k-at (pf-clause subject) path)))
      (if (and (consp term) (symbolp (car term)) (k-definition (car term) world))
          (b-beta-all-at (b-rewrite (b-cite (car term) world) 1 subject path nil world)
                         path world)
        (b-fail "no definition to open at this path"
                (list (pf-clause subject) path))))))

; == Deciding IF ==

; The prelude fact NAME, or a failure that names it.
(defun b-prelude (name world)
  (if (k-fact name world)
      (b-cite name world)
    (b-fail "a prelude fact is absent; include structured/prelude/ first"
            (list name))))

; SUBJECT with the (IF 'C A B) at PATH decided by its constant test:
; if-nil for 'NIL; otherwise if-non-nil, whose side literal
; (EQUAL 'C 'NIL) is then computed to 'NIL.
(defun b-decide-constant-if (subject path c world)
  (if (equal c ''nil)
      (b-rewrite (b-cite "if-nil" world) 1 subject path nil world)
    (let ((decided (b-rewrite (b-cite "if-non-nil" world) 2 subject path nil world)))
      (if (pf-fail-p decided)
          decided
        (let ((side (k-position (k-equal c ''nil) (pf-clause decided))))
          (if side
              (b-compute-at decided (list side) world)
            decided))))))

; SUBJECT with the (IF C A B) at PATH replaced by A when VALUE is true,
; by B otherwise. A constant test is decided by the ground clauses and
; leaves no side literal. Otherwise SP-IFT leaves (NOT C), SP-IFF leaves
; C; with EVIDENCE, a proof whose clause holds the opposite literal, the
; side literal is cut away.
(defun b-decide-if (subject path value evidence world)
  (if (pf-fail-p subject)
      subject
    (let ((term (k-at (pf-clause subject) path)))
      (cond ((not (k-call-p term 'if 3))
             (b-fail "no IF at this path" (list (pf-clause subject) path)))
            ((k-quoted-p (cadr term))
             (b-decide-constant-if subject path (cadr term) world))
            (t
             (let* ((c (cadr term))
                    (side (if value (k-not c) c))
                    (decided (b-rewrite (b-prelude (if value 'acl2::sp-ift 'acl2::sp-iff)
                                                   world)
                                        1 subject path nil world)))
               (if (or (not evidence) (pf-fail-p decided))
                   decided
                 (b-discharge decided side evidence world))))))))

; == True from an equation ==

; PF with its literal L, (EQUAL F 'C) for a constant C other than NIL,
; replaced by F, the other literals kept after it. For 'T, the equation
; rewrites SP-TRUE, ('T), right to left; otherwise it rewrites F to 'C
; in ((EQUAL F 'NIL) F), an instance of the ground clause non-nil-true,
; and rule 7 computes (EQUAL 'C 'NIL) to 'NIL, a literal that inclusion
; ignores.
(defun b-true-from-equation (pf l world)
  (cond ((pf-fail-p pf) pf)
        ((not (and (k-call-p l 'equal 2)
                   (k-quoted-p (caddr l))
                   (not (equal (caddr l) ''nil))))
         (b-fail "not an equation with a constant other than NIL" (list l)))
        ((not (k-position l (pf-clause pf)))
         (b-fail "the equation is absent" (list l (pf-clause pf))))
        ((equal (caddr l) ''t)
         (b-rewrite pf (k-position l (pf-clause pf)) (b-prelude 'acl2::sp-true world)
                    '(1) t world))
        (t
         (let* ((f (cadr l))
                (base (b-instance (b-cite "non-nil-true" world)
                                  (list (cons 'acl2::x f)) world))
                (rewritten (b-rewrite pf (k-position l (pf-clause pf)) base '(1 1) nil world)))
           (b-compute-at rewritten '(1) world)))))

; == Hypotheses and case merges ==

; ((NOT E) E): the instance of SP-XM that makes the hypothesis E usable
; as an equation, with equality index 2.
(defun b-hyp-equation (e world)
  (b-instance (b-prelude 'acl2::sp-xm world) (list (cons 'acl2::x e)) world))

; The hypothesis H as a proof under itself: a clause holding H and the
; literal (k-negate H) that H contributes as a hypothesis. It is the
; instance ((NOT X) X) of SP-XM, with X := H, or X := Y for H = (NOT Y).
(defun b-assumption (h world)
  (b-instance (b-prelude 'acl2::sp-xm world)
              (list (cons 'acl2::x (if (k-not-p h) (cadr h) h)))
              world))

; PF with its literal L replaced by (NOT (NOT L)): the cut of the instance
; ((NOT (NOT L)) (NOT L)) of SP-XM against L.
(defun b-not-not (pf l world)
  (if (pf-fail-p pf)
      pf
    (b-resolve (b-hyp-equation (k-not l) world) (k-not l) pf l world)))

; From PT, proved under TEST (its clause holds the negation of TEST), and
; PF, proved under the negation of TEST (its clause holds TEST), the
; clause of both without those two literals. When one of them does not
; hold its literal, it proves the merged clause alone and is returned.
(defun b-case-merge (pt pf test world)
  (or (b-first-failure (list pt pf))
      (cond ((not (k-position (k-negate test) (pf-clause pt))) pt)
            ((not (k-position test (pf-clause pf))) pf)
            (t (b-resolve pf test pt (k-negate test) world)))))

; == Evaluation ==

; Whether every term of TERMS is a quoted constant.
(defun b-all-quoted-p (terms)
  (or (atom terms)
      (and (k-quoted-p (car terms)) (b-all-quoted-p (cdr terms)))))

(defun b-numbers-from (n count)
  (if (zp count) nil (cons n (b-numbers-from (+ n 1) (- count 1)))))

; SUBJECT with the term at PATH evaluated innermost first, left to
; right: each primitive call whose arguments are constants is replaced
; by its value (rule 7). Calls of defined functions, IF and lambda
; applications are left as they are.
(mutual-recursion
 (defun b-evaluate (subject path world)
   (if (pf-fail-p subject)
       subject
     (let ((term (k-at (pf-clause subject) path)))
       (if (or (atom term) (k-quoted-p term) (b-lambda-application-p term))
           subject
         (let* ((subject (b-evaluate-arguments
                          subject path (b-numbers-from 1 (len (cdr term))) world))
                (term (if (pf-p subject) (k-at (pf-clause subject) path) nil)))
           (if (and (pf-p subject)
                    (consp term)
                    (k-primitive-p (car term) world)
                    (b-all-quoted-p (cdr term)))
               (let ((computed (b-compute-at subject path world)))
                 (if (pf-p computed) computed subject))
             subject))))))
 (defun b-evaluate-arguments (subject path positions world)
   (if (consp positions)
       (b-evaluate-arguments
        (b-evaluate subject (append path (list (car positions))) world)
        path (cdr positions) world)
     subject)))
