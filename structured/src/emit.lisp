; emit.lisp: kernel text from proofs (structured/src/INTERFACE.md,
; section 4.3). The layout nests a proof used once in its user and makes
; a proof used more than once an outer deduction, cited by relative
; index. The encoding follows the prover writer's choices: rules 10 and
; 9 where the negative literal or the reversed equation call for them
; (made by the builders), rule 12 where it is shorter than rule 2, no
; instantiation that the enclosing rule's own match makes, default
; positions omitted, and a term written as a reference to the goal or an
; earlier outer conclusion where that is shorter.

(in-package "BOYMOO-STRUCTURED")

(program)

; == Printing data ==
;
; The printer accumulates characters in reverse order.

(defun emit-chars (string acc)
  (revappend (coerce string 'list) acc))

; The decimal digits of the natural number N.
(defun emit-natural (n acc)
  (emit-chars (boymoo-checker::decimal-text n) acc))

(defun emit-integer (n acc)
  (if (< n 0)
      (emit-natural (- 0 n) (cons #\- acc))
    (emit-natural n acc)))

(defun emit-rational (x acc)
  (if (integerp x)
      (emit-integer x acc)
    (emit-natural (denominator x)
                  (cons #\/ (emit-integer (numerator x) acc)))))

; The characters of a string or barred part, with the delimiter D and
; the backslash escaped.
(defun emit-escaped (chars d acc)
  (cond ((atom chars) acc)
        ((or (equal (car chars) d) (equal (car chars) #\\))
         (emit-escaped (cdr chars) d (cons (car chars) (cons #\\ acc))))
        (t (emit-escaped (cdr chars) d (cons (car chars) acc)))))

; Whether NAME can be written without bars and unqualified, by the
; checker's syntax (spec/formats.md, section 2).
(defun emit-plain-name-p (name)
  (and (boymoo-checker::plain-part-p name)
       (not (boymoo-checker::part-requires-qualification-p name 0 (length name)))))

(defun emit-name (name acc)
  (if (boymoo-checker::plain-part-p name)
      (emit-chars name acc)
    (cons #\| (emit-escaped (coerce name 'list) #\| (cons #\| acc)))))

; The symbol S, bare when reading its name in PACKAGE gives S back,
; otherwise qualified by its home package.
(defun emit-symbol (s package world acc)
  (let ((name (k-symbol-name s))
        (home (k-symbol-package s)))
    (if (and (emit-plain-name-p name)
             (not (equal home "KEYWORD"))
             (equal (k-intern name package world) s))
        (emit-chars name acc)
      (emit-name name (emit-chars "::" (emit-name home acc))))))

(mutual-recursion
 (defun emit-datum (x package world acc)
   (cond ((consp x)
          (cons #\) (emit-list-tail (cdr x) package world
                                    (emit-datum (car x) package world
                                                (cons #\( acc)))))
         ((symbolp x) (emit-symbol x package world acc))
         ((stringp x)
          (cons #\" (emit-escaped (coerce x 'list) #\" (cons #\" acc))))
         ((characterp x) (cons x (emit-chars "#\\" acc)))
         ((rationalp x) (emit-rational x acc))
         ((acl2-numberp x)
          (cons #\) (emit-rational (imagpart x)
                                   (cons #\Space (emit-rational (realpart x)
                                                                (emit-chars "#C(" acc))))))
         (t acc)))
 (defun emit-list-tail (x package world acc)
   (cond ((consp x)
          (emit-list-tail (cdr x) package world
                          (emit-datum (car x) package world (cons #\Space acc))))
         ((equal x nil) acc)
         (t (emit-datum x package world (emit-chars " . " acc))))))

; The text of the datum X with PACKAGE current.
(defun emit-print (x package world)
  (coerce (reverse (emit-datum x package world nil)) 'string))

; The printed length of X, for choosing the shorter of two encodings.
(defun emit-size (x world)
  (len (emit-datum x "ACL2" world nil)))

; == Counting uses ==
;
; USES is an association list from each shared identifier to the number
; of its uses. A shared proof's own deduction is visited at its first use
; only.

(defun emit-count-use (id uses)
  (let ((entry (assoc-equal id uses)))
    (if entry
        (cons (cons id (+ 1 (cdr entry))) (remove1-assoc-equal id uses))
      (cons (cons id 1) uses))))

(mutual-recursion
 (defun emit-count (pf uses)
   (let ((d (pf-deduction pf)))
     (cond ((equal (car d) :shared)
            (let ((seen (assoc-equal (cadr d) uses)))
              (if seen
                  (emit-count-use (cadr d) uses)
                (emit-count (caddr d) (emit-count-use (cadr d) uses)))))
           ((equal (car d) :rule)
            (emit-count-list (caddr d) uses))
           (t uses))))
 (defun emit-count-list (pfs uses)
   (if (consp pfs)
       (emit-count-list (cdr pfs) (emit-count (car pfs) uses))
     uses)))

; == Encoding one deduction ==

; The replacements of rule 12 for BINDINGS over the clause's VARIABLES in
; first-occurrence order: a bound variable's term, 0 for an unbound one,
; trailing zeros omitted.
(defun emit-positional (variables bindings)
  (if (consp variables)
      (let ((rest (emit-positional (cdr variables) bindings))
            (entry (assoc-equal (car variables) bindings)))
        (if (and (not entry) (atom rest))
            nil
          (cons (if entry (cdr entry) 0) rest)))
    nil))

; The binding list of the flat operands (V1 T1 ...) of rule 2.
(defun emit-flat-to-bindings (flat)
  (if (and (consp flat) (consp (cdr flat)))
      (cons (cons (car flat) (cadr flat)) (emit-flat-to-bindings (cddr flat)))
    nil))

(defun emit-bindings-to-flat (bindings)
  (if (consp bindings)
      (cons (car (car bindings))
            (cons (cdr (car bindings)) (emit-bindings-to-flat (cdr bindings))))
    nil))

; BINDINGS without the binding at position N from 0.
(defun emit-remove-nth (n bindings)
  (if (zp n) (cdr bindings) (cons (car bindings) (emit-remove-nth (- n 1) (cdr bindings)))))

; The conclusion of rule TAG on the conclusions PREMISES with OPERANDS,
; or NIL.
(defun emit-apply (tag premises operands world)
  (boymoo-checker::apply-rule tag premises operands nil world
                              (boymoo-checker::proof-limit)))


; The instance of the conclusion BASE by BINDINGS, or BASE when there are
; none.
(defun emit-instance (base bindings world)
  (if (consp bindings)
      (emit-apply 2 (list base) (emit-bindings-to-flat bindings) world)
    base))

; The fewest of BINDINGS, an instance of the first premise of rule TAG,
; that leave the rule's conclusion CLAUSE unchanged: from position N on,
; each binding is dropped when the conclusion stays the same. BASE is
; the conclusion of the premise before instantiation, SECOND that of the
; second premise.
(defun emit-reduce-bindings (n bindings base second tag operands clause world)
  (if (< n (len bindings))
      (let* ((fewer (emit-remove-nth n bindings))
             (instance (emit-instance base fewer world))
             (result (if instance
                         (emit-apply tag (list instance second) operands world)
                       nil)))
        (if (and result (equal (car result) clause))
            (emit-reduce-bindings n fewer base second tag operands clause world)
          (emit-reduce-bindings (+ n 1) bindings base second tag operands clause
                                world)))
    bindings))

; The first premise of PF, a cut or rewrite, with an instantiation that
; the rule's own match makes reduced or dropped.
(defun emit-reduce-premise (pf world)
  (let* ((pd (pf-deduction pf))
         (premise (car (caddr pd)))
         (d (pf-deduction premise)))
    (if (and (equal (car d) :rule) (equal (cadr d) 2))
        (let* ((base (car (caddr d)))
               (bindings (emit-flat-to-bindings (cadddr d)))
               (fewer (emit-reduce-bindings 0 bindings (pf-conclusion base)
                                            (pf-conclusion (cadr (caddr pd)))
                                            (cadr pd) (cadddr pd) (pf-clause pf)
                                            world)))
          (cond ((atom fewer) base)
                ((equal (len fewer) (len bindings)) premise)
                (t (pf-make (emit-instance (pf-conclusion base) fewer world)
                            (list :rule 2 (list base) (emit-bindings-to-flat fewer))))))
      premise)))

; The operands of rule 2 or rule 12, whichever is shorter, for the flat
; bindings FLAT of an instance of a premise with CLAUSE: (TAG . OPERANDS).
(defun emit-instance-operands (flat clause world)
  (let ((positional (emit-positional (k-clause-variables clause)
                                     (emit-flat-to-bindings flat))))
    (if (< (emit-size positional world) (emit-size flat world))
        (cons 12 positional)
      (cons 2 flat))))

; Term operands are wrapped as (:TERM T) until the last pass, which may
; write them as references.
(defun emit-wrap-terms (terms)
  (if (consp terms)
      (cons (list :term (car terms)) (emit-wrap-terms (cdr terms)))
    nil))

(defun emit-wrap-flat (flat)
  (if (and (consp flat) (consp (cdr flat)))
      (cons (car flat) (cons (list :term (cadr flat)) (emit-wrap-flat (cddr flat))))
    flat))

; (TAG . OPERANDS) as written for rule TAG with the resolved OPERANDS of
; a premise list whose first clause is CLAUSE.
(defun emit-operands (tag operands clause world)
  (cond ((member-equal tag '(1 3 6 7)) (cons tag (emit-wrap-terms operands)))
        ((equal tag 2)
         (let ((chosen (emit-instance-operands operands clause world)))
           (if (equal (car chosen) 12)
               (cons 12 (emit-wrap-terms (cdr chosen)))
             (cons 2 (emit-wrap-flat (cdr chosen))))))
        ((member-equal tag '(4 10))
         (cons tag (if (equal operands '(1 1)) nil operands)))
        ((member-equal tag '(5 9))
         (cons tag (if (equal (cadr operands) 1)
                       (car operands)
                     operands)))
        ((equal tag 8)
         (cons tag (list (list :term (car operands)) (list :term (cadr operands))
                         (caddr operands))))
        (t (cons tag operands))))

; == Layout ==
;
; The layout state is the list of the outer deductions placed so far,
; the latest first, each (ID DATUM CONCLUSION). A shared proof used more
; than once is placed before its first user and written (:REF ID) until
; the last pass gives its relative index.

(defun emit-placed-p (id outers)
  (and (consp outers)
       (or (equal id (car (car outers)))
           (emit-placed-p id (cdr outers)))))

; (DATUM . OUTERS) for PF.
(mutual-recursion
 (defun emit-node (pf uses outers world)
   (let ((d (pf-deduction pf)))
     (cond ((equal (car d) :cite)
            (cons (if (assoc-equal (list :fact (cadr d)) uses)
                      (list :ref (list :fact (cadr d)))
                    (cadr d))
                  outers))
           ((equal (car d) :ground) (cons (- 0 (cadr d)) outers))
           ((equal (car d) :shared)
            (let ((id (cadr d)))
              (cond ((< (cdr (assoc-equal id uses)) 2)
                     (emit-node (caddr d) uses outers world))
                    ((emit-placed-p id outers)
                     (cons (list :ref id) outers))
                    (t
                     (let ((inner (emit-node (caddr d) uses outers world)))
                       (cons (list :ref id)
                             (cons (list id (car inner) (pf-conclusion pf))
                                   (cdr inner))))))))
           (t
            (let* ((tag (cadr d))
                   (premises (if (member-equal tag '(4 5 9 10))
                                 (cons (emit-reduce-premise pf world)
                                       (cdr (caddr d)))
                               (caddr d)))
                   (written (if (and (member-equal tag '(4 5 9 10))
                                     (equal (car (pf-deduction (cadr premises))) :rule))
                                (emit-spine premises uses outers world)
                              (emit-nodes premises uses outers world)))
                   (encoded (emit-operands
                             tag (cadddr d)
                             (if (consp premises) (pf-clause (car premises)) nil)
                             world)))
              (cons (cons (car encoded) (append (car written) (cdr encoded)))
                    (cdr written)))))))
 ; The second premise of a cut or rewrite, the clause that the step
 ; changes, is placed as an outer deduction of its own, so that later
 ; deductions can refer to its terms; the first premise is nested.
 (defun emit-spine (premises uses outers world)
   (let* ((second (emit-node (cadr premises) uses outers world))
          (id (list :spine (len (cdr second))))
          (placed (cons (list id (car second) (pf-conclusion (cadr premises)))
                        (cdr second)))
          (first (emit-node (car premises) uses placed world)))
     (cons (list (car first) (list :ref id)) (cdr first))))
 (defun emit-nodes (pfs uses outers world)
   (if (consp pfs)
       (let* ((first (emit-node (car pfs) uses outers world))
              (rest (emit-nodes (cdr pfs) uses (cdr first) world)))
         (cons (cons (car first) (car rest)) (cdr rest)))
     (cons nil outers))))

; == References ==

; The path (L J1 ... Jn) of the first occurrence of TERM in CLAUSE, or
; NIL.
(mutual-recursion
 (defun emit-find-in-term (term x apath)
   (cond ((equal term x) (list (reverse apath)))
         ((and (consp x) (not (k-quoted-p x)) (not (consp (car x))))
          (emit-find-in-arguments term (cdr x) apath 1))
         (t nil)))
 (defun emit-find-in-arguments (term xs apath n)
   (if (consp xs)
       (or (emit-find-in-term term (car xs) (cons n apath))
           (emit-find-in-arguments term (cdr xs) apath (+ n 1)))
     nil)))

(defun emit-find-in-clause (term clause n)
  (if (consp clause)
      (let ((found (emit-find-in-term term (car clause) nil)))
        (if found
            (cons n (car found))
          (emit-find-in-clause term (cdr clause) (+ n 1))))
    nil))

; The sources (SOURCE . CLAUSE) of the outer deductions at positions K
; to LAST, seen from the outer deduction at POSITION.
(defun emit-source-range (k last position clauses)
  (if (or (> k last) (>= k position))
      nil
    (cons (cons (- position k) (nth (- k 1) clauses))
          (emit-source-range (+ k 1) last position clauses))))

; The candidate sources of references for the outer deduction at
; POSITION: (SOURCE . CLAUSE) for the goal, the HOISTED facts placed
; first, and the three outer conclusions before POSITION. CLAUSES holds
; the outer conclusions in order.
(defun emit-sources (position clauses goal hoisted)
  (cons (cons 0 goal)
        (append (emit-source-range 1 hoisted position clauses)
                (emit-source-range (max (+ hoisted 1) (- position 3)) (- position 1)
                                   position clauses))))

; The shortest reference to TERM among SOURCES, or TERM.
(defun emit-reference (term sources world)
  (if (consp sources)
      (let* ((path (emit-find-in-clause term (cdr (car sources)) 1))
             (other (emit-reference term (cdr sources) world)))
        (if path
            (let ((reference (cons (car (car sources)) path)))
              (if (< (emit-size reference world) (emit-size other world))
                  reference
                other))
          other))
    term))

; TERM with itself or its largest subterms written as references where
; that is shorter. A small term is written as it is.
(mutual-recursion
 (defun emit-reference-term (term sources world)
   (if (or (atom term) (k-quoted-p term) (< (acl2-count term) 4))
       term
     (let ((whole (emit-reference term sources world)))
       (if (equal whole term)
           (cons (car term) (emit-reference-terms (cdr term) sources world))
         whole))))
 (defun emit-reference-terms (terms sources world)
   (if (consp terms)
       (cons (emit-reference-term (car terms) sources world)
             (emit-reference-terms (cdr terms) sources world))
     nil)))

; DATUM with (:REF ID) replaced by its relative index from the outer
; deduction at POSITION and (:TERM T) by T or a shorter reference.
(defun emit-resolve (datum position places sources world)
  (cond ((atom datum) datum)
        ((equal (car datum) 'quote) datum)
        ((equal (car datum) :ref)
         (- position (cdr (assoc-equal (cadr datum) places))))
        ((equal (car datum) :term)
         (emit-reference-term (cadr datum) sources world))
        (t (cons (emit-resolve (car datum) position places sources world)
                 (emit-resolve (cdr datum) position places sources world)))))

; The places (ID . POSITION) of the outer deductions OUTERS, in order
; from 1.
(defun emit-places (outers n)
  (if (consp outers)
      (cons (cons (car (car outers)) n) (emit-places (cdr outers) (+ n 1)))
    nil))

(defun emit-outer-clauses (outers)
  (if (consp outers)
      (cons (car (caddr (car outers))) (emit-outer-clauses (cdr outers)))
    nil))

(defun emit-resolve-outers (outers position places clauses goal hoisted world)
  (if (consp outers)
      (cons (emit-resolve (cadr (car outers)) position places
                          (emit-sources position clauses goal hoisted) world)
            (emit-resolve-outers (cdr outers) (+ position 1) places clauses goal
                                 hoisted world))
    nil))

; == Hoisted facts ==
;
; A named fact whose clause holds a large term operand of the proof
; that the goal does not hold is placed first, as an outer deduction,
; so that the operand can be written as a reference to it.

; FOUND is (TERMS SEEN CITED), and the result is FOUND with the term
; operands of rules 1, 3, 6 and 7 and the terms of rule 2's bindings in
; PF added to TERMS, the shared identifiers visited added to SEEN, and
; the names of the facts cited added to CITED.
(mutual-recursion
 (defun emit-operand-terms (pf found)
   (let ((d (pf-deduction pf)))
     (cond ((equal (car d) :cite)
            (list (car found) (cadr found)
                  (if (and (symbolp (cadr d)) (not (member-equal (cadr d) (caddr found))))
                      (cons (cadr d) (caddr found))
                    (caddr found))))
           ((equal (car d) :shared)
            (if (member-equal (cadr d) (cadr found))
                found
              (emit-operand-terms (caddr d)
                                  (list (car found) (cons (cadr d) (cadr found))
                                        (caddr found)))))
           ((equal (car d) :rule)
            (let ((terms (cond ((member-equal (cadr d) '(1 3 6 7)) (cadddr d))
                               ((equal (cadr d) 2) (strip-cdrs (emit-flat-to-bindings (cadddr d))))
                               (t nil))))
              (emit-operand-terms-list (caddr d)
                                       (list (append terms (car found))
                                             (cadr found) (caddr found)))))
           (t found))))
 (defun emit-operand-terms-list (pfs found)
   (if (consp pfs)
       (emit-operand-terms-list (cdr pfs) (emit-operand-terms (car pfs) found))
     found)))

; Whether a term of TERMS large enough to be worth a reference occurs in
; CLAUSE and not in GOAL.
(defun emit-referable-p (terms clause goal)
  (and (consp terms)
       (or (and (consp (car terms))
                (not (k-quoted-p (car terms)))
                (> (acl2-count (car terms)) 8)
                (emit-find-in-clause (car terms) clause 1)
                (not (emit-find-in-clause (car terms) goal 1)))
           (emit-referable-p (cdr terms) clause goal))))

; The names of CITED to hoist.
(defun emit-hoisted-names (cited terms goal world)
  (cond ((atom cited) nil)
        ((emit-referable-p terms (car (k-fact (car cited) world)) goal)
         (cons (car cited) (emit-hoisted-names (cdr cited) terms goal world)))
        (t (emit-hoisted-names (cdr cited) terms goal world))))

; The outer deductions of the hoisted NAMES, latest first, and USES
; marked so that their citations refer to them.
(defun emit-hoist (names outers uses world)
  (if (consp names)
      (emit-hoist (cdr names)
                  (cons (list (list :fact (car names)) (car names) (k-fact (car names) world))
                        outers)
                  (cons (cons (list :fact (car names)) 0) uses)
                  world)
    (cons outers uses)))

; PF without the proofs that its :CARRY nodes carry (b-carry).
(mutual-recursion
 (defun emit-strip (pf)
   (let ((d (pf-deduction pf)))
     (cond ((atom d) pf)
           ((equal (car d) :carry) (emit-strip (cadr d)))
           ((equal (car d) :shared)
            (pf-make (pf-conclusion pf) (list :shared (cadr d) (emit-strip (caddr d)))))
           ((equal (car d) :rule)
            (pf-make (pf-conclusion pf)
                     (cons :rule (cons (cadr d) (cons (emit-strip-list (caddr d))
                                                      (cdddr d))))))
           (t pf))))
 (defun emit-strip-list (pfs)
   (if (consp pfs)
       (cons (emit-strip (car pfs)) (emit-strip-list (cdr pfs)))
     nil)))

; The kernel PROOF datum of PF, which carries no proofs, for the goal
; clause GOAL.
(defun emit-proof-stripped (pf goal world)
  (let* ((found (emit-operand-terms pf (list nil nil nil)))
         (names (emit-hoisted-names (reverse (caddr found)) (car found) goal world))
         (hoist (emit-hoist names nil (emit-count pf nil) world))
         (uses (cdr hoist))
         (top (emit-node pf uses (car hoist) world))
         (outers (reverse (if (and (consp (car top))
                                   (equal (car (car top)) :ref)
                                   (consp (cdr top))
                                   (equal (cadr (car top)) (car (cadr top))))
                              (cdr top)
                            (cons (list :top (car top) (pf-conclusion pf))
                                  (cdr top)))))
         (written (emit-resolve-outers outers 1 (emit-places outers 1)
                                       (emit-outer-clauses outers) goal (len names)
                                       world)))
    (if (consp (cdr written))
        written
      (car written))))

; The kernel PROOF datum of PF for the goal clause GOAL, without the
; proofs that PF carries.
(defun emit-proof (pf goal world)
  (emit-proof-stripped (emit-strip pf) goal world))

; == Entries ==

(defun emit-line (string)
  (concatenate 'string string (coerce (list #\Newline) 'string)))

; (in-package "PACKAGE") and a line feed.
(defun emit-in-package (package)
  (emit-line (concatenate 'string "(in-package \"" package "\")")))

; The text of the data ITEMS, each after a space.
(defun emit-items (items package world)
  (if (consp items)
      (concatenate 'string " " (emit-print (car items) package world)
                   (emit-items (cdr items) package world))
    ""))

; (by P ...): PROOFS are the entry's operands as data, measures or
; witnesses first.
(defun emit-by (proofs package world)
  (emit-line (concatenate 'string "(by" (emit-items proofs package world) ")")))

; (lemma NAME PROOF L ...).
(defun emit-lemma (name proof clause package world)
  (emit-line (concatenate 'string "(lemma" (emit-items (cons name (cons proof clause))
                                                      package world)
                          ")")))

; (define RULERS (F FORMALS BODY) ...).
(defun emit-define (rulers definitions package world)
  (emit-line (concatenate 'string "(define"
                          (emit-items (cons rulers definitions) package world) ")")))

; (c G ... F ...): the ground citations, negative integers, then the
; selectors.
(defun emit-count-entry (citations selectors)
  (emit-line (concatenate 'string "(c" (emit-items (append citations selectors) "ACL2" nil)
                          ")")))

(defun emit-skip ()
  (emit-line "(skip)"))

; == Self-check ==

; Whether the checker's own CHECK-OBLIGATION-PROOF accepts the PROOF
; datum, as emit-proof writes it, for the goal clause GOAL in WORLD,
; budgets included. This is the compiler's check of its own output, to
; report a fault or an exceeded budget at the step; the verdict on the
; output remains the compiled checker's.
(defun emit-check (proof goal world)
  (if (boymoo-checker::check-obligation-proof proof goal world) t nil))

; == The step mode ==
;
; In the step mode (structured/SPEC.md, section 12.2) every step is a
; lemma entry of its own. The elaborator marks each step's proof with
; (b-share (list :step NAME) PF), NAME the lemma's name; emit-steps
; writes those lemmas in dependency order, each citing the lemmas of the
; steps it uses, and the statement's proof from them.

(defun emit-step-id-p (id)
  (and (consp id) (equal (car id) :step)))

; The steps of PF, (NAME . PROOF), each after the steps it uses, added
; to STEPS in reverse order.
(mutual-recursion
 (defun emit-collect-steps (pf steps)
   (let ((d (pf-deduction pf)))
     (cond ((equal (car d) :carry)
            (emit-collect-steps (cadr d) (emit-collect-steps-list (caddr d) steps)))
           ((and (equal (car d) :shared) (emit-step-id-p (cadr d)))
            (if (assoc-equal (cadr (cadr d)) steps)
                steps
              (cons (cons (cadr (cadr d)) (caddr d))
                    (emit-collect-steps (caddr d) steps))))
           ((equal (car d) :shared) (emit-collect-steps (caddr d) steps))
           ((equal (car d) :rule) (emit-collect-steps-list (caddr d) steps))
           (t steps))))
 (defun emit-collect-steps-list (pfs steps)
   (if (consp pfs)
       (emit-collect-steps-list (cdr pfs) (emit-collect-steps (car pfs) steps))
     steps)))

; PF with each step below its top replaced by a citation of its lemma.
(mutual-recursion
 (defun emit-cite-steps (pf)
   (let ((d (pf-deduction pf)))
     (cond ((equal (car d) :carry) (emit-cite-steps (cadr d)))
           ((and (equal (car d) :shared) (emit-step-id-p (cadr d)))
            (pf-make (pf-conclusion pf) (list :cite (cadr (cadr d)))))
           ((equal (car d) :shared)
            (pf-make (pf-conclusion pf) (list :shared (cadr d) (emit-cite-steps (caddr d)))))
           ((equal (car d) :rule)
            (pf-make (pf-conclusion pf)
                     (list :rule (cadr d) (emit-cite-steps-list (caddr d)) (cadddr d))))
           (t pf))))
 (defun emit-cite-steps-list (pfs)
   (if (consp pfs)
       (cons (emit-cite-steps (car pfs)) (emit-cite-steps-list (cdr pfs)))
     nil)))

; (TEXT WORLD) after the lemma entries of STEPS, in order, from TEXT and
; WORLD; or a failure when a lemma's name is not new.
(defun emit-step-lemmas (steps text package world)
  (if (consp steps)
      (let* ((name (car (car steps)))
             (pf (emit-cite-steps (cdr (car steps))))
             (clause (pf-clause pf))
             (entry (emit-lemma name (emit-proof pf clause world) clause package world))
             (next (k-admit-lemma name clause world)))
        (if next
            (emit-step-lemmas (cdr steps) (concatenate 'string text entry) package next)
          (b-fail "a step's lemma name is not new" (list name))))
    (list text world)))

; (TEXT WORLD PROOF) for PF in the step mode: TEXT the lemma entries of
; its steps, WORLD the world after them, PROOF the datum that proves
; GOAL from them; or a failure.
(defun emit-steps (pf goal package world)
  (let* ((top (pf-deduction pf))
         (steps (reverse (emit-collect-steps pf nil)))
         (lemmas (emit-step-lemmas steps "" package world)))
    (if (pf-fail-p lemmas)
        lemmas
      (list (car lemmas) (cadr lemmas)
            (emit-proof (if (and (equal (car top) :shared) (emit-step-id-p (cadr top)))
                            (pf-make (pf-conclusion pf) (list :cite (cadr (cadr top))))
                          (emit-cite-steps pf))
                        goal (cadr lemmas))))))
