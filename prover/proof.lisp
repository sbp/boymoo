(in-package "BOYMOO-PROVER")
(set-verify-guards-eagerness 0)

(defun proof-make-proof (facts definitions primitives)
  (list :proof facts definitions primitives))

(defun proof-proof-facts (proof)
  (cadr proof))

(defun proof-proof-definitions (proof)
  (caddr proof))

(defun proof-proof-primitives (proof)
  (cadddr proof))

(defun proof-proof-kind (proof)
  (or (car (cddddr proof)) :base))

(defun proof-proof-with-kind (proof kind)
  (let ((base (proof-make-proof (proof-proof-facts proof)
                                (proof-proof-definitions proof)
                                (proof-proof-primitives proof))))
    (if (eq kind :base)
        base
      (append base (list kind)))))

(defun proof-proof-with-facts (proof facts)
  (proof-proof-with-kind
   (proof-make-proof facts
                     (proof-proof-definitions proof)
                     (proof-proof-primitives proof))
   (proof-proof-kind proof)))

(defun proof-make-step (word data clause)
  (list :step word data clause))

(defun proof-step-p (value)
  (and (consp value)
       (eq (car value) :step)
       (consp (cdr value))
       (consp (cddr value))
       (consp (cdddr value))
       (null (cddddr value))))

(defun proof-step-word (step)
  (cadr step))

(defun proof-step-data (step)
  (caddr step))

(defun proof-step-clause (step)
  (cadddr step))

(defun proof-index-failure ()
  '(:failure "index" ""))

(defun proof-step-first (step)
  (let ((clause (proof-step-clause step)))
    (if (consp clause)
        (car clause)
      (proof-index-failure))))

(defun proof-sym (name package)
  (list "sym" package name))

(defun proof-cl (name)
  (proof-sym name "COMMON-LISP"))

(defconst *proof-nil* (proof-cl "NIL"))
(defconst *proof-t* (proof-cl "T"))
(defconst *proof-quote* (proof-cl "QUOTE"))
(defconst *proof-if* (proof-cl "IF"))
(defconst *proof-equal* (proof-cl "EQUAL"))
(defconst *proof-not* (proof-cl "NOT"))
(defconst *proof-cons* (proof-cl "CONS"))
(defconst *proof-consp* (proof-cl "CONSP"))
(defconst *proof-integerp* (proof-cl "INTEGERP"))
(defconst *proof-less* (proof-cl "<"))
(defconst *proof-plus* (proof-sym "BINARY-+" "ACL2"))
(defconst *proof-times* (proof-sym "BINARY-*" "ACL2"))
(defconst *proof-minus* (proof-sym "UNARY--" "ACL2"))
(defconst *proof-ordinalp* (proof-sym "O-P" "ACL2"))
(defconst *proof-ordinal-less* (proof-sym "O<" "ACL2"))
(defconst *proof-result* (proof-sym "SELF-RESULT" "ACL2"))

(defun proof-quote (datum)
  (list *proof-quote* datum))

(defconst *proof-false* (proof-quote *proof-nil*))
(defconst *proof-true* (proof-quote *proof-t*))
(defconst *proof-zero* (proof-quote 0))
(defconst *proof-one* (proof-quote 1))
(defconst *proof-neg-one* (proof-quote -1))

(defun proof-eq (left right)
  (list *proof-equal* left right))

(defun proof-neg (term)
  (list *proof-not* term))

(defun proof-ite (test yes no)
  (list *proof-if* test yes no))

(defun proof-freeze (datum)
  datum)

(defun proof-compound (datum)
  (or (null datum)
      (and (consp datum) (not (stringp (car datum))))))

(defun proof-is-call (term head)
  (and (consp term)
       (proof-compound term)
       (equal (car term) head)))

(mutual-recursion
 (defun proof-thaw (datum)
   (declare (xargs :measure (1+ (* 2 (acl2-count datum)))))
   (cond ((null datum) *proof-nil*)
         ((and (consp datum) (proof-compound datum))
          (proof-thaw-list datum))
         ((and (consp datum) (equal (car datum) "dot"))
          (if (endp (cdr datum))
              (proof-index-failure)
            (let ((tail (proof-thaw (cadr datum))))
              (if (failure-p tail) tail (list "dot" tail)))))
         (t datum)))
 (defun proof-thaw-list (data)
   (declare (xargs :measure (* 2 (acl2-count data))))
   (if (endp data)
       nil
     (let ((datum (proof-thaw (car data))))
       (if (failure-p datum)
           datum
         (let ((rest (proof-thaw-list (cdr data))))
           (if (failure-p rest) rest (cons datum rest))))))))

(defun proof-write (datum)
  (let ((thawed (proof-thaw datum)))
    (if (failure-p thawed) thawed (reader-write thawed))))

(defun proof-write-list (data)
  (if (endp data)
      nil
    (let ((datum (proof-write (car data))))
      (if (failure-p datum)
          datum
        (let ((rest (proof-write-list (cdr data))))
          (if (failure-p rest) rest (cons datum rest)))))))

(defun proof-form (word data)
  (let ((args (proof-write-list data)))
    (if (failure-p args)
        args
      (concatenate 'string "(" (text-join " " (cons word args)) ")"
                   (coerce (list #\Newline) 'string)))))

(defun proof-bytes-text (bytes)
  (concatenate 'string "b" (text-quoted bytes)))

(defun proof-paren-text (parts)
  (concatenate 'string "(" (text-join ", " parts)
               (if (and (consp parts) (endp (cdr parts))) ",)" ")")))

; The reader tags are strings. Symbol names and string datum contents are bytes.
(mutual-recursion
 (defun proof-datum-text (datum)
   (declare (xargs :measure (acl2-count datum)))
   (cond ((null datum) "()")
         ((eq datum t) "True")
         ((integerp datum) (decimal-text datum))
         ((stringp datum) (text-quoted datum))
         ((consp datum)
          (proof-paren-text
           (cons (proof-datum-text (car datum))
                 (proof-datum-text-items (cdr datum)
                                   (member-equal (car datum) '("sym" "str"))))))
         (t "")))
 (defun proof-datum-text-items (items byte-fields)
   (declare (xargs :measure (acl2-count items)))
   (if (endp items)
       nil
     (cons (if (and byte-fields (stringp (car items)))
               (proof-bytes-text (car items))
             (proof-datum-text (car items)))
           (proof-datum-text-items (cdr items) byte-fields)))))

(defun proof-length-failure (expected found)
  (list :failure "value"
        (if (< expected found)
            (concatenate 'string "too many values to unpack (expected "
                         (decimal-text expected) ")")
          (concatenate 'string "not enough values to unpack (expected "
                       (decimal-text expected) ", got " (decimal-text found) ")"))))

(mutual-recursion
 (defun proof-subst (term bindings)
   (declare (xargs :measure (acl2-count term)))
   (cond ((not (proof-compound term))
          (table-get bindings term term))
         ((endp term) (proof-index-failure))
         ((equal (car term) *proof-quote*) term)
         (t
          (let ((args (proof-subst-arguments (cdr term) bindings)))
            (if (failure-p args)
                args
              (cons (car term) args))))))
 (defun proof-subst-arguments (arguments bindings)
   (declare (xargs :measure (acl2-count arguments)))
   (if (endp arguments)
       nil
     (let ((first (proof-subst (car arguments) bindings)))
       (if (failure-p first)
           first
         (let ((rest (proof-subst-arguments (cdr arguments) bindings)))
           (if (failure-p rest) rest (cons first rest))))))))

(defun proof-change (term place old new)
  (declare (xargs :measure (acl2-count place)))
  (if (endp place)
      (if (equal term old)
          new
        (list :failure "assertion" ""))
    (let ((index (car place)))
      (cond ((not (proof-compound term)) '(:failure "assertion" ""))
            ((endp term) (proof-index-failure))
            ((or (equal (car term) *proof-quote*)
                 (not (and (integerp index) (< 0 index) (< index (len term)))))
             '(:failure "assertion" ""))
            (t
             (let ((changed (proof-change (nth index term) (cdr place) old new)))
               (if (failure-p changed)
                   changed
                 (append (take index term)
                         (cons changed (nthcdr (1+ index) term))))))))))

(defun proof-unique-items (items seen)
  (if (endp items)
      nil
    (if (member-equal (car items) seen)
        (proof-unique-items (cdr items) seen)
      (cons (car items) (proof-unique-items (cdr items) (cons (car items) seen))))))

(defun proof-unique (items)
  (proof-unique-items items nil))

(defun proof-bindings-table (pairs bindings)
  (if (endp pairs)
      bindings
    (proof-bindings-table (cdr pairs)
                         (table-put bindings (caar pairs) (cadar pairs)))))

; The serializer writes the deductions of a Step as the checker reads
; them. An emitted step records its absolute number and the clause that
; the checker concludes for it, which has the literals of the step's
; clause, perhaps in another order and with 'NIL. The traversal holds the
; step table, the reversed forms, and the next absolute number.
; References in a form count back from that number.
(defun proof-deduction-next (traversal)
  (caddr traversal))

(defun proof-deduction-add-form (form traversal)
  (list* (car traversal) (cons form (cadr traversal)) (1+ (proof-deduction-next traversal))
         (cdddr traversal)))

(defun proof-deduction-reference (entry traversal)
  (- (proof-deduction-next traversal) (car entry)))

; Add FORM, the deduction of STEP whose conclusion is CLAUSE, and give
; (entry . traversal).
(defun proof-deduction-record (step form clause traversal)
  (if (failure-p form)
      form
    (let ((entry (list (proof-deduction-next traversal) clause))
          (written (proof-deduction-add-form form traversal)))
      (cons entry (cons (acons step entry (car written)) (cdr written))))))

; The datum writer spells both representations of 1 and NIL alike.
; Compare the printed data without constructing text for each comparison.
(defun proof-deduction-datum-equal (left right)
  (declare (xargs :measure (acl2-count left)))
  (cond ((eq left t) (or (eq right t) (equal right 1)))
        ((eq right t) (equal left 1))
        ((null left) (or (null right) (equal right *proof-nil*)))
        ((null right) (equal left *proof-nil*))
        ((consp left)
         (and (consp right)
              (proof-deduction-datum-equal (car left) (car right))
              (proof-deduction-datum-equal (cdr left) (cdr right))))
        (t (equal left right))))

(defun proof-deduction-literal-position (literal clause index)
  (cond ((endp clause) 0)
        ((or (equal literal (car clause))
             (proof-deduction-datum-equal literal (car clause))) index)
        (t (proof-deduction-literal-position literal (cdr clause) (1+ index)))))

(defun proof-deduction-count (literal clause)
  (cond ((endp clause) 0)
        ((or (equal literal (car clause))
             (proof-deduction-datum-equal literal (car clause)))
         (1+ (proof-deduction-count literal (cdr clause))))
        (t (proof-deduction-count literal (cdr clause)))))

; The contraction of a clause: the first occurrence of each literal.
(defun proof-deduction-new-literals (clause seen)
  (if (endp clause)
      nil
    (let ((literal (car clause)))
      (if (posp (proof-deduction-literal-position literal seen 1))
          (proof-deduction-new-literals (cdr clause) seen)
        (cons literal (proof-deduction-new-literals (cdr clause) (cons literal seen)))))))

; Whether every literal of CLAUSE other than 'NIL is in CONCLUSION.
(defun proof-deduction-covered-p (clause conclusion)
  (cond ((endp clause) t)
        ((or (proof-deduction-datum-equal (car clause) *proof-false*)
             (posp (proof-deduction-literal-position (car clause) conclusion 1)))
         (proof-deduction-covered-p (cdr clause) conclusion))
        (t nil)))

(defun proof-deduction-repeats-p (clause)
  (and (consp clause)
       (or (posp (proof-deduction-literal-position (car clause) (cdr clause) 1))
           (proof-deduction-repeats-p (cdr clause)))))

(defun proof-deduction-remove-literal (clause position)
  (declare (xargs :measure (acl2-count clause)))
  (cond ((endp clause) nil)
        ((equal position 1) (cdr clause))
        (t (cons (car clause) (proof-deduction-remove-literal (cdr clause) (1- position))))))

(defun proof-deduction-put-literal (clause position literal)
  (declare (xargs :measure (acl2-count clause)))
  (cond ((endp clause) nil)
        ((equal position 1) (cons literal (cdr clause)))
        (t (cons (car clause) (proof-deduction-put-literal (cdr clause) (1- position) literal)))))

; The number of tokens, atoms and lists, of the text of TERM, or BOUND
; when it has at least that many.
(mutual-recursion
 (defun proof-deduction-tokens (term bound)
   (declare (xargs :measure (1+ (* 2 (acl2-count term)))))
   (cond ((zp bound) 0)
         ((and (consp term) (proof-compound term))
          (min bound (1+ (proof-deduction-tokens-list term (1- bound)))))
         (t 1)))
 (defun proof-deduction-tokens-list (terms bound)
   (declare (xargs :measure (* 2 (acl2-count terms))))
   (if (or (atom terms) (zp bound))
       0
     (let ((first (proof-deduction-tokens (car terms) bound)))
       (+ first (proof-deduction-tokens-list (cdr terms) (- bound first)))))))

; Whether the term reference REFERENCE has fewer tokens than TERM, which
; has TOKENS of them: a reference (P L J...) is a list of integers.
(defun proof-deduction-shorter-p (reference tokens)
  (< (1+ (len reference)) tokens))

; A term operand that stands at PATH in the conclusion of ENTRY is written
; as the term reference (P . PATH) when that is the shorter
; (spec/formats.md, section 6, "Term references").
(defun proof-deduction-term-or-reference (term entry path traversal)
  (let ((reference (cons (proof-deduction-reference entry traversal) path)))
    (if (and (consp term)
             (proof-compound term)
             (proof-deduction-shorter-p reference (proof-deduction-tokens term 64)))
        reference
      term)))

; The argument positions that lead to the first occurrence of TERM in
; SUBJECT, outside quotations and lambda bodies, or :none.
(mutual-recursion
 (defun proof-deduction-find (term subject)
   (declare (xargs :measure (acl2-count subject)))
   (cond ((proof-deduction-datum-equal term subject) nil)
         ((or (not (consp subject))
              (not (proof-compound subject))
              (equal (car subject) *proof-quote*))
          :none)
         (t (proof-deduction-find-list term (cdr subject) 1))))
 (defun proof-deduction-find-list (term subjects index)
   (declare (xargs :measure (acl2-count subjects)))
   (if (endp subjects)
       :none
     (let ((found (proof-deduction-find term (car subjects))))
       (if (eq found :none)
           (proof-deduction-find-list term (cdr subjects) (1+ index))
         (cons index found))))))

; The path (L J...) of the first occurrence of TERM in CLAUSE, or nil.
(defun proof-deduction-find-clause (term clause index)
  (if (endp clause)
      nil
    (let ((found (proof-deduction-find term (car clause))))
      (if (eq found :none)
          (proof-deduction-find-clause term (cdr clause) (1+ index))
        (cons index found)))))

; (entry . path) for TERM in one of the conclusions of the COUNT steps
; recorded last, or nil.
(defun proof-deduction-find-recent (term table count)
  (if (or (zp count) (endp table))
      nil
    (let ((found (proof-deduction-find-clause term (cadr (cdar table)) 1)))
      (if found
          (cons (cdar table) found)
        (proof-deduction-find-recent term (cdr table) (1- count))))))

; A term reference to an occurrence of TERM in the goal or in one of the
; conclusions of the last eight steps recorded, or nil.
(defun proof-deduction-locate (term traversal)
  (let ((in-goal (proof-deduction-find-clause term (cadddr traversal) 1)))
    (if in-goal
        (cons 0 in-goal)
      (let ((recent (proof-deduction-find-recent term (car traversal) 8)))
        (and recent
             (cons (proof-deduction-reference (car recent) traversal) (cdr recent)))))))

; A term of 5 tokens or more that stands in the goal or in a recent
; conclusion is written as a term reference to it, when that is the
; shorter.
(defun proof-deduction-whole-reference (term traversal)
  (if (not (and (consp term) (proof-compound term)))
      term
    (let* ((tokens (proof-deduction-tokens term 64))
           (reference (and (< 4 tokens) (proof-deduction-locate term traversal))))
      (if (and reference (proof-deduction-shorter-p reference tokens))
          reference
        term))))

; A term operand is a reference as a whole, or else each of its
; arguments, at any depth, may be one.
(mutual-recursion
 (defun proof-deduction-shared-term (term traversal)
   (declare (xargs :measure (acl2-count term)))
   (let ((whole (proof-deduction-whole-reference term traversal)))
     (if (or (not (equal whole term))
             (not (and (consp term) (proof-compound term)))
             (equal (car term) *proof-quote*)
             (< (proof-deduction-tokens term 6) 6))
         whole
       (cons (car term) (proof-deduction-shared-arguments (cdr term) traversal)))))
 (defun proof-deduction-shared-arguments (terms traversal)
   (declare (xargs :measure (acl2-count terms)))
   (if (atom terms)
       terms
     (cons (proof-deduction-shared-term (car terms) traversal)
           (proof-deduction-shared-arguments (cdr terms) traversal)))))

(defun proof-deduction-shared-pairs (pairs traversal)
  (if (endp pairs)
      nil
    (cons (list (caar pairs) (proof-deduction-shared-term (cadar pairs) traversal))
          (proof-deduction-shared-pairs (cdr pairs) traversal))))

(defun proof-deduction-weaken-operands (clause entry traversal)
  (if (endp clause)
      nil
    (let ((position (proof-deduction-literal-position (car clause) (cadr entry) 1)))
      (cons (if (posp position)
                (proof-deduction-term-or-reference (car clause) entry (list position) traversal)
              (proof-deduction-shared-term (car clause) traversal))
            (proof-deduction-weaken-operands (cdr clause) entry traversal)))))

; A rule-3 weakening of the conclusion of ENTRY to CLAUSE. A literal of
; CLAUSE that the premise has is a reference to it.
(defun proof-deduction-weaken-form (entry clause traversal)
  (proof-form "subsume" (cons (proof-deduction-reference entry traversal)
                              (proof-deduction-weaken-operands clause entry traversal))))

; A cut or rewrite removes or replaces one occurrence of its pivot, and
; the Step keeps the other occurrences. When the premise's conclusion has
; fewer of them, weaken it to the Step's clause first.
(defun proof-deduction-restore (original entry position traversal)
  (let ((literal (nth (1- position) original)))
    (if (and (< 1 (proof-deduction-count literal original))
             (< (proof-deduction-count literal (cadr entry)) 2))
        (let ((form (proof-deduction-weaken-form entry original traversal)))
          (if (failure-p form)
              form
            (cons (list (proof-deduction-next traversal) original)
                  (proof-deduction-add-form form traversal))))
      (cons entry traversal))))

(defun proof-deduction-instance (clause pairs)
  (let ((literals (proof-subst-arguments clause (proof-bindings-table pairs nil))))
    (if (failure-p literals) literals (proof-deduction-new-literals literals nil))))

; The variables of a term, outside quotations and lambda bodies.
(mutual-recursion
 (defun proof-deduction-variables (term found)
   (declare (xargs :measure (acl2-count term)))
   (cond ((not (proof-compound term))
          (if (member-equal term found) found (cons term found)))
         ((endp term) found)
         ((equal (car term) *proof-quote*) found)
         (t (proof-deduction-variables-list (cdr term) found))))
 (defun proof-deduction-variables-list (terms found)
   (declare (xargs :measure (acl2-count terms)))
   (if (endp terms)
       found
     (proof-deduction-variables-list (cdr terms)
                                     (proof-deduction-variables (car terms) found)))))

; The argument positions that lead to the first occurrence of VARIABLE in
; TERM, or :none.
(mutual-recursion
 (defun proof-deduction-variable-path (term variable)
   (declare (xargs :measure (acl2-count term)))
   (cond ((not (proof-compound term)) (if (equal term variable) nil :none))
         ((endp term) :none)
         ((equal (car term) *proof-quote*) :none)
         (t (proof-deduction-variable-path-list (cdr term) variable 1))))
 (defun proof-deduction-variable-path-list (terms variable index)
   (declare (xargs :measure (acl2-count terms)))
   (if (endp terms)
       :none
     (let ((path (proof-deduction-variable-path (car terms) variable)))
       (if (eq path :none)
           (proof-deduction-variable-path-list (cdr terms) variable (1+ index))
         (cons index path))))))

(defun proof-deduction-pair-values (pairs)
  (if (endp pairs)
      nil
    (cons (cadar pairs) (proof-deduction-pair-values (cdr pairs)))))

(defun proof-deduction-equation-p (literal)
  (and (proof-is-call literal *proof-equal*)
       (equal (len literal) 3)))

; Whether a rewrite whose equation is STEP, an instantiation, concludes
; the same with the instantiated Step in its place. Rules 5 and 9 match
; the side SIDE of the equation, 1 the left and 2 the right, and bind its
; variables as the instantiation does when the instantiation binds only
; those variables, puts none of the others into them, and makes no other
; literal equal to the equation.
(defun proof-deduction-matched-instance-p (step side)
  (let* ((data (proof-step-data step))
         (premise (car data))
         (pairs (cadr data)))
    (and (consp data)
         (proof-step-p premise)
         (consp (proof-step-clause premise))
         (consp (proof-step-clause step))
         (let* ((clause (proof-step-clause premise))
                (equation (car clause)))
           (and (proof-deduction-equation-p equation)
                (let* ((inside (proof-deduction-variables (nth side equation) nil))
                       (outside (set-difference-equal
                                 (proof-deduction-variables-list clause nil) inside)))
                  (and (subsetp-equal (strip-cars pairs) inside)
                       (not (intersectp-equal
                             outside
                             (proof-deduction-variables-list
                              (proof-deduction-pair-values pairs) nil)))
                       (let ((instance (proof-step-clause step)))
                         (zp (proof-deduction-literal-position
                              (car instance) (cdr instance) 1))))))))))

; Whether EQUALITY is the symmetric equality of proof-proof-symmetric: a
; rewrite at (1 1) of a reflexive equality (EQUAL A A) with a Step whose
; first literal is (EQUAL A B). Rule 9 rewrites with that Step itself.
(defun proof-deduction-symmetric-p (equality)
  (and (proof-step-p equality)
       (equal (proof-step-word equality) "substitute")
       (let ((data (proof-step-data equality)))
         (and (consp data)
              (consp (cdr data))
              (proof-step-p (car data))
              (proof-step-p (cadr data))
              (equal (cddr data) '(1 1))
              (let ((reflexive (proof-step-clause (cadr data)))
                    (equation (car (proof-step-clause (car data)))))
                (and (consp reflexive)
                     (endp (cdr reflexive))
                     (proof-deduction-equation-p (car reflexive))
                     (equal (cadr (car reflexive)) (caddr (car reflexive)))
                     (proof-deduction-equation-p equation)
                     (equal (cadr equation) (cadr (car reflexive)))))))))

(defun proof-deduction-cut (step premises traversal)
  (let* ((data (proof-step-data step))
         (positive (proof-step-clause (car data)))
         (negative (proof-step-clause (cadr data)))
         (first (proof-deduction-restore positive (car premises) 1 traversal))
         (second (and (not (failure-p first))
                      (proof-deduction-restore negative (cadr premises) 1 (cdr first)))))
    (cond ((failure-p first) first)
          ((failure-p second) second)
          (t (let* ((traversal (cdr second))
                    (left (car first))
                    (right (car second))
                    (i (proof-deduction-literal-position (car positive) (cadr left) 1))
                    (j (proof-deduction-literal-position (car negative) (cadr right) 1))
                    (references (list (proof-deduction-reference left traversal)
                                      (proof-deduction-reference right traversal))))
               (if (or (zp i) (zp j))
                   '(:failure "deduction" "cut literal")
                 (proof-deduction-record
                  step
                  (proof-form "cut" (if (and (equal i 1) (equal j 1))
                                        references
                                      (append references (list i j))))
                  (proof-deduction-new-literals
                   (append (proof-deduction-remove-literal (cadr left) i)
                           (proof-deduction-remove-literal (cadr right) j))
                   nil)
                  traversal)))))))

; A weakening whose clause has no literal outside its premise's
; conclusion is written as nothing: the deductions that use it take the
; positions of the literals in that conclusion.
(defun proof-deduction-emit (step operands traversal)
  (let ((word (proof-step-word step))
        (clause (proof-step-clause step)))
    (cond ((equal word "cut") (proof-deduction-cut step operands traversal))
          ((equal word "instantiate")
           (let ((premise (car operands)))
             (proof-deduction-record
              step
              (proof-form word (list (proof-deduction-reference premise traversal)
                                     (proof-deduction-shared-pairs (cadr operands) traversal)))
              (proof-deduction-instance (cadr premise) (cadr operands))
              traversal)))
          ((equal word "subsume")
           (let ((premise (car operands)))
             (if (and (proof-deduction-covered-p clause (cadr premise))
                      (not (proof-deduction-repeats-p (cadr premise))))
                 (cons premise (cons (acons step premise (car traversal)) (cdr traversal)))
               (proof-deduction-record
                step (proof-deduction-weaken-form premise clause traversal) clause traversal))))
          ((equal word "induct")
           (proof-deduction-record
            step
            (proof-form word (list* (proof-deduction-reference (car operands) traversal)
                                    (proof-deduction-reference (cadr operands) traversal)
                                    (cddr operands)))
            clause traversal))
          ((equal word "fact")
           (proof-deduction-record step (proof-form word operands) clause traversal))
          ((member-equal word '("beta" "compute"))
           (proof-deduction-record
            step (proof-form word (list (proof-deduction-shared-term (car operands) traversal)))
            clause traversal))
          (t '(:failure "deduction" "unknown proof step")))))

; The pairs of an instantiation whose equation is matched at PATH in the
; conclusion of ENTRY: a value that stands there is a term reference.
(defun proof-deduction-matched-pairs (pairs matched entry path traversal)
  (if (endp pairs)
      nil
    (let* ((pair (car pairs))
           (inner (proof-deduction-variable-path matched (car pair))))
      (cons (if (eq inner :none)
                (list (car pair) (proof-deduction-shared-term (cadr pair) traversal))
              (list (car pair)
                    (proof-deduction-term-or-reference
                     (cadr pair) entry (append path inner) traversal)))
            (proof-deduction-matched-pairs (cdr pairs) matched entry path traversal)))))

; The rewrite's conclusion: the subject's conclusion with LITERAL at
; POSITION, then the rest of the equation's conclusion, instantiated by
; PAIRS when the rewrite's match stands for an instantiation.
(defun proof-deduction-rewritten (subject position literal equation index pairs)
  (let* ((rest (proof-deduction-remove-literal equation index))
         (sides (if (endp pairs)
                    rest
                  (proof-subst-arguments rest (proof-bindings-table pairs nil)))))
    (if (failure-p sides)
        sides
      (proof-deduction-new-literals
       (append (proof-deduction-put-literal subject position literal) sides)
       nil))))

(defun proof-deduction-rewrite-shape-p (step)
  (let ((data (proof-step-data step)))
    (and (proof-step-p step)
         (consp data)
         (consp (cdr data))
         (proof-step-p (car data))
         (proof-step-p (cadr data))
         (posp (car (cddr data)))
         (<= (car (cddr data)) (len (proof-step-clause (cadr data)))))))

; After the subject of a rewrite is visited: (target path . traversal),
; where target is the subject's entry and path the place of the rewrite
; in its conclusion.
(defun proof-deduction-prepare-subject (step visited)
  (if (failure-p visited)
      visited
    (let* ((data (proof-step-data step))
           (original (proof-step-clause (cadr data)))
           (place (cddr data))
           (position (car place))
           (restored (proof-deduction-restore original (car visited) position (cdr visited))))
      (if (failure-p restored)
          restored
        (let ((literal (proof-deduction-literal-position
                        (nth (1- position) original) (cadr (car restored)) 1)))
          (if (zp literal)
              '(:failure "deduction" "rewrite literal")
            (list* (car restored) (cons literal (cdr place)) (cdr restored))))))))

(defun proof-deduction-matched-p (source side)
  (and (proof-step-p source)
       (equal (proof-step-word source) "instantiate")
       (proof-deduction-matched-instance-p source side)))

; How the equation CITED of a rewrite is written: :term for a beta or
; computation step whose term is the rewritten subterm, :pairs for an
; instantiation whose matched side is it, and :plain otherwise.
(defun proof-deduction-cited-mode (cited side matched table)
  (let ((word (proof-step-word cited))
        (data (proof-step-data cited)))
    (cond ((or matched (not (proof-step-p cited)) (not (consp data))
               (assoc-equal cited table))
           :plain)
          ((and (equal side 1) (member-equal word '("beta" "compute"))) :term)
          ((and (equal word "instantiate") (proof-step-p (car data))) :pairs)
          (t :plain))))

(defun proof-deduction-emit-term (cited prepared)
  (let ((target (car prepared))
        (path (cadr prepared))
        (traversal (cddr prepared)))
    (proof-deduction-record
     cited
     (proof-form (proof-step-word cited)
                 (list (proof-deduction-term-or-reference
                        (car (proof-step-data cited)) target path traversal)))
     (proof-step-clause cited)
     traversal)))

(defun proof-deduction-emit-pairs (cited side prepared premise)
  (if (failure-p premise)
      premise
    (let* ((traversal (cdr premise))
           (data (proof-step-data cited))
           (pairs (cadr data)))
      (proof-deduction-record
       cited
       (proof-form "instantiate"
                   (list (proof-deduction-reference (car premise) traversal)
                         (proof-deduction-matched-pairs
                          pairs (nth side (car (proof-step-clause (car data))))
                          (car prepared) (cadr prepared) traversal)))
       (proof-deduction-instance (cadr (car premise)) pairs)
       traversal))))

; The rewrite STEP with the equation CITED, written by EQUATION.
(defun proof-deduction-rewrite-finish (step cited backward matched source prepared equation)
  (if (failure-p equation)
      equation
    (let ((restored (proof-deduction-restore (proof-step-clause cited) (car equation) 1
                                             (cdr equation))))
      (if (failure-p restored)
          restored
        (let* ((traversal (cdr restored))
               (entry (car restored))
               (target (car prepared))
               (path (cadr prepared))
               (position (car (cddr (proof-step-data step))))
               (index (proof-deduction-literal-position
                       (car (proof-step-clause cited)) (cadr entry) 1))
               (clause (proof-deduction-rewritten
                        (cadr target) (car path) (nth (1- position) (proof-step-clause step))
                        (cadr entry) index (and matched (cadr (proof-step-data source)))))
               (references (list (proof-deduction-reference entry traversal)
                                 (proof-deduction-reference target traversal))))
          (cond ((zp index) '(:failure "deduction" "rewrite equation"))
                ((failure-p clause) clause)
                (t (proof-deduction-record
                    step
                    (proof-form (if backward "reverse" "substitute")
                                (if (equal index 1)
                                    (append references path)
                                  (append references (list path index))))
                    clause traversal))))))))

; The one-way match of rules 4, 5, 9 and 10 (spec/formats.md, section 6):
; PAIRS (VARIABLE TERM) extended so that PATTERN, instantiated, is TARGET,
; or :none.
(mutual-recursion
 (defun proof-deduction-match (pattern target pairs)
   (declare (xargs :measure (acl2-count pattern)))
   (cond ((eq pairs :none) :none)
         ((not (proof-compound pattern))
          (let ((previous (assoc-equal pattern pairs)))
            (cond ((not previous) (cons (list pattern target) pairs))
                  ((proof-deduction-datum-equal (cadr previous) target) pairs)
                  (t :none))))
         ((or (endp pattern) (equal (car pattern) *proof-quote*))
          (if (proof-deduction-datum-equal pattern target) pairs :none))
         ((and (consp target)
               (proof-compound target)
               (proof-deduction-datum-equal (car pattern) (car target))
               (equal (len pattern) (len target)))
          (proof-deduction-match-list (cdr pattern) (cdr target) pairs))
         (t :none)))
 (defun proof-deduction-match-list (patterns targets pairs)
   (declare (xargs :measure (acl2-count patterns)))
   (if (endp patterns)
       pairs
     (proof-deduction-match-list
      (cdr patterns) (cdr targets)
      (proof-deduction-match (car patterns) (car targets) pairs)))))

; The subterm of TERM at the argument positions PATH, or :none.
(defun proof-deduction-subterm (term path)
  (declare (xargs :measure (acl2-count path)))
  (cond ((endp path) term)
        ((and (consp term)
              (proof-compound term)
              (not (equal (car term) *proof-quote*))
              (posp (car path))
              (< (car path) (len term)))
         (proof-deduction-subterm (nth (car path) term) (cdr path)))
        (t :none)))

; The checker's cut of the conclusions FIRST, at its literal I, and SECOND,
; at its literal J: rule 10 when NEGATIVE, where the literal of FIRST is
; the negation, and rule 4 otherwise. The pattern comes from FIRST, and
; the match instantiates its remainder. Gives (conclusion . pairs) or
; :none.
(defun proof-deduction-cut-model (first i second j negative)
  (let* ((first-pivot (nth (1- i) first))
         (second-pivot (nth (1- j) second))
         (negation (if negative first-pivot second-pivot))
         (pairs (cond ((not (and (proof-is-call negation *proof-not*)
                                 (equal (len negation) 2)))
                       :none)
                      (negative (proof-deduction-match (cadr first-pivot) second-pivot nil))
                      (t (proof-deduction-match first-pivot (cadr second-pivot) nil))))
         (rest (if (eq pairs :none)
                   pairs
                 (proof-subst-arguments (proof-deduction-remove-literal first i)
                                        (proof-bindings-table pairs nil)))))
    (if (or (eq rest :none) (failure-p rest))
        :none
      (cons (proof-deduction-new-literals
             (append rest (proof-deduction-remove-literal second j)) nil)
            pairs))))

; The checker's rewrite of the literal (car PATH) of SUBJECT at the
; argument positions (cdr PATH) with the equality at INDEX of EQUATION,
; whose side SIDE is matched: 1 for rule 5 and 2 for rule 9. Gives the
; conclusion or :none.
(defun proof-deduction-rewrite-model (subject path equation index side)
  (let* ((literal (nth (1- (car path)) subject))
         (target (proof-deduction-subterm literal (cdr path)))
         (equality (nth (1- index) equation))
         (pairs (if (or (eq target :none) (not (proof-deduction-equation-p equality)))
                    :none
                  (proof-deduction-match (nth side equality) target nil))))
    (if (eq pairs :none)
        :none
      (let* ((table (proof-bindings-table pairs nil))
             (replacement (proof-subst (nth (- 3 side) equality) table))
             (changed (if (failure-p replacement)
                          replacement
                        (proof-change literal (cdr path) target replacement)))
             (rest (proof-subst-arguments (proof-deduction-remove-literal equation index) table)))
        (if (or (failure-p changed) (failure-p rest))
            :none
          (proof-deduction-new-literals
           (append (proof-deduction-put-literal subject (car path) changed) rest) nil))))))

(defun proof-deduction-same-literals-p (left right)
  (and (proof-deduction-covered-p left right)
       (proof-deduction-covered-p right left)))

; The cut CUT whose premise on the side NEGATIVE (the negative premise
; when true) stands for the instantiation INSTANCE, and whose other
; premise concludes SECOND, written with the instantiated Step, which
; concludes FIRST. CONTEXT is nil for the cut alone and
; (rewrite target path backward equality) for the equation of a rewrite.
; Gives (I J conclusion) for the cut alone, (I J conclusion INDEX clause)
; for the rewrite, where INDEX selects the equality in the cut's
; conclusion and clause is the rewrite's conclusion, or :none when the
; conclusion lacks or adds a literal of the Step's clause.
(defun proof-deduction-general-result (instance first second negative cut context)
  (let* ((data (proof-step-data cut))
         (top (if negative (cadr data) (car data)))
         (other (if negative (car data) (cadr data)))
         (source (proof-step-clause (car (proof-step-data instance))))
         (literals (proof-step-clause instance))
         (k (proof-deduction-literal-position (car (proof-step-clause top)) literals 1))
         (i (if (zp k) 0 (proof-deduction-literal-position (nth (1- k) source) first 1)))
         (j (proof-deduction-literal-position (car (proof-step-clause other)) second 1))
         (model (if (or (zp i) (zp j))
                    :none
                  (proof-deduction-cut-model first i second j negative))))
    (cond ((eq model :none) :none)
          ((not context)
           (if (proof-deduction-same-literals-p (car model) (proof-step-clause cut))
               (list i j (car model))
             :none))
          (t
           (let* ((place (proof-deduction-literal-position (nth 4 context) literals 1))
                  (equality (if (zp place)
                                (proof-index-failure)
                              (proof-subst (nth (1- place) source)
                                           (proof-bindings-table (cdr model) nil))))
                  (index (if (failure-p equality)
                             0
                           (proof-deduction-literal-position equality (car model) 1)))
                  (clause (if (zp index)
                              :none
                            (proof-deduction-rewrite-model
                             (cadr (cadr context)) (caddr context) (car model) index
                             (if (cadddr context) 2 1)))))
             (if (and (not (eq clause :none))
                      (proof-deduction-same-literals-p clause (proof-step-clause (car context))))
                 (list i j (car model) index clause)
               :none))))))

; Write the cut of the general result after the instantiated Step FIRST and
; the other premise SECOND are visited, then, for a rewrite, the rewrite
; with it as its equation.
(defun proof-deduction-general-finish (instance first second negative cut context traversal)
  (let ((result (proof-deduction-general-result
                 instance (cadr first) (cadr second) negative cut context)))
    (if (eq result :none)
        :none
      (let* ((i (car result))
             (j (cadr result))
             (conclusion (caddr result))
             (form (proof-form (if negative "negative-cut" "cut")
                               (append (list (proof-deduction-reference first traversal)
                                             (proof-deduction-reference second traversal))
                                       (if (and (equal i 1) (equal j 1)) nil (list i j))))))
        (cond ((failure-p form) form)
              ((not context) (proof-deduction-record cut form conclusion traversal))
              (t
               (let* ((entry (list (proof-deduction-next traversal) conclusion))
                      (written (proof-deduction-add-form form traversal))
                      (index (cadddr result))
                      (path (caddr context))
                      (references (list (proof-deduction-reference entry written)
                                        (proof-deduction-reference (cadr context) written))))
                 (proof-deduction-record
                  (car context)
                  (proof-form (if (cadddr context) "reverse" "substitute")
                              (if (equal index 1)
                                  (append references path)
                                (append references (list path index))))
                  (car (cddddr result))
                  written))))))))

; The visit of a rewrite goes down from the rewrite to its equation, from
; a symmetric equality to the equality it reverses, from a matched
; instantiation to its premise, and from an instantiation to its premise.
; The measures order these calls.
(mutual-recursion
 (defun proof-deduction-visit (step traversal)
   (declare (xargs :measure (+ 4 (* 10 (acl2-count step)))))
   (if (not (proof-step-p step))
       '(:failure "attribute" "")
     (let ((previous (assoc-equal step (car traversal))))
       (cond (previous (cons (cdr previous) traversal))
             ((equal (proof-step-word step) "substitute")
              (proof-deduction-visit-rewrite step traversal))
             ((equal (proof-step-word step) "cut")
              (proof-deduction-visit-cut step traversal))
             (t (let ((operands (proof-deduction-visit-operands (proof-step-data step) traversal)))
                  (if (failure-p operands)
                      operands
                    (proof-deduction-emit step (car operands) (cdr operands)))))))))

 ; A cut whose premise is an instantiation, under weakenings written as
 ; nothing, cites the instantiated Step when the cut's own match gives a
 ; conclusion with the literals of the Step: rule 4 matches the positive
 ; premise's literal and rule 10 the negative premise's.
 (defun proof-deduction-visit-cut (step traversal)
   (declare (xargs :measure (+ 3 (* 10 (acl2-count step)))))
   (let ((data (proof-step-data step)))
     (if (not (and (proof-step-p step) (consp data) (consp (cdr data))))
         (proof-index-failure)
       (let ((positive (proof-deduction-general-side (car data) (cadr data) nil step nil traversal)))
         (if (not (eq positive :none))
             positive
           (let ((negative (proof-deduction-general-side (cadr data) (car data) t step nil traversal)))
             (if (not (eq negative :none))
                 negative
               (let ((operands (proof-deduction-visit-operands data traversal)))
                 (if (failure-p operands)
                     operands
                   (proof-deduction-emit step (car operands) (cdr operands)))))))))))

 ; The premise G of the cut CUT, whose other premise is OTHER, looked at
 ; through the weakenings written as nothing above an instantiation. The
 ; instantiated Step and the other premise are visited only when the
 ; model, on the Steps' clauses, gives the Step's literals. Gives :none
 ; when the instantiation stays.
 (defun proof-deduction-general-side (g other negative cut context traversal)
   (declare (xargs :measure (+ 2 (* 10 (+ (acl2-count g) (acl2-count other))))))
   (let ((data (proof-step-data g)))
     (cond ((or (not (proof-step-p g))
                (not (consp data))
                (not (proof-step-p (car data)))
                (not (proof-step-p other))
                (assoc-equal g (car traversal)))
            :none)
           ((and (equal (proof-step-word g) "subsume")
                 (proof-deduction-covered-p (proof-step-clause g) (proof-step-clause (car data))))
            (proof-deduction-general-side (car data) other negative cut context traversal))
           ((equal (proof-step-word g) "instantiate")
            (proof-deduction-general-visit
             g other
             (proof-deduction-general-result
              g (proof-step-clause (car data)) (proof-step-clause other) negative cut context)
             negative cut context traversal))
           (t :none))))

 ; PLAN is the model's result on the Steps' clauses.
 (defun proof-deduction-general-visit (instance other plan negative cut context traversal)
   (declare (xargs :measure (+ 1 (* 10 (+ (acl2-count instance) (acl2-count other))))))
   (if (or (eq plan :none)
           (not (proof-step-p instance))
           (not (consp (proof-step-data instance))))
       :none
     (let ((first (proof-deduction-visit (car (proof-step-data instance)) traversal)))
       (if (failure-p first)
           first
         (let ((second (proof-deduction-visit other (cdr first))))
           (if (failure-p second)
               second
             (proof-deduction-general-finish
              instance (car first) (car second) negative cut context (cdr second))))))))

 ; The equation E of the rewrite STEP looked at through the weakenings
 ; written as nothing above a cut. When the premise of the cut that holds
 ; the equality is an instantiation, the rewrite's match may make it.
 (defun proof-deduction-general-equation (e source backward step prepared)
   (declare (xargs :measure (+ 6 (* 10 (acl2-count e)))))
   (let ((data (proof-step-data e))
         (equality (car (proof-step-clause source))))
     (cond ((or (not (proof-step-p e))
                (not (consp data))
                (not (proof-step-p (car data)))
                (assoc-equal e (car (cddr prepared))))
            :none)
           ((and (equal (proof-step-word e) "subsume")
                 (proof-deduction-covered-p (proof-step-clause e) (proof-step-clause (car data))))
            (proof-deduction-general-equation (car data) source backward step prepared))
           ((and (equal (proof-step-word e) "cut") (consp (cdr data)))
            (let ((context (list step (car prepared) (cadr prepared) backward equality)))
              (cond ((posp (proof-deduction-literal-position
                            equality (cdr (proof-step-clause (car data))) 1))
                     (proof-deduction-general-side (car data) (cadr data) nil e context
                                                   (cddr prepared)))
                    ((posp (proof-deduction-literal-position
                            equality (cdr (proof-step-clause (cadr data))) 1))
                     (proof-deduction-general-side (cadr data) (car data) t e context
                                                   (cddr prepared)))
                    (t :none))))
           (t :none))))

 ; The subject comes first, so that the equation's terms can refer to
 ; it. A symmetric equality gives rule 9 with the equality it reverses,
 ; and an instantiation that the rewrite's match makes gives the
 ; uninstantiated equation.
 (defun proof-deduction-visit-rewrite (step traversal)
   (declare (xargs :measure (+ 3 (* 10 (acl2-count step)))))
   (if (not (proof-deduction-rewrite-shape-p step))
       (proof-index-failure)
     (let* ((equality (car (proof-step-data step)))
            (backward (proof-deduction-symmetric-p equality)))
       (proof-deduction-visit-equation
        equality backward
        (proof-deduction-matched-p (if backward (car (proof-step-data equality)) equality)
                                   (if backward 2 1))
        step
        (proof-deduction-prepare-subject
         step (proof-deduction-visit (cadr (proof-step-data step)) traversal))))))

 (defun proof-deduction-visit-equation (equality backward matched step prepared)
   (declare (xargs :measure (+ 7 (* 10 (acl2-count equality)))))
   (let ((source (if backward (car (proof-step-data equality)) equality))
         (side (if backward 2 1)))
     (cond ((failure-p prepared) prepared)
           (matched (proof-deduction-visit-cited (car (proof-step-data source))
                                                 side backward matched source step prepared))
           (t (let ((general (proof-deduction-general-equation
                              source source backward step prepared)))
                (if (eq general :none)
                    (proof-deduction-visit-cited source side backward matched source step prepared)
                  general))))))

 (defun proof-deduction-visit-cited (cited side backward matched source step prepared)
   (declare (xargs :measure (+ 5 (* 10 (acl2-count cited)))))
   (let ((mode (proof-deduction-cited-mode cited side matched (car (cddr prepared)))))
     (proof-deduction-rewrite-finish
      step cited backward matched source prepared
      (cond ((eq mode :term) (proof-deduction-emit-term cited prepared))
            ((eq mode :pairs)
             (proof-deduction-emit-pairs
              cited side prepared
              (proof-deduction-visit (car (proof-step-data cited)) (cddr prepared))))
            (t (proof-deduction-visit cited (cddr prepared)))))))

 (defun proof-deduction-visit-operands (data traversal)
   (declare (xargs :measure (+ 4 (* 10 (acl2-count data)))))
   (if (endp data)
       (cons nil traversal)
     (let ((first (if (proof-step-p (car data))
                      (proof-deduction-visit (car data) traversal)
                    (cons (car data) traversal))))
       (if (failure-p first)
           first
         (let ((rest (proof-deduction-visit-operands (cdr data) (cdr first))))
           (if (failure-p rest)
               rest
             (cons (cons (car first) (car rest)) (cdr rest)))))))))

; The checker takes the last outer deduction's conclusion as the proof's.
; When the last Step is a weakening that is written as nothing and its
; premise is not the last deduction, write the weakening.
(defun proof-serialize-goal-deductions (last goal)
  (let ((visited (proof-deduction-visit last (list nil nil 1 goal))))
    (if (failure-p visited)
        visited
      (let ((entry (car visited))
            (traversal (cdr visited)))
        (if (equal (car entry) (1- (proof-deduction-next traversal)))
            (reverse (cadr traversal))
          (let ((form (proof-deduction-weaken-form entry (proof-step-clause last) traversal)))
            (if (failure-p form)
                form
              (reverse (cons form (cadr traversal))))))))))

(defun proof-serialize-deductions (last)
  (proof-serialize-goal-deductions last nil))

; Tactics resolve their local names in these blocks. The driver then
; encloses each sequence of deductions in its certificate entry.
(defconst *proof-end-deduction* "(end-deduction)")
(defconst *proof-skip-text* (proof-form "skip" nil))

; The first literal of CLAUSE other than 'NIL, as a clause, or nil.
(defun proof-entry-formula-goal (clause)
  (cond ((endp clause) nil)
        ((proof-deduction-datum-equal (car clause) *proof-false*)
         (proof-entry-formula-goal (cdr clause)))
        (t (list (car clause)))))

; The goal of a lemma's proof is its written literals. The goal of a
; theorem's proof is the clause of its formula alone, whose literal is
; the one that the proof concludes when the checker accepts it. The goals
; of other obligations are not known here.
(defun proof-entry-goal (kind fields proofs)
  (cond ((equal kind "lemma") (cdr fields))
        ((and (equal kind "theorem") (consp proofs) (proof-step-p (car proofs)))
         (proof-entry-formula-goal (proof-step-clause (car proofs))))
        (t nil)))

(defun proof-entry-proofs (proofs goal)
  (if (endp proofs)
      (list nil nil)
    (let ((steps (proof-serialize-goal-deductions (car proofs) goal)))
      (if (failure-p steps)
          steps
        (let ((rest (proof-entry-proofs (cdr proofs) goal)))
          (if (failure-p rest)
              rest
            (list (cons (len steps) (car rest))
                  (append steps (cons (string-append *proof-end-deduction* (string #\Newline)) (cadr rest))))))))))

(defun proof-proof-entry (kind name fields proofs)
  (let ((header (proof-form kind fields)))
    (if (failure-p header)
        header
      (let ((body (proof-entry-proofs proofs (proof-entry-goal kind fields proofs))))
        (if (failure-p body)
            body
          (list kind name (car body) (text-join "" (cons header (cadr body)))))))))

(defun proof-proof-add-definition (proof name formals body)
  (let* ((formals (if (equal formals *proof-nil*) nil formals))
         (definitions (table-put (proof-proof-definitions proof)
                                   name (list formals body)))
         (clause (list (proof-eq (cons name formals) body)))
         (facts (table-put (proof-proof-facts proof) name clause)))
    (proof-proof-with-kind
     (proof-make-proof facts definitions (proof-proof-primitives proof))
     (proof-proof-kind proof))))

(defun proof-add-ground-definitions (definitions proof)
  (if (endp definitions)
      proof
    (let ((definition (car definitions)))
      (proof-add-ground-definitions
       (cdr definitions)
       (proof-proof-add-definition proof (car definition) (cadr definition)
                                   (caddr definition))))))

(defun proof-init-records (records proof)
  (if (endp records)
      (proof-make-proof (proof-proof-facts proof)
                        (proof-proof-definitions proof)
                        (seq-sorted (proof-proof-primitives proof)))
    (let* ((record (car records))
           (word (car record))
           (data (cdr record))
           (name (car data))
           (next (cond ((equal word "clause")
                        (proof-proof-with-facts
                         proof (table-put (proof-proof-facts proof) name (cdr data))))
                       ((equal word "define")
                        (proof-add-ground-definitions (cdr data) proof))
                       ((and (equal word "primitive")
                             (not (member-equal name (proof-proof-primitives proof))))
                        (proof-make-proof (proof-proof-facts proof)
                                          (proof-proof-definitions proof)
                                          (cons name (proof-proof-primitives proof))))
                       (t proof))))
      (proof-init-records (cdr records) next))))

(defun proof-nonidentity-pairs (bindings)
  (if (endp bindings)
      nil
    (let* ((pair (car bindings))
           (size (len pair)))
      (if (equal size 2)
          (let ((rest (proof-nonidentity-pairs (cdr bindings))))
            (cond ((failure-p rest) rest)
                  ((equal (car pair) (cadr pair)) rest)
                  (t (cons pair rest))))
        (proof-length-failure 2 size)))))

(defun proof-proof-instantiate (proof step bindings)
  (declare (ignore proof))
  (let ((pairs (proof-nonidentity-pairs bindings)))
    (cond ((failure-p pairs) pairs)
          ((endp pairs) step)
          (t
           (let ((mapping (proof-bindings-table pairs nil)))
             (if (equal (len mapping) (len pairs))
                 (let ((clause (proof-subst-arguments (proof-step-clause step) mapping)))
                   (if (failure-p clause)
                       clause
                     (proof-make-step "instantiate" (list step pairs) clause)))
               '(:failure "assertion" "")))))))

(defun proof-proof-fact (proof name bindings)
  (let* ((name (if (stringp name) (list "str" name) name))
         (fact (assoc-equal name (proof-proof-facts proof))))
    (if fact
        (proof-proof-instantiate proof (proof-make-step "fact" (list name) (cdr fact))
                                 bindings)
      (list :failure "key" ""))))

(defun proof-subsumed-p (source clause)
  (if (endp source)
      t
    (and (or (equal (car source) *proof-false*)
             (member-equal (car source) clause))
         (proof-subsumed-p (cdr source) clause))))

(defun proof-proof-subsume (proof step clause)
  (declare (ignore proof))
  (let ((original (proof-step-clause step)))
    (cond ((equal original clause) step)
          ((proof-subsumed-p original clause)
           (proof-make-step "subsume" (cons step clause) clause))
          (t (list :failure "assertion" "")))))

(defun proof-without-literal (clause literal)
  (if (endp clause)
      nil
    (if (equal (car clause) literal)
        (proof-without-literal (cdr clause) literal)
      (cons (car clause) (proof-without-literal (cdr clause) literal)))))

(defun proof-proof-tidy (proof step)
  (proof-proof-subsume proof step
                       (proof-unique (proof-without-literal
                                      (proof-step-clause step) *proof-false*))))

(defun proof-proof-front (proof step literal)
  (let ((clause (proof-step-clause step)))
    (if (member-equal literal clause)
        (proof-proof-subsume
         proof step (cons literal (proof-without-literal clause literal)))
      '(:failure "assertion" ""))))

(defun proof-proof-cut (proof positive negative)
  (let* ((negative-first (proof-step-first negative))
         (positive-first (proof-step-first positive)))
    (cond ((failure-p negative-first) negative-first)
          ((failure-p positive-first) positive-first)
          ((equal negative-first (proof-neg positive-first))
           (proof-proof-tidy
            proof (proof-make-step "cut" (list positive negative)
                                   (append (cdr (proof-step-clause positive))
                                           (cdr (proof-step-clause negative))))))
          (t '(:failure "assertion" "")))))

(defun proof-discharge-error (step evidence-first)
  (let ((first (proof-write evidence-first)))
    (if (failure-p first)
        first
      (let ((clause (proof-write-list (proof-step-clause step))))
        (if (failure-p clause)
            clause
          '(:failure "value" ""))))))

(defun proof-discharge-sides (sides proof step evidence main evidence-first)
  (if (endp sides)
      (proof-discharge-error step evidence-first)
    (let* ((side (car sides))
           (positive (equal side (proof-neg evidence-first))))
      (cond ((and (not positive) (not (equal evidence-first (proof-neg side))))
             (proof-discharge-sides (cdr sides) proof step evidence main evidence-first))
            ((equal (proof-step-clause evidence) (list evidence-first side)) step)
            (t
             (let ((guard (proof-proof-front proof step side)))
               (if (failure-p guard)
                   guard
                 (let ((result (if positive
                                   (proof-proof-cut proof evidence guard)
                                 (proof-proof-cut proof guard evidence))))
                   (if (failure-p result)
                       result
                     (proof-proof-front proof result main))))))))))

(defun proof-discharge (proof step evidence)
  (let* ((main (proof-step-first step))
         (evidence-first (proof-step-first evidence)))
    (cond ((failure-p main) main)
          ((failure-p evidence-first) evidence-first)
          (t (proof-discharge-sides (cdr (proof-step-clause step))
                                     proof step evidence main evidence-first)))))

(defun proof-use-evidence (evidence proof step used)
  (if (endp evidence)
      step
    (let* ((premise (car evidence))
           (first (proof-step-first premise)))
      (cond ((failure-p first) first)
            ((member-equal first used)
             (proof-use-evidence (cdr evidence) proof step used))
            (t
             (let ((discharged (proof-discharge proof step premise)))
               (if (failure-p discharged)
                   discharged
                 (proof-use-evidence
                  (cdr evidence) proof discharged (cons first used)))))))))

(defun proof-proof-use (proof name bindings evidence)
  (let ((step (proof-proof-fact proof name bindings)))
    (if (failure-p step) step (proof-use-evidence evidence proof step nil))))

(defun proof-rewrite-at (step equality place old new)
  (if (endp place)
      (proof-index-failure)
    (let* ((clause (proof-step-clause step))
           (size (len clause))
           (index (1- (car place)))
           (offset (if (< index 0) (+ size index) index)))
      (if (or (< offset 0) (<= size offset))
          (proof-index-failure)
        (let ((literal (proof-change (nth offset clause) (cdr place) old new)))
          (if (failure-p literal)
              literal
            (let ((replaced (append (seq-slice clause 0 index)
                                    (cons literal (seq-slice clause (1+ index) :none)))))
              (proof-make-step "substitute" (list* equality step place)
                               (append replaced (cdr (proof-step-clause equality)))))))))))

(defun proof-proof-rewrite (proof step equality place)
  (declare (ignore proof))
  (let ((first (proof-step-first equality)))
    (cond ((failure-p first) first)
          ((integerp first) '(:failure "type" ""))
          ((not (equal (len first) 3)) (proof-length-failure 3 (len first)))
          ((not (equal (car first) *proof-equal*)) '(:failure "assertion" ""))
          (t (proof-rewrite-at step equality place (cadr first) (caddr first))))))

; A traversal can yield places before trying to inspect an empty tuple.
(mutual-recursion
 (defun proof-locate-places (term place slot)
   (declare (xargs :measure (acl2-count term)))
   (cond ((equal term slot) (list (list place) nil))
         ((not (proof-compound term)) (list nil nil))
         ((endp term) (list nil (proof-index-failure)))
         ((equal (car term) *proof-quote*) (list nil nil))
         (t (proof-places-arguments (cdr term) place slot 1))))
 (defun proof-places-arguments (arguments place slot index)
   (declare (xargs :measure (acl2-count arguments)))
   (if (endp arguments)
       (list nil nil)
     (let ((first (proof-locate-places (car arguments) (append place (list index)) slot)))
       (if (cadr first)
           first
         (let ((rest (proof-places-arguments (cdr arguments) place slot (1+ index))))
           (list (append (car first) (car rest)) (cadr rest))))))))

(defun proof-rewrite-places (places failure proof step equality)
  (if (endp places)
      (or failure (proof-proof-tidy proof step))
    (let ((step (proof-proof-rewrite proof step equality (car places))))
      (if (failure-p step)
          step
        (proof-rewrite-places (cdr places) failure proof step equality)))))

(defun proof-proof-rewrite-result (proof step equality template slot)
  (let ((located (proof-locate-places template '(1) slot)))
    (proof-rewrite-places (car located) (cadr located) proof step equality)))

(defun proof-proof-rewrite-first (proof step equality)
  (let* ((first (proof-step-first step))
         (equation (proof-step-first equality)))
    (cond ((failure-p first) first)
          ((failure-p equation) equation)
          ((integerp equation) '(:failure "type" ""))
          ((endp (cdr equation)) (proof-index-failure))
          (t (proof-proof-rewrite-result proof step equality first (cadr equation))))))

(defun proof-proof-beta (proof term)
  (declare (ignore proof))
  (if (endp term)
      '(:failure "value" "")
    (let ((head (car term)))
      (cond ((integerp head) '(:failure "type" ""))
            ((not (equal (len head) 3)) (proof-length-failure 3 (len head)))
            (t
             (let* ((bindings (proof-bindings-table (seq-zip (cadr head) (cdr term)) nil))
                    (body (proof-subst (caddr head) bindings)))
               (if (failure-p body)
                   body
                 (proof-make-step "beta" (list term) (list (proof-eq term body))))))))))

(defun proof-all-quoted-p (arguments)
  (if (endp arguments)
      t
    (and (proof-is-call (car arguments) *proof-quote*)
         (proof-all-quoted-p (cdr arguments)))))

(defun proof-proof-compute (proof term value)
  (cond ((integerp term) '(:failure "type" ""))
        ((endp term) (proof-index-failure))
        ((and (member-equal (car term) (proof-proof-primitives proof))
              (proof-all-quoted-p (cdr term)))
         (proof-make-step "compute" (list term) (list (proof-eq term (proof-quote value)))))
        (t '(:failure "assertion" ""))))

(defun proof-proof-induct-hypothesis (pairs formula measure)
  (let* ((bindings (proof-bindings-table pairs nil))
         (smaller (proof-subst measure bindings)))
    (if (failure-p smaller)
        smaller
      (let ((claim (proof-subst formula bindings)))
        (if (failure-p claim)
            claim
          (proof-neg (proof-ite (list *proof-ordinal-less* smaller measure)
                                claim *proof-true*)))))))

(defun proof-induction-hypotheses (substitutions formula measure)
  (if (endp substitutions)
      (list formula)
    (let ((first (proof-proof-induct-hypothesis (car substitutions) formula measure)))
      (if (failure-p first)
          first
        (let ((rest (proof-induction-hypotheses (cdr substitutions) formula measure)))
          (if (failure-p rest) rest (cons first rest)))))))

(defun proof-proof-induct (proof ordinal case formula measure substitutions)
  (if (equal (proof-step-clause ordinal) (list (list *proof-ordinalp* measure)))
      (let ((clause (proof-induction-hypotheses substitutions formula measure)))
        (if (failure-p clause)
            clause
          (let ((case (proof-proof-subsume proof case clause)))
            (if (failure-p case)
                case
              (proof-make-step "induct" (list ordinal case formula measure substitutions)
                               (list formula))))))
    '(:failure "assertion" "")))

; The clauses, definitions and primitives of spec/ground.txt.
(defconst *proof-ground*
  (proof-init-records
   '(
     ("primitive" ("sym" "ACL2" "ACL2-NUMBERP") 1)
     ("primitive" ("sym" "ACL2" "BAD-ATOM<=") 2)
     ("primitive" ("sym" "ACL2" "BINARY-*") 2)
     ("primitive" ("sym" "ACL2" "BINARY-+") 2)
     ("primitive" ("sym" "ACL2" "UNARY--") 1)
     ("primitive" ("sym" "ACL2" "UNARY-/") 1)
     ("primitive" ("sym" "COMMON-LISP" "<") 2)
     ("primitive" ("sym" "COMMON-LISP" "CAR") 1)
     ("primitive" ("sym" "COMMON-LISP" "CDR") 1)
     ("primitive" ("sym" "COMMON-LISP" "CHAR-CODE") 1)
     ("primitive" ("sym" "COMMON-LISP" "CHARACTERP") 1)
     ("primitive" ("sym" "COMMON-LISP" "CODE-CHAR") 1)
     ("primitive" ("sym" "COMMON-LISP" "COMPLEX") 2)
     ("primitive" ("sym" "ACL2" "COMPLEX-RATIONALP") 1)
     ("primitive" ("sym" "COMMON-LISP" "COERCE") 2)
     ("primitive" ("sym" "COMMON-LISP" "CONS") 2)
     ("primitive" ("sym" "COMMON-LISP" "CONSP") 1)
     ("primitive" ("sym" "COMMON-LISP" "DENOMINATOR") 1)
     ("primitive" ("sym" "COMMON-LISP" "EQUAL") 2)
     ("primitive" ("sym" "COMMON-LISP" "IF") 3)
     ("primitive" ("sym" "COMMON-LISP" "IMAGPART") 1)
     ("primitive" ("sym" "COMMON-LISP" "INTEGERP") 1)
     ("primitive" ("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") 2)
     ("primitive" ("sym" "COMMON-LISP" "NUMERATOR") 1)
     ("primitive" ("sym" "ACL2" "PKG-IMPORTS") 1)
     ("primitive" ("sym" "ACL2" "PKG-WITNESS") 1)
     ("primitive" ("sym" "COMMON-LISP" "RATIONALP") 1)
     ("primitive" ("sym" "COMMON-LISP" "REALPART") 1)
     ("primitive" ("sym" "COMMON-LISP" "STRINGP") 1)
     ("primitive" ("sym" "COMMON-LISP" "SYMBOL-NAME") 1)
     ("primitive" ("sym" "ACL2" "SYMBOL-PACKAGE-NAME") 1)
     ("primitive" ("sym" "COMMON-LISP" "SYMBOLP") 1)
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "COMMON-LISP" "EQ") (("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "BOOLEANP") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQ") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T")) (("sym" "COMMON-LISP" "EQ") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "P") ("sym" "ACL2" "Q")) (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "P") (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "Q") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T")))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "P")) (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "P") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T")))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "TRUE-LISTP") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "ACL2" "TRUE-LISTP") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "EQ") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "INTEGER-ABS") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X")) ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "LEN") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") 1) (("sym" "ACL2" "LEN") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X")))) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "COMMON-LISP" "LENGTH") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "ACL2" "LEN") (("sym" "COMMON-LISP" "COERCE") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "LIST")))) (("sym" "ACL2" "LEN") ("sym" "ACL2" "X")))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") 1) (("sym" "ACL2" "BINARY-+") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "ACL2" "INTEGER-ABS") ("sym" "ACL2" "X")) (("sym" "ACL2" "BINARY-+") (("sym" "ACL2" "INTEGER-ABS") (("sym" "COMMON-LISP" "NUMERATOR") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "DENOMINATOR") ("sym" "ACL2" "X")))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "COMPLEX-RATIONALP") ("sym" "ACL2" "X")) (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") 1) (("sym" "ACL2" "BINARY-+") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X"))))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "LENGTH") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0)))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "COMMON-LISP" "EQL") (("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "COMMON-LISP" "ATOM") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "COMMON-LISP" "ENDP") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "ATOM") ("sym" "ACL2" "X"))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "COMMON-LISP" "NULL") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "EQ") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "SYMBOL-LISTP") (("sym" "ACL2" "LST")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ATOM") ("sym" "ACL2" "LST")) (("sym" "COMMON-LISP" "EQ") ("sym" "ACL2" "LST") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "SYMBOLP") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "LST"))) (("sym" "ACL2" "SYMBOL-LISTP") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "LST"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "RETURN-LAST") (("sym" "ACL2" "FN") ("sym" "ACL2" "EAGER-ARG") ("sym" "ACL2" "LAST-ARG")) ("sym" "ACL2" "LAST-ARG")))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "COMMON-LISP" "=") (("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "ZP") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T")))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "FIX") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "NATP") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "POSP") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "O-FINP") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "ATOM") ("sym" "ACL2" "X"))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "O-FIRST-EXPT") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "O-FINP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "COMMON-LISP" "CAR") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X"))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "O-FIRST-COEFF") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "O-FINP") ("sym" "ACL2" "X")) ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "CDR") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X"))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "O-RST") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "O<") (("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "O-FINP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "O-FINP") ("sym" "ACL2" "Y"))) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "O-FINP") ("sym" "ACL2" "Y"))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "O-FINP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "O-FIRST-EXPT") ("sym" "ACL2" "X")) (("sym" "ACL2" "O-FIRST-EXPT") ("sym" "ACL2" "Y")))) (("sym" "ACL2" "O<") (("sym" "ACL2" "O-FIRST-EXPT") ("sym" "ACL2" "X")) (("sym" "ACL2" "O-FIRST-EXPT") ("sym" "ACL2" "Y"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "=") (("sym" "ACL2" "O-FIRST-COEFF") ("sym" "ACL2" "X")) (("sym" "ACL2" "O-FIRST-COEFF") ("sym" "ACL2" "Y")))) (("sym" "COMMON-LISP" "<") (("sym" "ACL2" "O-FIRST-COEFF") ("sym" "ACL2" "X")) (("sym" "ACL2" "O-FIRST-COEFF") ("sym" "ACL2" "Y"))) (("sym" "ACL2" "O<") (("sym" "ACL2" "O-RST") ("sym" "ACL2" "X")) (("sym" "ACL2" "O-RST") ("sym" "ACL2" "Y")))))))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "CHARACTER-LISTP") (("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ATOM") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "L") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CHARACTERP") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "L"))) (("sym" "ACL2" "CHARACTER-LISTP") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "L"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "MEMBER-SYMBOL-NAME") (("sym" "ACL2" "STR") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ENDP") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "STR") (("sym" "COMMON-LISP" "SYMBOL-NAME") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "L")))) ("sym" "ACL2" "L") (("sym" "ACL2" "MEMBER-SYMBOL-NAME") ("sym" "ACL2" "STR") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "L")))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "MEMBER-EQ-EXEC$GUARD-CHECK") (("sym" "ACL2" "X") ("sym" "ACL2" "LST")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T"))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "MEMBER-EQ-EXEC") (("sym" "ACL2" "X") ("sym" "ACL2" "LST")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ENDP") ("sym" "ACL2" "LST")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQ") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "LST"))) ("sym" "ACL2" "LST") (("sym" "ACL2" "MEMBER-EQ-EXEC") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "LST")))))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "MEMBER-EQUAL") (("sym" "ACL2" "X") ("sym" "ACL2" "LST")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ENDP") ("sym" "ACL2" "LST")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "LST"))) ("sym" "ACL2" "LST") (("sym" "ACL2" "MEMBER-EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "LST")))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "NO-DUPLICATESP-EQ-EXEC$GUARD-CHECK") (("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T"))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "NO-DUPLICATESP-EQ-EXEC") (("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ENDP") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T")) (("sym" "COMMON-LISP" "IF") ((("sym" "COMMON-LISP" "LAMBDA") (("sym" "ACL2" "X") ("sym" "ACL2" "L")) (("sym" "ACL2" "RETURN-LAST") (("sym" "COMMON-LISP" "QUOTE") ("sym" "ACL2" "MBE1-RAW")) (("sym" "ACL2" "MEMBER-EQ-EXEC") ("sym" "ACL2" "X") ("sym" "ACL2" "L")) (("sym" "ACL2" "RETURN-LAST") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "PROGN")) (("sym" "ACL2" "MEMBER-EQ-EXEC$GUARD-CHECK") ("sym" "ACL2" "X") ("sym" "ACL2" "L")) (("sym" "ACL2" "MEMBER-EQUAL") ("sym" "ACL2" "X") ("sym" "ACL2" "L"))))) (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "L"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "ACL2" "NO-DUPLICATESP-EQ-EXEC") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "L")))))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "NO-DUPLICATESP-EQUAL") (("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ENDP") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "MEMBER-EQUAL") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "L"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "ACL2" "NO-DUPLICATESP-EQUAL") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "L")))))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "MAKE-CHARACTER-LIST") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ATOM") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CHARACTERP") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X")) (("sym" "ACL2" "MAKE-CHARACTER-LIST") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X")))) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 0)) (("sym" "ACL2" "MAKE-CHARACTER-LIST") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))))))))
     ("define" ("sym" "COMMON-LISP" "NIL") (("sym" "ACL2" "BAD-ATOM") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")))))))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "O-P") (("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "O-FINP") ("sym" "ACL2" "X")) (("sym" "ACL2" "NATP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CONSP") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "O-P") (("sym" "ACL2" "O-FIRST-EXPT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "EQL") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "ACL2" "O-FIRST-EXPT") ("sym" "ACL2" "X")))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "POSP") (("sym" "ACL2" "O-FIRST-COEFF") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "O-P") (("sym" "ACL2" "O-RST") ("sym" "ACL2" "X"))) (("sym" "ACL2" "O<") (("sym" "ACL2" "O-FIRST-EXPT") (("sym" "ACL2" "O-RST") ("sym" "ACL2" "X"))) (("sym" "ACL2" "O-FIRST-EXPT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))))
     ("define" (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "MV-LIST") ("sym" "ACL2" "RETURN-LAST")) (("sym" "ACL2" "MV-NTH") (("sym" "ACL2" "N") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "ATOM") ("sym" "ACL2" "L")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ZP") ("sym" "ACL2" "N")) (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "L")) (("sym" "ACL2" "MV-NTH") (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") -1) ("sym" "ACL2" "N")) (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "L")))))))
     ("clause" ("str" "if-nil") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) ("sym" "ACL2" "Y") ("sym" "ACL2" "Z")) ("sym" "ACL2" "Z")))
     ("clause" ("str" "if-non-nil") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "IF") ("sym" "ACL2" "X") ("sym" "ACL2" "Y") ("sym" "ACL2" "Z")) ("sym" "ACL2" "Y")))
     ("clause" ("str" "equal-same") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T"))))
     ("clause" ("str" "equal-different") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))
     ("clause" ("str" "non-nil-true") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) ("sym" "ACL2" "X"))
     ("clause" ("str" "booleanp-consp") (("sym" "ACL2" "BOOLEANP") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "booleanp-integerp") (("sym" "ACL2" "BOOLEANP") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "booleanp-rationalp") (("sym" "ACL2" "BOOLEANP") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "booleanp-complex-rationalp") (("sym" "ACL2" "BOOLEANP") (("sym" "ACL2" "COMPLEX-RATIONALP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "booleanp-acl2-numberp") (("sym" "ACL2" "BOOLEANP") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "booleanp-stringp") (("sym" "ACL2" "BOOLEANP") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "booleanp-symbolp") (("sym" "ACL2" "BOOLEANP") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "booleanp-<") (("sym" "ACL2" "BOOLEANP") (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))))
     ("clause" ("str" "consp-not-acl2-numberp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "consp-not-characterp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "consp-not-stringp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "consp-not-symbolp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "acl2-numberp-not-characterp") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "acl2-numberp-not-stringp") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "acl2-numberp-not-symbolp") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "characterp-not-stringp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "characterp-not-symbolp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "stringp-not-symbolp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "rationalp-acl2-numberp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "complex-rationalp-acl2-numberp") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "COMPLEX-RATIONALP") ("sym" "ACL2" "X")) (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "acl2-numberp-cases") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T")) (("sym" "ACL2" "COMPLEX-RATIONALP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "complex-rationalp-not-rationalp") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "COMPLEX-RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")))))
     ("clause" ("str" "imagpart-rationalp") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("str" "integerp-binary-+") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "INTEGERP") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")))))
     ("clause" ("str" "integerp-binary-*") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "INTEGERP") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")))))
     ("clause" ("str" "integerp-unary--") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "INTEGERP") (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X")))))
     ("clause" ("str" "rationalp-binary-+") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "RATIONALP") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")))))
     ("clause" ("str" "rationalp-binary-*") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "RATIONALP") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")))))
     ("clause" ("str" "rationalp-unary--") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X")))))
     ("clause" ("str" "rationalp-unary-/") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") (("sym" "ACL2" "UNARY-/") ("sym" "ACL2" "X")))))
     ("clause" ("str" "integer-discrete") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 1)))))
     ("clause" ("str" "consp-cons") (("sym" "COMMON-LISP" "CONSP") (("sym" "COMMON-LISP" "CONS") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))))
     ("clause" ("str" "stringp-symbol-name") (("sym" "COMMON-LISP" "STRINGP") (("sym" "COMMON-LISP" "SYMBOL-NAME") ("sym" "ACL2" "X"))))
     ("clause" ("str" "integerp-char-code") (("sym" "COMMON-LISP" "INTEGERP") (("sym" "COMMON-LISP" "CHAR-CODE") ("sym" "ACL2" "X"))))
     ("clause" ("str" "char-code-non-negative") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "CHAR-CODE") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("str" "stringp-coerce") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "Y") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "LIST")))) (("sym" "COMMON-LISP" "STRINGP") (("sym" "COMMON-LISP" "COERCE") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")))))
     ("clause" ("str" "built-in-clause-1") (("sym" "ACL2" "O-P") (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))))
     ("clause" ("str" "built-in-clause-2") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "built-in-clause-3") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "built-in-clause-4") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "ATOM") ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-5") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "ATOM") ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-6") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "ENDP") ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-7") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "ENDP") ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-8") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") -1))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ZP") ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-9") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") -1) ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ZP") ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-10") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") -1))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X"))))
     ("clause" ("str" "built-in-clause-11") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") -1))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "=") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)))
     ("clause" ("str" "built-in-clause-12") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") -1))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "=") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-13") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") -1))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)))
     ("clause" ("str" "built-in-clause-14") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") -1) ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X"))))
     ("clause" ("str" "built-in-clause-15") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") -1) ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "=") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)))
     ("clause" ("str" "built-in-clause-16") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") -1) ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "=") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-17") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") -1) ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)))
     ("clause" ("str" "built-in-clause-18") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "COMPLEX-RATIONALP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "built-in-clause-19") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "COMPLEX-RATIONALP") ("sym" "ACL2" "X"))))
     ("clause" ("str" "built-in-clause-20") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "TRUE-LISTP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "EQ") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))
     ("clause" ("str" "built-in-clause-21") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "TRUE-LISTP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NULL") ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-22") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "TRUE-LISTP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "EQ") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) ("sym" "ACL2" "X")))
     ("clause" ("str" "built-in-clause-23") (("sym" "ACL2" "O<") (("sym" "ACL2" "ACL2-COUNT") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-COUNT") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "TRUE-LISTP") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))
     ("clause" ("sym" "ACL2" "CAR-CDR-ELIM") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X"))) ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "CAR-CONS") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CAR") (("sym" "COMMON-LISP" "CONS") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))) ("sym" "ACL2" "X")))
     ("clause" ("sym" "ACL2" "CDR-CONS") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CDR") (("sym" "COMMON-LISP" "CONS") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))) ("sym" "ACL2" "Y")))
     ("clause" ("sym" "ACL2" "CONS-EQUAL") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CONS") ("sym" "ACL2" "X1") ("sym" "ACL2" "Y1")) (("sym" "COMMON-LISP" "CONS") ("sym" "ACL2" "X2") ("sym" "ACL2" "Y2"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X1") ("sym" "ACL2" "X2")) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "Y1") ("sym" "ACL2" "Y2")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "NONNEGATIVE-PRODUCT") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "CLOSURE") (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X"))) (("sym" "ACL2" "ACL2-NUMBERP") (("sym" "ACL2" "UNARY-/") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))
     ("clause" ("sym" "ACL2" "ASSOCIATIVITY-OF-+") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-+") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) ("sym" "ACL2" "Z")) (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "Y") ("sym" "ACL2" "Z")))))
     ("clause" ("sym" "ACL2" "COMMUTATIVITY-OF-+") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "Y") ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "UNICITY-OF-0") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-+") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")) (("sym" "ACL2" "FIX") ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "INVERSE-OF-+") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "QUOTE") 0)))
     ("clause" ("sym" "ACL2" "ASSOCIATIVITY-OF-*") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-*") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) ("sym" "ACL2" "Z")) (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "Y") ("sym" "ACL2" "Z")))))
     ("clause" ("sym" "ACL2" "COMMUTATIVITY-OF-*") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "Y") ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "UNICITY-OF-1") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-*") (("sym" "COMMON-LISP" "QUOTE") 1) ("sym" "ACL2" "X")) (("sym" "ACL2" "FIX") ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "INVERSE-OF-*") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") (("sym" "ACL2" "UNARY-/") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "QUOTE") 1))))
     ("clause" ("sym" "ACL2" "DISTRIBUTIVITY") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "Y") ("sym" "ACL2" "Z"))) (("sym" "ACL2" "BINARY-+") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Z")))))
     ("clause" ("sym" "ACL2" "<-ON-OTHERS") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "<") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "Y"))) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "ZERO") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "TRICHOTOMY") (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X")))))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X"))))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))
     ("clause" ("sym" "ACL2" "POSITIVE") (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")))) (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))
     ("clause" ("sym" "ACL2" "RATIONAL-IMPLIES1") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") (("sym" "COMMON-LISP" "DENOMINATOR") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") (("sym" "COMMON-LISP" "NUMERATOR") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "COMMON-LISP" "DENOMINATOR") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "RATIONAL-IMPLIES2") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-*") (("sym" "ACL2" "UNARY-/") (("sym" "COMMON-LISP" "DENOMINATOR") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "NUMERATOR") ("sym" "ACL2" "X"))) ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "INTEGER-IMPLIES-RATIONAL") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "COMPLEX-IMPLIES1") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "RATIONALP") (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))
     ("clause" ("sym" "ACL2" "COMPLEX-DEFINITION") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "COMPLEX") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "ACL2" "BINARY-*") (("sym" "COMMON-LISP" "QUOTE") ("complex" 0 1)) ("sym" "ACL2" "Y"))))))
     ("clause" ("sym" "ACL2" "NONZERO-IMAGPART") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "COMPLEX-RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X"))))))
     ("clause" ("sym" "ACL2" "REALPART-IMAGPART-ELIM") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "COMPLEX") (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X"))) ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "REALPART-COMPLEX") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "REALPART") (("sym" "COMMON-LISP" "COMPLEX") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))) ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "IMAGPART-COMPLEX") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "IMAGPART") (("sym" "COMMON-LISP" "COMPLEX") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))) ("sym" "ACL2" "Y"))))
     ("clause" ("sym" "ACL2" "INTEGER-0") (("sym" "COMMON-LISP" "INTEGERP") (("sym" "COMMON-LISP" "QUOTE") 0)))
     ("clause" ("sym" "ACL2" "INTEGER-1") (("sym" "COMMON-LISP" "INTEGERP") (("sym" "COMMON-LISP" "QUOTE") 1)))
     ("clause" ("sym" "ACL2" "INTEGER-STEP") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 1))) (("sym" "COMMON-LISP" "INTEGERP") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") -1))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "LOWEST-TERMS") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "N")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "R")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "Q")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "QUOTE") 0) ("sym" "ACL2" "N")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "NUMERATOR") ("sym" "ACL2" "X")) (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "N") ("sym" "ACL2" "R"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "DENOMINATOR") ("sym" "ACL2" "X")) (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "N") ("sym" "ACL2" "Q"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "N") (("sym" "COMMON-LISP" "QUOTE") 1))))
     ("clause" ("sym" "ACL2" "BOOLEANP-CHARACTERP") (("sym" "ACL2" "BOOLEANP") (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "CHARACTERP-PAGE") (("sym" "COMMON-LISP" "CHARACTERP") (("sym" "COMMON-LISP" "QUOTE") ("char" 12))))
     ("clause" ("sym" "ACL2" "CHARACTERP-TAB") (("sym" "COMMON-LISP" "CHARACTERP") (("sym" "COMMON-LISP" "QUOTE") ("char" 9))))
     ("clause" ("sym" "ACL2" "CHARACTERP-RUBOUT") (("sym" "COMMON-LISP" "CHARACTERP") (("sym" "COMMON-LISP" "QUOTE") ("char" 127))))
     ("clause" ("sym" "ACL2" "CHARACTERP-RETURN") (("sym" "COMMON-LISP" "CHARACTERP") (("sym" "COMMON-LISP" "QUOTE") ("char" 13))))
     ("clause" ("sym" "ACL2" "COERCE-INVERSE-1") (("sym" "ACL2" "IMPLIES") (("sym" "ACL2" "CHARACTER-LISTP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "COERCE") (("sym" "COMMON-LISP" "COERCE") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "STRING"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "LIST"))) ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "COERCE-INVERSE-2") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "COERCE") (("sym" "COMMON-LISP" "COERCE") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "LIST"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "STRING"))) ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "CHARACTER-LISTP-COERCE") (("sym" "ACL2" "CHARACTER-LISTP") (("sym" "COMMON-LISP" "COERCE") ("sym" "ACL2" "STR") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "LIST")))))
     ("clause" ("sym" "ACL2" "STRINGP-SYMBOL-PACKAGE-NAME") (("sym" "COMMON-LISP" "STRINGP") (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "SYMBOLP-INTERN-IN-PACKAGE-OF-SYMBOL") (("sym" "COMMON-LISP" "SYMBOLP") (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))))
     ("clause" ("sym" "ACL2" "SYMBOLP-PKG-WITNESS") (("sym" "COMMON-LISP" "SYMBOLP") (("sym" "ACL2" "PKG-WITNESS") ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL-SYMBOL-NAME") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "X")) (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "Y"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") (("sym" "COMMON-LISP" "SYMBOL-NAME") ("sym" "ACL2" "X")) ("sym" "ACL2" "Y")) ("sym" "ACL2" "X"))))
     ("clause" ("sym" "ACL2" "SYMBOL-NAME-PKG-WITNESS") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "SYMBOL-NAME") (("sym" "ACL2" "PKG-WITNESS") ("sym" "ACL2" "PKG-NAME"))) (("sym" "COMMON-LISP" "QUOTE") ("str" "ACL2-PKG-WITNESS"))))
     ("clause" ("sym" "ACL2" "SYMBOL-PACKAGE-NAME-PKG-WITNESS-NAME") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") (("sym" "ACL2" "PKG-WITNESS") ("sym" "ACL2" "PKG-NAME"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "PKG-NAME")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "PKG-NAME") (("sym" "COMMON-LISP" "QUOTE") ("str" "")))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) ("sym" "ACL2" "PKG-NAME") (("sym" "COMMON-LISP" "QUOTE") ("str" "ACL2")))))
     ("clause" ("sym" "ACL2" "SYMBOL-NAME-INTERN-IN-PACKAGE-OF-SYMBOL") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "S")) (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "ANY-SYMBOL")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "SYMBOL-NAME") (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") ("sym" "ACL2" "S") ("sym" "ACL2" "ANY-SYMBOL"))) ("sym" "ACL2" "S"))))
     ("clause" ("sym" "ACL2" "SYMBOL-PACKAGE-NAME-INTERN-IN-PACKAGE-OF-SYMBOL") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "NOT") (("sym" "ACL2" "MEMBER-SYMBOL-NAME") ("sym" "ACL2" "X") (("sym" "ACL2" "PKG-IMPORTS") (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "Y"))))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))) (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "Y")))))
     ("clause" ("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL-IS-IDENTITY") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "Y")) (("sym" "ACL2" "MEMBER-SYMBOL-NAME") ("sym" "ACL2" "X") (("sym" "ACL2" "PKG-IMPORTS") (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "Y")))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "CAR") (("sym" "ACL2" "MEMBER-SYMBOL-NAME") ("sym" "ACL2" "X") (("sym" "ACL2" "PKG-IMPORTS") (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "Y"))))))))
     ("clause" ("sym" "ACL2" "SYMBOL-LISTP-PKG-IMPORTS") (("sym" "ACL2" "SYMBOL-LISTP") (("sym" "ACL2" "PKG-IMPORTS") ("sym" "ACL2" "PKG"))))
     ("clause" ("sym" "ACL2" "NO-DUPLICATESP-EQ-PKG-IMPORTS") ((("sym" "COMMON-LISP" "LAMBDA") (("sym" "ACL2" "X")) (("sym" "ACL2" "RETURN-LAST") (("sym" "COMMON-LISP" "QUOTE") ("sym" "ACL2" "MBE1-RAW")) (("sym" "ACL2" "NO-DUPLICATESP-EQ-EXEC") ("sym" "ACL2" "X")) (("sym" "ACL2" "RETURN-LAST") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "PROGN")) (("sym" "ACL2" "NO-DUPLICATESP-EQ-EXEC$GUARD-CHECK") ("sym" "ACL2" "X")) (("sym" "ACL2" "NO-DUPLICATESP-EQUAL") ("sym" "ACL2" "X"))))) (("sym" "ACL2" "PKG-IMPORTS") ("sym" "ACL2" "PKG"))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-PKG-IMPORTS") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "PKG-IMPORTS") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "ACL2" "PKG-IMPORTS") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "STRING-IS-NOT-CIRCULAR") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "STRING")) (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") (("sym" "COMMON-LISP" "COERCE") (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 83)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 84)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 82)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 73)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 78)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 71)) (("sym" "COMMON-LISP" "QUOTE") 0))))))) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 83)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 84)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 82)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 73)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 78)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 71)) (("sym" "COMMON-LISP" "QUOTE") 0)))))))) (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") (("sym" "COMMON-LISP" "QUOTE") 0) (("sym" "COMMON-LISP" "QUOTE") 0)))))
     ("clause" ("sym" "ACL2" "NIL-IS-NOT-CIRCULAR") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")) (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") (("sym" "COMMON-LISP" "COERCE") (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 78)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 73)) (("sym" "COMMON-LISP" "CONS") (("sym" "COMMON-LISP" "QUOTE") ("char" 76)) (("sym" "COMMON-LISP" "QUOTE") 0)))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "STRING"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "STRING")))))
     ("clause" ("sym" "ACL2" "CHAR-CODE-LINEAR") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "CHAR-CODE") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 256)))
     ("clause" ("sym" "ACL2" "CODE-CHAR-TYPE") (("sym" "COMMON-LISP" "CHARACTERP") (("sym" "COMMON-LISP" "CODE-CHAR") ("sym" "ACL2" "N"))))
     ("clause" ("sym" "ACL2" "CODE-CHAR-CHAR-CODE-IS-IDENTITY") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "C")) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CODE-CHAR") (("sym" "COMMON-LISP" "CHAR-CODE") ("sym" "ACL2" "C"))) ("sym" "ACL2" "C"))))
     ("clause" ("sym" "ACL2" "CHAR-CODE-CODE-CHAR-IS-IDENTITY") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "N")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "N") (("sym" "COMMON-LISP" "QUOTE") 0))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "N") (("sym" "COMMON-LISP" "QUOTE") 256)) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CHAR-CODE") (("sym" "COMMON-LISP" "CODE-CHAR") ("sym" "ACL2" "N"))) ("sym" "ACL2" "N"))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-SYMBOL-NAME") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "SYMBOL-NAME") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "SYMBOL-NAME") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("str" "")))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-SYMBOL-PACKAGE-NAME") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "X")) (("sym" "ACL2" "SYMBOL-PACKAGE-NAME") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("str" "")))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-+") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BINARY-+") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "Y")) ("sym" "ACL2" "Y") (("sym" "COMMON-LISP" "QUOTE") 0)))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-*") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BINARY-*") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-UNARY-MINUS") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "ACL2" "UNARY--") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-UNARY-/") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "UNARY-/") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "ACL2" "UNARY-/") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-<") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) ((("sym" "COMMON-LISP" "LAMBDA") (("sym" "ACL2" "X1") ("sym" "ACL2" "Y1")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X1")) (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "Y1"))) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X1")) (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "Y1"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X1")) (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "Y1"))) (("sym" "COMMON-LISP" "<") (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X1")) (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "Y1"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "Y")) ("sym" "ACL2" "Y") (("sym" "COMMON-LISP" "QUOTE") 0))))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-CAR") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "CAR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-CDR") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CONSP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "CDR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-CHAR-CODE") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CHAR-CODE") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "CHARACTERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "CHAR-CODE") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-CODE-CHAR") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "CODE-CHAR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "INTEGERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "NOT") (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0))) (("sym" "COMMON-LISP" "<") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 256)) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "CODE-CHAR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("char" 0)))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-COMPLEX") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "COMPLEX") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "COMPLEX") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") 0)) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "Y")) ("sym" "ACL2" "Y") (("sym" "COMMON-LISP" "QUOTE") 0)))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-COERCE") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "COERCE") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "Y") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "LIST"))) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "COERCE") ("sym" "ACL2" "X") (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "LIST"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "COERCE") (("sym" "ACL2" "MAKE-CHARACTER-LIST") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "STRING"))))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-DENOMINATOR") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "DENOMINATOR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "DENOMINATOR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 1))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-IMAGPART") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IMAGPART") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-INTERN-IN-PACKAGE-OF-SYMBOL") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "STRINGP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "SYMBOLP") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "ACL2" "INTERN-IN-PACKAGE-OF-SYMBOL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-NUMERATOR") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "NUMERATOR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "RATIONALP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "NUMERATOR") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "COMPLETION-OF-REALPART") (("sym" "COMMON-LISP" "EQUAL") (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "ACL2-NUMBERP") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "REALPART") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") 0))))
     ("clause" ("sym" "ACL2" "BOOLEANP-BAD-ATOM<=") (("sym" "COMMON-LISP" "IF") (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "T"))) (("sym" "COMMON-LISP" "EQUAL") (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL")))))
     ("clause" ("sym" "ACL2" "BAD-ATOM<=-ANTISYMMETRIC") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "Y") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "EQUAL") ("sym" "ACL2" "X") ("sym" "ACL2" "Y"))))
     ("clause" ("sym" "ACL2" "BAD-ATOM<=-TRANSITIVE") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "Y") ("sym" "ACL2" "Z")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM") ("sym" "ACL2" "X")) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BAD-ATOM") ("sym" "ACL2" "Z")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "X") ("sym" "ACL2" "Z"))))
     ("clause" ("sym" "ACL2" "BAD-ATOM<=-TOTAL") (("sym" "ACL2" "IMPLIES") (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM") ("sym" "ACL2" "X")) (("sym" "ACL2" "BAD-ATOM") ("sym" "ACL2" "Y")) (("sym" "COMMON-LISP" "QUOTE") ("sym" "COMMON-LISP" "NIL"))) (("sym" "COMMON-LISP" "IF") (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "X") ("sym" "ACL2" "Y")) (("sym" "ACL2" "BAD-ATOM<=") ("sym" "ACL2" "Y") ("sym" "ACL2" "X")))))
     )
   (proof-make-proof nil nil nil)))

(defun proof-proof-init ()
  *proof-ground*)
