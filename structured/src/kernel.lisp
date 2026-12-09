; kernel.lisp: the compiler's interface to the checker. Every use of the
; checker's representation of symbols, terms, clauses and the world goes
; through the functions of this book (structured/src/INTERFACE.md,
; section 2). The checker's functions are called with their package.

(in-package "BOYMOO-STRUCTURED")

(program)

; == Symbols ==

; The input symbol of the strings NAME and PACKAGE, imports resolved as
; the checker's reader resolves them.
(defun k-intern (name package world)
  (boymoo-checker::intern-input-symbol name package world))

; The name of the input symbol S, a string.
(defun k-symbol-name (s)
  (boymoo-checker::input-symbol-name s))

; The home package of the input symbol S, a string.
(defun k-symbol-package (s)
  (boymoo-checker::input-symbol-package s))

; == Term constructors ==

(defun k-quote (x)
  (list 'quote x))

(defun k-not (x)
  (list 'not x))

(defun k-equal (a b)
  (list 'equal a b))

(defun k-if (a b c)
  (list 'if a b c))

(defun k-implies (a b)
  (list 'acl2::implies a b))

; Whether TERM is a call of the symbol F with exactly N arguments.
(defun k-call-p (term f n)
  (and (consp term)
       (equal (car term) f)
       (true-listp term)
       (equal (len (cdr term)) n)))

; Whether TERM is a quoted constant.
(defun k-quoted-p (term)
  (and (consp term) (equal (car term) 'quote)))

; Whether TERM is (NOT X).
(defun k-not-p (term)
  (k-call-p term 'not 1))

; Whether TERM is the conjunction (IF A B 'NIL).
(defun k-and-p (term)
  (and (k-call-p term 'if 3)
       (equal (cadddr term) ''nil)))

; X when L is (NOT X), otherwise (NOT L): the literal that a hypothesis
; L contributes to a clause.
(defun k-negate (l)
  (if (k-not-p l) (cadr l) (k-not l)))

(defun k-negate-all (ls)
  (if (consp ls)
      (cons (k-negate (car ls)) (k-negate-all (cdr ls)))
    nil))

; The conjuncts of F: those of A and of B for (IF A B 'NIL), otherwise
; the list of F itself.
(defun k-conjuncts (f)
  (if (k-and-p f)
      (append (k-conjuncts (cadr f)) (k-conjuncts (caddr f)))
    (list f)))

; The clause form of the formula F: for (IMPLIES A C), the clause form of
; C followed by the negations of the conjuncts of A; the clause form of X
; for (NOT (NOT X)); otherwise the one literal F.
(defun k-clause-form (f)
  (cond ((k-call-p f 'acl2::implies 2)
         (append (k-clause-form (caddr f))
                 (k-negate-all (k-conjuncts (cadr f)))))
        ((and (k-not-p f) (k-not-p (cadr f)))
         (k-clause-form (cadr (cadr f))))
        (t (list f))))

; == Matching, substitution and places ==

; The checker's one-way match: BINDINGS extended so that PATTERN under
; them is TARGET, or :NO-MATCH.
(defun k-match (pattern target bindings)
  (boymoo-checker::match-term pattern target bindings))

(defun k-subst (term bindings)
  (boymoo-checker::substitute-term term bindings))

(defun k-subst-clause (clause bindings)
  (boymoo-checker::substitute-clause clause bindings))

; The subterm of TERM at the argument path APATH, or NIL.
(defun k-subterm (term apath)
  (boymoo-checker::term-at-argument-path term apath))

; TERM with its subterm at the existing argument path APATH replaced by
; NEW.
(defun k-replace (term apath new)
  (boymoo-checker::replace-term-at-argument-path term apath new))

; The term at PATH, (L J1 ... Jn), of CLAUSE, or NIL.
(defun k-at (clause path)
  (boymoo-checker::term-at-path clause path))

; PATHS with N put before each.
(defun k-prefix-paths (n paths)
  (if (consp paths)
      (cons (cons n (car paths)) (k-prefix-paths n (cdr paths)))
    nil))

; The argument paths of the maximal places where X and Y differ, from
; left to right. Calls of one function with as many arguments are
; compared argument by argument; anything else differs at the top.
(mutual-recursion
 (defun k-differences (x y)
   (cond ((equal x y) nil)
         ((and (consp x)
               (consp y)
               (not (k-quoted-p x))
               (not (k-quoted-p y))
               (equal (car x) (car y))
               (true-listp x)
               (true-listp y)
               (equal (len x) (len y)))
          (k-argument-differences (cdr x) (cdr y) 1))
         (t (list nil))))
 (defun k-argument-differences (xs ys n)
   (if (consp xs)
       (append (k-prefix-paths n (k-differences (car xs) (car ys)))
               (k-argument-differences (cdr xs) (cdr ys) (+ n 1)))
     nil)))

; The longest common prefix of two paths.
(defun k-path-prefix (p q)
  (if (and (consp p) (consp q) (equal (car p) (car q)))
      (cons (car p) (k-path-prefix (cdr p) (cdr q)))
    nil))

(defun k-paths-prefix (path paths)
  (if (consp paths)
      (k-paths-prefix (k-path-prefix path (car paths)) (cdr paths))
    path))

; The deepest argument path that holds every difference of X and Y: the
; place of a rewrite from X to Y. NIL, the top, when they are equal.
(defun k-common-path (x y)
  (let ((paths (k-differences x y)))
    (if (consp paths)
        (k-paths-prefix (car paths) (cdr paths))
      nil)))

; The one-based position of the literal L in CLAUSE, or NIL.
(defun k-position-from (l clause n)
  (if (consp clause)
      (if (equal l (car clause))
          n
        (k-position-from l (cdr clause) (+ n 1)))
    nil))

(defun k-position (l clause)
  (k-position-from l clause 1))

; The checker's inclusion test.
(defun k-included-p (c d)
  (boymoo-checker::clause-included-p c d))

; The variables of TERM, or of CLAUSE, in first-occurrence order, as
; rule 12 numbers them.
(defun k-variables (term)
  (reverse (boymoo-checker::collect-term-variables term nil)))

(defun k-clause-variables (clause)
  (reverse (boymoo-checker::collect-clause-variables clause nil)))

; Whether S is a subterm of TERM outside quotations and function
; positions.
(mutual-recursion
 (defun k-occurs-p (s term)
   (cond ((equal s term) t)
         ((and (consp term) (not (k-quoted-p term)))
          (k-occurs-in-list-p s (cdr term)))
         (t nil)))
 (defun k-occurs-in-list-p (s terms)
   (and (consp terms)
        (or (k-occurs-p s (car terms))
            (k-occurs-in-list-p s (cdr terms))))))

; == Fields, frames and options ==

; The checker's field (TEXT START . END) of the whole string TEXT.
(defun k-field (text)
  (cons text (cons 0 (length text))))

; The bytes of FIELD as a string.
(defun k-field-text (field)
  (subseq (car field) (cadr field) (cddr field)))

; The COUNT fields of the frame TEXT, in order, or NIL when TEXT is not a
; frame of exactly COUNT fields (compiler/frame.sh).
(defun k-frame-fields (text count)
  (boymoo-checker::read-frame-fields text 0 (length text) count nil))

; The words of the characters CHARS, separated by spaces or line feeds.
(defun k-words (chars word words)
  (cond ((atom chars)
         (reverse (if word (cons (coerce (reverse word) 'string) words) words)))
        ((or (equal (car chars) #\Space) (equal (car chars) #\Newline))
         (k-words (cdr chars) nil
                  (if word (cons (coerce (reverse word) 'string) words) words)))
        (t (k-words (cdr chars) (cons (car chars) word) words))))

; The option words of the options FIELD.
(defun k-options (field)
  (k-words (coerce (k-field-text field) 'list) nil nil))

; == The world ==

; The world after the ground theory in FIELD, or NIL.
(defun k-ground-world (field)
  (boymoo-checker::check-ground-theory (boymoo-checker::start-cursor field)
                                       (boymoo-checker::initial-world)))

; The world after the checker has checked the statements FIELD with the
; kernel proofs FIELD, from ORIGIN (:LIBRARY, :INITIAL-LIBRARY or
; :STATEMENTS), or the checker's verdict string when it rejects them.
(defun k-check-pair (world statements proofs origin)
  (boymoo-checker::check-input-pair statements proofs origin world))

; The world in which a book's proofs are compiled: the ground theory, the
; library with its proofs (checked as a startup audit when AUDIT is
; true), then the prelude with its proofs. Return the world, or a string
; that says which input the checker rejected and its verdict.
(defun k-input-world (audit ground library library-proofs prelude prelude-proofs)
  (let ((world (k-ground-world ground)))
    (if (not world)
        "the ground theory could not be read"
      (let ((world (k-check-pair world library library-proofs
                                 (if audit :initial-library :library))))
        (if (stringp world)
            (concatenate 'string "library: " world)
          (let ((world (k-check-pair world prelude prelude-proofs :statements)))
            (if (stringp world)
                (concatenate 'string "prelude: " world)
              world)))))))

; A cursor at the start of the statements FIELD.
(defun k-cursor (field)
  (boymoo-checker::start-cursor field))

; The next statement at CURSOR: (:EVENT EVENT NUMBER CURSOR2), NUMBER the
; statement's form number from 1; (:END) at the end of the text; or
; (:ERROR NUMBER) for a form that cannot be read.
(defun k-next (cursor world)
  (let ((parsed (boymoo-checker::read-cursor-form cursor world :event)))
    (cond ((equal parsed t) (list :end))
          ((and (consp parsed)
                (boymoo-checker::cursor-result-advances-p cursor parsed))
           (list :event (car parsed)
                 (boymoo-checker::cursor-form-number cursor)
                 (boymoo-checker::advance-cursor cursor parsed)))
          (t (list :error (boymoo-checker::cursor-form-number cursor))))))

; (WORLD2 . PENDING) for the book statement EVENT, as the checker's
; PREPARE-STATEMENT gives it. PENDING is NIL when the statement has no
; obligation; WORLD2 then already holds it. NIL when the checker rejects
; the statement.
(defun k-prepare (event world)
  (boymoo-checker::prepare-statement event :statements world))

; :THEOREM, :DEFINE or :CONSTRAIN.
(defun k-pending-kind (pending)
  (car pending))

(defun k-pending-name (pending)
  (boymoo-checker::statement-primary-name pending))

; The formula of a pending theorem.
(defun k-theorem-formula (pending)
  (caddr pending))

; The definitions ((F FORMALS BODY) ...) of a pending definition.
(defun k-pending-definitions (pending)
  (boymoo-checker::statement-definitions pending))

; (PROOF-WORLD . GOALS) for PENDING with the measures or witnesses
; INPUTS, or NIL when they are invalid. A theorem takes no inputs.
(defun k-obligations (pending inputs world)
  (boymoo-checker::prepare-obligations pending inputs world))

; The world after PENDING is proved.
(defun k-finish (pending world)
  (boymoo-checker::finish-statement pending world))

; The world after PENDING is skipped.
(defun k-skip (pending world)
  (boymoo-checker::skip-statement pending nil world))

; The world with the lemma NAME of CLAUSE admitted, or NIL.
(defun k-admit-lemma (name clause world)
  (let ((prepared (boymoo-checker::prepare-lemma name clause world)))
    (if prepared
        (boymoo-checker::finish-statement (cdr prepared) (car prepared))
      nil)))

; (WORLD2 . PENDING) for a local (define ...) or (choose ...) entry, the
; entry as data with its head :DEFINE or :CHOOSE; NIL when rejected.
(defun k-admit-local (event world)
  (boymoo-checker::prepare-statement event :local world))

; == Facts and functions ==

; The conclusion (CLAUSE) of the fact named by the symbol or string
; NAME, or NIL.
(defun k-fact (name world)
  (boymoo-checker::lookup-fact name world))

; The conclusion of the K-th ground clause, or NIL.
(defun k-ground-clause (k world)
  (boymoo-checker::lookup-ground-clause k world))

; The list of the ground facts in order.
(defun k-ground-facts (world)
  (cadr (boymoo-checker::world-ground-data world)))

; K when the fact named NAME is the K-th ground clause, otherwise NIL.
(defun k-ground-index (name world)
  (let ((fact (k-fact name world)))
    (if fact
        (k-position fact (k-ground-facts world))
      nil)))

; (FORMALS BODY) of the defined function F, from its equation, or NIL.
(defun k-definition (f world)
  (let ((fact (k-fact f world)))
    (if (and fact
             (consp (car fact))
             (atom (cdr (car fact))))
        (let ((equation (car (car fact))))
          (if (and (k-call-p equation 'equal 2)
                   (consp (cadr equation))
                   (equal (car (cadr equation)) f))
              (list (cdr (cadr equation)) (caddr equation))
            nil))
      nil)))

(defun k-arity (f world)
  (boymoo-checker::world-function-arity f world))

(defun k-primitive-p (f world)
  (boymoo-checker::world-primitive-p f world))

(defun k-term-p (term world)
  (boymoo-checker::term-p term :any nil world))

(defun k-variable-p (x world)
  (boymoo-checker::variable-p x world))

; The names of the prelude facts that the builders cite.
(defun k-prelude-names ()
  '(acl2::sp-true acl2::sp-not-nil acl2::sp-if-same acl2::sp-xm
    acl2::sp-ift acl2::sp-iff acl2::sp-and-l acl2::sp-and-r
    acl2::sp-and-i acl2::sp-impl-1 acl2::sp-impl-2 acl2::sp-mp))

(defun k-missing-facts (names world)
  (if (consp names)
      (if (k-fact (car names) world)
          (k-missing-facts (cdr names) world)
        (cons (car names) (k-missing-facts (cdr names) world)))
    nil))

; NIL when every prelude fact is available, otherwise the missing names.
(defun k-require-prelude (world)
  (k-missing-facts (k-prelude-names) world))

; == A diagnostic entry ==

; The lines "NUMBER KIND NAME" for the statements at CURSOR, each
; admitted as if proved.
(defun k-list-statements (cursor world lines)
  (let ((next (k-next cursor world)))
    (cond ((equal (car next) :end) (reverse lines))
          ((equal (car next) :error)
           (reverse (cons (concatenate 'string "unreadable statement "
                                       (boymoo-checker::decimal-text
                                        (cadr next)))
                          lines)))
          (t
           (let ((prepared (k-prepare (cadr next) world))
                 (number (boymoo-checker::decimal-text (caddr next))))
             (cond ((not prepared)
                    (reverse (cons (concatenate 'string number " rejected")
                                   lines)))
                   ((not (cdr prepared))
                    (k-list-statements (cadddr next) (car prepared) lines))
                   (t
                    (let ((pending (cdr prepared)))
                      (k-list-statements
                       (cadddr next)
                       (k-finish pending (car prepared))
                       (cons (concatenate
                              'string number " "
                              (k-symbol-name (k-pending-kind pending)) " "
                              (k-symbol-name (k-pending-name pending)))
                             lines))))))))))

(defun k-join-lines (lines)
  (if (consp lines)
      (concatenate 'string (car lines) (coerce (list #\Newline) 'string)
                   (k-join-lines (cdr lines)))
    ""))

; Read the compiler's input frame (INTERFACE.md, section 5.1) and list
; the book's statements that have obligations, with the missing prelude
; facts: a check of the world that the compiler builds.
(defun kernel-main (text)
  (let ((fields (k-frame-fields text 9)))
    (if (not fields)
        (k-join-lines (list "invalid input frame"))
      (let ((world (k-input-world
                    (member-equal "audit" (k-options (car fields)))
                    (nth 1 fields) (nth 2 fields) (nth 3 fields)
                    (nth 4 fields) (nth 5 fields))))
        (if (stringp world)
            (k-join-lines (list world))
          (k-join-lines
           (append (if (k-require-prelude world)
                       (list "missing prelude facts")
                     nil)
                   (k-list-statements (k-cursor (nth 6 fields)) world nil))))))))

; Whether WORLD declares the package NAME, a string.
(defun k-package-p (name world)
  (if (boymoo-checker::find-package name (boymoo-checker::world-packages world))
      t
    nil))
