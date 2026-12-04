(in-package "BOYMOO-PROVER")
(set-verify-guards-eagerness 0)

(defconst *t3-books-books* "build/export/books")
(defconst *t3-books-fact-step* "^\\(fact .+\\)$")
(defconst *t3-books-compute-step* "^\\(compute .+\\)$")

; Selecting a definition obligation stops at the first recursive call.
(defund t3-books-obligation-action (term ruled names)
  (cond
   ((not (proof-compound term)) nil)
   ((endp term) '(:failure "failure" ""))
   ((equal (car term) *proof-quote*) nil)
   ((proof-compound (car term))
    (proof-with-checked-results ((parts (proof-list-of-length (car term) 3)))
      (list :lambda (cadr parts))))
   ((and (equal (car term) *termination-return-last*) (endp (cdr term)))
    '(:failure "failure" ""))
   ((and (equal (car term) *termination-return-last*)
         (equal (cadr term) *termination-mbe*))
    (if (consp (cdddr term))
        :mbe
      '(:failure "failure" "")))
   ((and (equal (car term) *proof-if*) ruled)
    (if (equal (len (cdr term)) 3)
        :if
      (proof-list-of-length (cdr term) 3)))
   ((member-equal (car term) names) :call)
   (t :arguments)))

(mutual-recursion
 (defun t3-books-obligation-walk (n term env ruled rulers names)
   (declare (xargs :measure (nfix n)))
   (if (zp n)
       '(:failure "fuel" "t3-books-obligation")
     (proof-with-checked-results ((action (t3-books-obligation-action term ruled names)))
       (cond
        ((not action) nil)
        ((consp action)
         (let ((found (t3-books-obligation-walk-args
                       (1- n) (cdr term) env
                       (and ruled (termination-recursive-calls-extends
                                   *termination-lambdas* rulers))
                       rulers names)))
           (if found
               found
             (proof-with-checked-results
                 ((formals (cadr action))
                  (bindings (if (integerp formals)
                                '(:failure "failure" "")
                              (termination-lambda-bindings formals (cdr term) env nil))))
               (t3-books-obligation-walk (1- n) (caddar term) bindings ruled rulers names)))))
        ((eq action :mbe)
         (t3-books-obligation-walk (1- n) (cadddr term) env ruled rulers names))
        ((eq action :if)
         (let ((found (t3-books-obligation-walk
                       (1- n) (cadr term) env (termination-recursive-calls-extends *proof-if* rulers)
                       rulers names)))
           (if found
               found
             (let ((literal (proof-subst (cadr term) env)))
               (if (failure-p literal)
                   literal
                 (or (t3-books-obligation-walk (1- n) (caddr term) env t rulers names)
                     (t3-books-obligation-walk (1- n) (cadddr term) env t rulers names)))))))
        ((eq action :call)
         (let ((actuals (termination-subst-actuals (cdr term) env)))
           (if (failure-p actuals) actuals t)))
        (t (t3-books-obligation-walk-args
            (1- n) (cdr term) env
            (and ruled (termination-recursive-calls-extends (car term) rulers))
            rulers names))))))
 (defun t3-books-obligation-walk-args (n args env ruled rulers names)
   (declare (xargs :measure (nfix n)))
   (cond ((zp n) '(:failure "fuel" "t3-books-obligation"))
         ((endp args) nil)
         (t (or (t3-books-obligation-walk (1- n) (car args) env ruled rulers names)
                (t3-books-obligation-walk-args (1- n) (cdr args) env ruled rulers names))))))

(defun t3-books-obligation-definitions (definitions rulers names)
  (if (endp definitions)
      nil
    (proof-with-checked-results ((definition (proof-list-of-length (car definitions) 3)))
      (or (t3-books-obligation-walk 1000000 (caddr definition) nil t rulers names)
          (t3-books-obligation-definitions (cdr definitions) rulers names)))))

(defun t3-books-obligation (kind data)
  (cond
   ((equal kind "theorem") (proof-term-at data 0))
   ((equal kind "constrain")
    (proof-with-checked-results ((constraints (proof-term-at data 1)))
      (if (equal constraints *proof-nil*)
          nil
        (proof-with-checked-results ((declarations (proof-term-at data 0))
                                     (first (proof-term-at declarations 0)))
          (proof-term-at first 0)))))
   ((equal kind "define")
    (proof-with-checked-results ((rulers (proof-term-at data 0))
                                 (names (termination-definition-names (cdr data)))
                                 (found (t3-books-obligation-definitions (cdr data) rulers names)))
      (and found (proof-term-at (cadr data) 0))))
   (t nil)))

(defun t3-books-zip-bindings (keys values bindings)
  (if (or (endp keys) (endp values))
      bindings
    (t3-books-zip-bindings (cdr keys) (cdr values)
                          (table-put bindings (car keys) (car values)))))

(defun t3-books-choice-results (bound index value)
  (if (endp bound)
      nil
    (cons (list (proof-sym "MV-NTH" "ACL2") (proof-quote index) value)
          (t3-books-choice-results (cdr bound) (1+ index) value))))

(defun t3-books-choice-bindings (value bound)
  (if (integerp bound)
      '(:failure "failure" "")
    (t3-books-zip-bindings
     bound (if (equal (len bound) 1)
               (list value)
             (t3-books-choice-results bound 0 value))
     nil)))

(defun t3-books-choice-call (name free)
  (cond ((equal free *proof-nil*) (list name))
        ((integerp free) '(:failure "failure" ""))
        (t (cons name free))))

(defun t3-books-choice (data)
  (proof-with-checked-results ((fields (proof-choice-fields data)))
    (let ((name (car fields))
          (bound (cadr fields))
          (free (caddr fields))
          (body (cadddr fields))
          (free-again (if (equal (nth 4 fields) *proof-nil*) nil (nth 4 fields))))
      (proof-with-checked-results
          ((call (t3-books-choice-call name free))
           (first-bindings (t3-books-choice-bindings call bound))
           (chosen (proof-subst body first-bindings)))
        (let* ((implication (list (proof-sym "IMPLIES" "ACL2") body chosen))
               (basic (if (> (len bound) 1)
                          (proof-ite (list (proof-sym "TRUE-LISTP" "ACL2") call)
                                     implication *proof-false*)
                        implication)))
          (if (not (proof-strengthened-choice-p fields))
              basic
            (proof-with-checked-results
                ((other-call (t3-books-choice-call name free-again))
                 (other-body (proof-subst body (t3-books-zip-bindings free free-again nil)))
                 (same (proof-eq call other-call))
                 (other-at-first (proof-subst other-body first-bindings))
                 (only-first (proof-ite chosen (proof-neg other-at-first) *proof-false*))
                 (second-bindings (t3-books-choice-bindings other-call bound))
                 (other-at-second (proof-subst other-body second-bindings))
                 (body-at-second (proof-subst body second-bindings)))
              (let ((only-second (proof-ite other-at-second (proof-neg body-at-second) *proof-false*)))
                (proof-ite basic
                           (proof-ite same same (proof-ite only-first only-first only-second))
                           *proof-false*)))))))))

(defun t3-books-step-form-argument (form)
  (proof-with-checked-results ((parsed (reader-reader-form (reader-reader-init form)))
                               (argument (proof-term-at (cadar parsed) 0)))
    (proof-freeze argument)))

(defun t3-books-computation-package (term)
  (proof-with-checked-results ((function (proof-term-at term 0)))
    (let ((package-arg
           (cond ((or (equal function (proof-sym "PKG-IMPORTS" "ACL2"))
                      (equal function (proof-sym "PKG-WITNESS" "ACL2")))
                  '(1 "str"))
                 ((equal function (proof-sym "SYMBOL-PACKAGE-NAME" "ACL2")) '(1 "sym"))
                 ((equal function (proof-sym "INTERN-IN-PACKAGE-OF-SYMBOL" "ACL2")) '(2 "sym"))
                 (t nil))))
      (if (endp package-arg)
          :none
        (proof-with-checked-results ((arg (proof-term-at term (car package-arg)))
                                     (datum (proof-term-at arg 1)))
          (if (and (consp datum) (equal (car datum) (cadr package-arg)))
              (proof-term-at datum 1)
            :none))))))

; A step matches when its form begins with PREFIX and ends with a closing
; parenthesis. The forms are those of the proof of an entry, as
; TEXT-SPLIT-FORMS of prover/basics.lisp gives them.
(defun t3-books-step-form-matches-p (form prefix)
  (and (> (length form) (1+ (length prefix)))
       (text-starts-with form prefix)
       (text-ends-with form ")")))

(defun t3-books-step-arguments-forms (forms prefix packages-p reversed)
  (if (endp forms)
      reversed
    (if (t3-books-step-form-matches-p (car forms) prefix)
        (proof-with-checked-results
            ((argument (t3-books-step-form-argument (car forms)))
             (value (if packages-p (t3-books-computation-package argument) argument)))
          (t3-books-step-arguments-forms (cdr forms) prefix packages-p
                                        (if (eq value :none) reversed (cons value reversed))))
      (t3-books-step-arguments-forms (cdr forms) prefix packages-p reversed))))

(defun t3-books-step-arguments-entries (entries prefix packages-p reversed)
  (if (endp entries)
      (reverse reversed)
    (proof-with-checked-results
        ((entry (proof-list-of-length (car entries) 4))
         (source (cadddr entry))
         (forms (if (integerp source)
                    '(:failure "failure" "")
                  (text-split-forms source nil)))
         (arguments (t3-books-step-arguments-forms forms prefix packages-p reversed)))
      (t3-books-step-arguments-entries (cdr entries) prefix packages-p arguments))))

(defun t3-books-step-arguments (entries pattern)
  (cond ((endp entries) nil)
        ((equal pattern *t3-books-fact-step*)
         (t3-books-step-arguments-entries entries "(fact " nil nil))
        ((equal pattern *t3-books-compute-step*)
         (t3-books-step-arguments-entries entries "(compute " nil nil))
        (t (proof-with-checked-results ((entry (proof-list-of-length (car entries) 4)))
             '(:failure "failure" "")))))

(defun t3-books-used-packages (entries)
  (t3-books-step-arguments-entries entries "(compute " t nil))

(defun t3-books-fragment-init (entries facts packages reason)
  (list :t3-fragment entries facts packages reason))

(defun t3-books-fragment-entries (fragment)
  (cadr fragment))

(defun t3-books-admit-definitions (definitions proof)
  (if (endp definitions)
      proof
    (proof-with-checked-results ((name (proof-term-at (car definitions) 0)))
      (if (assoc-equal name (proof-proof-definitions proof))
          (t3-books-admit-definitions (cdr definitions) proof)
        (proof-with-checked-results ((definition (proof-list-of-length (car definitions) 3)))
          (if (integerp (cadr definition))
              '(:failure "failure" "")
            (t3-books-admit-definitions
             (cdr definitions)
             (proof-proof-add-definition proof name (cadr definition) (caddr definition)))))))))

(defun t3-books-admit-formulas (formulas facts)
  (if (endp formulas)
      facts
    (proof-with-checked-results ((formula (proof-list-of-length (car formulas) 2)))
      (let ((name (car formula)))
        (t3-books-admit-formulas
         (cdr formulas)
         (if (assoc-equal name facts)
             facts
           (table-put facts name (list (cadr formula)))))))))

(defun t3-books-admit-add-statement (proof kind data)
  (cond
   ((equal kind "define")
    (if (integerp data)
        '(:failure "failure" "")
      (t3-books-admit-definitions (cdr data) proof)))
   ((or (equal kind "theorem") (equal kind "axiom"))
    (proof-with-checked-results ((facts (t3-books-admit-formulas (list data) (proof-proof-facts proof))))
      (proof-proof-with-facts proof facts)))
   ((equal kind "constrain")
    (proof-with-checked-results ((formulas (proof-term-at data 1)))
      (cond ((equal formulas *proof-nil*) proof)
            ((integerp formulas) '(:failure "failure" ""))
            (t (proof-with-checked-results
                   ((facts (t3-books-admit-formulas formulas (proof-proof-facts proof))))
                 (proof-proof-with-facts proof facts))))))
   (t proof)))

(defun t3-books-admit (lib kind data)
  (proof-with-checked-results
      ((declared (t3-book-values-book-proofs-declaration lib kind data)))
    (let ((library (t3-book-values-book-proofs-library declared)))
      (proof-with-checked-results
          ((proof (t3-books-admit-add-statement (library-library-proof library) kind data))
           (updated (if (equal kind "choose")
                        (proof-with-checked-results ((formula (t3-books-choice data)))
                          (proof-proof-with-facts
                           proof (table-put (proof-proof-facts proof) (car data) (list formula))))
                      proof)))
        (t3-book-values-book-proofs-with-library
         declared (library-library-with-proof library updated))))))

(defun t3-books-package-state (lib package)
  (let ((exports (t3-book-values-book-proofs-packages lib))
        (visible (t3-book-values-book-proofs-visible lib)))
    (list (if (member-equal package visible) t nil)
          (table-values (table-get exports package nil)))))

(defun t3-books-failure-kind-p (result kinds)
  (and (failure-p result) (member-equal (cadr result) kinds)))

(defun t3-books-recoverable-proof-failure-p (result)
  (t3-books-failure-kind-p
   result '("unproved" "unsupported" "missing-proof-input" "proof-mismatch"
            "value" "index" "key" "assertion")))

(defun t3-books-theorem-search (lib search name formula)
  (proof-with-checked-results ((found (t3-book-theorems-theorems-theorem search name formula)))
    (cons (car found) lib)))

(defun t3-books-theorem-proof (lib search name formula)
  (let* ((selected (t3-book-recipes-theorem-tactic formula))
         (tactic (if (t3-books-failure-kind-p selected
                     '("malformed-lambda-formals" "unsupported" "index" "type" "value"))
                     nil
                   selected)))
    (cond
     ((failure-p tactic) tactic)
     ((not tactic) (t3-books-theorem-search lib search name formula))
     (t
      (let ((proved (t3-book-recipes-apply tactic (t3-book-values-book-proofs-library lib) name formula)))
        (cond
         ((t3-books-recoverable-proof-failure-p proved)
          (let ((found (t3-books-theorem-search lib search name formula)))
            (if (t3-books-failure-kind-p found '("unsupported"))
                '(:failure "unsupported" "")
              found)))
         ((failure-p proved) proved)
         (t (cons (car proved) (t3-book-values-book-proofs-with-library lib (cdr proved))))))))))

(defun t3-books-constrain-proof (lib search declarations formulas)
  (proof-with-checked-results ((evaluator (t3-book-evaluators-evaluator-shape declarations formulas)))
    (let* ((library (t3-book-values-book-proofs-library lib))
           (evaluation (and evaluator (t3-book-evaluators-witness library declarations formulas)))
           (witness (if (or (not evaluator) (t3-books-recoverable-proof-failure-p evaluation))
                        (t3-tactics-witnesses library declarations formulas)
                      evaluation)))
      (cond
       ((not (failure-p witness))
        (cons (car witness) (t3-book-values-book-proofs-with-library lib (cdr witness))))
       ((t3-books-recoverable-proof-failure-p witness)
        (proof-with-checked-results
            ((proved (t3-book-witnesses-witness-proof library search declarations formulas)))
          (cons (car proved) (t3-book-values-book-proofs-with-library lib (cadr proved)))))
       (t witness)))))

(defun t3-books-generate-proof (lib search kind data measures)
  (cond
   ((equal kind "define")
    (proof-with-checked-results
        ((rulers (proof-term-at data 0))
         (proved (t3-book-measures-measure-proof
                  (t3-book-values-book-proofs-library lib) search rulers (cdr data) measures)))
      (cons (car proved) (t3-book-values-book-proofs-with-library lib (cadr proved)))))
   ((integerp data) '(:failure "failure" ""))
   ((equal kind "constrain")
    (if (equal (len data) 2)
        (t3-books-constrain-proof lib search (car data) (cadr data))
      '(:failure "failure" "")))
   (t
    (if (equal (len data) 2)
        (t3-books-theorem-proof lib search (car data) (cadr data))
      '(:failure "failure" "")))))

(defun t3-books-generate-supplied (entries)
  (if (endp entries)
      nil
    (proof-with-checked-results ((name (proof-term-at (car entries) 1))
                                 (names (t3-books-generate-supplied (cdr entries))))
      (cons name names))))

(defun t3-books-generate-facts (names supplied facts reversed)
  (if (endp names)
      (reverse reversed)
    (let ((name (car names)))
      (if (or (member-equal name supplied) (assoc-equal name reversed))
          (t3-books-generate-facts (cdr names) supplied facts reversed)
        (let ((found (assoc-equal name facts)))
          (if found
              (t3-books-generate-facts (cdr names) supplied facts (cons found reversed))
            '(:failure "failure" "")))))))

(defun t3-books-generate-packages (names lib reversed)
  (if (endp names)
      (reverse reversed)
    (let ((package (car names)))
      (t3-books-generate-packages
       (cdr names) lib
       (if (assoc-equal package reversed)
           reversed
         (acons package (t3-books-package-state lib package) reversed))))))

(defun t3-books-generate-fragment (entry lib)
  (let* ((library (t3-book-values-book-proofs-library lib))
         (proof (library-library-proof library)))
    (proof-with-checked-results
        ((source (proof-term-at entry 3))
         (auxiliary (t3-logic-libraryproofs-required-entries library source))
         (supplied (t3-books-generate-supplied auxiliary)))
      (let ((entries (append auxiliary (list entry))))
        (proof-with-checked-results
            ((fact-names (t3-books-step-arguments entries *t3-books-fact-step*))
             (facts (t3-books-generate-facts fact-names supplied (proof-proof-facts proof) nil))
             (package-names (t3-books-used-packages entries)))
          (t3-books-fragment-init entries facts (t3-books-generate-packages package-names lib nil) ""))))))

(defun t3-books-generate-result (result name)
  (if (t3-books-failure-kind-p result '("unproved" "unsupported" "value"))
      (proof-with-checked-results ((source (proof-form "skip" (list name))))
        (t3-books-fragment-init (list (list "skip" name nil source)) nil nil "unproved"))
    result))

(defun t3-books-generate (lib search kind name data measures)
  (let* ((library (t3-book-values-book-proofs-library lib))
         (start (len (library-library-entries library)))
         (proved (t3-books-generate-proof lib search kind data measures))
         (failed (failure-p proved))
         (extended (if failed library (t3-book-values-book-proofs-library (cdr proved))))
         (fragment (if failed proved (t3-books-generate-fragment (car proved) (cdr proved))))
         (result (t3-books-generate-result fragment name))
         (discarded (t3-logic-libraryproofs-discard-entries extended start)))
    (if (failure-p discarded) discarded result)))

; The prefix stores admitted statements in reverse admission order.
