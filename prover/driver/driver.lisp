(in-package "BOYMOO-PROVER")
(set-verify-guards-eagerness 0)

; The build stages this book under build/prover/driver/acl2.
(add-include-book-dir :prover-books "../../acl2")
(include-book "open" :dir :prover-books :uncertified-okp nil)
(include-book "t2/open" :dir :prover-books :uncertified-okp nil)
(include-book "t3/open" :dir :prover-books :uncertified-okp nil)
(include-book "t4/open" :dir :prover-books :uncertified-okp nil)
(include-book "h1/open" :dir :prover-books :uncertified-okp nil)
(include-book "h2/open" :dir :prover-books :uncertified-okp nil)
(include-book "h3/open" :dir :prover-books :uncertified-okp nil)
(include-book "h4/open" :dir :prover-books :uncertified-okp nil)
(include-book "b1/open" :dir :prover-books :uncertified-okp nil)
(include-book "b2/open" :dir :prover-books :uncertified-okp nil)
(include-book "l1/open" :dir :prover-books :uncertified-okp nil)
(include-book "worklist" :uncertified-okp nil)
(include-book "prove" :uncertified-okp nil)
(include-book "checker/check" :uncertified-okp nil)

(defun driver-open (set library)
  (cond ((equal set "T1") (api-open library))
        ((equal set "T2") (t2-api-open library))
        ((equal set "T3") (t3-api-open library))
        ((equal set "T4") (t4-api-open library))
        ((equal set "H1") (h1-api-open library))
        ((equal set "H2") (h2-api-open library))
        ((equal set "H3") (h3-api-open library))
        ((equal set "H4") (h4-api-open library))
        ((equal set "B1") (b1-api-open library))
        ((equal set "B2") (b2-api-open library))
        ((equal set "L1") (l1-api-open library))))

(defun driver-prove-open (set session form earlier aids)
  (cond ((equal set "T1") (api-prove-open session form earlier aids))
        ((equal set "T2") (t2-api-prove-open session form earlier aids))
        ((equal set "T3") (t3-api-prove-open session form earlier aids))
        ((equal set "T4") (t4-api-prove-open session form earlier aids))
        ((equal set "H1") (h1-api-prove-open session form earlier aids))
        ((equal set "H2") (h2-api-prove-open session form earlier aids))
        ((equal set "H3") (h3-api-prove-open session form earlier aids))
        ((equal set "H4") (h4-api-prove-open session form earlier aids))
        ((equal set "B1") (b1-api-prove-open session form earlier aids))
        ((equal set "B2") (b2-api-prove-open session form earlier aids))
        ((equal set "L1") (l1-api-prove-open session form earlier aids))
        (t (cons nil session))))

(defun driver-attempt (set session statement form earlier aids)
  (if (failure-p session)
      (cons nil session)
    (let ((result (driver-prove-open set session form earlier aids)))
      (if (failure-p result)
          (cons nil session)
        (let* ((answer (car result))
               (blocks (and (not (failure-p answer))
                            (prove-valid-blocks answer statement))))
          (cons (and (not (failure-p blocks)) blocks) (cdr result)))))))

; The packages of the ground theory, as forms.lisp holds packages, from the
; data of its package statements that B1 holds.
(defun driver-ground-packages (data)
  (if (endp data)
      nil
    (cons (list* (cadr (caar data)) nil (forms-imports (cadar data)))
          (driver-ground-packages (cdr data)))))

(defconst *driver-ground-packages*
  (driver-ground-packages *b1-api-ground-package-data*))

; The forms of the three texts, each as its canonical text (forms.lisp). The
; library may use the packages of the ground theory, the statements those of
; the library too, and the aids those of the statements too.
(defun driver-input (library statements aids options)
  (let* ((sets (cdr (assoc-eq :sets options)))
         (selection (assoc-eq :selected options))
         (library-read (forms-text-read library *driver-ground-packages* nil))
         (statement-read (if (failure-p library-read)
                             library-read
                           (forms-text-read statements (cdr library-read) nil)))
         (aid-read (if (failure-p statement-read)
                       statement-read
                     (forms-text-read aids (cdr statement-read) t)))
         (aid-index (if (failure-p aid-read) aid-read (prove-aids (car aid-read))))
         (ground (cdr (assoc-eq :ground options)))
         (library-forms (and (not (failure-p aid-index))
                             (forms-resolve-upgrades (car library-read) ground nil nil)))
         (statement-forms (and (not (failure-p aid-index))
                               (forms-resolve-upgrades (car statement-read) ground nil nil))))
    (if (failure-p aid-index)
        aid-index
      (cond ((failure-p library-forms) library-forms)
            ((failure-p statement-forms) statement-forms)
            (t (let ((work (prove-prover-run
                            (prove-options (or sets :none)
                                           (cdr (assoc-eq :library-order options)) nil)
                            library-forms statement-forms aid-index
                            (if selection (cdr selection) :none))))
                 (if (failure-p work) work (cons library-forms work))))))))

(defun driver-target-number (target)
  (prove-entry-number (prove-target-entry target)))

; Each context holds (number target prefix). Consecutive prefixes share
; the list of the statements' forms they have in common, stored in reverse
; order.
(defun driver-contexts (rows prefix contexts)
  (if (endp rows)
      (reverse contexts)
    (let* ((row (car rows))
           (target (prove-row-target row)))
      (driver-contexts (cdr rows)
                       (prove-prefix-add prefix (prove-row-form row)
                                         (prove-row-statement row))
                       (if target
                           (cons (list (driver-target-number target) target prefix)
                                 contexts)
                         contexts)))))

(defun driver-context-attempt (set context library sessions)
  (let* ((target (cadr context))
         (saved (assoc-equal set sessions))
         (session (if saved (cdr saved) (driver-open set library)))
         (result (driver-attempt set session
                                 (prove-target-statement target)
                                 (prove-target-form target)
                                 (prove-prefix-forms (caddr context))
                                 (prove-target-aids target))))
    (cons (car result) (table-put sessions set (cdr result)))))

(defun driver-target-set (target rank)
  (and (prove-target-pending target)
       (car (nth rank (prove-target-order target)))))

(defun driver-order-width (targets)
  (if (endp targets)
      0
    (max (len (prove-target-order (car targets)))
         (driver-order-width (cdr targets)))))

(defun driver-rank-count (targets options)
  (let ((width (driver-order-width targets))
        (limit (cdr (assoc-eq :ranks options))))
    (if (natp limit) (min limit width) width)))

(defun driver-search-pass (contexts rank library sessions answers pending)
  (if (endp contexts)
      (list (reverse pending) sessions answers)
    (let* ((context (car contexts))
           (set (driver-target-set (cadr context) rank)))
      (if (not set)
          (driver-search-pass (cdr contexts) rank library sessions answers pending)
        (let* ((attempt (driver-context-attempt set context library sessions))
               (blocks (car attempt)))
          (driver-search-pass (cdr contexts) rank library (cdr attempt)
                              (if blocks (acons (car context) blocks answers) answers)
                              (if blocks pending (cons context pending))))))))

(defun driver-search-ranks (remaining rank contexts library sessions answers)
  (declare (xargs :measure (nfix remaining)))
  (if (or (zp remaining) (endp contexts))
      answers
    (let ((pass (driver-search-pass contexts rank library sessions answers nil)))
      (driver-search-ranks (1- remaining) (1+ rank) (car pass)
                           library (cadr pass) (caddr pass)))))

(defun driver-entry-answers (entries answers)
  (if (endp entries)
      nil
    (let* ((entry (car entries))
           (blocks (cdr (assoc-equal (prove-entry-number entry) answers))))
      (cons (if blocks (prove-entry-with-blocks entry blocks) entry)
            (driver-entry-answers (cdr entries) answers)))))

(defun driver-search (library statements aids options)
  (let ((input (driver-input library statements aids options)))
    (if (failure-p input)
        input
      (let* ((remaining (driver-rank-count (cadddr input) options))
             (contexts (and (not (zp remaining))
                            (driver-contexts (cadr input) (prove-prefix) nil)))
             (answers (driver-search-ranks remaining 0 contexts (car input) nil nil)))
        (driver-entry-answers (caddr input) answers)))))

(defun driver-prove (library statements aids options)
  (let ((entries (driver-search library statements aids options)))
    (if (failure-p entries)
        entries
      (let ((result (prove-prover-assemble entries nil)))
        (if (failure-p result) result (car result))))))

(defun driver-entry-numbers (entries)
  (if (endp entries)
      nil
    (cons (prove-entry-number (car entries))
          (driver-entry-numbers (cdr entries)))))

(defun driver-without-certificate (entries index)
  (cond ((endp entries) nil)
        ((zp index) (cons (prove-entry-with-blocks (car entries) nil) (cdr entries)))
        (t (cons (car entries) (driver-without-certificate (cdr entries) (1- index))))))

(defun driver-checker-field (text)
  (cons text (cons 0 (length text))))

(defun driver-check-certificate (ground library statements proofs)
  (boymoo-checker::format-check-result
   (boymoo-checker::check-five-fields
    (driver-checker-field ground)
    (driver-checker-field library)
    (driver-checker-field statements)
    (driver-checker-field proofs)
    (driver-checker-field "")
    :library)))

(defun driver-check (n ground library statements entries numbers skips-checked)
  (if (zp n)
      '(:failure "fuel" "driver-check")
    (let* ((assembled (prove-prover-assemble entries nil))
           (text (car assembled))
           (verdict (and (not (failure-p assembled))
                         (driver-check-certificate ground library statements text)))
           (choice (and verdict (prove-prover-checked entries (cadr assembled) numbers verdict))))
      (cond ((failure-p assembled) assembled)
            ((not choice) (list text verdict))
            ((failure-p choice)
             (if (prove-rejected verdict) (list text verdict) choice))
            (t
             (let* ((check-skips (and (not skips-checked)
                                     (not (equal (car (prove-rejected verdict)) "proofs"))))
                    (skip-text (and check-skips (car (prove-prover-assemble entries t))))
                    (skip-verdict (and check-skips
                                       (driver-check-certificate ground library statements skip-text))))
               (cond ((or (not check-skips) (equal (prove-skip-count skip-verdict) (len entries)))
                      (driver-check (1- n) ground library statements
                                    (driver-without-certificate entries choice) numbers
                                    (or check-skips skips-checked)))
                     ((prove-rejected skip-verdict)
                      (list skip-text skip-verdict))
                     (t '(:failure "failure" "")))))))))

(defun driver-prove-checked (ground library statements aids options)
  (let ((entries (driver-search library statements aids (acons :ground ground options))))
    (if (failure-p entries)
        entries
      (driver-check 1000000 ground library statements entries
                    (driver-entry-numbers entries) nil))))

(defun driver-attempt-numbers (numbers set library contexts sessions answers)
  (if (endp numbers)
      (reverse answers)
    (let* ((number (car numbers))
           (context (assoc-equal number contexts))
           (attempt (if context
                        (driver-context-attempt set context library sessions)
                      (cons nil sessions))))
      (driver-attempt-numbers (cdr numbers) set library contexts (cdr attempt)
                              (acons number (car attempt) answers)))))

(defun driver-attempts (set library statements aids numbers)
  (let ((input (driver-input library statements aids
                             (list (cons :selected numbers) (list :sets set)))))
    (if (failure-p input)
        input
      (driver-attempt-numbers numbers set (car input)
                              (driver-contexts (cadr input) (prove-prefix) nil)
                              nil nil))))

(defun driver-entries-from-answers (library statements answers)
  (let ((input (driver-input library statements "" '((:selected)))))
    (if (failure-p input)
        input
      (driver-entry-answers (caddr input) answers))))

(defun driver-assemble-answers (library statements answers)
  (let ((entries (driver-entries-from-answers library statements answers)))
    (if (failure-p entries)
        entries
      (car (prove-prover-assemble entries nil)))))

(defun driver-refuse-answers (library statements answers verdict)
  (let ((entries (driver-entries-from-answers library statements answers)))
    (if (failure-p entries)
        entries
      (let* ((ends (cadr (prove-prover-assemble entries nil)))
             (numbers (driver-entry-numbers entries))
             (choice (prove-prover-checked entries ends numbers verdict)))
        (cond ((failure-p choice) choice)
              (choice (table-delete answers (nth choice numbers)))
              (t answers))))))

(defun driver-plan-rank (targets rank plan)
  (if (endp targets)
      plan
    (let* ((target (car targets))
           (set (driver-target-set target rank)))
      (driver-plan-rank (cdr targets) rank
                        (if set (cons (list rank (driver-target-number target) set) plan)
                          plan)))))

(defun driver-plan-ranks (remaining rank targets plan)
  (declare (xargs :measure (nfix remaining)))
  (if (zp remaining)
      (reverse plan)
    (driver-plan-ranks (1- remaining) (1+ rank) targets
                       (driver-plan-rank targets rank plan))))

(defun driver-plan (library statements aids options)
  (let ((input (driver-input library statements aids options)))
    (if (failure-p input)
        input
      (let ((targets (cadddr input)))
        (driver-plan-ranks (driver-rank-count targets options) 0 targets nil)))))
