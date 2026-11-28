(in-package "BOYMOO-PROVER")
(set-verify-guards-eagerness 0)

; Consume a sorted list of pairs of a raw form and its parse, returning the
; tree and the unused tail.
(defun b1-open-form-tree (size forms)
  (declare (xargs :measure (nfix size)))
  (if (zp size)
      (cons nil forms)
    (let* ((left-size (floor size 2))
           (right-size (- (1- size) left-size)))
      (if (or (not (< left-size size)) (not (< right-size size)))
          (cons nil forms)
        (let* ((left (b1-open-form-tree left-size forms))
               (rest (cdr left))
               (right (b1-open-form-tree right-size (cdr rest))))
          (cons (list (car rest) (car left) (car right)) (cdr right)))))))

(defun b1-open-form-lookup (raw tree)
  (cond ((endp tree) nil)
        ((equal raw (caar tree)) (car tree))
        ((string< raw (caar tree)) (b1-open-form-lookup raw (cadr tree)))
        (t (b1-open-form-lookup raw (caddr tree)))))

(defun b1-open-make-session (given library-forms prefixes measures history statement)
  (list :b1-session given library-forms prefixes measures history statement))

(defun b1-open-given (session)
  (cadr session))

(defun b1-open-library-forms (session)
  (caddr session))

(defun b1-open-prefixes (session)
  (cadddr session))

(defun b1-open-measures (session)
  (nth 4 session))

(defun b1-open-history (session)
  (nth 5 session))

(defun b1-open-statement (session)
  (nth 6 session))

(defun b1-open-parse-form (raw previous-form previous-statement)
  (cond ((and previous-form (equal raw (car previous-form))) (cdr previous-form))
        ((and previous-statement (equal raw (car previous-statement))) (cdr previous-statement))
        (t (b1-api-parse raw))))

(defun b1-open-context-add-form (form library-forms previous-form previous-statement updated)
  (proof-with-checked-results ((raw (b1-api-raw form)))
    (let ((seen (car updated)))
      (if (or (b1-open-form-lookup raw library-forms) (member-equal raw seen))
          (cons updated nil)
        (proof-with-checked-results
         ((fields (b1-open-parse-form raw previous-form previous-statement))
          (result (b1-api-context-add-statement (car fields) (cadr fields)
                                               (cadr updated) (caddr updated)
                                               (cadddr updated) (nth 4 updated))))
         (cons (cons (cons raw seen) result) (cons raw fields)))))))

; The second part of the result has one parse or an empty slot per form.
(defun b1-open-context-add-forms (forms library-forms previous previous-statement updated parsed)
  (if (endp forms)
      (cons updated (reverse parsed))
    (proof-with-checked-results
     ((result (b1-open-context-add-form (car forms) library-forms
                                        (car previous) previous-statement updated)))
     (b1-open-context-add-forms (cdr forms) library-forms (cdr previous) previous-statement
                                (car result) (cons (cdr result) parsed)))))

(defun b1-open-context-extend (context forms library-forms previous previous-statement)
  (if (endp forms)
      (cons context nil)
    (let ((inputs (list (b1-api-context-seen context)
                        (b1-api-context-world context)
                        (b1-api-context-formulas context)
                        (b1-api-context-names context)
                        nil)))
      (proof-with-checked-results
       ((admitted (b1-open-context-add-forms forms library-forms previous previous-statement inputs nil))
        (extended (b1-api-context-finish context (car admitted))))
       (cons extended (cdr admitted))))))

(defun b1-open-prepare-library (library)
  (if (or (true-listp library) (equal library ""))
      (proof-with-checked-results ((ground (b1-api-ground)))
        (b1-open-context-extend ground library nil nil nil))
    '(:failure "failure" "")))

(defun b1-api-open (library)
  (let ((prepared (b1-open-prepare-library library)))
    (if (failure-p prepared)
        (b1-open-make-session prepared nil nil nil nil nil)
      (let* ((context (car prepared))
             (sorted (acl2::merge-sort-lexorder (remove-equal nil (cdr prepared))))
             (tree (car (b1-open-form-tree (len sorted) sorted)))
             (given (b1-api-make-context (b1-api-context-world context) nil
                                         (b1-api-context-formulas context)
                                         (b1-api-context-facts context)
                                         (b1-api-context-names context))))
        (b1-open-make-session given tree nil nil nil nil)))))

(defun b1-open-cache-record (key value cache size)
  (if (and (consp cache) (equal key (caar cache)))
      cache
    (let ((others (remove-assoc-equal key cache)))
      (cons (cons key value) (take (min (1- size) (len others)) others)))))

; Each prefix is admitted as one group. Its fact index has a single
; addition per name, even if the name occurs in several distinct forms.
(defun b1-open-context-for (session earlier)
  (let* ((given (b1-open-given session))
         (library-forms (b1-open-library-forms session))
         (prefixes (b1-open-prefixes session))
         (history (b1-open-history session))
         (statement (b1-open-statement session))
         (boundary (* 64 (floor (len earlier) 64)))
         (forms (take boundary earlier))
         (hit (assoc-equal forms prefixes))
         (same-boundary (equal boundary (car history)))
         (previous (if (and hit same-boundary) nil (append (cadr history) (caddr history))))
         (prefix (if hit (cdr hit)
                   (b1-open-context-extend given forms library-forms previous statement))))
    (if (failure-p prefix)
        (cons prefix session)
      (let* ((suffix (nthcdr boundary earlier))
             (previous-suffix (if same-boundary (caddr history) (nthcdr boundary previous)))
             (extended (b1-open-context-extend (car prefix) suffix library-forms
                                                previous-suffix statement))
             (prefixes (if forms (b1-open-cache-record forms prefix prefixes 16) prefixes))
             (failed (failure-p extended))
             (history (if failed history (list boundary (cdr prefix) (cdr extended)))))
        (cons (if failed extended (car extended))
              (b1-open-make-session given library-forms prefixes (b1-open-measures session)
                                    history statement))))))

(defun b1-open-prove-prepared (session context parsed obligation aids)
  (let* ((word (car parsed))
         (definition (equal word "define"))
         (cache (b1-open-measures session))
         (hit (and definition (assoc-equal aids cache)))
         (measures (cond (hit (cdr hit))
                         (definition (b1-api-measures aids))
                         (t nil))))
    (if (failure-p measures)
        (cons nil session)
      (let* ((answer (b1-api-prove-prepared context word (cadr parsed)
                                            (car obligation) (cadr obligation) measures))
             (cache (if definition (b1-open-cache-record aids measures cache 12) cache)))
        (cons (if (failure-p answer) nil answer)
              (b1-open-make-session (b1-open-given session) (b1-open-library-forms session)
                                    (b1-open-prefixes session) cache
                                    (b1-open-history session) (b1-open-statement session)))))))

(defun b1-open-prove (session raw parsed earlier aids library-form)
  (let ((obligation (b1-generate-obligations (car parsed) (cadr parsed))))
    (if (or (failure-p obligation)
            (not (car obligation))
            (failure-p (b1-open-given session))
            (not (or (true-listp earlier) (equal earlier ""))))
        (cons nil session)
      (let* ((prepared (b1-open-context-for session earlier))
             (context (car prepared))
             (session (cdr prepared)))
        (if (or (failure-p context)
                library-form
                (member-equal raw (b1-api-context-seen context)))
            (cons nil session)
          (b1-open-prove-prepared session context parsed obligation aids))))))

(defun b1-api-prove-open (session statement earlier aids)
  (let ((raw (b1-api-raw statement)))
    (if (failure-p raw)
        (cons nil session)
      (let* ((library-form (b1-open-form-lookup raw (b1-open-library-forms session)))
             (parsed (b1-open-parse-form raw library-form (b1-open-statement session))))
        (if (failure-p parsed)
            (cons nil session)
          (let* ((result (b1-open-prove session raw parsed earlier aids library-form))
                 (session (cdr result)))
            (cons (car result)
                  (b1-open-make-session (b1-open-given session) (b1-open-library-forms session)
                                        (b1-open-prefixes session) (b1-open-measures session)
                                        (b1-open-history session) (cons raw parsed)))))))))

(defun b1-open-prove-all-reversed (session cases answers)
  (if (endp cases)
      answers
    (let* ((case (car cases))
           (result (b1-api-prove-open session (car case) (cadr case) (caddr case))))
      (b1-open-prove-all-reversed (cdr result) (cdr cases) (cons (car result) answers)))))

(defun b1-api-prove-all-loop (session cases)
  (reverse (b1-open-prove-all-reversed session cases nil)))

(defun b1-api-prove-all (library cases)
  (b1-api-prove-all-loop (b1-api-open library) cases))
