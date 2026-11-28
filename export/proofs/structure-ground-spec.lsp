; The fields of the ground theory that the order check of the structure
; proofs uses.  export/proofs/structure.sh loads this file into ACL2, from
; the root of the repository, after the book build/export/acl2/canon, and
; calls
;
;   (structure-write-ground-spec FILE state)
;
; which reads spec/ground.txt with ACL2's own reader (checks/acl2-read.lsp),
; so that no script picks the forms out of the text by its lines, and
; writes to FILE the one form
;
;   (er-progn (assign structure-ground-spec '(ITEM ...))
;             (value :structure-ground-ready))
;
; with one item for each form of spec/ground.txt that the check uses, in
; the order of the file: (:package NAME IMPORTS) for a package form;
; (:primitive NAME N) for a primitive form; (:define F N) for a define
; form, whose one definition defines F with N formals; and (:axiom NAME)
; for a clause form whose name is a symbol.  Each datum is written as the
; printer of the formats (checks/canon.lisp) writes it.

(in-package "ACL2")

(ld "../../checks/acl2-read.lsp")

(program)
(set-state-ok t)

; The items of the forms FORMS, each (WORD . DATA), in order.

(defun structure-ground-items (forms)
  (cond ((endp forms) nil)
        (t (let ((word (car (car forms)))
                 (data (cdr (car forms)))
                 (rest (structure-ground-items (cdr forms))))
             (cond ((equal word "package")
                    (cons (cons :package data) rest))
                   ((equal word "primitive")
                    (cons (cons :primitive data) rest))
                   ((equal word "define")
                    (cons (list :define
                                (car (cadr data))
                                (len (cadr (cadr data))))
                          rest))
                   ((and (equal word "clause") (symbolp (car data)))
                    (cons (list :axiom (car data)) rest))
                   (t rest))))))

(defun structure-write-ground-spec (file state)
  (let ((forms (bm-acl2-read-text "spec/ground.txt")))
    (cond ((or (eq forms :missing)
               (assoc-eq :error forms))
           (prog2$ (er hard? 'structure-write-ground-spec
                       "ACL2 cannot read spec/ground.txt: ~x0"
                       (if (eq forms :missing) forms (assoc-eq :error forms)))
                   state))
          (t (mv-let (chan state)
               (open-output-channel file :character state)
               (if (null chan)
                   (prog2$ (er hard? 'structure-write-ground-spec
                               "Cannot write ~x0" file)
                           state)
                 (pprogn
                  (princ$ "(er-progn (assign structure-ground-spec '" chan state)
                  (princ$ (coerce (reverse (bm-obj (structure-ground-items forms)
                                                   nil))
                                  'string)
                          chan state)
                  (princ$ ") (value :structure-ground-ready))" chan state)
                  (newline chan state)
                  (close-output-channel chan state))))))))
