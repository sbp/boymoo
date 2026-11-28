; The functions that the ground theory defines, which the library leaves
; out.  export/ground-fns.sh, for export/book.sh and the scripts of
; export/proofs/, loads this file into ACL2, from the root of the
; repository, after the book build/export/acl2/canon, and calls
;
;   (bx-write-ground-fns FILE state)
;
; which reads spec/ground.txt with ACL2's own reader (checks/acl2-read.lsp)
; and writes to FILE the one form
;
;   (assign bx-ground-fns '(F ...))
;
; with every function that a define form of spec/ground.txt defines, in
; the order of the file, each written as the printer of the formats
; (checks/canon.lisp) writes a symbol.  Loading FILE into ACL2 sets the
; state global BX-GROUND-FNS, the argument GROUND-FNS of the exporter
; (export/export.lsp) and of its read-back check (export/readback.lsp).

(in-package "ACL2")

(ld "../checks/acl2-read.lsp")

(program)
(set-state-ok t)

; The functions defined by the forms FORMS, each (WORD . DATA), in order.
; The data of a define form are its ruler-extenders and then its
; definitions, each (F FORMALS BODY).

(defun bx-define-names (forms)
  (cond ((endp forms) nil)
        ((equal (car (car forms)) "define")
         (append (strip-cars (cddr (car forms)))
                 (bx-define-names (cdr forms))))
        (t (bx-define-names (cdr forms)))))

(defun bx-write-ground-fns (file state)
  (let ((forms (bm-acl2-read-text "spec/ground.txt")))
    (cond ((or (eq forms :missing)
               (assoc-eq :error forms))
           (prog2$ (er hard? 'bx-write-ground-fns
                       "ACL2 cannot read spec/ground.txt: ~x0"
                       (if (eq forms :missing) forms (assoc-eq :error forms)))
                   state))
          (t (mv-let (chan state)
               (open-output-channel file :character state)
               (if (null chan)
                   (prog2$ (er hard? 'bx-write-ground-fns "Cannot write ~x0" file)
                           state)
                 (pprogn
                  (princ$ "(assign bx-ground-fns '" chan state)
                  (princ$ (coerce (reverse (bm-obj (bx-define-names forms) nil))
                                  'string)
                          chan state)
                  (princ$ ")" chan state)
                  (newline chan state)
                  (close-output-channel chan state))))))))
