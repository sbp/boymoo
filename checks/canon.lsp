; The printer of the formats, for the scripts of this repository: the
; book checks/canon.lisp, which defines it, and two functions that write
; a list of texts to a file, each followed by a line feed, so that a list
; of the texts of forms that BM-FORM prints is written as canonical text.
; A script loads it with
;
;     (ld "checks/canon.lsp")
;
; from the root of the repository.

(in-package "ACL2")

(ld "canon.lisp")

(program)

(defun bm-write-texts (texts chan state)
  (declare (xargs :stobjs state))
  (cond ((endp texts) state)
        (t (pprogn (princ$ (car texts) chan state)
                   (newline chan state)
                   (bm-write-texts (cdr texts) chan state)))))

(defun bm-write-file (texts file state)
  (declare (xargs :stobjs state))
  (mv-let (chan state)
    (open-output-channel file :character state)
    (cond ((null chan)
           (prog2$ (er hard 'bm-write-file "Cannot write ~x0" file) state))
          (t (pprogn (bm-write-texts texts chan state)
                     (close-output-channel chan state))))))

(logic)
