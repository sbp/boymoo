; ACL2's value of each call of a file, for the tests of the reference
; runner (runner/test.sh).  (rt-expect "IN" "OUT" state) reads IN, a file
; of calls (FN ARG ...) whose arguments are data, and evaluates the term
; (FN 'ARG ...) of each call as ACL2's top level does, with attachments
; in force and guard checking :none, the setting of a runner
; (spec/language.md, section 4).  It writes, each in the canonical text
; of spec/formats.md and followed by a line feed, the terms that have a
; value into OUT.terms and their values, in the same order, into
; OUT.expected; and the terms that have none into OUT.none.  It needs
; checks/canon.lsp.

(in-package "ACL2")

(set-guard-checking :none)

(program)
(set-state-ok t)

(defun rt-text (x) (coerce (reverse (bm-obj x nil)) 'string))

(defun rt-kwote-lst (args)
  (if (endp args) nil (cons (kwote (car args)) (rt-kwote-lst (cdr args)))))

(defun rt-texts (calls terms values none state)
  (if (endp calls)
      (mv (reverse terms) (reverse values) (reverse none) state)
    (let ((term (cons (car (car calls)) (rt-kwote-lst (cdr (car calls))))))
      (mv-let (erp val state)
        (trans-eval term 'rt-expect state t)
        (if erp
            (rt-texts (cdr calls) terms values (cons (rt-text term) none) state)
          (rt-texts (cdr calls)
                    (cons (rt-text term) terms)
                    (cons (rt-text (cdr val)) values)
                    none
                    state))))))

(defun rt-expect (in out state)
  (mv-let (erp calls state)
    (read-file in state)
    (if erp
        (mv erp nil state)
      (mv-let (terms values none state)
        (rt-texts calls nil nil nil state)
        (let* ((state (bm-write-file terms (concatenate 'string out ".terms") state))
               (state (bm-write-file values (concatenate 'string out ".expected") state))
               (state (bm-write-file none (concatenate 'string out ".none") state)))
          (mv nil (len calls) state))))))
