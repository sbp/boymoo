; Evaluates the terms of a file in ACL2 and writes their values: the terms
; that the runner reads on its standard input (spec/formats.md), read with
; ACL2's own reader through checks/acl2-read.lsp, since every text of ACL2
; Core is ACL2 text.  Load after the certified prover books, checks/canon.lsp
; (or the certified canon book) and export/readback.lsp, which loads
; checks/acl2-read.lsp.

(in-package "ACL2")

(program)
(set-state-ok t)

; The value of the term TERM, numbered NUMBER: (mv ERROR VALUE SECONDS STATE).
(defun prover-run-value (term number state)
  (if (and (consp term) (eq (car term) :error))
      (prog2$ (cw "~%prover-run: term ~x0: ~s1~%" number (caddr term))
              (mv t nil 0 state))
    (mv-let (before state)
      (read-run-time state)
      (mv-let (error result state)
        ; The prover's functions declare no guards: run TERM by the logic
        ; definitions, with no guard checked.
        (trans-eval (list 'with-guard-checking :none term) 'prover-run-value state t)
        (mv-let (after state)
          (read-run-time state)
          (mv error (cdr result) (- after before) state))))))

; The values of TERMS, the terms numbered from NUMBER, each in canonical text
; followed by a line feed on CHANNEL, or "no value": (mv FAILURES CPU STATE).
(defun prover-run-terms (terms channel number failures cpu state)
  (if (endp terms)
      (mv failures cpu state)
    (mv-let (error result seconds state)
      (prover-run-value (car terms) number state)
      (let* ((value (if error "no value"
                      (coerce (reverse (bm-obj result nil)) 'string)))
             (state (princ$ value channel state))
             (state (newline channel state)))
        (if (and (consp (car terms)) (eq (car (car terms)) :error))
            (mv (+ failures 1) (+ cpu seconds) state)
          (prover-run-terms (cdr terms) channel (1+ number)
                            (+ failures (if error 1 0)) (+ cpu seconds) state))))))

(defun prover-run-file (input output state)
  (let ((terms (bm-acl2-read-terms input)))
    (cond ((eq terms :missing)
           (er soft 'prover-run-file "Could not read ~x0." input))
          (t (mv-let (channel state)
               (open-output-channel output :character state)
               (if (null channel)
                   (er soft 'prover-run-file "Could not write ~x0." output)
                 (mv-let (failures cpu state)
                   (prover-run-terms terms channel 1 0 0 state)
                   (let ((state (close-output-channel channel state)))
                     (prog2$ (cw "~%prover-run-cpu ~x0~%prover-run-finished ~x1~%"
                                 cpu failures)
                             (value failures))))))))))
