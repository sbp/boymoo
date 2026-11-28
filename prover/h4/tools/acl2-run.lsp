; Evaluate the terms of a file in one ACL2 world, numbered from FIRST, with
; the start and the processor time of each on the log.
; Load after the H4 books and prover/tools/acl2-run.lsp.

(in-package "ACL2")

(program)
(set-state-ok t)

(defun h4-prover-run-terms (terms channel number failures state)
  (if (endp terms)
      (mv failures state)
    (prog2$ (cw "~%h4-run-start ~x0~%" number)
            (mv-let (error result seconds state)
              (prover-run-value (car terms) number state)
              (let* ((value (if error "no value"
                              (coerce (reverse (bm-obj result nil)) 'string)))
                     (state (princ$ value channel state))
                     (state (newline channel state)))
                (prog2$ (cw "~%h4-run-cpu ~x0 ~x1~%" number seconds)
                        (if (and (consp (car terms)) (eq (car (car terms)) :error))
                            (mv (+ failures 1) state)
                          (h4-prover-run-terms (cdr terms) channel (1+ number)
                                               (+ failures (if error 1 0)) state))))))))

(defun h4-prover-run-file (input output first state)
  (let ((terms (bm-acl2-read-terms input)))
    (cond ((eq terms :missing)
           (er soft 'h4-prover-run-file "Could not read ~x0." input))
          (t (mv-let (channel state)
               (open-output-channel output :character state)
               (if (null channel)
                   (er soft 'h4-prover-run-file "Could not write ~x0." output)
                 (mv-let (failures state)
                   (h4-prover-run-terms terms channel first 0 state)
                   (let ((state (close-output-channel channel state)))
                     (prog2$ (cw "~%prover-run-finished ~x0~%" failures)
                             (value failures))))))))))

; The number of terms of a file, for the numbers of the next file's terms.
(defun h4-prover-run-count (input)
  (let ((terms (bm-acl2-read-terms input)))
    (if (eq terms :missing) 0 (len terms))))
