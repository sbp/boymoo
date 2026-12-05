(in-package "BOYMOO-PROVER")
(set-verify-guards-eagerness 0)

(defun h4-book-encoding-step-count (counts)
  (if (endp counts)
      0
    (+ (car counts) (h4-book-encoding-step-count (cdr counts)))))

(defun h4-book-encoding-book-entry (kind name arguments proofs)
  (proof-with-checked-results
   ((kind (h4-api-encoding-ascii-text kind))
    (entry (proof-proof-entry kind name (cons name arguments) proofs)))
   (list (h4-book-encoding-step-count (caddr entry)) (cadddr entry))))
