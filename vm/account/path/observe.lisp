(in-package "ACL2")
(program)

; Form the reversed prefix and suffix expected by KAM-LEGAL.
(defun kzp-at (n pos)
  (if (zp n) pos (kzp-at (1- n) (kam-advance pos))))

(defun kzp-positions (indices code)
  (if (endp indices) nil
    (cons (kzp-at (car indices) (cons nil code))
          (kzp-positions (cdr indices) code))))

; Write the local program counter and the cumulative prepaid charge.
(defun kzp-log (positions paid)
  (if (endp positions) ""
    (let* ((position (car positions))
           (next (kab-add (kam-point position) paid)))
      (concatenate 'string " " (km-decimal (car (kam-row position)))
                   " " (km-decimal next) (kzp-log (cdr positions) next)))))

(defun kzp-observe (s)
  (let* ((p (equal (char s 0) #\1))
         (q (equal (char s 1) #\1))
         (b (kzl-registers p q))
         (v (kzl-view p q))
         (pcs (kzl-trace p q))
         (r (kdn-run pcs (kdx-pack (kdx-code 0)) 0 b nil nil))
         (exit (kdn-next (kdx-line (kdx-last 14)) 14 (cdr r)))
         (body (append pcs (list 14 exit)))
         (positions (append (kzp-positions '(0 1 2 3 4) (kzp-entry))
                            (kzp-positions body (kzp-function)))))
    (if (and (equal (kzl-rows) (cdr (kdx-record '(nil nil nil nil))))
             (equal (kaz-code (kzl-rows) 0 nil nil) (kzp-prefix))
             (equal r (cons t (kn-scan (kzl-rows) nil b nil nil)))
             (equal (kdx-finish (cdr r)) (car v))
             (kam-legal positions)
             (equal (kab-ticks (kam-trace positions)) (+ 7 (cdr v))))
        (concatenate 'string (car v) " " (km-decimal (cdr v)) (kzp-log positions 0))
      "invalid path")))
