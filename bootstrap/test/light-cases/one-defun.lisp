; A program of one function that calls itself.
(in-package "ACL2")

(defun count-conses (x)
  (if (consp x)
      (+ 1 (count-conses (car x)) (count-conses (cdr x)))
    0))
