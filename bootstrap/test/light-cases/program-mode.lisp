; The events program and logic, which set the default defun-mode: a
; function in program mode is written with each mbe replaced by its
; executable half, and with no ruler-extenders even when it calls itself.
(in-package "ACL2")

(program)

(defun count-down (n)
  (if (zp n) nil (cons n (count-down (mbe :logic (- n 1) :exec (1- n))))))

(defun pick-fast (x)
  (mbe :logic (if (consp x) (car x) nil) :exec (car x)))

(logic)

(defun count-up (n acc)
  (declare (xargs :measure (nfix n)))
  (if (zp n) acc (count-up (mbe :logic (- n 1) :exec (1- n)) (cons n acc))))
