; Functions of several values that ACL2 admits: its checks of the number of
; values, as translation makes them, pass on each.
(in-package "ACL2")

(defun vals-two (a b) (mv a b))
(defun vals-if (a) (if a (mv a a) (vals-two a a)))
(defun vals-mv-let (a) (mv-let (x y) (vals-two a a) (mv y x)))
(defun vals-mbe (a) (mbe :logic (mv a a) :exec (vals-two a a)))
(defun vals-prog2 (a) (prog2$ a (mv a a)))
(defun vals-rec (n) (if (zp n) (mv 0 0) (vals-rec (- n 1))))
(defun vals-lambda (a) ((lambda (x) (mv x x)) a))
(defun vals-cond (a) (cond ((consp a) (mv a a)) (t (vals-two a a))))
(defun vals-case (a) (case a (1 (mv a a)) (t (vals-two a a))))
(defun vals-hide (a b) (mv-let (x y) (vals-two a b) (declare (ignore y)) x))
