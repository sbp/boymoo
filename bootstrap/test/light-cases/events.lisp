; Each kind of event that ACL2 Light takes, in one book.
(in-package "ACL2")

(defconst *limit* (* 4 8))

(defmacro twice (x)
  `(+ ,x ,x))

(defun double (n)
  (declare (xargs :guard (natp n)))
  (twice n))

(defund halve (n)
  (if (zp n) 0 (if (zp (1- n)) 0 (+ 1 (halve (- n 2))))))

(mutual-recursion
 (defun take-evens (x)
   (if (consp x) (cons (car x) (take-odds (cdr x))) nil))
 (defun take-odds (x)
   (if (consp x) (take-evens (cdr x)) nil)))

(local (defun hidden (x) x))

(defthm double-is-twice
  (equal (double n) (+ n n)))

(defun under-limit (n)
  (declare (xargs :mode :program))
  (mbe :logic (< n *limit*) :exec (< n 32)))

(defun walk (x)
  (declare (xargs :ruler-extenders :all))
  (cons 'step (if (consp x) (walk (cdr x)) nil)))

(defun pick (x)
  (let* ((a (car x)) (b (cdr x)))
    (cond ((null a) b)
          ((eq a 'first) (list a))
          (t (append (list a) b)))))
