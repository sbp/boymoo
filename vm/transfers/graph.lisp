(in-package "ACL2")
(program)

; Register zero holds N. The constant operands select 0, 1, -1
; and -2. Each function has the same initial operand map.
(defun ktx-function (body)
  (list* body '(nil)
         '((n nil) (zero t) (one t nil) (minus t nil nil) (two-less t nil nil nil))))

; The test, branch and argument positions each contain a lambda.
(defun ktx-module ()
  (list (cons 'ev (ktx-function '(if ((lambda (k) (zp k)) n)
                                    one (od (add n minus)))))
        (cons 'od (ktx-function '(if (zp n) zero
                                    ((lambda (k) (ev k)) (add n minus)))))
        (cons 'fib (ktx-function
                    '(if (zp n) zero
                       (if (equal n one) one
                         (add ((lambda (k) (fib k)) (add n minus))
                              (fib ((lambda (k d) (add k d)) n two-less)))))))))

; Generate only primitive facts. Track consecutive summands to include
; the needed ADD keys. Each answer is the operation on the key's inputs.
(defun ktx-primitives (i n a b)
  (if (< n i) nil
    (let ((next (+ a b)))
      (list* (cons (list 'zp i) (zp i))
             (cons (list 'equal i 1) (equal i 1))
             (cons (list 'add i -1) (+ i -1))
             (cons (list 'add i -2) (+ i -2))
             (cons (list 'add b a) (+ b a))
             (ktx-primitives (1+ i) n b next)))))

; Interleave three call families, changing the order within each level.
(defun ktx-keys (n swap)
  (let ((rest (if (zp n) nil (ktx-keys (1- n) swap)))
        (u (list 'ev n))
        (v (list 'od n))
        (w (list 'fib n)))
    (if swap (list* v u w rest) (list* w u v rest))))

(defun ktx-chain (n op)
  (cons (list op n)
        (if (zp n) nil (ktx-chain (1- n) (if (eq op 'ev) 'od 'ev)))))

(defun ktx-lookup (op n r)
  (ks-find (list op n) (cdr r)))

(defun ktx-rejections (m p q)
  (and (not (kto-build t '((ev 1)) m p q))
       (not (kto-build nil '((ev 0) (ev 0)) m p q))
       (not (kto-build t '((other 0)) m p q))
       (not (kto-build nil '((fib 0)) m p (cons (cons '(ev 0) 7) q)))
       (not (kto-build t '((ev 0)) m p nil))))

(defun ktx-test (s)
  (let* ((n (length s))
         (p '(0 1 -1 -2))
         (m (ktx-module))
         (q (ktx-primitives 0 n 0 1))
         (x (ktx-keys n nil))
         (y (ktx-keys n t))
         (a (kto-build nil x m p q))
         (b (kto-build t x m p q))
         (c (kto-build t y m p q))
         (r (kto-build nil (ktx-chain n 'ev) m p q)))
    (if (and a b c r
             (equal a b)
             (equal (ktx-lookup 'fib n a) (ktx-lookup 'fib n c))
             (equal (ktx-lookup 'ev n b) (ktx-lookup 'ev n r))
             (kto-rows nil x m p (cdr b))
             (kto-rows t y m p (cdr c))
             (ktx-rejections m p q))
        (concatenate 'string (km-decimal (ktx-lookup 'fib n b)) " "
                     (km-decimal (ktx-lookup 'ev n b)) " "
                     (km-decimal (ktx-lookup 'od n b)))
      "inconsistent call graph")))
