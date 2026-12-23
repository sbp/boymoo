(in-package "ACL2")
(program)

; Turn the numbered instruction into the proper list of fields
; written by the compiler. Every operation in this corpus is EQUAL.
(defun kdy-fields (i)
  (cond ((eq (car i) 'op)
         (cons (caddr i) (cons (cadr i) (cdddr i))))
        ((eq (car i) 'jmp) (list 'jmp (cdr i)))
        (t (list (car i) (cadr i) (cddr i)))))

(defun kdy-rows (c)
  (if (endp c) nil
    (cons (kdy-fields (car c)) (kdy-rows (cdr c)))))

; All four parameters and intermediate values are Boolean.
(defun kdy-equality ()
  (list (cons '(equal nil nil) t)
        (cons '(equal nil t) nil)
        (cons '(equal t nil) nil)
        (cons '(equal t t) t)))

; Each record contains the expression, its emitted result register
; and the instruction rows that deliver the result. Return one pair
; of bytes for the result and the number of executed rows.
(defun kdy-example (record b)
  (let* ((x (car record))
         (h '(nil nil nil nil))
         (n '((p nil) (q nil nil) (x nil nil nil) (y nil nil nil nil)))
         (o (kdy-equality))
         (r (kdf-gen nil x h n))
         (rows (kdy-rows (kdn-code (cdr r) 0 nil)))
         (f (kdl-trace r 0 b nil o))
         (out (kdl-result r 0 b nil o))
         (want (kdf-direct nil x (kt-env n b nil) o)))
    (if (and (equal (kd-operand (car r) nil) (cadr record))
             (equal rows (cddr record))
             (equal (kdn-obs out h nil) (cons want (ks-view h b)))
             (< (len f) 256))
        (list (if want #\1 #\0) (code-char (len f)))
      (list #\? #\?))))

(defun kdy-examples (records b)
  (if (endp records) nil
    (append (kdy-example (car records) b)
            (kdy-examples (cdr records) b))))

(defun kdy-test (s)
  (let ((b (list (eql (char s 0) #\1) (eql (char s 1) #\1)
                 (eql (char s 2) #\1) (eql (char s 3) #\1))))
    (coerce (kdy-examples *kdy-records* b) 'string)))
