; Visit decimal places from the largest to the smallest. R is
; strictly below 10P, so division takes at most nine subtractions.
(in-package "ACL2")
(program)

(defun kc-places (n p)
  (if (and (natp n) (posp p) (not (< n p)))
      (mv-let (r acc) (kc-places n (* p 10))
        (let ((d (nonnegative-integer-quotient r p)))
          (mv (- r (* p d)) (cons (code-char (+ 48 d)) acc))))
    (mv n nil)))

; Start at the tens place. The remainder is the units digit,
; including when the number itself is zero.
(defun kc-decimal (n acc)
  (mv-let (r ds) (kc-places (abs n) 10)
    (let ((xs (revappend ds (cons (code-char (+ 48 r)) acc))))
      (if (< n 0) (cons #\- xs) xs))))

(defun kc-hex-loop (s i acc)
  (if (zp i) (if acc (coerce acc 'string) "-")
    (let* ((n (char-code (char s (1- i)))) (h (nonnegative-integer-quotient n 16))
           (digits "0123456789abcdef"))
      (kc-hex-loop s (1- i)
                   (list* (char digits h) (char digits (- n (* 16 h))) acc)))))

(defun kc-hex (raw)
  (let ((s (kc-decode raw)))
    (kc-hex-loop s (length s) nil)))

; Emit each row onto an existing suffix, starting with the last row.
; The elements of the row are separated by a single space.
(defun kc-copy (s i acc)
  (if (zp i) acc (kc-copy s (1- i) (cons (char s (1- i)) acc))))

(defun kc-fields (xs acc)
  (cond ((consp xs)
         (kc-fields (car xs)
                    (if (cdr xs) (cons #\Space (kc-fields (cdr xs) acc)) acc)))
        ((stringp xs) (kc-copy xs (length xs) acc))
        (t (kc-decimal xs acc))))

(defun kc-rows (xs acc)
  (if (endp xs) acc
    (kc-rows (cdr xs) (kc-fields (car xs) (cons #\Newline acc)))))

; A table contains the next index, the index map, and new keys in
; reverse order of insertion. A hit changes nothing.
(defun kc-id (s table)
  (let* ((next (car table)) (tree (cadr table)) (old (kc-get s tree)))
    (if old (mv old table)
      (mv next (list (1+ next) (kc-put s next tree) (cons s (third table)))))))

(defun kc-record (xs p)
  (kc-id (coerce (kc-fields xs nil) 'string) p))

; A rational token is an integer or two integers separated by a slash.
; Visit the numerator before the denominator.
(defun kc-rational (x p)
  (let ((j (kc-through x 0 #\/)))
    (if (> j (length x))
        (kc-record (list "int" x) p)
      (mv-let (a p1) (kc-record (list "int" (subseq x 0 (1- j))) p)
        (mv-let (b p2) (kc-record (list "int" (subseq x j nil)) p1)
          (kc-record (list "frac" a b) p2))))))

(defun kc-literal (x p)
  (let ((c (and (stringp x) (char x 0))))
    (cond ((or (not x) (equal x "COMMON-LISP::NIL")) (mv 0 p))
          ((equal x "COMMON-LISP::T") (mv 1 p))
          ((equal c #\")
           (kc-record (list "str" (kc-hex x)) p))
          ((equal c #\#)
           (if (equal (char x 1) #\\)
               (kc-record (list "char" (char-code (char x 2))) p)
             (let ((j (kc-through x 3 #\Space)))
               (mv-let (a p1) (kc-rational (subseq x 3 (1- j)) p)
                 (mv-let (b p2) (kc-rational (subseq x j (1- (length x))) p1)
                   (kc-record (list "complex" a b) p2))))))
          ((< (kc-part x 0) (length x))
           (kc-record (list "sym" (kc-hex (subseq x 0 (kc-part x 0))) (kc-hex (kc-name x))) p))
          (t (kc-rational x p)))))

; A dot introduces the single element that denotes the final cdr.
; In an ordinary pair visit the cdr first. All links point backwards.
(defun kc-datum (x p dotted)
  (cond ((not (consp x)) (kc-literal x p))
        (dotted (kc-datum (car x) p nil))
        ((equal (car x) ".") (kc-datum (cdr x) p t))
        (t (mv-let (d p1) (kc-datum (cdr x) p nil)
             (mv-let (a p2) (kc-datum (car x) p1 nil)
               (kc-record (list "cons" a d) p2))))))

(defun kc-constant (x p)
  (kc-datum x p nil))

(defun kc-package-rows (packages p acc)
  (if (endp packages) (mv acc p)
    (let ((rec (car packages)))
      (mv-let (i p1) (kc-constant (fourth rec) p)
        (kc-package-rows (cdr packages) p1
                         (cons (list "pkg" (kc-hex (car rec))
                                     (third rec) i)
                               acc))))))

(defun kc-image (pool packages count code)
  (mv-let (imports p) (kc-package-rows packages pool nil)
    (let ((head (list "kestrel" 1 (car p) (len imports) count)))
      (coerce (kc-rows (list head)
                       (kc-rows (third p) (kc-rows imports (kc-rows code nil))))
              'string))))
