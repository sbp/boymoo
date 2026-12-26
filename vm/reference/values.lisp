(in-package "ACL2")
(program)

; A dynamic object's identity is the cumulative number of bytes
; allocated through its creation. This counter never decreases.
; Zero is reserved for the immutable module. Characters, immediate
; integers, NIL and T are represented by their ACL2 values.
;
; A cons has representation (identity first . rest). A symbol other
; than NIL or T is (identity :symbol package . name), where package
; is a module string and name can be dynamic. No guest value is the
; bare keyword :symbol. A dynamic string or number is (identity . value).
; Module strings and numbers need no wrapper.

(defun kd-id (x)
  (if (consp x) (car x) 0))

(defun kd-raw (x)
  (if (and (consp x) (atom (cdr x))) (cdr x) x))

(defun kd-pairp (x)
  (and (consp (cdr x)) (not (eq (cadr x) :symbol))))

(defun kd-first (x)
  (if (kd-pairp x) (cadr x) nil))

(defun kd-rest (x)
  (if (kd-pairp x) (cddr x) nil))

(defun kd-symbolp (x)
  (or (not x) (eq x t) (eq (cadr x) :symbol)))

(defun kd-name (x)
  (cond ((not x) "NIL") ((eq x t) "T")
        ((eq (cadr x) :symbol) (cdddr x))
        (t "")))

(defun kd-home (x)
  (cond ((or (not x) (eq x t)) "COMMON-LISP")
        ((eq (cadr x) :symbol) (caddr x))
        (t "")))

(defun kd-symbol (id home name)
  (cond ((and (equal home "COMMON-LISP") (equal (kd-raw name) "NIL")) nil)
        ((and (equal home "COMMON-LISP") (equal (kd-raw name) "T")) t)
        (t (list* id :symbol home name))))

(defun kd-lookup (name table)
  (cond ((endp table) nil)
        ((equal name (caar table)) (car table))
        (t (kd-lookup name (cdr table)))))

(defun kd-import (name imports home)
  (cond ((not imports) home)
        ((equal name (kd-name (cadr imports))) (kd-home (cadr imports)))
        (t (kd-import name (cddr imports) home))))

(defun kd-intern (name in packages id)
  (if (and (stringp (kd-raw name)) (kd-symbolp in))
      (let* ((home (kd-home in))
             (entry (kd-lookup home packages)))
        (if entry
            (kd-symbol id (kd-import (kd-raw name) (cddr entry) home) name)
          :refuse))
    nil))

(defun kd-package (op x packages id)
  (if (and (eq op :imports) (not (stringp (kd-raw x))))
      nil
    (if (and (eq op :symbolpackage) (not (kd-symbolp x)))
        ""
      (let* ((name (cond ((eq op :symbolpackage) (kd-home x))
                         ((stringp (kd-raw x)) (kd-raw x))
                         (t "ACL2")))
             (entry (kd-lookup name packages)))
        (cond ((or (not entry) (equal (cadr entry) 1)) :refuse)
              ((eq op :imports) (cddr entry))
              ((eq op :witness) (kd-symbol id (car entry) "ACL2-PKG-WITNESS"))
              (t (car entry)))))))

; Structural equality ignores allocation identities. Comparing a
; shared dynamic subtree with itself requires no descent.
(defun kd-equal (x y todo)
  (cond ((and (consp x) (consp y) (< 0 (car x)) (equal (car x) (car y)))
         (if todo (kd-equal (caar todo) (cdar todo) (cdr todo)) t))
        ((kd-pairp x)
         (and (kd-pairp y)
              (kd-equal (cadr x) (cadr y) (cons (cons (cddr x) (cddr y)) todo))))
        ((kd-pairp y) nil)
        ((if (kd-symbolp x)
             (and (kd-symbolp y) (equal (kd-home x) (kd-home y))
                  (equal (kd-raw (kd-name x)) (kd-raw (kd-name y))))
           (equal (kd-raw x) (kd-raw y)))
         (if todo (kd-equal (caar todo) (cdar todo) (cdr todo)) t))
        (t nil)))

(defun kd-string-size (s)
  (+ 8 (ash (ash (+ 7 (length s)) -3) 3)))

(defun kd-string (s next)
  (cons (+ next (kd-string-size s)) s))

(defun kd-words (n size)
  (if (zp n) size (kd-words (ash n -64) (+ size 8))))

(defun kd-immediate (n)
  (and (integerp n) (< n 4611686018427387904) (<= -4611686018427387904 n)))

(defun kd-number-size (n)
  (cond ((integerp n)
         (if (kd-immediate n) 0 (kd-words (if (< n 0) (- n) n) 8)))
        ((rationalp n)
         (+ 24 (kd-number-size (numerator n)) (kd-number-size (denominator n))))
        (t (+ 24 (kd-number-size (realpart n)) (kd-number-size (imagpart n))))))

(defun kd-number (n next)
  (if (kd-immediate n) n (cons (+ next (kd-number-size n)) n)))

; Components occupy consecutive ranges. Projecting one computes the
; identity it received at construction, without any fresh allocation.
(defun kd-component (id a b firstp)
  (let ((part (if firstp a b)))
    (if (or (zp id) (kd-immediate part)) part
      (cons (- (- id 24) (if firstp (kd-number-size b) 0)) part))))

(defun kd-part (x firstp)
  (let ((n (kd-raw x)))
    (if (complex-rationalp n)
        (kd-component (kd-id x) (realpart n) (imagpart n) firstp)
      (if firstp (if (rationalp n) x 0) 0))))

(defun kd-field (x firstp)
  (let ((n (kd-raw x)))
    (if (and (rationalp n) (not (integerp n)))
        (kd-component (kd-id x) (numerator n) (denominator n) firstp)
      (if firstp (if (integerp n) x 0) 1))))

(defun kd-list-size (x n)
  (if (kd-pairp x) (kd-list-size (cddr x) (+ n 1)) n))

(defun kd-length (x)
  (if (stringp (kd-raw x)) (length (kd-raw x)) (kd-list-size x 0)))

(defun kd-drop (n x)
  (if (or (zp n) (not (kd-pairp x))) x
    (kd-drop (- n 1) (cddr x))))

(defun kd-chars (s n next acc)
  (if (zp n) acc
    (kd-chars s (- n 1) (+ next 16)
              (list* (+ next 16) (char s (- n 1)) acc))))

(defun kd-reverse (xs out)
  (if (endp xs) out (kd-reverse (cdr xs) (cons (car xs) out))))

(defun kd-text (x acc)
  (if (kd-pairp x)
      (kd-text (cddr x) (cons (if (characterp (cadr x)) (cadr x) (code-char 0)) acc))
    (coerce (kd-reverse acc nil) 'string)))

(defun kd-coerce (x y next)
  (if (and (equal (kd-home y) "COMMON-LISP") (equal (kd-raw (kd-name y)) "LIST"))
      (let ((s (kd-raw x)))
        (if (stringp s) (kd-chars s (length s) next nil) nil))
    (kd-string (kd-text x nil) next)))

; ACC holds the characters of the strings before X in reverse order. A value
; that is no string has none.
(defun kd-join (x acc)
  (if (kd-pairp x)
      (kd-join (cddr x) (revappend (coerce (kd-raw (cadr x)) 'list) acc))
    (coerce (kd-reverse acc nil) 'string)))

(defun kd-take (x n acc)
  (if (zp n) acc (kd-take (kd-rest x) (- n 1) (cons (kd-first x) acc))))

(defun kd-build-list (xs next out)
  (if (endp xs) out
    (kd-build-list (cdr xs) (+ next 16) (list* (+ next 16) (car xs) out))))

(defun kd-subseq (x y z next)
  (let* ((start (kd-raw y))
         (end (if z (kd-raw z) (kd-length x)))
         (s (kd-raw x)))
    (if (stringp s)
        (kd-string (subseq s start end) next)
      (kd-build-list (kd-take (kd-drop start x) (- end start) nil) next nil))))
