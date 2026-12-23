; Read a well-formed Kestrel module followed by arbitrary input bytes.
; The end of the last instruction line is the boundary between the two.
(in-package "ACL2")
(program)

(defun km-places (n p acc)
  (if (< n p) acc
    (km-places n (* p 10) (cons p acc))))

(defun km-digits (n places d)
  (cond ((endp places) nil)
        ((< n (car places))
         (cons (code-char (+ 48 d)) (km-digits n (cdr places) 0)))
        (t (km-digits (- n (car places)) places (1+ d)))))

(defun km-decimal (n)
  (coerce (km-digits n (km-places n 10 '(1)) 0) 'string))

(defun km-integer (s i acc)
  (if (>= i (length s)) acc
    (km-integer s (1+ i) (+ (* 10 acc) (- (char-code (char s i)) 48)))))

(defun km-number (s)
  (if (equal (char s 0) #\-)
      (- (km-integer s 1 0))
    (km-integer s 0 0)))

(defun km-numbers (fields)
  (if (endp fields) nil
    (cons (km-number (car fields)) (km-numbers (cdr fields)))))

(defun km-hex-digit (c)
  (let ((v (char-code c)))
    (if (< v 58) (- v 48) (- v 87))))

(defun km-hex-bytes (s i acc)
  (if (>= i (length s)) (coerce (reverse acc) 'string)
    (let ((v (+ (* 16 (km-hex-digit (char s i)))
                (km-hex-digit (char s (1+ i))))))
      (km-hex-bytes s (+ i 2) (cons (code-char v) acc)))))

(defun km-bytes (s)
  (if (equal s "-") "" (km-hex-bytes s 0 nil)))

; The scanner returns a pair of the fields and the next byte index.
(defun km-line (s start i acc)
  (let ((c (char s i)))
    (cond ((equal c #\Space)
           (km-line s (1+ i) (1+ i) (cons (subseq s start i) acc)))
          ((or (equal c #\Newline) (not c))
           (cons (reverse (cons (subseq s start i) acc)) (1+ i)))
          (t (km-line s start (1+ i) acc)))))

(defun km-row (fields)
  (let ((op (car fields)))
    (cond ((equal op "str") (list op (km-bytes (second fields))))
          ((equal op "sym") (list op (km-bytes (second fields))
                                     (km-bytes (third fields))))
          ((equal op "pkg") (cons (km-bytes (second fields))
                                   (km-numbers (cddr fields))))
          (t (cons op (km-numbers (cdr fields)))))))

; A function record contains its arity, register count and decoded
; instruction list. Every other row takes exactly one line.
(defun km-records (s i left acc)
  (if (zp left) (cons (reverse acc) i)
    (let* ((line (km-line s i i nil))
           (pos (cdr line))
           (row (km-row (car line))))
      (if (equal (caar line) "fn")
          (let ((code (km-records s pos (fourth row) nil)))
            (km-records s (cdr code) (1- left)
                        (cons (list (second row) (third row) (car code)) acc)))
        (km-records s pos (1- left) (cons row acc))))))

(defun km-read (s)
  (let* ((header (km-line s 0 0 nil))
         (counts (km-numbers (cddr (car header))))
         (pool (km-records s (cdr header) (first counts) nil))
         (packages (km-records s (cdr pool) (second counts) nil))
         (code (km-records s (cdr packages) (third counts) nil)))
    (list (car pool) (car packages) (car code) (subseq s (cdr code) nil))))
