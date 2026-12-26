(in-package "ACL2")
(program)

; A table is a binary tree. Starting with an index plus one, follow
; the low bit, then shift right, stopping at one.
(defun kd-insert (i v tree)
  (let ((j (ash i -1)))
    (cond ((equal i 1) (cons v (cdr tree)))
          ((equal i (+ j j))
           (list* (car tree) (kd-insert j v (cadr tree)) (cddr tree)))
          (t (list* (car tree) (cadr tree) (kd-insert j v (cddr tree)))))))

(defun kd-at (i tree)
  (let ((j (ash i -1)))
    (cond ((equal i 1) (car tree))
          ((equal i (+ j j)) (kd-at j (cadr tree)))
          (t (kd-at j (cddr tree))))))

(defun kd-constant (row pool)
  (let ((tag (car row)) (a (second row)) (b (third row)))
    (cond ((equal tag "nil") nil)
          ((equal tag "t") t)
          ((equal tag "char") (code-char a))
          ((equal tag "sym") (kd-symbol 0 a b))
          ((or (equal tag "str") (equal tag "int")) a)
          (t (let ((x (kd-at (1+ a) pool)) (y (kd-at (1+ b) pool)))
               (cond ((equal tag "cons") (list* 0 x y))
                     ((equal tag "frac") (/ x y))
                     (t (complex x y))))))))

(defun kd-constants (rows i pool)
  (if (endp rows) pool
    (kd-constants (cdr rows) (1+ i)
                  (kd-insert i (kd-constant (car rows) pool) pool))))

(defun kd-packages (rows pool acc)
  (if (endp rows) acc
    (let ((r (car rows)))
      (kd-packages (cdr rows) pool
                   (cons (list* (first r) (second r) (kd-at (1+ (third r)) pool)) acc)))))

(defconst *kd-operations*
  '(("mov" . :mov) ("brnil" . :brnil) ("jmp" . :jmp) ("ret" . :ret)
    ("call" . :call) ("tail" . :tail) ("trap" . :trap) ("numberp" . :numberp)
    ("badatom" . :badatom) ("mul" . :mul) ("add" . :add) ("neg" . :neg)
    ("recip" . :recip) ("lt" . :lt) ("car" . :car) ("cdr" . :cdr)
    ("charcode" . :charcode) ("characterp" . :characterp) ("codechar" . :codechar)
    ("complex" . :complex) ("complexp" . :complexp) ("coerce" . :coerce)
    ("append" . :append) ("join" . :join) ("stringlt" . :stringlt)
    ("cons" . :cons) ("consp" . :consp) ("denominator" . :denominator)
    ("equal" . :equal) ("imagpart" . :imagpart) ("integerp" . :integerp)
    ("intern" . :intern) ("numerator" . :numerator) ("imports" . :imports)
    ("witness" . :witness) ("rationalp" . :rationalp) ("realpart" . :realpart)
    ("stringp" . :stringp) ("symbolname" . :symbolname)
    ("symbolpackage" . :symbolpackage) ("symbolp" . :symbolp) ("ash" . :ash)
    ("xor" . :xor) ("length" . :length) ("char" . :char) ("subseq" . :subseq)
    ("zp" . :zp) ("nth" . :nth)))

; Constant operands become singleton lists. Register indices remain
; integers. A literal NIL is therefore distinct from register zero.
(defun kd-operands (xs pool)
  (if (endp xs) nil
    (cons (if (< (car xs) 0) (list (kd-at (- (car xs)) pool)) (car xs))
          (kd-operands (cdr xs) pool))))

(defun kd-suffix (n xs)
  (if (zp n) xs (kd-suffix (- n 1) (cdr xs))))

; The list beginning at the next instruction is the fall-through PC.
; Resolve a forward branch to the suffix at its absolute target.
; Other targets retain the index into the whole function.
(defun kd-target (target pc code)
  (if (> target pc) (kd-suffix (- target (+ 1 pc)) code) target))

(defun kd-code (backward pc pool code)
  (if (endp backward) code
    (let* ((row (car backward))
           (op (cdr (kd-lookup (car row) *kd-operations*)))
           (xs (kd-operands (cdr row) pool))
           (i (cond ((eq op :brnil) (list* op (car xs) (kd-target (cadr xs) pc code)))
                    ((eq op :jmp) (cons op (kd-target (car xs) pc code)))
                    (t (cons op xs)))))
      (kd-code (cdr backward) (- pc 1) pool (cons i code)))))

; A function stores its frame charge and the code starting at PC zero.
(defun kd-functions (rows i pool table)
  (if (endp rows) table
    (let* ((fn (car rows))
           (body (third fn))
           (code (kd-code (kd-reverse body nil) (- (length body) 1) pool nil))
           (size (+ 16 (* 8 (second fn)))))
      (kd-functions (cdr rows) (+ i 1) pool (kd-insert i (cons size code) table)))))
