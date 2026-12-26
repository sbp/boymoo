(in-package "ACL2")
(program)

; Registers are a list in ascending order with implicit trailing NILs.
(defun kd-read (s r)
  (cond ((consp s) (car s))
        ((equal s 0) (car r))
        ((equal s 1) (cadr r))
        ((equal s 2) (caddr r))
        ((equal s 3) (cadddr r))
        (t (nth s r))))

(defun kd-write (d v r)
  (cond ((zp d) (cons v (cdr r)))
        ((equal d 1) (list* (car r) v (cddr r)))
        ((equal d 2) (list* (car r) (cadr r) v (cdddr r)))
        (t (cons (car r) (kd-write (- d 1) v (cdr r))))))

(defun kd-args (ss r)
  (if (endp ss) nil
    (cons (kd-read (car ss) r) (kd-args (cdr ss) r))))

(defun kd-extra (op x y z next packages)
  (let ((a (kd-raw x)) (b (kd-raw y)))
    (case op
      (:neg (kd-number (- a) next))
      (:recip (kd-number (/ a) next))
      (:ash (kd-number (ash a b) next))
      (:xor (kd-number (binary-logxor a b) next))
      (:numberp (acl2-numberp a))
      (:rationalp (rationalp a))
      (:integerp (integerp a))
      (:complexp (complex-rationalp a))
      (:complex (kd-number (complex a b) next))
      (:numerator (kd-field x t))
      (:denominator (kd-field x nil))
      (:realpart (kd-part x t))
      (:imagpart (kd-part x nil))
      (:char (char a b))
      (:charcode (char-code a))
      (:codechar (code-char a))
      (:characterp (characterp a))
      (:stringp (stringp a))
      (:coerce (kd-coerce x y next))
      (:subseq (kd-subseq x y z next))
      (:append (kd-string (string-append a b) next))
      (:join (kd-string (kd-join x nil) next))
      (:stringlt (let ((i (string< a b))) (and i (kd-number i next))))
      (:length (kd-number (kd-length x) next))
      (:nth (kd-first (kd-drop a y)))
      (:symbolp (kd-symbolp x))
      (:symbolname (kd-name x))
      (:intern (kd-intern x y packages (+ next 24)))
      ((:witness :imports :symbolpackage) (kd-package op x packages (+ next 24)))
      (:badatom nil)
      (otherwise :refuse))))

(defun kd-primitive (op x y z next packages)
  (case op
    (:add (if (and (integerp x) (integerp y)) (kd-number (+ x y) next)
            (kd-number (+ (kd-raw x) (kd-raw y)) next)))
    (:lt (< (kd-raw x) (kd-raw y)))
    (:car (kd-first x))
    (:cdr (kd-rest x))
    (:cons (list* (+ next 16) x y))
    (:consp (kd-pairp x))
    (:equal (if (or (consp x) (consp y)) (kd-equal x y nil) (equal x y)))
    (:mul (kd-number (* (kd-raw x) (kd-raw y)) next))
    (:zp (zp (kd-raw x)))
    (otherwise (kd-extra op x y z next packages))))

(defun kd-jump (target fn)
  (if (integerp target) (kd-suffix target (cdr fn)) target))

; The first line is an envelope for the shell driver. The guest
; result, if present, follows without any quoting or final newline.
(defun kd-finish (v steps peak)
  (let* ((result (kd-raw v))
         (header (concatenate 'string
                              (if (stringp result) "0 " "1 ")
                              (km-decimal steps) " " (km-decimal peak))))
    ; Only the short header is traversed by APPEND.
    (coerce (append (coerce header 'list)
                    (cons #\Newline (if (stringp result) (coerce result 'list) nil)))
            'string)))

; PC is the remaining code in the active function FN. R holds its
; registers. Each suspended frame is (registers function resume-pc .
; destination). STACK-SIZE includes the active frame. NEXT is the
; cumulative guest allocation, DEAD the total reclaimed by collections.
(defun kd-run (pc r fn stack functions packages steps next dead limit stack-size peak)
  (let* ((bytes (- next dead))
         (used (+ bytes stack-size))
         (high (if (< peak used) used peak)))
    (if (>= bytes limit)
        (let ((live (kd-collect r stack)))
          (kd-run pc r fn stack functions packages steps next (- next live)
                  (if (< live 4194304) 8388608 (+ live live)) stack-size high))
      (let* ((i (car pc))
             (op (car i))
             (d (cadr i))
             (count (+ steps 1)))
        (case op
          (:brnil (kd-run (if (kd-read d r) (cdr pc) (kd-jump (cddr i) fn))
                          r fn stack functions packages count next dead limit stack-size high))
          (:ret (let ((v (kd-read d r)))
                  (if (endp stack) (kd-finish v count high)
                    (let ((caller (car stack)))
                      (kd-run (caddr caller) (kd-write (cdddr caller) v (car caller))
                              (cadr caller) (cdr stack) functions packages count next dead limit
                              (- stack-size (car fn)) high)))))
          (:tail (let ((callee (kd-at (+ d 1) functions)))
                   (kd-run (cdr callee) (kd-args (cddr i) r) callee stack functions packages
                           count next dead limit (+ (- stack-size (car fn)) (car callee)) high)))
          (:call (let ((callee (kd-at (+ (caddr i) 1) functions)))
                   (kd-run (cdr callee) (kd-args (cdddr i) r) callee
                           (cons (list* r fn (cdr pc) d) stack)
                           functions packages count next dead limit (+ stack-size (car callee)) high)))
          (:mov (kd-run (cdr pc) (kd-write d (kd-read (caddr i) r) r)
                        fn stack functions packages count next dead limit stack-size high))
          (:jmp (kd-run (kd-jump (cdr i) fn) r fn stack functions packages
                        count next dead limit stack-size high))
          (:trap (kd-finish :refuse count high))
          (otherwise
           (let* ((ss (cddr i))
                  (x (kd-read (car ss) r))
                  (y (if (cdr ss) (kd-read (cadr ss) r) nil))
                  (z (if (cddr ss) (kd-read (caddr ss) r) nil))
                  (v (kd-primitive op x y z next packages)))
             (if (eq v :refuse) (kd-finish v count high)
               (kd-run (cdr pc) (kd-write d v r) fn stack functions packages count
                       (if (and (consp v) (< next (car v))) (car v) next)
                       dead limit stack-size high)))))))))

(defun kd-main (s)
  (let* ((module (km-read s))
         (pool (kd-constants (first module) 1 nil))
         (packages (kd-packages (second module) pool nil))
         (functions (kd-functions (third module) 1 pool nil))
         (fn (car functions))
         (input (kd-string (fourth module) 0)))
    (kd-run (cdr fn) (list input) fn nil functions packages
            0 (car input) 0 8388608 (car fn) 0)))
