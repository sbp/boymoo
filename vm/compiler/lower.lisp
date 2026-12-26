; Lower Core expressions to Kestrel instructions. The compilation
; context pairs the constant pool with the table of called functions.
(in-package "ACL2")
(program)

; Each primitive has a name in Core and an instruction. ATOM and NOT stand
; for the instructions of KC-PRIMITIVE.
(defconst *kc-ops*
  '(("ACL2::ACL2-NUMBERP" . "numberp") ("ACL2::BAD-ATOM<=" . "badatom")
    ("ACL2::BINARY-*" . "mul") ("ACL2::BINARY-+" . "add")
    ("ACL2::UNARY--" . "neg") ("ACL2::UNARY-/" . "recip")
    ("ACL2::COMPLEX-RATIONALP" . "complexp")
    ("ACL2::INTERN-IN-PACKAGE-OF-SYMBOL" . "intern")
    ("ACL2::STRING-APPEND-LST" . "join") ("ACL2::STRING-APPEND" . "append")
    ("COMMON-LISP::STRING<" . "stringlt")
    ("ACL2::PKG-IMPORTS" . "imports") ("ACL2::PKG-WITNESS" . "witness")
    ("ACL2::SYMBOL-PACKAGE-NAME" . "symbolpackage")
    ("ACL2::BINARY-LOGXOR" . "xor") ("ACL2::ZP" . "zp")
    ("ACL2::MV-NTH" . "nth") ("COMMON-LISP::<" . "lt")
    ("COMMON-LISP::CAR" . "car") ("COMMON-LISP::CDR" . "cdr")
    ("COMMON-LISP::CHAR-CODE" . "charcode")
    ("COMMON-LISP::CHARACTERP" . "characterp")
    ("COMMON-LISP::CODE-CHAR" . "codechar")
    ("COMMON-LISP::COMPLEX" . "complex") ("COMMON-LISP::COERCE" . "coerce")
    ("COMMON-LISP::CONS" . "cons") ("COMMON-LISP::CONSP" . "consp")
    ("COMMON-LISP::DENOMINATOR" . "denominator")
    ("COMMON-LISP::EQUAL" . "equal") ("COMMON-LISP::IMAGPART" . "imagpart")
    ("COMMON-LISP::INTEGERP" . "integerp")
    ("COMMON-LISP::NUMERATOR" . "numerator")
    ("COMMON-LISP::RATIONALP" . "rationalp")
    ("COMMON-LISP::REALPART" . "realpart")
    ("COMMON-LISP::STRINGP" . "stringp")
    ("COMMON-LISP::SYMBOL-NAME" . "symbolname")
    ("COMMON-LISP::SYMBOLP" . "symbolp") ("COMMON-LISP::ASH" . "ash")
    ("COMMON-LISP::LENGTH" . "length") ("COMMON-LISP::CHAR" . "char")
    ("COMMON-LISP::SUBSEQ" . "subseq") ("COMMON-LISP::NTH" . "nth")
    ("COMMON-LISP::EQ" . "equal") ("COMMON-LISP::EQL" . "equal")
    ("COMMON-LISP::=" . "equal") ("COMMON-LISP::NOT" . "not")
    ("COMMON-LISP::NULL" . "not") ("COMMON-LISP::ATOM" . "atom")
    ("COMMON-LISP::ENDP" . "atom")))

(defun kc-op (f)
  (cdr (assoc-equal f *kc-ops*)))

(defun kc-target (f links)
  (let ((next (assoc-equal f links)))
    (if next (kc-target (cdr next) links) f)))

(defun kc-return (r tail)
  (and tail (list (list "ret" r))))

(defun kc-move (h r)
  (and (not (equal h r)) (list (list "mov" h r))))

(defun kc-primitive (op h xs)
  (cond ((equal op "atom")
         (list (list "consp" h (car xs)) (list "equal" h h -1)))
        ((equal op "not")
         (list (list "equal" h (car xs) -1)))
        (t (list (list* op h xs)))))

; W pairs the definitions with their attachments. C pairs the pool
; with the queue of functions. E maps in-scope names to operands.
(defun kc-call (name xs h tail w c)
  (let* ((f (kc-target name (cdr w)))
         (op (kc-op f)))
    (cond (op (mv h (append (kc-primitive op h xs) (kc-return h tail)) c))
          ((not (kc-get f (car w))) (mv -1 '(("trap")) c))
          (t (mv-let (i q) (kc-id f (cdr c))
               (mv h (list (if tail (list* "tail" i xs) (list* "call" h i xs)))
                   (cons (car c) q)))))))

(defun kc-bind (params args env)
  (if (consp args)
      (cons (cons (car params) (car args)) (kc-bind (cdr params) (cdr args) env))
    env))

(defun kc-values (xs)
  (if (consp xs)
      (list "COMMON-LISP::CONS" (car xs) (kc-values (cdr xs)))
    '("COMMON-LISP::QUOTE" "COMMON-LISP::NIL")))

; The auxiliary variable NIL here is an internal key distinct from
; every Core name, since every Core name is represented by a string.
(defun kc-project (xs i)
  (if (endp xs) nil
    (cons (list "ACL2::MV-NTH" (list "COMMON-LISP::QUOTE" (coerce (kc-decimal i nil) 'string)) nil)
          (kc-project (cdr xs) (1+ i)))))

(defun kc-apply (vars body args)
  (cons (list "COMMON-LISP::LAMBDA" vars body) args))

; Both binding forms evaluate a single producer before the body.
(defun kc-let (x multiple)
  (let ((vars (second x)) (body (car (last x))))
    (if multiple
        (kc-apply (list nil) (kc-apply vars body (kc-project vars 0)) (list (third x)))
      (kc-apply (list (caar vars)) body (list (cadar vars))))))

; H is the first free register. A value fragment preserves all registers
; below H and returns a source at or below H. A tail fragment terminates
; the activation, so its caller needs no source for the result.
(mutual-recursion
 (defun kc-term (x e h tail w c pc)
   (let ((f (car x)))
     (cond
      ((atom x)
       (let ((r (cdr (assoc-equal x e)))) (mv r (kc-return r tail) c)))
      ((equal f "COMMON-LISP::QUOTE")
       (mv-let (i p) (kc-constant (second x) (car c))
         (let ((r (- -1 i))) (mv r (kc-return r tail) (cons p (cdr c))))))
      ((equal f "COMMON-LISP::IF")
       (mv-let (s test c1) (kc-term (second x) e h nil w c pc)
         (let ((start (+ pc (len test) 1)))
           (mv-let (a yes c2) (kc-term (third x) e h tail w c1 start)
             (let* ((left (if tail yes (append yes (kc-move h a))))
                    (other (+ start (len left) (if tail 0 1))))
               (mv-let (b no c3) (kc-term (fourth x) e h tail w c2 other)
                 (let* ((right (if tail no (append no (kc-move h b))))
                        (jump (and (not tail) (list (list "jmp" (+ other (len right)))))))
                   (mv h (append test (list (list "brnil" s other)) left jump right)
                       c3))))))))
      ((and (equal f "ACL2::RETURN-LAST")
            (equal (second x) '("COMMON-LISP::QUOTE" "ACL2::MBE1-RAW")))
       (kc-term (fourth x) e h tail w c pc))
      ((equal f "ACL2::MV")
       (kc-term (kc-values (cdr x)) e h tail w c pc))
      ((member-equal f '("ACL2::MV-LET" "COMMON-LISP::LET"))
       (kc-term (kc-let x (equal f "ACL2::MV-LET")) e h tail w c pc))
      (t
       (mv-let (args prefix n c1) (kc-args (cdr x) e h w c pc)
         (if (consp f)
             (mv-let (r body c2)
               (kc-term (third f) (kc-bind (second f) args e)
                        n tail w c1 (+ pc (len prefix)))
               (if (and (not tail) (> r h))
                   (mv h (append prefix body (kc-move h r)) c2)
                 (mv r (append prefix body) c2)))
           (mv-let (r code c2) (kc-call f args h tail w c1)
             (mv r (append prefix code) c2))))))))

 (defun kc-args (xs e h w c pc)
   (if (endp xs) (mv nil nil h c)
     (mv-let (r first c1) (kc-term (car xs) e h nil w c pc)
       (mv-let (rs rest n c2)
         (kc-args (cdr xs) e (if (equal r h) (1+ h) h)
                  w c1 (+ pc (len first)))
         (mv (cons r rs) (append first rest) n c2))))))
