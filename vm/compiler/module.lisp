; Link reachable definitions in order of first reference.
(in-package "ACL2")
(program)

(defun kc-formals (xs i)
  (if (endp xs) nil
    (acons (car xs) i (kc-formals (cdr xs) (1+ i)))))

(defun kc-shape (code width used)
  (if (endp code) (mv width used)
    (let ((op (caar code)))
      (kc-shape (cdr code)
                (if (member-equal op '("ret" "trap" "brnil" "jmp" "tail")) width
                  (max width (1+ (cadar code))))
                (or used (member-equal op '("intern" "imports" "witness" "symbolpackage")))))))

; W is the fixed world, C the compilation context and PS the packages.
; Pending functions form a queue. Drain one batch, then reverse the
; newly inserted keys to obtain the next batch without changing indices.
(defun kc-functions (xs c w ps needed acc)
  (let ((q (cdr c)))
    (cond
     ((consp xs)
      ; Only the entry can be primitive or undefined. Emit a wrapper
      ; that takes the input and calls that target in tail position.
      (let* ((name (car xs))
             (def (or (and (not (kc-op name)) (kc-get name (car w)))
                      (cons '("input") (list name "input"))))
             (vars (car def)) (n (len vars)))
        (if (and (not acc) (/= n 1)) nil
          (mv-let (r code c1) (kc-term (cdr def) (kc-formals vars 0) n t w c 0)
            (declare (ignore r))
            (mv-let (width used) (kc-shape code n needed)
              (kc-functions (cdr xs) c1 w ps used
                            (revappend code (cons (list "fn" n width (len code)) acc))))))))
     ((third q)
      (kc-functions (reverse (third q)) (cons (car c) (list (car q) (cadr q)))
                    w ps needed acc))
     (t (kc-image (car c) (and needed ps) (car q) acc)))))

(defun kc-main (s)
  (mv-let (w ps entry) (kc-events s 0 nil nil nil nil "ACL2::MAIN")
    (let* ((name (kc-target entry (cdr w)))
           (q (list 1 (kc-put name 0 nil) nil)))
      (kc-functions (list name) (cons '(2 nil ("t" "nil")) q)
                    w ps nil nil))))
