(in-package "BOYMOO-PROVER")
(set-verify-guards-eagerness 0)

(defun reader-byte-codes (chars)
  (if (endp chars)
      nil
    (cons (char-code (car chars)) (reader-byte-codes (cdr chars)))))

(defconst *reader-plain*
  (reader-byte-codes (coerce "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-+*/<=>!?$%&_^~.@" 'list)))

(defconst *reader-word-chars*
  (reader-byte-codes (coerce "abcdefghijklmnopqrstuvwxyz-" 'list)))

(defconst *reader-value-error* '(:failure "value" ""))

(defconst *reader-decimal-limit* 4300)

(defun reader-reader-init (source)
  (list :reader source 0))

(defun reader-reader (source)
  (reader-reader-init source))

(defun reader-reader-s (r)
  (cadr r))

(defun reader-reader-i (r)
  (caddr r))

; A cursor used within a call pairs the offset with the unread characters.
(defun reader-cursor (r)
  (let ((index (reader-reader-i r)))
    (cons index (nthcdr index (coerce (reader-reader-s r) 'list)))))

(defun reader-at-cursor (r cursor)
  (list :reader (reader-reader-s r) (car cursor)))

(defun reader-at-result (r result)
  (if (failure-p result)
      result
    (cons (car result) (reader-at-cursor r (cdr result)))))

(defun reader-cursor-peek (cursor)
  (if (endp (cdr cursor)) -1 (char-code (cadr cursor))))

(defun reader-cursor-advance (cursor count)
  (cons (+ (car cursor) count) (nthcdr count (cdr cursor))))

(defun reader-prefix-p (prefix chars)
  (cond ((endp prefix) t)
        ((endp chars) nil)
        ((eql (car prefix) (car chars))
         (reader-prefix-p (cdr prefix) (cdr chars)))
        (t nil)))

(defun reader-cursor-take (cursor text)
  (if (reader-prefix-p (coerce text 'list) (cdr cursor))
      (reader-cursor-advance cursor (length text))
    *reader-value-error*))

(defun reader-reader-take (r text)
  (if (text-starts-at (reader-reader-s r) text (reader-reader-i r))
      (list :reader (reader-reader-s r) (+ (reader-reader-i r) (length text)))
    *reader-value-error*))

; The characters of a string or of a part between bars, after its opening
; quote or bar, up to the closing one, CLOSE (34 or 124). The closing
; character and the backslash are written with a backslash before them, and
; every other character, of any code from 0 to 255, is written as itself.
(defun reader-escaped-chars (chars index close reversed)
  (declare (xargs :measure (acl2-count chars)))
  (let ((byte (if (endp chars) -1 (char-code (car chars)))))
    (cond
     ((endp chars) *reader-value-error*)
     ((= byte close)
      (cons (coerce (reverse reversed) 'string) (cons (1+ index) (cdr chars))))
     ((= byte 92)
      (let ((next (if (endp (cdr chars)) -1 (char-code (cadr chars)))))
        (if (or (= next close) (= next 92))
            (reader-escaped-chars (cddr chars) (+ index 2) close
                                  (cons (cadr chars) reversed))
          *reader-value-error*)))
     (t (reader-escaped-chars (cdr chars) (1+ index) close (cons (car chars) reversed))))))

(defun reader-cursor-escaped (cursor close)
  (reader-escaped-chars (cdr cursor) (car cursor) close nil))

(defun reader-scan (chars index alphabet reversed)
  (if (and (consp chars) (member-equal (char-code (car chars)) alphabet))
      (reader-scan (cdr chars) (1+ index) alphabet (cons (car chars) reversed))
    (cons (coerce (reverse reversed) 'string) (cons index chars))))

; Whether CODE is a member of *reader-plain*, found by comparing: the letters
; A to Z, the digits, and - + * / < = > ! ? $ % & _ ^ ~ . @
(defun reader-plain-code-p (code)
  (or (and (<= 65 code) (<= code 90))
      (and (<= 42 code) (<= code 57) (not (= code 44)))
      (and (<= 60 code) (<= code 64))
      (= code 33)
      (and (<= 36 code) (<= code 38))
      (= code 94)
      (= code 95)
      (= code 126)))

; reader-scan with the alphabet *reader-plain*.
(defun reader-scan-plain (chars index reversed)
  (if (and (consp chars) (reader-plain-code-p (char-code (car chars))))
      (reader-scan-plain (cdr chars) (1+ index) (cons (car chars) reversed))
    (cons (coerce (reverse reversed) 'string) (cons index chars))))

(defun reader-cursor-plain (cursor)
  (reader-scan-plain (cdr cursor) (car cursor) nil))

(defun reader-all-plain-p (chars)
  (if (endp chars)
      t
    (and (reader-plain-code-p (char-code (car chars)))
         (reader-all-plain-p (cdr chars)))))

(defun reader-cursor-part (cursor)
  (if (= (reader-cursor-peek cursor) 124)
      (let ((result (reader-cursor-escaped (reader-cursor-advance cursor 1) 124)))
        (if (failure-p result)
            result
          (let ((p (car result)))
            (if (and (not (equal p "")) (reader-all-plain-p (coerce p 'list)))
                *reader-value-error*
              result))))
    (reader-cursor-plain cursor)))

(defun reader-partition-slash (chars reversed)
  (if (or (endp chars) (eql (car chars) #\/))
      (cons (reverse reversed) chars)
    (reader-partition-slash (cdr chars) (cons (car chars) reversed))))

(defun reader-digit-p (c)
  (let ((byte (char-code c)))
    (and (<= 48 byte) (<= byte 57))))

(defun reader-all-digits-p (chars)
  (if (endp chars)
      t
    (and (reader-digit-p (car chars)) (reader-all-digits-p (cdr chars)))))

(defun reader-canonical-digits-p (chars)
  (and (consp chars)
       (reader-all-digits-p chars)
       (not (and (eql (car chars) #\0) (consp (cdr chars))))))

(defun reader-decimal (digits value)
  (if (endp digits)
      value
    (reader-decimal (cdr digits) (+ (* 10 value) (- (char-code (car digits)) 48)))))

(defun reader-decimal-value (digits)
  (let ((count (len digits)))
    (if (> count *reader-decimal-limit*)
        (quote (:failure "value" ""))
      (reader-decimal digits 0))))

(defun reader-gcd (n a b)
  (declare (xargs :measure (nfix n)))
  (cond ((zp n) '(:failure "fuel" "reader-gcd"))
        ((zp b) a)
        (t (reader-gcd (1- n) b (mod a b)))))

(defun reader-reduced-ratio (n magnitude denominator)
  (let ((d (reader-decimal-value denominator)))
    (if (failure-p d)
        d
      (let ((gcd (reader-gcd 1000000 magnitude d)))
        (cond ((failure-p gcd) gcd)
              ((or (< d 2) (/= gcd 1)) *reader-value-error*)
              (t (list "ratio" n d)))))))

(defun reader-rational-text (text)
  (let* ((parts (reader-partition-slash (coerce text 'list) nil))
         (num (car parts))
         (fractionp (consp (cdr parts)))
         (den (cddr parts))
         (negativep (eql (car num) #\-))
         (digits (if negativep (cdr num) num)))
    (cond
     ((not (reader-canonical-digits-p digits)) *reader-value-error*)
     ((and fractionp (not (reader-canonical-digits-p den))) *reader-value-error*)
     ((equal num '(#\- #\0)) *reader-value-error*)
     (t (let ((magnitude (reader-decimal-value digits)))
          (if (failure-p magnitude)
              magnitude
            (let ((n (if negativep (- magnitude) magnitude)))
              (if fractionp (reader-reduced-ratio n magnitude den) n))))))))

(defun reader-complex-imaginary (re cursor)
  (let* ((field (reader-cursor-plain cursor))
         (im (reader-rational-text (car field))))
    (if (failure-p im)
        im
      (let ((closed (reader-cursor-take (cdr field) ")")))
        (cond ((failure-p closed) closed)
              ((equal im 0) *reader-value-error*)
              (t (cons (list "complex" re im) closed)))))))

(defun reader-cursor-complex (cursor)
  (let ((opened (reader-cursor-take cursor "#C(")))
    (if (failure-p opened)
        opened
      (let* ((field (reader-cursor-plain opened))
             (re (reader-rational-text (car field))))
        (if (failure-p re)
            re
          (let ((space (reader-cursor-take (cdr field) " ")))
            (if (failure-p space) space (reader-complex-imaginary re space))))))))

; A character is #\ followed by the character itself, of any code from 0 to
; 255, and then by a space, a line feed, a semicolon or a closing
; parenthesis, which ends the atom.
(defun reader-cursor-sharp (cursor)
  (if (reader-prefix-p '(#\# #\\) (cdr cursor))
      (let ((rest (cdddr cursor)))
        (if (and (consp rest)
                 (consp (cdr rest))
                 (member (char-code (cadr rest)) '(32 10 59 41)))
            (cons (list "char" (char-code (car rest))) (reader-cursor-advance cursor 3))
          *reader-value-error*))
    (reader-cursor-complex cursor)))

(defun reader-cursor-string (cursor)
  (let ((result (reader-cursor-escaped (reader-cursor-advance cursor 1) 34)))
    (if (failure-p result)
        result
      (cons (list "str" (car result)) (cdr result)))))

(defun reader-cursor-symbol-or-rational (cursor byte)
  (let ((first (reader-cursor-part cursor)))
    (if (failure-p first)
        first
      (let ((next (cdr first)))
        (cond
         ((reader-prefix-p '(#\: #\:) (cdr next))
          (let ((second (reader-cursor-part (reader-cursor-advance next 2))))
            (if (failure-p second)
                second
              (cons (list "sym" (car first) (car second)) (cdr second)))))
         ((or (= byte 124) (= (car cursor) (car next))) *reader-value-error*)
         (t (let ((rational (reader-rational-text (car first))))
              (if (failure-p rational) rational (cons rational next)))))))))

(defun reader-datum-list-p (x)
  (and (consp x) (not (stringp (car x)))))

(defun reader-close-list (cursor reversed)
  (let ((closed (reader-cursor-take cursor ")")))
    (if (failure-p closed) closed (cons (reverse reversed) closed))))

(mutual-recursion
 (defun reader-cursor-datum (n cursor)
   (declare (xargs :measure (nfix n)))
   (if (zp n)
       '(:failure "fuel" "reader-reader-datum")
     (let ((byte (reader-cursor-peek cursor)))
       (cond
        ((= byte 40)
         (let ((first (reader-cursor-datum (1- n) (reader-cursor-advance cursor 1))))
           (if (failure-p first)
               first
             (reader-cursor-list-items (1- n) (cdr first) (list (car first))))))
        ((= byte 34) (reader-cursor-string cursor))
        ((= byte 35) (reader-cursor-sharp cursor))
        (t (reader-cursor-symbol-or-rational cursor byte))))))
 (defun reader-cursor-list-items (n cursor reversed)
   (declare (xargs :measure (nfix n)))
   (cond
    ((zp n) '(:failure "fuel" "reader-cursor-list-items"))
    ((/= (reader-cursor-peek cursor) 32) (reader-close-list cursor reversed))
    (t (let ((next (reader-cursor-advance cursor 1)))
         (if (reader-prefix-p '(#\. #\Space) (cdr next))
             (let ((tail (reader-cursor-datum (1- n) (reader-cursor-advance next 2))))
               (cond ((failure-p tail) tail)
                     ((or (reader-datum-list-p (car tail))
                          (equal (car tail) '("sym" "COMMON-LISP" "NIL")))
                      *reader-value-error*)
                     (t (reader-close-list (cdr tail) (cons (list "dot" (car tail)) reversed)))))
           (let ((item (reader-cursor-datum (1- n) next)))
             (if (failure-p item)
                 item
               (reader-cursor-list-items (1- n) (cdr item) (cons (car item) reversed))))))))))

(defun reader-reader-datum (r)
  (reader-at-result r (reader-cursor-datum 1000000 (reader-cursor r))))

(defun reader-cursor-form-args (n cursor word reversed size)
  (declare (xargs :measure (nfix n)))
  (cond
   ((zp n) '(:failure "fuel" "reader-cursor-form-args"))
   ((= (reader-cursor-peek cursor) 32)
    (let ((arg (reader-cursor-datum 1000000 (reader-cursor-advance cursor 1))))
      (if (failure-p arg)
          arg
        (reader-cursor-form-args (1- n) (cdr arg) word (cons (car arg) reversed) size))))
   (t (let ((end (reader-cursor-take cursor ")")))
        (cond ((failure-p end) end)
              ((/= (car end) size) *reader-value-error*)
              (t (cons (list word (reverse reversed)) end)))))))

(defconst *reader-nil* '("sym" "COMMON-LISP" "NIL"))
(defconst *reader-true* '("sym" "COMMON-LISP" "T"))

; The Common Lisp specials of spec/ground.txt with a decimal suffix.
(defconst *reader-choice-cl-specials*
  '("BOOLE-1" "BOOLE-2" "BOOLE-ANDC1" "BOOLE-ANDC2" "BOOLE-C1" "BOOLE-C2"
    "BOOLE-ORC1" "BOOLE-ORC2" "PRIN1"))

(defun reader-unquote (value)
  (and (equal (len value) 2)
       (equal (car value) '("sym" "COMMON-LISP" "QUOTE"))
       (cadr value)))

(defun reader-synp-argument (term)
  (if (and (equal (len term) 2)
           (equal (car term) '(("sym" "COMMON-LISP" "LAMBDA")
                               (("sym" "ACL2" "BOYMOO-SYNP-DATA"))
                               ("sym" "ACL2" "BOYMOO-SYNP-DATA")))
           (reader-unquote (cadr term)))
      (cadr term)
    term))

(defconst *reader-lambda* '("sym" "COMMON-LISP" "LAMBDA"))
(defconst *reader-state* '("sym" "ACL2" "STATE"))
(defconst *reader-mv* '("sym" "ACL2" "MV"))

(mutual-recursion
 (defun reader-logical-variables (term seen)
   (declare (xargs :measure (acl2-count term)))
   (cond ((and (equal (car term) "sym")
               (not (equal term *reader-nil*)) (not (equal term *reader-true*)))
          (if (member-equal term seen) seen (cons term seen)))
         ((and (reader-datum-list-p term) (not (reader-unquote term)))
          (reader-logical-variables-list (cdr term) seen))
         (t seen)))
 (defun reader-logical-variables-list (terms seen)
   (declare (xargs :measure (acl2-count terms)))
   (if (consp terms)
       (reader-logical-variables-list (cdr terms) (reader-logical-variables (car terms) seen))
     seen)))

(defun reader-mv-variable (n remaining avoid)
  (declare (xargs :measure (nfix remaining)))
  (if (zp remaining)
      *reader-mv*
    (let ((name (list "sym" "ACL2" (concatenate 'string "MV" (decimal-text n)))))
      (if (member-equal name avoid)
          (reader-mv-variable (1+ n) (1- remaining) avoid)
        name))))

(defun reader-mv-projections (bound n variable ignored)
  (if (endp bound)
      nil
    (let ((projection (list '("sym" "ACL2" "MV-NTH") (list '("sym" "COMMON-LISP" "QUOTE") n) variable)))
      (cons (if (member-equal (car bound) ignored) (list '("sym" "ACL2" "HIDE") projection) projection)
            (reader-mv-projections (cdr bound) (1+ n) variable ignored)))))

(defun reader-native-binding (bound value body multi ignored)
  (let ((free (set-difference-equal (reader-logical-variables body nil) bound)))
    (if multi
        (let* ((avoid (reader-logical-variables value free))
               (variable (if (member-equal *reader-mv* avoid)
                             (reader-mv-variable 0 (1+ (len avoid)) avoid)
                           *reader-mv*))
               (inner (cons (list *reader-lambda* (append bound free) body)
                            (append (reader-mv-projections bound 0 variable ignored) free))))
          (cons (list *reader-lambda* (cons variable free) inner) (cons value free)))
      (cons (list *reader-lambda* (append bound free) body) (cons value free)))))

(defun reader-mv-ignored (clauses bound)
  (cond ((endp clauses) (list t))
        ((and (reader-datum-list-p (car clauses))
              (member-equal (caar clauses) '(("sym" "COMMON-LISP" "IGNORE")
                                             ("sym" "COMMON-LISP" "IGNORABLE")))
              (subsetp-equal (cdar clauses) bound))
         (let ((rest (reader-mv-ignored (cdr clauses) bound)))
           (if (and rest (equal (caar clauses) '("sym" "COMMON-LISP" "IGNORE")))
               (cons t (append (cdar clauses) (cdr rest)))
             rest)))
        (t nil)))

(mutual-recursion
 (defun reader-logical-term (term)
   (declare (xargs :measure (acl2-count term)))
   (if (and (reader-datum-list-p term) (not (reader-unquote term)))
       (let ((head (car term)) (args (cdr term)))
         (cond ((and (equal head *reader-mv*) (consp (cdr args)))
                (reader-logical-terms args t))
               ((and (equal head '("sym" "ACL2" "SYNP")) (equal (len args) 3))
                (list head (reader-logical-term (car args)) (reader-logical-term (cadr args))
                      (reader-synp-argument (reader-logical-term (caddr args)))))
               ((and (equal head '("sym" "COMMON-LISP" "LET")) (equal (len args) 2)
                     (reader-datum-list-p (car args)) (equal (len (car args)) 1)
                     (equal (len (caar args)) 2) (equal (caaar args) *reader-state*))
                (reader-native-binding (list *reader-state*) (reader-logical-term (cadaar args))
                                       (reader-logical-term (cadr args)) nil nil))
               ((and (equal head '("sym" "ACL2" "MV-LET"))
                     (reader-datum-list-p (car args)) (consp (cdar args)))
                (cond ((equal (len args) 3)
                       (reader-native-binding (car args) (reader-logical-term (cadr args))
                                              (reader-logical-term (caddr args)) t nil))
                      ((and (equal (len args) 4)
                            (equal (car (caddr args)) '("sym" "COMMON-LISP" "DECLARE")))
                       (let ((ignored (reader-mv-ignored (cdr (caddr args)) (car args))))
                         (if ignored
                             (reader-native-binding (car args) (reader-logical-term (cadr args))
                                                    (reader-logical-term (cadddr args)) t (cdr ignored))
                           term)))
                      (t term)))
               ((and (equal head '(("sym" "COMMON-LISP" "LAMBDA")
                                   (("sym" "ACL2" "BOYMOO-MV-LIST-DATA"))
                                   ("sym" "ACL2" "BOYMOO-MV-LIST-DATA")))
                     (consp args) (not (cdr args)) (true-listp (car args))
                     (equal (len (car args)) 3)
                     (equal (caar args) '("sym" "ACL2" "MV-LIST"))
                     (true-listp (cadar args))
                     (let ((count (reader-unquote (cadar args))))
                       (and (integerp count) (<= 2 count))))
                (reader-logical-term (caddar args)))
               ((and (reader-datum-list-p head) (equal (len head) 3)
                     (equal (car head) *reader-lambda*))
                (cons (list (car head) (cadr head) (reader-logical-term (caddr head)))
                      (reader-logical-terms args nil)))
               (t (cons head (reader-logical-terms args nil)))))
     term))
 (defun reader-logical-terms (terms mv)
   (declare (xargs :measure (acl2-count terms)))
   (if (consp terms)
       (let ((term (reader-logical-term (car terms)))
             (rest (reader-logical-terms (cdr terms) mv)))
         (if mv (list '("sym" "COMMON-LISP" "CONS") term rest) (cons term rest)))
     (if mv (list '("sym" "COMMON-LISP" "QUOTE") *reader-nil*) terms))))

(defun reader-ruler-argument (args rulers)
  (cond ((endp args) rulers)
        ((endp (cdr args)) *reader-value-error*)
        ((equal (car args) '("sym" "KEYWORD" "RULER-EXTENDERS"))
         (reader-ruler-argument (cddr args) (cadr args)))
        (t (reader-ruler-argument (cddr args) rulers))))

(defun reader-declaration-rulers (specs rulers)
  (cond ((endp specs) rulers)
        ((and (consp (car specs)) (equal (caar specs) '("sym" "ACL2" "XARGS")))
         (let ((value (reader-ruler-argument (cdar specs) rulers)))
           (if (failure-p value) value (reader-declaration-rulers (cdr specs) value))))
        (t (reader-declaration-rulers (cdr specs) rulers))))

(defun reader-definition-tail (body rulers)
  (cond ((endp body) *reader-value-error*)
        ((endp (cdr body)) (list rulers (car body)))
        ((and (consp (car body)) (equal (caar body) '("sym" "COMMON-LISP" "DECLARE")))
         (let ((value (reader-declaration-rulers (cdar body) rulers)))
           (if (failure-p value) value (reader-definition-tail (cdr body) value))))
        (t *reader-value-error*)))

(defun reader-event-definition (data)
  (let ((tail (reader-definition-tail (cddr data) *reader-nil*)))
    (if (failure-p tail)
        tail
      (list (car tail) (list (car data) (cadr data) (reader-logical-term (cadr tail)))))))

(defun reader-event-clique (events rulers definitions)
  (cond ((endp events)
         (if definitions (cons rulers (reverse definitions)) *reader-value-error*))
        ((and (consp (car events)) (equal (caar events) '("sym" "COMMON-LISP" "DEFUN")))
         (let ((member (reader-event-definition (cdar events))))
           (if (or (failure-p member) (and definitions (not (equal rulers (car member)))))
               *reader-value-error*
             (reader-event-clique (cdr events) (car member) (cons (cadr member) definitions)))))
        (t *reader-value-error*)))

(defun reader-event-formula (data allow-well-founded-relation)
  (if (and (equal (len data) 4)
           (equal (caddr data) '("sym" "KEYWORD" "RULE-CLASSES"))
           (or (equal (cadddr data) *reader-nil*)
               (and allow-well-founded-relation
                    (equal (cadddr data) '("sym" "KEYWORD" "WELL-FOUNDED-RELATION")))))
      (list (car data) (reader-logical-term (cadr data)))
    *reader-value-error*))

(defun reader-signature-markers-p (arguments)
  (cond ((endp arguments) t)
        (t (and (member-equal (car arguments) '(("sym" "COMMON-LISP" "*") ("sym" "ACL2" "STATE")))
                (reader-signature-markers-p (cdr arguments))))))

(defun reader-signature-result-p (result)
  (or (member-equal result '(("sym" "COMMON-LISP" "*") ("sym" "ACL2" "STATE")))
      (and (reader-datum-list-p result) (equal (car result) *reader-mv*)
           (consp (cddr result)) (reader-signature-markers-p (cdr result)))))

(defun reader-signature-options-p (options)
  (and (true-listp options)
       (let ((keys '(("sym" "KEYWORD" "FORMALS") ("sym" "KEYWORD" "GUARD"))))
         (case (len options)
           (0 t)
           (2 (member-equal (car options) keys))
           (4 (and (member-equal (car options) keys) (member-equal (caddr options) keys)
                   (not (equal (car options) (caddr options)))))
           (otherwise nil)))))

(defun reader-event-signatures (rows)
  (if (endp rows)
      nil
    (let ((row (car rows)))
      (if (and (reader-datum-list-p row) (reader-datum-list-p (car row))
               (equal (cadr row) '("sym" "ACL2" "=>"))
               (reader-signature-result-p (caddr row))
               (reader-signature-options-p (cdddr row))
               (reader-signature-markers-p (cdar row)))
          (let ((rest (reader-event-signatures (cdr rows))))
            (if (failure-p rest) rest (cons (list (caar row) (len (cdar row))) rest)))
        *reader-value-error*))))

(defun reader-event-formulas (events)
  (if (endp events)
      nil
    (let ((event (car events)))
      (cond ((not (reader-datum-list-p event)) *reader-value-error*)
            ((equal (car event) '("sym" "ACL2" "LOCAL")) (reader-event-formulas (cdr events)))
            ((equal (car event) '("sym" "ACL2" "DEFTHM"))
             (let ((formula (reader-event-formula (cdr event) nil))
                   (rest (reader-event-formulas (cdr events))))
               (if (or (failure-p formula) (failure-p rest))
                   *reader-value-error*
                 (cons formula rest))))
            (t *reader-value-error*)))))

(defun reader-import-named (name imports)
  (cond ((atom imports) nil)
        ((and (consp (car imports)) (equal (caddr (car imports)) name)) (car imports))
        (t (reader-import-named name (cdr imports)))))

(defun reader-name-in-package (name package packages)
  (or (reader-import-named name (cddr (assoc-equal package packages)))
      (list "sym"
            (if (and (equal package "ACL2") (not (assoc-equal package packages)))
                (symbol-package-name (intern-in-package-of-symbol name 'acl2::len))
              package)
            name)))

(defun reader-choice-name-root (reversed digits)
  (if (and (consp reversed) (reader-digit-p (car reversed)))
      (reader-choice-name-root (cdr reversed) (cons (car reversed) digits))
    (cons (reverse reversed) (reader-decimal digits 0))))

(defun reader-choice-fresh (fuel package root number avoid packages)
  (declare (xargs :measure (nfix fuel)))
  (if (zp fuel)
      *reader-value-error*
    (let* ((name (concatenate 'string root (decimal-text number)))
           (symbol (reader-name-in-package name package packages)))
      (if (or (member-equal symbol avoid)
              (equal (cadr symbol) "KEYWORD")
              (and (equal (cadr symbol) "COMMON-LISP")
                   (or (member-equal name *reader-choice-cl-specials*)
                       (not (equal (cadr (reader-name-in-package name "ACL2" packages)) "COMMON-LISP")))))
          (reader-choice-fresh (1- fuel) package root (1+ number) avoid packages)
        symbol))))

(defun reader-choice-generated (free avoid packages)
  (if (endp free)
      nil
    (let ((formal (car free)))
      (if (and (equal (car formal) "sym") (stringp (caddr formal)))
          (let* ((package (if (member-equal (cadr formal) '("COMMON-LISP" "KEYWORD"))
                              "ACL2" (cadr formal)))
                 (parts (reader-choice-name-root (reverse (coerce (caddr formal) 'list)) nil))
                 (root (car parts))
                 (root (if (or (not root) (member-equal (car root) '(#\* #\&)))
                           (cons #\V root) root))
                 (imports (if (and (equal package "ACL2") (not (assoc-equal package packages)))
                              (pkg-imports "ACL2") (cddr (assoc-equal package packages))))
                 (fuel (+ 1 (len avoid) (len imports)))
                 (value (reader-choice-fresh fuel package (coerce root 'string) (1+ (cdr parts))
                                             avoid packages)))
            (if (failure-p value)
                value
              (let ((rest (reader-choice-generated (cdr free) (cons value avoid) packages)))
                (if (failure-p rest) rest (cons value rest)))))
        *reader-value-error*))))

(defun reader-event-fields (word data packages)
  (cond
   ((equal word "defun") (list "define" (reader-event-definition data)))
   ((equal word "mutual-recursion") (list "define" (reader-event-clique data nil nil)))
   ((member-equal word '("defthm" "defaxiom"))
    (let ((theorem (equal word "defthm")))
      (list (if theorem "theorem" "axiom") (reader-event-formula data theorem))))
   ((equal word "defmacro")
    (if (and (equal (len data) 3) (equal (cdr data) (list *reader-nil* *reader-nil*)))
        (list "reserve" (list (car data)))
      *reader-value-error*))
   ((equal word "defpkg")
    (let ((imports (reader-unquote (cadr data))))
      (cond ((not imports) *reader-value-error*)
            ((equal (len data) 2) (list "package" (list (car data) imports)))
            ((equal (cddr data) (list *reader-nil* *reader-nil* *reader-true*))
             (list "hidden-package" (list (car data) imports)))
            (t *reader-value-error*))))
   ((equal word "encapsulate")
    (let ((fns (reader-event-signatures (car data)))
          (formulas (reader-event-formulas (cdr data))))
      (if (or (not fns) (failure-p fns) (failure-p formulas))
          *reader-value-error*
        (list "constrain" (list fns (or formulas *reader-nil*))))))
   ((equal word "defchoose")
    (cond ((equal (len data) 4)
           (list "choose" (append (take 3 data) (list (reader-logical-term (cadddr data)) *reader-nil*))))
          ((equal (cddddr data) (list '("sym" "KEYWORD" "STRENGTHEN") *reader-true*))
           (let* ((bound (cadr data)) (free (caddr data))
                  (free2 (if (equal free *reader-nil*)
                             nil
                           (reader-choice-generated free (append bound free) packages))))
             (if (failure-p free2)
                 free2
               (list "choose" (append (take 3 data) (list (reader-logical-term (cadddr data)))
                                      (if free2 (list free2) (list *reader-nil* *reader-true*)))))))
          (t *reader-value-error*)))
   (t (list word data))))

(defun reader-reader-form-in-packages (r packages)
  (let* ((opened (reader-cursor-take (reader-cursor r) "("))
         (opened (if (and (not (failure-p opened))
                          (reader-prefix-p '(#\A #\C #\L #\2 #\: #\:) (cdr opened)))
                     (reader-cursor-advance opened 6) opened)))
    (if (failure-p opened)
        opened
      (let* ((field (reader-scan (cdr opened) (car opened) *reader-word-chars* nil))
             (word (car field)))
        (if (or (endp (cddr field)) (equal word ""))
            *reader-value-error*
          (let ((form (reader-cursor-form-args 1000000 (cdr field) word nil (length (reader-reader-s r)))))
            (if (failure-p form)
                form
              (let ((decoded (reader-event-fields word (cadar form) packages)))
                (cond ((failure-p decoded) decoded)
                      ((failure-p (cadr decoded)) (cadr decoded))
                      (t (reader-at-result r (cons decoded (cdr form)))))))))))))

(defun reader-reader-form (r)
  (reader-reader-form-in-packages r nil))

(defun reader-escape-chars (chars close)
  (if (endp chars)
      nil
    (let* ((byte (char-code (car chars)))
           (rest (reader-escape-chars (cdr chars) close)))
      (if (or (= byte close) (= byte 92))
          (list* #\\ (car chars) rest)
        (cons (car chars) rest)))))

(defun reader-escape (bytes close)
  (coerce (reader-escape-chars (coerce bytes 'list) close) 'string))

(defun reader-part (p)
  (if (and (not (equal p "")) (reader-all-plain-p (coerce p 'list)))
      p
    (text-join "" (list "|" (reader-escape p 124) "|"))))

(defun reader-rat (x)
  (cond ((integerp x) (decimal-text x))
        ((eq x t) "1")
        (t (text-join "/" (list (decimal-text (cadr x)) (decimal-text (caddr x)))))))

(defun reader-write-atom (x)
  (cond
   ((or (integerp x) (eq x t) (equal (car x) "ratio")) (reader-rat x))
   ((equal (car x) "str") (text-join "" (list "\"" (reader-escape (cadr x) 34) "\"")))
   ((equal (car x) "char") (coerce (list #\# #\\ (code-char (cadr x))) 'string))
   ((equal (car x) "complex")
    (text-join "" (list "#C(" (reader-rat (cadr x)) " " (reader-rat (caddr x)) ")")))
   (t (text-join "::" (list (reader-part (cadr x)) (reader-part (caddr x)))))))

(mutual-recursion
 (defun reader-write-into (x reversed)
   (declare (xargs :measure (1+ (* 2 (acl2-count x)))))
   (cond ((null x) '(:failure "index" ""))
         ((reader-datum-list-p x) (reader-write-list-into x t (cons #\( reversed)))
         (t (revappend (coerce (reader-write-atom x) 'list) reversed))))
 (defun reader-write-list-into (xs firstp reversed)
   (declare (xargs :measure (* 2 (acl2-count xs))))
   (cond
    ((endp xs) (cons #\) reversed))
    ((and (endp (cdr xs)) (consp (car xs)) (equal (caar xs) "dot"))
     (let ((written (reader-write-into (cadar xs)
                                      (list* #\Space #\. #\Space reversed))))
       (if (failure-p written) written (cons #\) written))))
    (t (let ((written (reader-write-into (car xs)
                                        (if firstp reversed (cons #\Space reversed)))))
         (if (failure-p written) written (reader-write-list-into (cdr xs) nil written)))))))

(defun reader-write (x)
  (let ((written (reader-write-into x nil)))
    (if (failure-p written) written (coerce (reverse written) 'string))))
