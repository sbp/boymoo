; Refuse a text that breaks a rule of Core where that could change what the
; program means, and compile any other. The rules are in spec/formats.md,
; spec/language.md and spec/logic.md. vm/COMPILER.md says which of them this
; book checks and which it leaves to ACL2. KC-MAIN assumes what this book
; checks: a module that KC-COMPILE returns is the one that KC-MAIN returns.
;
; A fault is a message, a string, and NIL means that there is none. A call of
; a function without a definition is not a fault, since the program refuses
; when it reaches it.
(in-package "ACL2")
(program)

(defun kc-say (xs)
  (if (endp xs) "" (string-append (car xs) (kc-say (cdr xs)))))

; Quote the text from position I, at most sixty characters of it.
(defun kc-at (message s i)
  (let ((n (length s)))
    (kc-say (list message ": " (subseq s i (if (< (+ i 60) n) (+ i 60) n))))))

; The text of an atom.

; The characters of a part of a symbol that is not between bars are
; ! $ % & * + - . / 0-9 < = > ? @ A-Z ^ _ and ~.
(defun kc-plain-end (s i)
  (let* ((c (char s i)) (n (char-code c)))
    (if (and c (or (and (<= 45 n) (<= n 57)) (and (<= 60 n) (<= n 90))
                   (member n '(33 36 37 38 42 43 94 95 126))))
        (kc-plain-end s (1+ i))
      i)))

; The end of the part of a symbol at I, or NIL if there is none. A part
; stands between bars only if it must.
(defun kc-part-end (s i)
  (if (equal (char s i) #\|)
      (let* ((j (kc-through s (1+ i) #\|)) (x (subseq s i j)))
        (and (<= j (length s)) (equal x (kc-spell (kc-decode x))) j))
    (let ((j (kc-plain-end s i)))
      (and (< i j) j))))

(defun kc-digit (c)
  (member c '(#\0 #\1 #\2 #\3 #\4 #\5 #\6 #\7 #\8 #\9)))

(defun kc-digits-end (s i)
  (if (kc-digit (char s i)) (kc-digits-end s (1+ i)) i))

(defun kc-value (s i j n)
  (if (>= i j) n
    (kc-value s (1+ i) j (+ (* 10 n) (- (char-code (char s i)) 48)))))

; The end of the integer or fraction at I in lowest terms, without a
; needless zero or sign, or NIL.
(defun kc-number-end (s i)
  (let* ((k (if (equal (char s i) #\-) (1+ i) i)) (j (kc-digits-end s k))
         (zero (equal (char s k) #\0)) (e (kc-digits-end s (1+ j))))
    (cond ((or (equal j k) (and zero (or (< i k) (< (1+ k) j)))) nil)
          ((not (equal (char s j) #\/)) j)
          ((or zero (equal e (1+ j)) (equal (char s (1+ j)) #\0)) nil)
          (t (let ((d (kc-value s (1+ j) e 0)))
               (and (< 1 d)
                    (equal (denominator (* (kc-value s k j 0) (unary-/ d))) d)
                    e))))))

; #C(X Y), where Y is not zero.
(defun kc-complex-end (s i)
  (let ((j (and (equal (subseq s i (+ i 3)) "#C(") (kc-number-end s (+ i 3)))))
    (and j (equal (char s j) #\Space) (not (equal (char s (1+ j)) #\0))
         (let ((k (kc-number-end s (1+ j))))
           (and k (equal (char s k) #\)) (1+ k))))))

(defun kc-dots-end (s i)
  (if (equal (char s i) #\.) (kc-dots-end s (1+ i)) i))

(defun kc-has-digit (s i j)
  (and (< i j) (or (kc-digit (char s i)) (kc-has-digit s (1+ i) j))))

; A run without a package can be a number, or look too much like one to be
; a symbol. A single dot stands in a dotted list.
(defun kc-run-end (s i j)
  (cond ((equal (kc-number-end s i) j) j)
        ((equal (kc-dots-end s i) j) (and (equal j (1+ i)) j))
        ((and (or (kc-digit (char s i)) (member (char s i) '(#\+ #\- #\. #\^ #\_)))
              (kc-has-digit s i j))
         nil)
        (t j)))

; Whether each backslash among the characters CS stands before a quotation
; mark or a backslash, where a string needs it. So a string has one text.
(defun kc-escapes (cs)
  (cond ((endp cs) t)
        ((equal (car cs) #\\)
         (and (member (cadr cs) '(#\" #\\)) (kc-escapes (cddr cs))))
        (t (kc-escapes (cdr cs)))))

(defun kc-atom-end (s i)
  (let ((c (char s i)) (n (length s)))
    (cond ((equal c #\")
           (let ((j (kc-through s (1+ i) c)))
             (and (<= j n) (kc-escapes (coerce (subseq s i j) 'list)) j)))
          ((and (equal c #\#) (equal (char s (1+ i)) #\\))
           (and (<= (+ i 3) n) (+ i 3)))
          ((equal c #\#) (and (<= (+ i 3) n) (kc-complex-end s i)))
          (t (let ((j (kc-part-end s i)))
               (cond ((not j) nil)
                     ((equal (char s j) #\:)
                      (and (equal (char s (1+ j)) #\:) (kc-part-end s (+ j 2))))
                     ((equal c #\|) j)
                     (t (kc-run-end s i j))))))))

; The end of the word that begins an event, with or without a package.
(defun kc-word-end (s i)
  (let ((j (kc-part s i)))
    (if (equal (char s j) #\:) (kc-part s (+ j 2)) j)))

; The fault of the text from I on, inside DEPTH lists of the event that
; begins at START. The word that begins an event is checked later.
(defun kc-text-fault (s i depth start)
  (let ((c (char s i)))
    (cond ((not c)
           (if (zp depth) nil (kc-at "an event is not finished" s start)))
          ((or (equal c #\Space) (equal c #\Newline))
           (kc-text-fault s (1+ i) depth start))
          ((equal c #\;) (kc-text-fault s (kc-through s i #\Newline) depth start))
          ((equal c #\()
           (if (zp depth) (kc-text-fault s (kc-word-end s (1+ i)) 1 i)
             (kc-text-fault s (1+ i) (1+ depth) start)))
          ((zp depth) (kc-at "not an event" s i))
          ((equal c #\)) (kc-text-fault s (1+ i) (1- depth) start))
          (t (let ((j (kc-atom-end s i)))
               (if (and j (member (char s j) '(nil #\Space #\Newline #\) #\;)))
                   (kc-text-fault s j depth start)
                 (kc-at "not the text of a datum" s i)))))))

; Symbols. KC-LIST gives each its package, if there is a current one. The
; packages COMMON-LISP and KEYWORD import nothing. Declarations of packages
; can use their symbols before their own, and any other event stands after
; both (KC-EVENT-FAULT), since a module lists the packages of its symbols.

(defun kc-home (x)
  (subseq x 0 (kc-part x 0)))

(defun kc-symbol (x)
  (and (stringp x) (not (member (char x 0) '(#\" #\#)))
       (< (kc-part x 0) (length x))))

; Whether X is a symbol that can name a variable.
(defun kc-variable (x)
  (and (kc-symbol x)
       (not (member-equal x '("COMMON-LISP::NIL" "COMMON-LISP::T")))
       (not (equal (kc-home x) "KEYWORD"))
       (let* ((name (kc-decode (kc-name x))) (n (length name)))
         (or (equal n 0)
             (not (or (equal (char name 0) #\&)
                      (and (equal (char name 0) #\*)
                           (equal (char name (1- n)) #\*))))))))

(defun kc-find-package (prefix ps)
  (cond ((endp ps) nil)
        ((equal (cadar ps) prefix) (car ps))
        (t (kc-find-package prefix (cdr ps)))))

(defun kc-atom-fault (x ps)
  (cond ((kc-symbol x)
         (let* ((k (+ 2 (kc-part x 0))) (p (kc-find-package (subseq x 0 k) ps)))
           (cond ((not p)
                  (if (member-equal (subseq x 0 k) '("COMMON-LISP::" "KEYWORD::")) nil
                    (kc-say (list "no package is declared for " x))))
                 ((equal (third p) 1) (kc-say (list "the package is hidden of " x)))
                 ((kc-get (subseq x k nil) (fifth p))
                  (kc-say (list x " is not a symbol, since its package imports one of that name")))
                 (t nil))))
        ((or (member (char x 0) '(#\" #\#))
             (kc-digit (char x (if (equal (char x 0) #\-) 1 0))))
         nil)
        (t (kc-say (list "no package is current for " x)))))

; A dot stands before the last element of a list, which is not a list.
(mutual-recursion
 (defun kc-datum-fault (x ps)
   (cond ((consp x) (kc-data-fault x t ps))
         ((not x) nil)
         (t (kc-atom-fault x ps))))

 (defun kc-data-fault (xs first ps)
   (cond ((endp xs) nil)
         ((equal (car xs) ".")
          (if (or first (atom (cdr xs)) (cddr xs) (not (stringp (cadr xs)))
                  (member-equal (cadr xs) '("." "COMMON-LISP::NIL")))
              "a dot is out of place"
            (kc-atom-fault (cadr xs) ps)))
         (t (let ((fault (kc-datum-fault (car xs) ps)))
              (if fault fault (kc-data-fault (cdr xs) nil ps)))))))

; Terms.

; ACL2's primitive functions, which have no definition, and their
; numbers of arguments.
(defconst *kc-primitives*
  '(("ACL2::ACL2-NUMBERP" . 1) ("ACL2::BAD-ATOM<=" . 2) ("ACL2::BINARY-*" . 2)
    ("ACL2::BINARY-+" . 2) ("ACL2::UNARY--" . 1) ("ACL2::UNARY-/" . 1)
    ("COMMON-LISP::<" . 2) ("COMMON-LISP::CAR" . 1) ("COMMON-LISP::CDR" . 1)
    ("COMMON-LISP::CHAR-CODE" . 1) ("COMMON-LISP::CHARACTERP" . 1)
    ("COMMON-LISP::CODE-CHAR" . 1) ("COMMON-LISP::COMPLEX" . 2)
    ("ACL2::COMPLEX-RATIONALP" . 1) ("COMMON-LISP::COERCE" . 2)
    ("COMMON-LISP::CONS" . 2) ("COMMON-LISP::CONSP" . 1)
    ("COMMON-LISP::DENOMINATOR" . 1) ("COMMON-LISP::EQUAL" . 2)
    ("COMMON-LISP::IF" . 3) ("COMMON-LISP::IMAGPART" . 1)
    ("COMMON-LISP::INTEGERP" . 1) ("ACL2::INTERN-IN-PACKAGE-OF-SYMBOL" . 2)
    ("COMMON-LISP::NUMERATOR" . 1) ("ACL2::PKG-IMPORTS" . 1)
    ("ACL2::PKG-WITNESS" . 1) ("COMMON-LISP::RATIONALP" . 1)
    ("COMMON-LISP::REALPART" . 1) ("COMMON-LISP::STRINGP" . 1)
    ("COMMON-LISP::SYMBOL-NAME" . 1) ("ACL2::SYMBOL-PACKAGE-NAME" . 1)
    ("COMMON-LISP::SYMBOLP" . 1)))

; The functions with a definition in ACL2's library that the compiler reads
; in a way of its own, each with its variables and its body. No text can
; define them otherwise, nor a function that these bodies call, unless it
; gives a constant of the library, *BOYMOO-INITIAL-NAMES*, itself. Of
; RETURN-LAST the compiler reads only the call that an MBE makes. Any other
; is a call of the function, at which a text without the library refuses.
(defconst *kc-instructions*
  '(("ACL2::BINARY-LOGXOR" ("ACL2::I" "ACL2::J") "COMMON-LISP::LOGNOT"
     ("ACL2::BINARY-LOGEQV" "ACL2::I" "ACL2::J"))
    ("ACL2::MV-NTH" ("ACL2::N" "ACL2::L") "COMMON-LISP::IF"
     ("COMMON-LISP::ATOM" "ACL2::L") ("COMMON-LISP::QUOTE"
     "COMMON-LISP::NIL") ("COMMON-LISP::IF" ("ACL2::ZP" "ACL2::N")
     ("COMMON-LISP::CAR" "ACL2::L") ("ACL2::MV-NTH" ("ACL2::BINARY-+"
     ("COMMON-LISP::QUOTE" "-1") "ACL2::N") ("COMMON-LISP::CDR"
     "ACL2::L"))))
    ("ACL2::RETURN-LAST" ("ACL2::FN" "ACL2::EAGER-ARG" "ACL2::LAST-ARG") .
     "ACL2::LAST-ARG")
    ("ACL2::STRING-APPEND" ("ACL2::STR1" "ACL2::STR2") "ACL2::RETURN-LAST"
     ("COMMON-LISP::QUOTE" "ACL2::MBE1-RAW") ("ACL2::STRING-APPEND"
     "ACL2::STR1" "ACL2::STR2") ("COMMON-LISP::COERCE" ("ACL2::BINARY-APPEND"
     ("COMMON-LISP::COERCE" "ACL2::STR1" ("COMMON-LISP::QUOTE"
     "COMMON-LISP::LIST")) ("COMMON-LISP::COERCE" "ACL2::STR2"
     ("COMMON-LISP::QUOTE" "COMMON-LISP::LIST"))) ("COMMON-LISP::QUOTE"
     "COMMON-LISP::STRING")))
    ("ACL2::STRING-APPEND-LST" ("ACL2::X") "COMMON-LISP::IF"
     ("COMMON-LISP::ENDP" "ACL2::X") ("COMMON-LISP::QUOTE" "\"\"")
     ("ACL2::STRING-APPEND" ("COMMON-LISP::CAR" "ACL2::X")
     ("ACL2::STRING-APPEND-LST" ("COMMON-LISP::CDR" "ACL2::X"))))
    ("ACL2::ZP" ("ACL2::X") "COMMON-LISP::IF" ("COMMON-LISP::INTEGERP"
     "ACL2::X") ("COMMON-LISP::NOT" ("COMMON-LISP::<" ("COMMON-LISP::QUOTE"
     "0") "ACL2::X")) ("COMMON-LISP::QUOTE" "COMMON-LISP::T"))
    ("COMMON-LISP::=" ("ACL2::X" "ACL2::Y") "COMMON-LISP::EQUAL" "ACL2::X"
     "ACL2::Y")
    ("COMMON-LISP::ASH" ("ACL2::I" "ACL2::C") "COMMON-LISP::FLOOR"
     ("ACL2::BINARY-*" ("ACL2::IFIX" "ACL2::I") ("COMMON-LISP::EXPT"
     ("COMMON-LISP::QUOTE" "2") "ACL2::C")) ("COMMON-LISP::QUOTE" "1"))
    ("COMMON-LISP::ATOM" ("ACL2::X") "COMMON-LISP::NOT"
     ("COMMON-LISP::CONSP" "ACL2::X"))
    ("COMMON-LISP::CHAR" ("ACL2::S" "ACL2::N") "COMMON-LISP::NTH" "ACL2::N"
     ("COMMON-LISP::COERCE" "ACL2::S" ("COMMON-LISP::QUOTE"
     "COMMON-LISP::LIST")))
    ("COMMON-LISP::ENDP" ("ACL2::X") "COMMON-LISP::ATOM" "ACL2::X")
    ("COMMON-LISP::EQ" ("ACL2::X" "ACL2::Y") "COMMON-LISP::EQUAL" "ACL2::X"
     "ACL2::Y")
    ("COMMON-LISP::EQL" ("ACL2::X" "ACL2::Y") "COMMON-LISP::EQUAL" "ACL2::X"
     "ACL2::Y")
    ("COMMON-LISP::LENGTH" ("ACL2::X") "COMMON-LISP::IF"
     ("COMMON-LISP::STRINGP" "ACL2::X") ("ACL2::LEN" ("COMMON-LISP::COERCE"
     "ACL2::X" ("COMMON-LISP::QUOTE" "COMMON-LISP::LIST"))) ("ACL2::LEN"
     "ACL2::X"))
    ("COMMON-LISP::NOT" ("ACL2::P") "COMMON-LISP::IF" "ACL2::P"
     ("COMMON-LISP::QUOTE" "COMMON-LISP::NIL") ("COMMON-LISP::QUOTE"
     "COMMON-LISP::T"))
    ("COMMON-LISP::NTH" ("ACL2::N" "ACL2::L") "COMMON-LISP::IF"
     ("COMMON-LISP::ENDP" "ACL2::L") ("COMMON-LISP::QUOTE"
     "COMMON-LISP::NIL") ("COMMON-LISP::IF" ("ACL2::ZP" "ACL2::N")
     ("COMMON-LISP::CAR" "ACL2::L") ("COMMON-LISP::NTH" ("ACL2::BINARY-+"
     ("COMMON-LISP::QUOTE" "-1") "ACL2::N") ("COMMON-LISP::CDR"
     "ACL2::L"))))
    ("COMMON-LISP::NULL" ("ACL2::X") "COMMON-LISP::EQ" "ACL2::X"
     ("COMMON-LISP::QUOTE" "COMMON-LISP::NIL"))
    ("COMMON-LISP::STRING<" ("ACL2::STR1" "ACL2::STR2") "ACL2::STRING<-L"
     ("COMMON-LISP::COERCE" "ACL2::STR1" ("COMMON-LISP::QUOTE"
     "COMMON-LISP::LIST")) ("COMMON-LISP::COERCE" "ACL2::STR2"
     ("COMMON-LISP::QUOTE" "COMMON-LISP::LIST")) ("COMMON-LISP::QUOTE" "0"))
    ("COMMON-LISP::SUBSEQ" ("ACL2::SEQ" "ACL2::START" "ACL2::END")
     "COMMON-LISP::IF" ("COMMON-LISP::STRINGP" "ACL2::SEQ")
     ("COMMON-LISP::COERCE" ("ACL2::SUBSEQ-LIST" ("COMMON-LISP::COERCE"
     "ACL2::SEQ" ("COMMON-LISP::QUOTE" "COMMON-LISP::LIST")) "ACL2::START"
     ("COMMON-LISP::IF" "ACL2::END" "ACL2::END" ("COMMON-LISP::LENGTH"
     "ACL2::SEQ"))) ("COMMON-LISP::QUOTE" "COMMON-LISP::STRING"))
     ("ACL2::SUBSEQ-LIST" "ACL2::SEQ" "ACL2::START" ("COMMON-LISP::IF"
     "ACL2::END" "ACL2::END" ("COMMON-LISP::LENGTH" "ACL2::SEQ"))))))

; What defines F, its variables and its body, or NIL.
(defun kc-known (f defs)
  (let ((p (assoc-equal f *kc-instructions*)))
    (if p (cdr p) (kc-get f defs))))

; The number of arguments of F, or NIL if nothing defines it.
(defun kc-arity (f defs)
  (let ((p (assoc-equal f *kc-primitives*)))
    (if p (cdr p)
      (let ((def (kc-known f defs)))
        (if def (len (car def)) nil)))))

; The names in XS must be distinct variables. SEEN are those before them.
(defun kc-names-fault (xs seen)
  (cond ((endp xs) nil)
        ((not (stringp (car xs))) "a variable is expected in place of a list")
        ((not (kc-variable (car xs))) (kc-say (list (car xs) " cannot be a variable")))
        ((member-equal (car xs) seen) (kc-say (list "the variable " (car xs) " is bound twice")))
        (t (kc-names-fault (cdr xs) (cons (car xs) seen)))))

(defun kc-formals-fault (x)
  (if (or (consp x) (equal x "COMMON-LISP::NIL")) (kc-names-fault (kc-elements x) nil)
    "a list of variables is expected"))

(defun kc-declaration (x)
  (and (consp x) (equal (car x) "COMMON-LISP::DECLARE")))

; W pairs the definitions with the attachments.
(mutual-recursion
 (defun kc-term-fault (x vars w)
   (let ((f (if (consp x) (car x) nil)) (n (len (cdr x))))
     (cond
      ((stringp x)
       (if (member-equal x vars) nil
         (kc-say (list x " is not a variable that is bound here"))))
      ((atom x) "an empty list is not a term")
      ((consp f)
       (cond ((or (not (equal (car f) "COMMON-LISP::LAMBDA")) (not (equal (len f) 3)))
              "a list calls neither a function nor a lambda")
             ((not (equal (len (kc-elements (second f))) n))
              "a lambda is called with a different number of arguments")
             (t (let ((fault (kc-formals-fault (second f))))
                  (if fault fault
                    (let ((fault (kc-term-fault (third f) (kc-elements (second f)) w)))
                      (if fault fault (kc-terms-fault (cdr x) vars w))))))))
      ((equal f "COMMON-LISP::QUOTE")
       (if (equal n 1) nil "QUOTE takes one datum"))
      ((equal f "ACL2::MV")
       (if (< n 2) "MV takes two results or more" (kc-terms-fault (cdr x) vars w)))
      ((equal f "ACL2::MV-LET")
       (if (or (< (len (kc-elements (second x))) 2)
               (not (or (equal n 3) (and (equal n 4) (kc-declaration (fourth x))))))
           "MV-LET takes two variables or more, a value, a declaration and a body"
         (kc-let-fault (second x) (third x) (car (last x)) vars w)))
      ((equal f "COMMON-LISP::LET")
       (let ((b (kc-elements (second x))))
         (if (and (equal n 2) (equal (len b) 1) (equal (len (car b)) 2))
             (kc-let-fault (list (caar b)) (cadar b) (third x) vars w)
           "LET binds one variable in Core")))
      ((not (kc-symbol f)) (kc-say (list f " is not a function")))
      (t (let ((k (kc-arity (kc-target f (cdr w)) (car w))))
           (if (and k (not (equal k n)))
               (kc-say (list f " is called with a different number of arguments"))
             (kc-terms-fault (cdr x) vars w)))))))

 (defun kc-let-fault (names value body vars w)
   (let ((fault (kc-names-fault names nil)))
     (if fault fault
       (let ((fault (kc-term-fault value vars w)))
         (if fault fault (kc-term-fault body (append names vars) w))))))

 (defun kc-terms-fault (xs vars w)
   (if (endp xs) nil
     (let ((fault (kc-term-fault (car xs) vars w)))
       (if fault fault (kc-terms-fault (cdr xs) vars w))))))

; Events.

; Words that begin a term and are not functions.
(defconst *kc-words*
  '("COMMON-LISP::QUOTE" "COMMON-LISP::LAMBDA" "COMMON-LISP::LET" "ACL2::MV-LET"
    "ACL2::MV"))

; What cannot have a definition: these words, the primitives, and the two
; functions that stop a program, which the library leaves undefined.
(defun kc-reserved (f)
  (or (assoc-equal f *kc-primitives*) (member-equal f *kc-words*)
      (member-equal f '("ACL2::HARD-ERROR" "ACL2::THROW-NONEXEC-ERROR"))))

; The functions that ACL2's library defines. No program can define another
; of the functions that ACL2 begins with.
(defconst *kc-library*
  '("ACL2::ACL2-COUNT" "ACL2::ADD-TO-SET-EQ-EXEC"
    "ACL2::ADD-TO-SET-EQ-EXEC$GUARD-CHECK" "ACL2::ADD-TO-SET-EQUAL"
    "ACL2::ALPHORDER" "ACL2::AND-MACRO" "ACL2::APPEND-LST"
    "ACL2::ASSOC-EQ-EXEC" "ACL2::ASSOC-EQ-EXEC$GUARD-CHECK"
    "ACL2::ASSOC-EQL-EXEC" "ACL2::ASSOC-EQL-EXEC$GUARD-CHECK"
    "ACL2::ASSOC-EQUAL" "ACL2::ASSOC-KEYWORD" "ACL2::BAD-ATOM"
    "ACL2::BINARY-APPEND" "ACL2::BINARY-LOGAND" "ACL2::BINARY-LOGEQV"
    "ACL2::BINARY-LOGIOR" "ACL2::BINARY-LOGXOR" "ACL2::BOOLEANP"
    "ACL2::CASE-LIST" "ACL2::CASE-LIST-CHECK" "ACL2::CASE-TEST"
    "ACL2::CHARACTER-LISTP" "ACL2::COLLECT-CADRS-WHEN-CAR-MEMBER-EQ"
    "ACL2::COLLECT-CDRS-WHEN-CAR-EQ" "ACL2::COND-MACRO"
    "ACL2::CONS-WITH-HINT" "ACL2::DEFUN-NX-DCLS" "ACL2::DEFUN-NX-FORM"
    "ACL2::EVENS" "ACL2::EVENT-KEYWORD-NAME" "ACL2::EVENT-KEYWORD-NAME-LST"
    "ACL2::FETCH-DCL-FIELD" "ACL2::FETCH-DCL-FIELDS"
    "ACL2::FETCH-DCL-FIELDS1" "ACL2::FETCH-DCL-FIELDS2" "ACL2::FIRST-N-AC"
    "ACL2::FIX" "ACL2::GC$-FN" "ACL2::GET-TYPE-DECLS" "ACL2::HIDE"
    "ACL2::IFF" "ACL2::IFIX" "ACL2::IMPLIES" "ACL2::INTEGER-ABS"
    "ACL2::INTEGER-LISTP" "ACL2::INTERSECTP-EQUAL"
    "ACL2::KEYWORD-VALUE-LISTP" "ACL2::KWOTE"
    "ACL2::LEGAL-VARIABLE-OR-CONSTANT-NAMEP" "ACL2::LEGAL-VARIABLEP"
    "ACL2::LEN" "ACL2::LET*-MACRO" "ACL2::LEXORDER" "ACL2::LIST*-MACRO"
    "ACL2::LIST-MACRO" "ACL2::MAKE-CHARACTER-LIST" "ACL2::MAKE-LIST-AC"
    "ACL2::MAKE-MV-NTHS" "ACL2::MEMBER-EQ-EXEC"
    "ACL2::MEMBER-EQ-EXEC$GUARD-CHECK" "ACL2::MEMBER-EQL-EXEC"
    "ACL2::MEMBER-EQL-EXEC$GUARD-CHECK" "ACL2::MEMBER-EQUAL"
    "ACL2::MEMBER-SYMBOL-NAME" "ACL2::MERGE-LEXORDER"
    "ACL2::MERGE-SORT-LEXORDER" "ACL2::MV-LIST" "ACL2::MV-NTH" "ACL2::NATP"
    "ACL2::NFIX" "ACL2::NO-DUPLICATESP-EQ-EXEC"
    "ACL2::NO-DUPLICATESP-EQ-EXEC$GUARD-CHECK" "ACL2::NO-DUPLICATESP-EQUAL"
    "ACL2::NONNEGATIVE-INTEGER-QUOTIENT" "ACL2::O-FINP"
    "ACL2::O-FIRST-COEFF" "ACL2::O-FIRST-EXPT" "ACL2::O-P" "ACL2::O-RST"
    "ACL2::O<" "ACL2::ODDS" "ACL2::OR-MACRO" "ACL2::PAIRLIS$"
    "ACL2::PAIRLIS$-TAILREC" "ACL2::PAIRLIS-X1" "ACL2::PLAUSIBLE-DCLSP"
    "ACL2::PLAUSIBLE-DCLSP1" "ACL2::POSITION-AC-EQL-EXEC"
    "ACL2::POSITION-AC-EQL-EXEC$GUARD-CHECK" "ACL2::POSITION-EQUAL"
    "ACL2::POSITION-EQUAL-AC" "ACL2::POSP" "ACL2::PROGRAM-DECLARED-P"
    "ACL2::PROGRAM-DECLARED-P1" "ACL2::PROGRAM-DECLARED-P2"
    "ACL2::REMOVE-ASSOC-EQUAL" "ACL2::REMOVE-EQ-EXEC"
    "ACL2::REMOVE-EQ-EXEC$GUARD-CHECK" "ACL2::REMOVE-EQL-EXEC"
    "ACL2::REMOVE-EQL-EXEC$GUARD-CHECK" "ACL2::REMOVE-EQUAL"
    "ACL2::REMOVE1-ASSOC-EQUAL" "ACL2::REMOVE1-EQUAL" "ACL2::RESTRICT-ALIST"
    "ACL2::RETURN-LAST" "ACL2::SET-DIFFERENCE-EQUAL"
    "ACL2::SOME-PROGRAM-DECLARED-P" "ACL2::STRING-APPEND"
    "ACL2::STRING-APPEND-LST" "ACL2::STRING-DOWNCASE1" "ACL2::STRING<-L"
    "ACL2::STRIP-CARS" "ACL2::STRIP-CDRS" "ACL2::STRIP-DCLS"
    "ACL2::STRIP-DCLS1" "ACL2::STRIP-KEYWORD-LIST" "ACL2::SUBSEQ-LIST"
    "ACL2::SUBSETP-EQ-EXEC" "ACL2::SUBSETP-EQ-EXEC$GUARD-CHECK"
    "ACL2::SUBSETP-EQUAL" "ACL2::SYMBOL-LISTP" "ACL2::SYMBOL<" "ACL2::TAKE"
    "ACL2::TRUE-LISTP" "ACL2::UNION-EQ-EXEC"
    "ACL2::UNION-EQ-EXEC$GUARD-CHECK" "ACL2::UNION-EQUAL"
    "ACL2::UPDATE-MUTUAL-RECURSION-FOR-DEFUN-NX"
    "ACL2::UPDATE-MUTUAL-RECURSION-FOR-DEFUN-NX-1" "ACL2::UPDATE-NTH"
    "ACL2::XXXJOIN" "ACL2::ZIP" "ACL2::ZP" "COMMON-LISP::/="
    "COMMON-LISP::=" "COMMON-LISP::ABS" "COMMON-LISP::ACONS"
    "COMMON-LISP::ASH" "COMMON-LISP::ATOM" "COMMON-LISP::BUTLAST"
    "COMMON-LISP::CEILING" "COMMON-LISP::CHAR" "COMMON-LISP::CHAR-DOWNCASE"
    "COMMON-LISP::CHAR<" "COMMON-LISP::ENDP" "COMMON-LISP::EQ"
    "COMMON-LISP::EQL" "COMMON-LISP::EVENP" "COMMON-LISP::EXPT"
    "COMMON-LISP::FLOOR" "COMMON-LISP::KEYWORDP" "COMMON-LISP::LAST"
    "COMMON-LISP::LENGTH" "COMMON-LISP::LOGNOT" "COMMON-LISP::LOGORC1"
    "COMMON-LISP::MAX" "COMMON-LISP::MIN" "COMMON-LISP::MINUSP"
    "COMMON-LISP::MOD" "COMMON-LISP::NOT" "COMMON-LISP::NTH"
    "COMMON-LISP::NTHCDR" "COMMON-LISP::NULL" "COMMON-LISP::REVAPPEND"
    "COMMON-LISP::REVERSE" "COMMON-LISP::STANDARD-CHAR-P"
    "COMMON-LISP::STRING" "COMMON-LISP::STRING-DOWNCASE"
    "COMMON-LISP::STRING<" "COMMON-LISP::STRING<=" "COMMON-LISP::SUBSEQ"
    "COMMON-LISP::ZEROP"))

; Whether X can name a function.
(defun kc-function (x)
  (and (kc-symbol x) (not (equal (kc-home x) "KEYWORD"))
       (not (member-equal x '("COMMON-LISP::NIL" "COMMON-LISP::T")))))

; NAME, which an event defines as DEF, must be free. Common Lisp's names
; are not, but for those that the library defines.
(defun kc-name-fault (name def defs)
  (let ((old (kc-known name defs)))
    (cond ((or (kc-reserved name)
               (and (equal (kc-home name) "COMMON-LISP")
                    (not (member-equal name *kc-library*))))
           (kc-say (list name " cannot be defined")))
          ((and old (not (equal old def))) (kc-say (list name " has another definition")))
          (t nil))))

(defun kc-declarations (xs)
  (or (endp xs) (and (kc-declaration (car xs)) (kc-declarations (cdr xs)))))

; Whether the option KEY among XS, or in the declarations XS, is there with
; VALUE, or with anything but NIL if VALUE is NIL.
(defun kc-option (key value xs)
  (and (consp xs)
       (or (and (equal (car xs) key)
                (if value (equal (cadr xs) value)
                  (not (equal (cadr xs) "COMMON-LISP::NIL"))))
           (kc-option key value (cddr xs)))))

(defun kc-declared (key value xs)
  (and (consp xs)
       (or (and (consp (car xs)) (equal (caar xs) "ACL2::XARGS")
                (kc-option key value (cdar xs)))
           (kc-declared key value (cdr xs)))))

(defun kc-any-declared (key value xs)
  (and (consp xs)
       (or (kc-declared key value (cdar xs)) (kc-any-declared key value (cdr xs)))))

; The body that ACL2 stores for a function that is not executable begins
; with a call that stops it, and shows the name and the variables.
(defun kc-listed (xs)
  (if (endp xs) '("COMMON-LISP::QUOTE" "COMMON-LISP::NIL")
    (list "COMMON-LISP::CONS" (car xs) (kc-listed (cdr xs)))))

(defun kc-stops (name formals body)
  (and (consp body)
       (equal (butlast body 1)
              (list "ACL2::RETURN-LAST" '("COMMON-LISP::QUOTE" "COMMON-LISP::PROGN")
                    (list "ACL2::THROW-NONEXEC-ERROR" (list "COMMON-LISP::QUOTE" name)
                          (kc-listed formals))))))

; X is (DEFUN NAME FORMALS DECLARATION... BODY), and DEFS holds the
; definitions before it. The same definition can stand twice.
(defun kc-definition-fault (x defs)
  (let* ((name (second x)) (rest (cdddr x)) (body (car (last x)))
         (formals (kc-elements (third x)))
         (fault (if (kc-function name) (kc-name-fault name (cons formals body) defs)
                  "a definition names no function")))
    (cond ((or (not (member-equal (kc-keyword x)
                                  '("defun" "defund" "COMMON-LISP::DEFUN" "DEFUND")))
               (< (len x) 4))
           "a definition is expected")
          (fault fault)
          ((not (kc-declarations (butlast rest 1)))
           "only declarations stand between the variables and the body")
          (t (kc-formals-fault (third x))))))

(defun kc-definitions-fault (xs defs)
  (if (endp xs) nil
    (let ((fault (if (and (consp (car xs)) (stringp (caar xs)))
                     (kc-definition-fault (car xs) defs)
                   "a definition is expected")))
      (if fault fault
        (kc-definitions-fault (cdr xs) (kc-defs (list (car xs)) defs))))))

; Whether an MBE stands in the term X, whose form is checked later.
(mutual-recursion
 (defun kc-mbe (x)
   (let ((f (if (consp x) (car x) nil)))
     (cond ((or (not f) (equal f "COMMON-LISP::QUOTE")) nil)
           ((consp f) (if (kc-mbe (third f)) t (kc-any-mbe (cdr x))))
           ((equal f "COMMON-LISP::LET")
            (if (kc-mbe (cadr (car (kc-elements (second x))))) t (kc-mbe (third x))))
           ((equal f "ACL2::MV-LET")
            (if (kc-mbe (third x)) t (kc-mbe (car (last x)))))
           ((and (equal f "ACL2::RETURN-LAST")
                 (equal (second x) '("COMMON-LISP::QUOTE" "ACL2::MBE1-RAW")))
            t)
           (t (kc-any-mbe (cdr x))))))

 (defun kc-any-mbe (xs)
   (cond ((atom xs) nil) ((kc-mbe (car xs)) t) (t (kc-any-mbe (cdr xs))))))

; What one of the definitions of an event declares holds in ACL2 for all.
(defun kc-group-declares (key value xs)
  (cond ((endp xs) nil)
        ((kc-any-declared key value (butlast (cdddr (car xs)) 1)) t)
        (t (kc-group-declares key value (cdr xs)))))

; XS are definitions of one event. If they are not executable, ACL2 stores
; each body with a call that stops it. In program mode ACL2 runs the
; executable half of an MBE, and the text of such a function has that half
; alone (spec/language.md, section 7).
(defun kc-group-fault (xs stopped program)
  (if (endp xs) nil
    (let* ((x (car xs)) (name (second x)) (body (car (last x))))
      (cond ((and stopped (not (kc-stops name (kc-elements (third x)) body)))
             (kc-say (list name " is not executable, and its body does not stop")))
            ((and program (kc-mbe body))
             (kc-say (list name " is in program mode, and its body has an MBE")))
            (t (kc-group-fault (cdr xs) stopped program))))))

(defun kc-modes-fault (xs)
  (kc-group-fault xs (kc-group-declares "KEYWORD::NON-EXECUTABLE" nil xs)
                  (kc-group-declares "KEYWORD::MODE" "KEYWORD::PROGRAM" xs)))

(defun kc-imports-fault (xs seen)
  (cond ((endp xs) nil)
        ((not (kc-symbol (car xs))) "a package imports only symbols")
        ((equal (kc-name (car xs)) "ACL2-PKG-WITNESS")
         "a package does not import the symbol that stands for it")
        ((kc-get (kc-name (car xs)) seen)
         (kc-say (list "a package imports two symbols with the name of " (car xs))))
        (t (kc-imports-fault (cdr xs) (kc-put (kc-name (car xs)) (car xs) seen)))))

; Whether the names of the symbols XS ascend. PKG-IMPORTS gives them in
; the order of the text, and in ACL2 they are sorted.
(defun kc-ascending (xs)
  (or (endp xs) (endp (cdr xs))
      (and (string< (kc-decode (kc-name (car xs))) (kc-decode (kc-name (cadr xs))))
           (kc-ascending (cdr xs)))))

; A package is hidden by three further arguments. One that is declared
; again must have the same imports. The initial world gives those of ACL2's
; own package in an order of its own.
(defun kc-package-fault (x ps)
  (let* ((name (second x)) (imports (third x)) (old (assoc-equal name ps))
         (xs (if (consp imports) (kc-elements (second imports)) nil)))
    (cond ((or (not (stringp name)) (not (equal (char name 0) #\")) (equal (length name) 2)
               (not (or (equal imports "COMMON-LISP::NIL")
                        (and (equal (len imports) 2)
                             (equal (car imports) "COMMON-LISP::QUOTE")
                             (or xs (equal (second imports) "COMMON-LISP::NIL"))))))
           "a package has a name and a quoted list of symbols")
          ((not (or (not (cdddr x))
                    (equal (cdddr x) '("COMMON-LISP::NIL" "COMMON-LISP::NIL" "COMMON-LISP::T"))))
           "a package has no other argument in Core")
          ((and xs (member-equal name '("\"COMMON-LISP\"" "\"KEYWORD\"")))
           (kc-say (list "the package " name " imports nothing")))
          ((and old (not (equal (fourth old) xs)))
           (kc-say (list "the package " name " is declared twice")))
          (t (let ((fault (kc-imports-fault xs nil)))
               (cond (fault fault)
                     ((or (equal name "\"ACL2\"") (kc-ascending xs)) nil)
                     (t (kc-say (list "the imports of the package " name
                                      " are not in the order of their names")))))))))

(defun kc-attachment-fault (x)
  (let ((pair (if (consp (second x)) (second x) (cdr x))))
    (if (and (equal (len pair) 2) (kc-function (first pair)) (kc-function (second pair))
             (not (kc-reserved (first pair)))
             (not (member-equal (second pair) (cons "COMMON-LISP::IF" *kc-words*)))
             (or (atom (second x))
                 (equal (cddr x) '("KEYWORD::SYSTEM-OK" "COMMON-LISP::T"))))
        nil
      "an attachment names two functions")))

; MADE holds the two functions that a single-threaded object defines. ACL2
; makes their names in the package of the object, where such a name can
; belong to another package.
(defun kc-made-fault (name made ps defs)
  (let ((fault (kc-atom-fault name ps)))
    (if fault fault (kc-name-fault name (kc-get name made) defs))))

(defun kc-stobj-fault (x ps defs)
  (if (and (kc-variable (second x)) (not (cddr x)))
      (let* ((s (second x)) (prefix (string-append (kc-home s) "::"))
             (name (kc-decode (kc-name s))) (made (kc-stobj s nil))
             (fault (kc-made-fault (string-append prefix (kc-spell (string-append name "P")))
                                   made ps defs)))
        (if fault fault
          (kc-made-fault (string-append prefix (kc-spell (string-append "CREATE-" name)))
                         made ps defs)))
    "a single-threaded object has no fields in Core"))

; The older form of a signature, (F (X) T), is not one of Core.
(defun kc-signatures-fault (xs)
  (cond ((endp xs) nil)
        ((and (consp (car xs)) (consp (caar xs)) (stringp (car (caar xs))))
         (kc-signatures-fault (cdr xs)))
        (t "a signature begins with a function and its arguments in one list")))

; What ENCAPSULATE holds besides signatures is local or a theorem. Any
; other event in it would count in ACL2.
(defun kc-encapsulate-fault (xs)
  (cond ((endp xs) nil)
        ((and (consp (car xs)) (member-equal (caar xs) '("ACL2::LOCAL" "ACL2::DEFTHM")))
         (kc-encapsulate-fault (cdr xs)))
        (t "it holds an event that is neither local nor a theorem")))

; A local event counts in ACL2 when it loads the text itself. A theorem or a
; theory gives the program no other meaning. A book could attach a function
; that already has one of the attachments LINKS.
(defun kc-local-fault (x links)
  (let ((head (if (and (equal (len x) 2) (consp (second x))) (car (second x)) nil)))
    (cond ((member-equal head '("ACL2::DEFTHM" "ACL2::DEFTHMD" "ACL2::IN-THEORY")) nil)
          ((not (equal head "ACL2::INCLUDE-BOOK"))
           "a local event is a theorem, a theory or a book")
          (links "a local book stands after an attachment")
          (t nil))))

; A setting of the program is a keyword and one value. The entry is a
; quoted name, and not a form that ACL2 would have to expand. ACL2's own
; defaults could put definitions in program mode.
(defun kc-setting-fault (x)
  (let ((key (third x)) (value (fourth x)))
    (cond ((equal (second x) "ACL2::ACL2-DEFAULTS-TABLE")
           "a definition in Core states its own mode")
          ((not (equal (second x) "ACL2::BOYMOO-PROGRAM")) nil)
          ((not (and (equal (len x) 4) (kc-symbol key)
                     (equal (kc-home key) "KEYWORD")))
           "a setting of the program is a keyword and a value")
          ((and (equal key "KEYWORD::ENTRY")
                (not (and (equal (len value) 2) (equal (car value) "COMMON-LISP::QUOTE")
                          (kc-symbol (second value)))))
           "an entry is a quoted name")
          (t nil))))

; Theorems, theories, macros and settings give no code. Any other event
; could mean something that would be lost.
; LINKS are the attachments before the event. ACL2's axioms stand before the
; functions of bootstrap/startup-library.lisp, and /= is one of these. A
; program with an axiom of its own could have ACL2 believe that the halves of
; an MBE agree.
(defun kc-event-fault (op x ps defs links)
  (let ((fault (kc-datum-fault (cdr x) ps)))
    (cond
     (fault fault)
     ((and (not (equal op "defpkg"))
           (not (and (assoc-equal "\"COMMON-LISP\"" ps) (assoc-equal "\"KEYWORD\"" ps))))
      "the packages COMMON-LISP and KEYWORD are not declared")
     ((member-equal op '("defun" "defund"))
      (or (kc-definition-fault x defs) (kc-modes-fault (list x))))
     ((equal op "mutual-recursion")
      (or (kc-definitions-fault (cdr x) defs) (kc-modes-fault (cdr x))))
     ((equal op "defpkg") (kc-package-fault x ps))
     ((equal op "in-package")
      (let ((p (assoc-equal (second x) ps)))
        (if (and p (equal (third p) 0) (not (cddr x))) nil
          "no such package is open")))
     ((equal op "defattach") (kc-attachment-fault x))
     ((equal op "defstobj") (kc-stobj-fault x ps defs))
     ((equal op "table") (kc-setting-fault x))
     ((equal op "encapsulate")
      (or (kc-signatures-fault (kc-elements (second x))) (kc-encapsulate-fault (cddr x))))
     ((equal op "local") (kc-local-fault x links))
     ((equal op "defaxiom")
      (if (kc-get "COMMON-LISP::/=" defs) "a program has no axiom of its own" nil))
     ((member-equal op '("defthm" "defmacro" "defconst" "in-theory"
                         "defchoose" "verify-termination" "set-ignore-ok"
                         "set-irrelevant-formals-ok" "set-bogus-mutual-recursion-ok"))
      nil)
     (t (kc-say (list "Core has no event " op))))))

(defun kc-in (fault op x)
  (kc-say (list fault ", in (" op
                (if (stringp (second x)) (kc-say (list " " (second x))) "") " ...)")))

; Attachments lead in a circle if N steps, the number of attachments, do not
; reach a function without one.
(defun kc-circle (f links n)
  (let ((next (assoc-equal f links)))
    (cond ((not next) nil) ((zp n) t) (t (kc-circle (cdr next) links (1- n))))))

(defun kc-links-fault (xs links)
  (cond ((endp xs) nil)
        ((kc-circle (caar xs) links (len links))
         (kc-say (list "the attachment of " (caar xs) " leads into a circle")))
        (t (kc-links-fault (cdr xs) links))))

; NAMES are those that ACL2 begins with, of functions and of all else, which
; the library gives in a constant. A program that defines one is not ACL2's.
(defun kc-names (op x names)
  (if (and (not names) (equal op "defconst")
           (equal (second x) "ACL2::*BOYMOO-INITIAL-NAMES*"))
      (second (third x))
    names))

; None of NAMES has a definition but those that the LIBRARY defines.
(defun kc-occupied-fault (names library defs)
  (cond ((atom names) nil)
        ((and (kc-get (car names) defs) (not (member-equal (car names) library)))
         (kc-say (list (car names) " is a name of ACL2 and cannot be defined")))
        (t (kc-occupied-fault (cdr names) library defs))))

; Only a constrained function takes an attachment, not one with a
; definition, before the attachment or after it, nor one of Common Lisp.
; None that ACL2 begins with takes one here, though ACL2 allows it for some.
(defun kc-attached-fault (links defs names)
  (cond ((endp links) nil)
        ((or (kc-known (caar links) defs) (equal (kc-home (caar links)) "COMMON-LISP")
             (member-equal (caar links) names))
         (kc-say (list "nothing can be attached to " (caar links))))
        (t (kc-attached-fault (cdr links) defs names))))

; FORMS are the definitions, each (NAME FORMALS . BODY). A body can call
; functions that stand after it.
(defun kc-bodies-fault (forms w)
  (if (endp forms) nil
    (let ((fault (kc-term-fault (cddar forms) (cadar forms) w)))
      (if fault (kc-say (list fault ", in the definition of " (caar forms)))
        (kc-bodies-fault (cdr forms) w)))))

; The numbers of arguments that the signatures XS of an ENCAPSULATE give.
(defun kc-signatures (xs sigs)
  (if (endp xs) sigs
    (kc-signatures (cdr xs) (acons (car (caar xs)) (len (cdr (caar xs))) sigs))))

; SIGS with the functions that an event introduces without a definition. A
; choice function takes as many arguments as its formula has free variables.
(defun kc-introduced (op x sigs)
  (cond ((equal op "encapsulate") (kc-signatures (kc-elements (second x)) sigs))
        ((equal op "defchoose") (acons (second x) (len (kc-elements (fourth x))) sigs))
        (t sigs)))

; Attachments lead each function of XS, a part of SIGS, to one that has as
; many arguments, by its definition or by SIGS.
(defun kc-signature-fault (xs sigs w)
  (if (endp xs) nil
    (let* ((f (kc-target (caar xs) (cdr w))) (n (kc-arity f (car w)))
           (n (if n n (cdr (assoc-equal f sigs)))))
      (if (and n (not (equal n (cdar xs))))
          (kc-say (list (caar xs) " is declared with another number of arguments"))
        (kc-signature-fault (cdr xs) sigs w)))))

; SIGS are the functions declared without a definition, each with its number
; of arguments. If the text has not given the NAMES that ACL2 begins with, it
; is without the library, and defines none of its functions.
(defun kc-program-fault (w entry forms names sigs)
  (let ((fault (kc-links-fault (cdr w) (cdr w))))
    (if fault fault
      (let ((fault (kc-attached-fault (cdr w) (car w) (if names names *kc-library*)))
            (occupied (if names (kc-occupied-fault names *kc-library* (car w))
                        (kc-occupied-fault *kc-library* nil (car w))))
            (signature (kc-signature-fault sigs sigs w))
            (n (kc-arity (kc-target entry (cdr w)) (car w))))
        (cond (fault fault)
              (occupied occupied)
              (signature signature)
              ((member-equal entry *kc-words*)
               (kc-say (list "the entry " entry " is not a function")))
              ((and n (not (equal n 1)))
               (kc-say (list "the entry " entry " does not take one argument")))
              (t (kc-bodies-fault forms w)))))))

(defun kc-forms (xs forms)
  (if (endp xs) forms
    (kc-forms (cdr xs)
              (cons (list* (second (car xs)) (kc-elements (third (car xs)))
                           (car (last (car xs))))
                    forms))))

; The words that begin events, and the symbols that ACL2 reads them as.
(defconst *kc-events*
  '(("defun" . "COMMON-LISP::DEFUN") ("defmacro" . "COMMON-LISP::DEFMACRO")
    ("in-package" . "COMMON-LISP::IN-PACKAGE") ("defund" . "ACL2::DEFUND")
    ("mutual-recursion" . "ACL2::MUTUAL-RECURSION") ("defpkg" . "ACL2::DEFPKG")
    ("defattach" . "ACL2::DEFATTACH") ("defstobj" . "ACL2::DEFSTOBJ")
    ("table" . "ACL2::TABLE") ("defthm" . "ACL2::DEFTHM") ("defaxiom" . "ACL2::DEFAXIOM")
    ("defconst" . "ACL2::DEFCONST") ("local" . "ACL2::LOCAL")
    ("in-theory" . "ACL2::IN-THEORY") ("encapsulate" . "ACL2::ENCAPSULATE")
    ("defchoose" . "ACL2::DEFCHOOSE") ("verify-termination" . "ACL2::VERIFY-TERMINATION")
    ("set-ignore-ok" . "ACL2::SET-IGNORE-OK")
    ("set-irrelevant-formals-ok" . "ACL2::SET-IRRELEVANT-FORMALS-OK")
    ("set-bogus-mutual-recursion-ok" . "ACL2::SET-BOGUS-MUTUAL-RECURSION-OK")))

; Whether RAW, the word that begins an event, means ACL2's event in the
; package PKG. Without a package of its own it is a symbol like others: the
; package must import the event's symbol, or no other of that name and be the
; event's own.
(defun kc-own (raw pkg)
  (let* ((event (cdr (assoc-equal raw *kc-events*)))
         (import (if event (kc-get (kc-name event) (fifth pkg)) nil)))
    (cond ((or (not event) (not pkg)) t)
          (import (equal import event))
          (t (equal (second pkg) (string-append (kc-home event) "::"))))))

; Take the events in order as KC-SCAN does.
(defun kc-events-fault (s pos pkg ps defs links entry forms names sigs)
  (let ((i (kc-skip s pos)))
    (if (>= i (length s))
        (kc-program-fault (cons defs links) entry (reverse forms) names sigs)
      (mv-let (x j) (kc-list s (1+ i) pkg t nil)
        (let* ((op (if (and (consp x) (stringp (car x))) (kc-keyword x) "without a name"))
               (fault (if (and (consp x) (stringp (car x)) (not (kc-own (car x) pkg)))
                          "the current package has another symbol of this name"
                        (kc-event-fault op x ps defs links))))
          (if fault (kc-in fault op x)
            (kc-events-fault
             s j
             (if (equal op "in-package") (assoc-equal (second x) ps) pkg)
             (if (equal op "defpkg") (kc-package x ps) ps)
             (kc-bodies op x defs)
             (kc-aliases op x links)
             (kc-entry op x entry)
             (cond ((member-equal op '("defun" "defund")) (kc-forms (list x) forms))
                   ((equal op "mutual-recursion") (kc-forms (cdr x) forms))
                   (t forms))
             (kc-names op x names)
             (kc-introduced op x sigs))))))))

(defun kc-fault (s)
  (let ((fault (kc-text-fault s 0 0 0)))
    (if fault fault
      (kc-events-fault s 0 nil nil nil nil "ACL2::MAIN" nil nil nil))))

; The entry of the compiler. A module begins with its version, so the mark
; before a message tells the two apart.
(defun kc-compile (s)
  (let ((fault (kc-fault s)))
    (if fault (kc-say (list "!" fault (coerce (list #\Newline) 'string)))
      (kc-main s))))
