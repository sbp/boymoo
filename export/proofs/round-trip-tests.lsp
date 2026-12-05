; Checks of both printer spellings against the checker reader.

(in-package "ACL2")

(f-put-global 'rt-startup-packages (global-val 'known-package-alist (w state)) state)
(include-book "arithmetic/rationals" :dir :system :uncertified-okp nil)
(include-book "std/osets/top" :dir :system :uncertified-okp nil)
(include-book "std/strings/pretty" :dir :system :uncertified-okp nil)
(f-put-global 'rt-book-packages (global-val 'known-package-alist (w state)) state)

(ld "checker-package.lsp" :ld-error-action :error)
(include-book "round-trip-bare-text"
              :uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)
(include-book "round-trip-lexical"
              :uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)
(include-book "core" :uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)

(program)
(set-guard-checking :none)

(defun rt-test-certificate (name entries)
  (cond ((endp entries) nil)
        ((equal name (caddr (car entries))) (cadddr (car entries)))
        (t (rt-test-certificate name (cdr entries)))))

(defun rt-test-certificates-p (names entries)
  (or (endp names)
      (and (equal (rt-test-certificate (car names) entries)
                  '((:skipped-proofsp) (:axiomsp) (:ttags)))
           (rt-test-certificates-p (cdr names) entries))))

(assert-event
 (rt-test-certificates-p
  '("canon" "core" "checker-text" "checker-reader" "round-trip-text" "round-trip-numbers"
    "round-trip-symbols" "round-trip-bare-lexical" "round-trip-atoms" "round-trip"
    "round-trip-bare-form" "round-trip-native" "round-trip-bare-text" "round-trip-converse"
    "round-trip-lexical")
  (global-val 'include-book-alist (w state))))
(value-triple (cw "~%ROUND-TRIP-OK certificates~%"))

(defun rt-test-guards-p (names world)
  (or (endp names)
      (and (eq (getpropc (car names) 'symbol-class nil world) :common-lisp-compliant)
           (rt-test-guards-p (cdr names) world))))

(assert-event
 (rt-test-guards-p
  '(bm-plain-charp bm-all-plain bm-escaped bm-part bm-nat bm-int
    bm-rat bm-obj bm-tail bm-args bm-form bm-digit-charp bm-has-digit-p
    bm-only-dots-p bm-bare-name-p bm-bare-symbol-p bm-atom-in bm-obj-in
    bm-tail-in bm-args-in bm-form-in)
  (w state)))
(value-triple (cw "~%ROUND-TRIP-OK printer-guards~%"))

(defun rt-test-packages (entries world)
  (if (endp entries)
      (boymoo-checker::world-packages world)
    (let* ((entry (car entries))
           (name (package-entry-name entry)))
      (rt-test-packages
       (cdr entries)
       (boymoo-checker::install-startup-package
        name (rt-datum-form (package-entry-imports entry))
        (package-entry-hidden-p entry)
        (boymoo-checker::native-input-package-anchor name) world)))))

(defun rt-test-field (text)
  (cons text (cons 0 (length text))))

(defun rt-test-form (pkg word args packages)
  (let* ((canonical (bm-form word args))
         (bare (bm-form-in pkg word args))
         (current (boymoo-checker::visible-current-package pkg packages))
         (form (cons (car (boymoo-checker::event-word word)) (rt-datum-form args))))
    (and current
         (rt-datum-readable-p nil args packages nil)
         (rt-datum-readable-p pkg args packages current)
         (equal (boymoo-checker::read-raw-form
                 (rt-test-field canonical) 0 nil packages :event)
                (cons form (length canonical)))
         (equal (boymoo-checker::read-raw-form
                 (rt-test-field bare) 0 current packages :event)
                (cons form (length bare))))))

(assert-event
 (let* ((packages (rt-test-packages (@ rt-startup-packages) nil))
        (args (list nil t 'len 'car :len (cons 'car 'len) (list nil t)
                    0 -19 3/7 #C(-1/2 3/7) (code-char 255)
                    (coerce (list #\" #\\ #\Newline (code-char 128)) 'string)
                    (intern-in-package-of-symbol
                     (coerce (list #\; #\( #\Newline #\| #\\ (code-char 0)) 'string)
                     'len))))
   (and (rt-test-form "ACL2" "defthm" (list nil) packages)
        (rt-test-form "ACL2" "defthm" args packages)
        (equal (bm-form-in "ACL2" "defthm" (take 7 args))
               "(defthm NIL T LEN CAR KEYWORD::LEN (CAR . LEN) (NIL T))"))))
(value-triple (cw "~%ROUND-TRIP-OK startup-world~%"))

(defun rt-test-atom-spans (atoms packages)
  (if (endp atoms)
      t
    (let* ((atom (car atoms))
           (spelling (reverse (bm-obj atom nil)))
           (text (concatenate 'string "  " (coerce spelling 'string) " ; suffix"))
           (parsed (boymoo-checker::read-input-atom text 2 (length text) packages nil)))
      (and (equal parsed (cons (rt-datum-form atom) (+ 2 (len spelling))))
           (equal (rt-reader-atom-text (car parsed)) spelling)
           (equal (rt-text-span text 2 (cdr parsed)) spelling)
           (rt-test-atom-spans (cdr atoms) packages)))))

(assert-event
 (let ((packages (rt-test-packages (@ rt-book-packages) nil)))
   (and (rt-reader-package-witnesses-p packages)
        (rt-test-atom-spans
         (list nil 'len 'str::print-atom (intern-in-package-of-symbol "a|b\\c" 'str::print-atom)
               -8 2/7 #C(-1/2 5/3) #\) (coerce (list #\" #\\ #\Newline (code-char 255)) 'string))
         packages))))
(value-triple (cw "~%ROUND-TRIP-OK canonical-atom-span~%"))

(defun rt-test-name-cases (cases packages)
  (if (endp cases)
      t
    (let* ((case (car cases))
           (symbol (intern-in-package-of-symbol (car case) (pkg-witness "ACL2"))))
      (and (equal (bm-form-in "ACL2" "defthm" (list symbol))
                  (concatenate 'string "(defthm " (cadr case) ")"))
           (rt-test-form "ACL2" "defthm" (list symbol) packages)
           (rt-test-name-cases (cdr cases) packages)))))

(assert-event
 (rt-test-name-cases
  '(("" "||") ("abc" "|abc|") ("a|b\\c" "|a\\|b\\\\c|")
    ("1 A" "|1 A|") ("X1" "X1") ("A.B" "A.B") ("+" "+") ("-" "-") (".X" ".X")
    ("0" "ACL2::0") ("2/3" "ACL2::2/3") ("1+" "COMMON-LISP::1+") ("+5" "ACL2::+5")
    ("-FOO1" "ACL2::-FOO1") (".1" "ACL2::.1") ("^1" "ACL2::^1") ("_1" "ACL2::_1")
    ("." "ACL2::.") ("..." "ACL2::..."))
  (rt-test-packages (@ rt-startup-packages) nil)))
(value-triple (cw "~%ROUND-TRIP-OK symbol-cases~%"))

(assert-event
 (let* ((packages (rt-test-packages (@ rt-startup-packages) nil))
        (text "; lead
(ACL2::defthm ACL2::LEN ; name
 (COMMON-LISP::CAR . COMMON-LISP::CDR) \"a;b\")")
        (args (list 'len (cons 'car 'cdr) "a;b"))
        (canonical (bm-form "defthm" args))
        (parsed (boymoo-checker::read-raw-form (rt-test-field text) 0 nil packages :event)))
   (and (rt-compatible-packages-p packages)
        (rt-reader-atom-p nil packages)
        (equal (rt-accepted-form-word (rt-test-field text) 0 :event) "defthm")
        (equal parsed (cons (cons :defthm (rt-datum-form args)) (length text)))
        (equal (rt-native-datum (cdar parsed)) args)
        (equal (car parsed)
               (car (boymoo-checker::read-raw-form
                     (rt-test-field canonical) 0 nil packages :event))))))
(value-triple (cw "~%ROUND-TRIP-OK accepted-layout~%"))

(assert-event
 (let* ((packages (rt-test-packages (@ rt-startup-packages) nil))
        (extended (acons "OTHER-PACKAGE" (list nil nil 'car nil) packages))
        (input "(defthm ACL2::LEN ; comment
 COMMON-LISP::NIL)")
        (parsed (boymoo-checker::read-raw-form (rt-test-field input) 0 nil extended :event))
        (text (bm-form "defthm" (rt-native-datum (cdar parsed)))))
   (and (consp parsed)
        (not (rt-compatible-packages-p extended))
        (rt-native-names-available-p (cdar parsed) extended)
        (equal (boymoo-checker::read-raw-form (rt-test-field text) 0 nil extended :event)
               (cons (car parsed) (length text))))))
(value-triple (cw "~%ROUND-TRIP-OK available-native-names~%"))

(defun rt-test-refused-texts-p (texts packages)
  (or (endp texts)
      (and (not (boymoo-checker::read-raw-form
                 (rt-test-field (car texts)) 0 nil packages :event))
           (rt-test-refused-texts-p (cdr texts) packages))))

(assert-event
 (rt-test-refused-texts-p
  '("(defthm 01)" "(defthm -0)" "(defthm 2/4)" "(defthm #C(1 0))"
    "(defthm #C(1  2))" "(defthm \"\\q\")" "(defthm #\\41)"
    "(defthm ACL2::|LEN|)" "(defthm ())" "(defthm (1 . COMMON-LISP::NIL))"
    "(defthm (1 . (2)))" "( defthm)" "(defthm 1 )" "(defthm LEN)" "(defthm .)")
  (rt-test-packages (@ rt-startup-packages) nil)))
(value-triple (cw "~%ROUND-TRIP-OK refused-texts~%"))

(assert-event
 (let* ((packages (rt-test-packages (@ rt-startup-packages) nil))
        (args (list (cons 'car (intern-in-package-of-symbol
                               (coerce (list #\) #\; #\Newline) 'string) 'len))))
        (input (list (list "set-ignore-ok" '(t))
                     (list "defthm" args)
                     (list "set-irrelevant-formals-ok" '(:warn))
                     (list "defmacro" (list 'len nil nil))))
        (text (rt-printed-acl2-text input))
        (field (rt-test-field text))
        (current (boymoo-checker::visible-current-package "ACL2" packages))
        (first (boymoo-checker::read-next-form field 0 nil packages :event))
        (next (boymoo-checker::read-next-form field (cadr first) (cddr first)
                                               packages :event)))
   (and (rt-acl2-form-inputs-p input packages current)
        (equal (rt-read-acl2-forms field 0 packages nil (+ 1 (len input)))
               (rt-acl2-form-results input current))
        (equal (car first) (cons :defthm (rt-datum-form args)))
        (equal (car next) (cons :defmacro (rt-datum-form (list 'len nil nil))))
        (equal (boymoo-checker::read-next-form field (cadr next) (cddr next)
                                                packages :event) t)
        (equal (boymoo-checker::read-next-form
                (rt-test-field (rt-printed-acl2-text nil)) 0 nil packages :event)
               t))))
(value-triple (cw "~%ROUND-TRIP-OK whole-text~%"))

(assert-event
 (let* ((packages (rt-test-packages (@ rt-startup-packages) nil))
        (hidden (acons "HIDDEN" (list t nil nil nil) packages))
        (wrong-home (rt-test-field "(defthm ACL2::CAR)"))
        (invisible (rt-test-field "(defthm HIDDEN::X)")))
   (and (not (boymoo-checker::visible-current-package "HIDDEN" hidden))
        (not (boymoo-checker::read-raw-form wrong-home 0 nil packages :event))
        (not (boymoo-checker::read-raw-form invisible 0 nil hidden :event)))))
(value-triple (cw "~%ROUND-TRIP-OK package-visibility~%"))

(assert-event
 (let* ((packages (rt-test-packages (@ rt-book-packages) nil))
        (args (list 'set::in (cons 'str::print-atom 'car)
                    (list (intern-in-package-of-symbol "A::B" 'str::print-atom)
                          #C(5/3 -4) #\Space))))
   (and (rt-test-form "ACL2" "defthm" args packages)
        (equal (rt-native-datum (rt-datum-form args)) args))))
(value-triple (cw "~%ROUND-TRIP-OK world-with-books~%"))
