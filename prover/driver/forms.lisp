(in-package "BOYMOO-PROVER")
(set-verify-guards-eagerness 0)

; The texts that the driver reads: the library, the statements and the aids,
; each in the format of spec/formats.md. A text is a run of forms, with
; whitespace between them: spaces, line feeds and comments, a comment running
; from a semicolon that stands outside a string, a part between bars and a
; character to the end of its line. A form begins at the first byte after
; whitespace and ends where its outermost parenthesis closes. A string, a part
; between bars and a character may hold any byte; every other byte of a text
; is a line feed or from 32 to 126.
;
; FORMS-TEXT-READ gives the data of the events in the order of the text. The
; driver passes them to every set as one form per logical statement, with
; every symbol qualified and with a line feed after each form. This makes the
; set independent of the text's layout.
;
; A bare symbol is read in the current package, which the form
; (in-package "NAME") sets for the forms after it in the same text. Each text
; begins with no current package. An in-package form is not one of the forms
; given: like whitespace, it belongs to the form after it.
;
; The pass here checks the bytes, the comments, where whitespace may stand,
; the end of each form and the kind of each atom, and it resolves the bare
; symbols. Each form's text that it makes is then read by READER-READER-FORM of
; prover/reader.lisp, which checks the text of each atom and the place of the
; period of a dotted list. A text with a form that fails either check is
; refused.

(defconst *forms-error* '(:failure "value" ""))

(defconst *forms-line-feed* (coerce (list #\Newline) 'string))

(defun forms-text-code-p (code)
  (and (<= 32 code) (<= code 126)))

(defun forms-word-code-p (code)
  (or (= code 45) (and (<= 97 code) (<= code 122))))

(defconst *forms-event-heads*
  '(("defun" "COMMON-LISP" "DEFUN")
    ("defmacro" "COMMON-LISP" "DEFMACRO")
    ("in-package" "COMMON-LISP" "IN-PACKAGE")
    ("defpkg" "ACL2" "DEFPKG")
    ("mutual-recursion" "ACL2" "MUTUAL-RECURSION")
    ("encapsulate" "ACL2" "ENCAPSULATE")
    ("defchoose" "ACL2" "DEFCHOOSE")
    ("defthm" "ACL2" "DEFTHM")
    ("defaxiom" "ACL2" "DEFAXIOM")
    ("set-ignore-ok" "ACL2" "SET-IGNORE-OK")
    ("set-irrelevant-formals-ok" "ACL2" "SET-IRRELEVANT-FORMALS-OK")
    ("set-bogus-mutual-recursion-ok" "ACL2" "SET-BOGUS-MUTUAL-RECURSION-OK")
    ("verify-termination" "ACL2" "VERIFY-TERMINATION")
    ("defstobj" "ACL2" "DEFSTOBJ")))

(defun forms-head-p (word qualified package packages aids)
  (let ((event (assoc-equal word *forms-event-heads*)))
    (cond ((and aids (not (equal word "in-package")))
           (not qualified))
          (event
           (or qualified (not package)
               (equal (reader-name-in-package (caddr event) package packages)
                      (cons "sym" (cdr event)))))
          (t nil))))

; The parts of a symbol (spec/formats.md, section 2): a run of plain
; characters, or a part between bars. FORMS-PART gives the first part of
; CHARS, with its bars, as (PART . REST), or NIL if CHARS begins with
; neither. Between bars, a backslash stands before a bar or a backslash that
; is part of the name.
(defun forms-run (chars reversed)
  (if (and (consp chars) (reader-plain-code-p (char-code (car chars))))
      (forms-run (cdr chars) (cons (car chars) reversed))
    (cons (reverse reversed) chars)))

(defun forms-bars (chars reversed)
  (cond ((endp chars) nil)
        ((eql (car chars) #\|) (cons (reverse (cons #\| reversed)) (cdr chars)))
        ((and (eql (car chars) #\\) (consp (cdr chars)))
         (forms-bars (cddr chars) (list* (cadr chars) #\\ reversed)))
        (t (forms-bars (cdr chars) (cons (car chars) reversed)))))

(defun forms-part (chars)
  (cond ((endp chars) nil)
        ((eql (car chars) #\|) (forms-bars (cdr chars) (list #\|)))
        ((reader-plain-code-p (char-code (car chars))) (forms-run chars nil))
        (t nil)))

; The name that a part writes: a run of plain characters is its own name, and
; a part between bars is read as prover/reader.lisp reads it.
(defun forms-part-name (part)
  (if (eql (car part) #\|)
      (let ((read (reader-cursor-part (cons 0 part))))
        (if (failure-p read) read (car read)))
    (coerce part 'string)))

(defun forms-integer-text-p (chars)
  (if (eql (car chars) #\-)
      (and (reader-canonical-digits-p (cdr chars))
           (not (equal (cdr chars) '(#\0))))
    (reader-canonical-digits-p chars)))

; Whether a run of plain characters is the text of an integer or of a fraction
; (spec/formats.md, section 2): no leading zero, no -0, and a fraction in
; lowest terms with a denominator of at least 2.
(defun forms-number-text-p (chars)
  (let* ((parts (reader-partition-slash chars nil))
         (numerator (car parts))
         (denominator (cddr parts)))
    (cond ((not (forms-integer-text-p numerator)) nil)
          ((endp (cdr parts)) t)
          ((not (reader-canonical-digits-p denominator)) nil)
          (t (let ((n (reader-decimal (if (eql (car numerator) #\-)
                                          (cdr numerator)
                                        numerator)
                                      0))
                   (d (reader-decimal denominator 0)))
               (and (<= 2 d) (equal (reader-gcd 1000000 n d) 1)))))))

(defun forms-digit-in-p (chars)
  (and (consp chars)
       (or (reader-digit-p (car chars)) (forms-digit-in-p (cdr chars)))))

(defun forms-dots-p (chars)
  (or (endp chars)
      (and (eql (car chars) #\.) (forms-dots-p (cdr chars)))))

; Whether a run of plain characters that is not the text of a number is
; refused rather than read as a bare symbol: it holds a digit and begins with
; a digit, +, -, ., ^ or _, or it is made only of periods. Such a run is a
; number to ACL2, or a token that Common Lisp leaves to each implementation,
; so a symbol of that name is written with its package.
(defun forms-refused-run-p (chars)
  (or (forms-dots-p chars)
      (and (forms-digit-in-p chars)
           (member (car chars) '(#\0 #\1 #\2 #\3 #\4 #\5 #\6 #\7 #\8 #\9
                                 #\+ #\- #\. #\^ #\_)))))

; The packages that a text may name: a list of (NAME HIDDEN . IMPORTS), NAME
; the name of a package, HIDDEN whether a hidden-package statement declared
; it, and IMPORTS the list of the symbols it imports, as prover/reader.lisp
; holds symbols. The driver begins with the packages of the ground theory and
; adds those that each package or hidden-package statement declares.
(defun forms-imports (data)
  (if (equal data '("sym" "COMMON-LISP" "NIL")) nil data))

; A package statement for a package that a hidden-package statement declared
; opens it.
(defun forms-add-package (read packages)
  (let ((word (caar read))
        (data (cadar read)))
    (if (and (member-equal word '("package" "hidden-package"))
             (consp data)
             (consp (car data))
             (equal (car (car data)) "str")
             (consp (cdr data)))
        (let* ((name (cadr (car data)))
               (entry (assoc-equal name packages)))
          (if (or (not entry) (and (cadr entry) (equal word "package")))
              (cons (list* name (equal word "hidden-package") (forms-imports (cadr data)))
                    packages)
            packages))
      packages)))

; The canonical text, as a list of characters, of the bare symbol whose name
; is written PART, with the current package PACKAGE: the symbol of that name
; that the package imports, or else the symbol of that name in the package
; (spec/formats.md, section 2). With no current package it is an error.
(defun forms-bare-symbol (part package packages)
  (let ((name (forms-part-name part))
        (entry (and package (assoc-equal package packages))))
    (cond ((or (null entry) (failure-p name)) *forms-error*)
          (t (let* ((import (reader-import-named name (cddr entry)))
                    (symbol (or import (list "sym" package name)))
                    (text (reader-write symbol)))
               (if (failure-p text) text (coerce text 'list)))))))

; The canonical text of an atom that begins with a plain character, a colon or
; a bar, as a list of characters, or a failure. DEPTH is the depth of the list
; that holds it, 1 for a datum of the form itself. A part followed by two
; colons and a second part is a symbol with its package. A lone period inside
; a list is the period of a dotted list, and it stays as it is for
; READER-READER-FORM to check its place.
(defun forms-atom-text (chars depth package packages)
  (let* ((first (forms-part chars))
         (part (car first))
         (rest (cdr first)))
    (cond
     ((null first) *forms-error*)
     ((and (consp rest) (eql (car rest) #\:)
           (consp (cdr rest)) (eql (cadr rest) #\:))
      (let* ((second (forms-part (cddr rest)))
             (entry (assoc-equal (forms-part-name part) packages)))
        (if (and second (endp (cdr second)) entry (not (cadr entry))
                 (not (reader-import-named (forms-part-name (car second)) (cddr entry))))
            chars
          *forms-error*)))
     ((consp rest) *forms-error*)
     ((eql (car part) #\|) (forms-bare-symbol part package packages))
     ((and (equal part '(#\.)) (< 1 depth)) part)
     ((forms-number-text-p part) part)
     ((forms-refused-run-p part) *forms-error*)
     (t (forms-bare-symbol part package packages)))))

; A form has been read as READ, in the current package PACKAGE with the
; packages PACKAGES. The result is (KEEP PACKAGE . PACKAGES): KEEP says
; whether the form is one of the forms given, and the rest is the state for
; the forms after it. An in-package form names a package that is declared
; and not hidden, and sets the current package; it is not kept.
(defun forms-after (read package packages)
  (let ((word (caar read))
        (data (cadar read)))
    (cond ((member-equal word '("set-ignore-ok" "set-irrelevant-formals-ok"
                               "set-bogus-mutual-recursion-ok"))
           (if (and (equal (len data) 1)
                    (member-equal (car data) (list *reader-nil* *reader-true*
                                                  '("sym" "KEYWORD" "WARN"))))
               (list* (equal word "set-bogus-mutual-recursion-ok") package packages)
             *forms-error*))
          ((equal word "in-package")
           (let ((entry (and (consp data)
                             (null (cdr data))
                             (consp (car data))
                             (equal (car (car data)) "str")
                             (assoc-equal (cadr (car data)) packages))))
             (if (and entry (not (cadr entry)))
                 (list* nil (car entry) packages)
               *forms-error*)))
          (t (list* t package (forms-add-package read packages))))))

(defun forms-fieldless-stobj (data packages)
  (let* ((name (car data))
         (package (cadr name))
         (root (caddr name)))
    (if (and (equal (len data) 1) (consp name) (equal (car name) "sym")
             (stringp package) (stringp root)
             (not (member-equal package '("COMMON-LISP" "KEYWORD")))
             (not (equal name '("sym" "ACL2" "STATE"))))
        (let ((recognizer (reader-name-in-package (string-append root "P") package packages))
              (creator (reader-name-in-package (string-append "CREATE-" root) package packages)))
          (proof-form "define" (list *proof-nil*
                                    (list recognizer (list name)
                                          (proof-ite (list (proof-sym "TRUE-LISTP" "ACL2") name)
                                                     (proof-ite (list (proof-cl "=")
                                                                      (list (proof-cl "LENGTH") name)
                                                                      *proof-zero*)
                                                                *proof-true* *proof-false*)
                                                     *proof-false*))
                                    (list creator *proof-nil* *proof-false*))))
      *forms-error*)))

; The proof engines consume the logical data of statement events. The driver
; supplies the original text to the checker when it checks a certificate.
(defun forms-for-prover (read text packages)
  (let ((word (caar read)) (data (cadar read)))
    (cond ((member-equal word '("package" "hidden-package" "define" "constrain"
                               "choose" "theorem" "axiom" "reserve"))
           (proof-form word (proof-freeze data)))
          ((equal word "defstobj") (forms-fieldless-stobj data packages))
          (t (string-append text *forms-line-feed*)))))

; One pass over the characters of a text. MODE says where the pass stands:
;   :between       between forms; WS says that whitespace stands since the
;                  last form, which must separate it from the next
;   :top-comment   in a comment between forms
;   :word          in the word of a form. ATOM says it had an ACL2 prefix
;   :code          inside a form, between atoms; WS says that whitespace
;                  stands since the last atom or parenthesis
;   :comment       in a comment inside a form
;   :atom, :bars   in an atom that begins with a plain character, a colon or a
;                  bar, held in ATOM in reverse; :bars inside a part between
;                  bars, and :bars-escape after a backslash there
;   :string        in a string, and :string-escape after a backslash there
;   :sharp         after # in a form
;   :char          after #\, where the next byte is the character
;   :char-end      after the character, where the atom must end
;   :open          after #C
;   :complex       in a complex rational, after #C(
; DEPTH counts the lists open, OUT holds the canonical text of the form so far
; in reverse, and FORMS the forms read, in reverse. PACKAGE is the current
; package, NIL for none, and PACKAGES the packages declared. A step that
; changes the mode without taking a character costs one unit of N, as a step
; that takes one does, so twice the length of the text is enough. The result
; is (FORMS . PACKAGES), or a failure. AIDS selects the aid forms instead of
; the statement events.
(defun forms-scan (n chars mode ws depth atom out forms package packages aids)
  (declare (xargs :measure (nfix n)))
  (if (zp n)
      '(:failure "fuel" "forms-scan")
    (let* ((endp (endp chars))
           (c (if endp nil (car chars)))
           (code (if endp -1 (char-code c)))
           (rest (if endp nil (cdr chars))))
      (cond
       ((eq mode :between)
        (cond (endp (cons (reverse forms) packages))
              ((or (= code 32) (= code 10))
               (forms-scan (1- n) rest :between t 0 nil nil forms package packages aids))
              ((= code 59)
               (forms-scan (1- n) rest :top-comment t 0 nil nil forms package packages aids))
              ((and (= code 40) ws)
               (let* ((qualified (reader-prefix-p '(#\A #\C #\L #\2 #\: #\:) rest))
                      (rest (if qualified (nthcdr 6 rest) rest)))
                 (forms-scan (1- n) rest :word nil 1 qualified (list c) forms package packages aids)))
              (t *forms-error*)))
       ((eq mode :top-comment)
        (cond (endp (cons (reverse forms) packages))
              ((= code 10)
               (forms-scan (1- n) rest :between t 0 nil nil forms package packages aids))
              ((forms-text-code-p code)
               (forms-scan (1- n) rest :top-comment t 0 nil nil forms package packages aids))
              (t *forms-error*)))
       ((eq mode :word)
        (if (and (not endp) (forms-word-code-p code))
            (forms-scan (1- n) rest :word nil depth atom (cons c out) forms package packages aids)
          (if (forms-head-p (coerce (cdr (reverse out)) 'string) atom package packages aids)
              (forms-scan (1- n) chars :code nil depth nil out forms package packages aids)
            *forms-error*)))
       ((eq mode :code)
        (cond
         (endp *forms-error*)
         ((or (= code 32) (= code 10))
          (forms-scan (1- n) rest :code t depth nil out forms package packages aids))
         ((= code 59)
          (forms-scan (1- n) rest :comment t depth nil out forms package packages aids))
         ((and ws (or (= code 41)
                      (and (eql (car out) #\() (not (eql (cadr out) #\\)))))
          ; Whitespace after an opening parenthesis or before a closing one.
          ; The character #\( is no opening parenthesis.
          *forms-error*)
         (t
          (let ((out (if ws (cons #\Space out) out)))
            (cond
             ((= code 40)
              (forms-scan (1- n) rest :code nil (1+ depth) nil (cons c out) forms package
                          packages aids))
             ((= code 41)
              (if (< 1 depth)
                  (forms-scan (1- n) rest :code nil (1- depth) nil (cons c out) forms package
                              packages aids)
                (let* ((text (coerce (reverse (cons c out)) 'string))
                       (read (reader-reader-form-in-packages (reader-reader-init text) packages))
                       (after (if (failure-p read) read (forms-after read package packages)))
                       (source (and (not (failure-p after)) (car after)
                                    (forms-for-prover read text packages))))
                  (cond ((failure-p after) after)
                        ((failure-p source) source)
                        (t (forms-scan (1- n) rest :between nil 0 nil nil
                                       (if source (cons source forms) forms)
                                       (cadr after) (cddr after) aids))))))
             ((= code 34)
              (forms-scan (1- n) rest :string nil depth nil (cons c out) forms package packages aids))
             ((= code 35)
              (forms-scan (1- n) rest :sharp nil depth nil (cons c out) forms package packages aids))
             ((or (= code 58) (= code 124) (reader-plain-code-p code))
              (forms-scan (1- n) rest (if (= code 124) :bars :atom) nil depth
                          (list c) out forms package packages aids))
             (t *forms-error*))))))
       ((eq mode :comment)
        (cond (endp *forms-error*)
              ((= code 10)
               (forms-scan (1- n) rest :code t depth nil out forms package packages aids))
              ((forms-text-code-p code)
               (forms-scan (1- n) rest :comment t depth nil out forms package packages aids))
              (t *forms-error*)))
       ((eq mode :atom)
        (if (and (not endp)
                 (or (= code 58) (= code 124) (reader-plain-code-p code)))
            (forms-scan (1- n) rest (if (= code 124) :bars :atom) nil depth
                        (cons c atom) out forms package packages aids)
          (let ((text (forms-atom-text (reverse atom) depth package packages)))
            (if (failure-p text)
                text
              (forms-scan (1- n) chars :code nil depth nil (revappend text out) forms
                          package packages aids)))))
       ((eq mode :bars)
        (cond (endp *forms-error*)
              ((= code 124)
               (forms-scan (1- n) rest :atom nil depth (cons c atom) out forms package
                           packages aids))
              ((= code 92)
               (forms-scan (1- n) rest :bars-escape nil depth (cons c atom) out forms package
                           packages aids))
              (t (forms-scan (1- n) rest :bars nil depth (cons c atom) out forms package
                             packages aids))))
       ((eq mode :bars-escape)
        (if (or (= code 124) (= code 92))
            (forms-scan (1- n) rest :bars nil depth (cons c atom) out forms package packages aids)
          *forms-error*))
       ((eq mode :string)
        (cond (endp *forms-error*)
              ((= code 34)
               (forms-scan (1- n) rest :code nil depth nil (cons c out) forms package packages aids))
              ((= code 92)
               (forms-scan (1- n) rest :string-escape nil depth nil (cons c out) forms package
                           packages aids))
              (t (forms-scan (1- n) rest :string nil depth nil (cons c out) forms package
                             packages aids))))
       ((eq mode :string-escape)
        (if (or (= code 34) (= code 92))
            (forms-scan (1- n) rest :string nil depth nil (cons c out) forms package packages aids)
          *forms-error*))
       ((eq mode :sharp)
        (cond ((= code 92)
               (forms-scan (1- n) rest :char nil depth nil (cons c out) forms package packages aids))
              ((= code 67)
               (forms-scan (1- n) rest :open nil depth nil (cons c out) forms package packages aids))
              (t (forms-scan (1- n) chars :code nil depth nil out forms package packages aids))))
       ((eq mode :char)
        (if endp
            *forms-error*
          (forms-scan (1- n) rest :char-end nil depth nil (cons c out) forms package
                      packages aids)))
       ((eq mode :char-end)
        (if (member code '(32 10 59 41))
            (forms-scan (1- n) chars :code nil depth nil out forms package packages aids)
          *forms-error*))
       ((eq mode :open)
        (if (= code 40)
            (forms-scan (1- n) rest :complex nil depth nil (cons c out) forms package packages aids)
          (forms-scan (1- n) chars :code nil depth nil out forms package packages aids)))
       ((eq mode :complex)
        (cond (endp *forms-error*)
              ((= code 41)
               (forms-scan (1- n) rest :code nil depth nil (cons c out) forms package packages aids))
              ((forms-text-code-p code)
               (forms-scan (1- n) rest :complex nil depth nil (cons c out) forms package
                           packages aids))
              (t *forms-error*)))
       (t *forms-error*)))))

; The statement data of TEXT and the resulting packages, as (FORMS . PACKAGES).
; A read error gives a failure of the kind "value". PACKAGES are the packages
; declared before TEXT, and the text begins with no current package. AIDS
; selects proof aids in place of statement events.
(defun forms-text-read (text packages aids)
  (let ((chars (coerce text 'list)))
    (forms-scan (+ 2 (* 2 (len chars))) chars :between t 0 nil nil nil nil packages aids)))

; The ground source ends with the quoted reclassification records.
(defun forms-initial-upgrades (ground)
  (and (stringp ground)
       (let ((position (text-find ground "(defconst ACL2::*BOYMOO-INITIAL-UPGRADES* ")))
         (and (<= 0 position)
              (let* ((text (seq-slice ground position :none))
                     (source (if (text-ends-with text *forms-line-feed*) (seq-slice text 0 -1) text))
                     (read (reader-reader-form (reader-reader source)))
                     (data (and (not (failure-p read)) (cadar read)))
                     (value (cadr data)))
                (and (equal (car data) '("sym" "ACL2" "*BOYMOO-INITIAL-UPGRADES*"))
                     (consp value) (equal (car value) *proof-quote*)
                     (cadr value)))))))

(defun forms-resolve-upgrades (forms ground catalog loaded)
  (if (endp forms)
      nil
    (let ((text (car forms)))
      (if (text-starts-with text "(verify-termination ")
          (let* ((catalog (if loaded catalog (forms-initial-upgrades ground)))
                 (read (reader-reader-form (reader-reader (seq-slice text 0 -1))))
                 (entry (and (not (failure-p read)) (assoc-equal (cadar read) catalog))))
            (if entry
                (let ((rest (forms-resolve-upgrades (cdr forms) ground catalog t)))
                  (if (failure-p rest)
                      rest
                    (cons (proof-form "define" (cdr entry)) rest)))
              *forms-error*))
        (let ((rest (forms-resolve-upgrades (cdr forms) ground catalog loaded)))
          (if (failure-p rest) rest (cons text rest)))))))

; The number of forms that end in the characters CHARS, added to COUNT, for a
; text in which every form has data, as the proofs that the sets write do.
; MODE is :code, :string, :bars, :comment or :char, as in FORMS-SCAN, with
; :string-escape and :bars-escape after a backslash; :sharp is after # in a
; form.
(defun forms-count (chars mode depth count)
  (if (endp chars)
      count
    (let ((c (car chars)))
      (cond
       ((eq mode :string)
        (forms-count (cdr chars)
                     (cond ((eql c #\") :code) ((eql c #\\) :string-escape) (t :string))
                     depth count))
       ((eq mode :bars)
        (forms-count (cdr chars)
                     (cond ((eql c #\|) :code) ((eql c #\\) :bars-escape) (t :bars))
                     depth count))
       ((eq mode :string-escape) (forms-count (cdr chars) :string depth count))
       ((eq mode :bars-escape) (forms-count (cdr chars) :bars depth count))
       ((eq mode :comment)
        (forms-count (cdr chars) (if (eql c #\Newline) :code :comment) depth count))
       ((eq mode :char) (forms-count (cdr chars) :code depth count))
       ((and (eq mode :sharp) (eql c #\\)) (forms-count (cdr chars) :char depth count))
       ((eql c #\") (forms-count (cdr chars) :string depth count))
       ((eql c #\|) (forms-count (cdr chars) :bars depth count))
       ((eql c #\;) (forms-count (cdr chars) :comment depth count))
       ((eql c #\#) (forms-count (cdr chars) :sharp depth count))
       ((eql c #\() (forms-count (cdr chars) :code (1+ depth) count))
       ((eql c #\))
        (forms-count (cdr chars) :code (1- depth) (if (equal depth 1) (1+ count) count)))
       (t (forms-count (cdr chars) :code depth count))))))

; The text of a proofs document in package ACL2 (spec/formats.md, section
; 2). The driver assembles its certificate in canonical text, in which every
; symbol is written with its package, and gives it in package ACL2: the
; form *FORMS-IN-ACL2* first, and then each symbol whose name, read alone in
; ACL2, gives that same symbol written by its name alone. Read alone in
; ACL2, a name gives the symbol of that name that ACL2 imports, or else
; ACL2's own symbol of that name, as INTERN-IN-PACKAGE-OF-SYMBOL finds it.
; A name written as itself must also read as no number and not be refused
; as one, as FORMS-ATOM-TEXT reads it.
(defconst *forms-in-acl2*
  (concatenate 'string "(in-package \"ACL2\")" *forms-line-feed*))

; Whether the part NAME, as written, reads alone as a symbol: it is written
; between bars, or it cannot begin a number or a refused run, or it is
; neither.
(defun forms-bare-name-p (name)
  (or (eql (car name) #\|)
      (not (member (car name) '(#\0 #\1 #\2 #\3 #\4 #\5 #\6 #\7 #\8 #\9
                                #\+ #\- #\. #\^ #\_)))
      (not (or (forms-number-text-p name) (forms-refused-run-p name)))))

; Whether the symbol written with the parts PACKAGE and NAME, as written, is
; written NAME alone in package ACL2.
(defun forms-acl2-bare-p (package name)
  (and (forms-bare-name-p name)
       (let ((package-text (forms-part-name package))
             (name-text (forms-part-name name)))
         (and (stringp package-text)
              (stringp name-text)
              (equal (symbol-package-name
                      (intern-in-package-of-symbol name-text 'acl2::len))
                     package-text)))))

; CHARS follow the opening quotation mark of a string, and REVERSED is the
; text before them, reversed: the text through the closing quotation mark
; added to REVERSED, and the characters after it; nil if the text ends
; first. A backslash stands before a quotation mark or a backslash.
(defun forms-copy-string (chars reversed)
  (cond ((endp chars) nil)
        ((eql (car chars) #\") (cons (cons #\" reversed) (cdr chars)))
        ((and (eql (car chars) #\\) (consp (cdr chars)))
         (forms-copy-string (cddr chars) (list* (cadr chars) #\\ reversed)))
        (t (forms-copy-string (cdr chars) (cons (car chars) reversed)))))

; The characters CHARS of a canonical text, in package ACL2, added to
; REVERSED in reverse order. Each step takes at least one character, so N,
; one more than their number, bounds the steps.
(defun forms-acl2-chars (n chars reversed)
  (declare (xargs :measure (nfix n)))
  (if (or (zp n) (endp chars))
      (revappend chars reversed)
    (let ((c (car chars)))
      (cond
       ((eql c #\")
        (let ((quoted (forms-copy-string (cdr chars) (cons c reversed))))
          (if quoted
              (forms-acl2-chars (1- n) (cdr quoted) (car quoted))
            (revappend chars reversed))))
       ((and (eql c #\#) (eql (cadr chars) #\\) (consp (cddr chars)))
        ; A character: the byte after #\ is the character, whatever it is.
        (forms-acl2-chars (1- n) (cdddr chars) (list* (caddr chars) #\\ c reversed)))
       ((or (eql c #\|) (reader-plain-code-p (char-code c)))
        (let* ((first (forms-part chars))
               (rest (cdr first))
               (second (and first (eql (car rest) #\:) (eql (cadr rest) #\:)
                            (forms-part (cddr rest)))))
          (cond ((null first) (revappend chars reversed))
                ((null second)
                 (forms-acl2-chars (1- n) rest (revappend (car first) reversed)))
                ((forms-acl2-bare-p (car first) (car second))
                 (forms-acl2-chars (1- n) (cdr second) (revappend (car second) reversed)))
                (t (forms-acl2-chars (1- n) (cdr second)
                                     (revappend (car second)
                                                (list* #\: #\: (revappend (car first) reversed))))))))
       (t (forms-acl2-chars (1- n) (cdr chars) (cons c reversed)))))))

; The canonical text TEXT, its symbols written in package ACL2.
(defun forms-acl2-text (text)
  (let ((chars (coerce text 'list)))
    (coerce (reverse (forms-acl2-chars (1+ (len chars)) chars nil)) 'string)))
