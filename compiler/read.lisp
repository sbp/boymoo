(in-package "BOYMOO-COMPILER")

(include-book "a64")

(set-verify-guards-eagerness 0)

(defconst *nil-name* "COMMON-LISP::NIL")
(defconst *quote-name* "COMMON-LISP::QUOTE")
(defconst *if-name* "COMMON-LISP::IF")

; The bytes of a text: inside a string, inside a part between bars and as
; the one byte of a character, any byte from 0 to 255 stands for itself;
; everywhere else every byte is a line feed or from 32 to 126.
(defun printable-byte-p (c)
  (let ((n (char-code c)))
    (and (<= 32 n) (<= n 126))))

; Whitespace is a run of spaces, line feeds and comments. A comment begins
; with a semicolon outside an atom and runs to the next line feed or to
; the end of the text.
(defun whitespace-start-p (c)
  (or (equal c #\Space) (equal c #\Newline) (equal c #\;)))

; The end of the run of whitespace that begins at I. COMMENT is true
; inside a comment, whose bytes are line feeds or from 32 to 126.
(defun whitespace-end (s i left comment)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      i
    (let ((c (char s i)))
      (cond ((equal c #\Newline) (whitespace-end s (+ i 1) (- left 1) nil))
            (comment
             (if (printable-byte-p c)
                 (whitespace-end s (+ i 1) (- left 1) t)
               (compiler-error "A byte in a comment that is neither a line feed nor from 32 to 126, at byte ~x0." i)))
            ((equal c #\Space) (whitespace-end s (+ i 1) (- left 1) nil))
            ((equal c #\;) (whitespace-end s (+ i 1) (- left 1) t))
            (t i)))))

(defun delimiter (c)
  (or (equal c #\Space) (equal c #\Newline) (equal c #\;)
      (equal c #\() (equal c #\))))

; Bars and quotes delimit parts of atoms. Inside a part, a backslash and
; the byte after it stand for that byte, and only the part's own
; delimiter closes it.
(defun atom-end (s i left closing)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (if closing (compiler-error "Unclosed atom at byte ~x0." i) i)
    (let ((c (char s i)))
      (cond (closing
             (if (equal c #\\)
                 (atom-end s (+ i 2) (- left 2) closing)
               (atom-end s (+ i 1) (- left 1)
                         (if (equal c closing) nil closing))))
            ((delimiter c) i)
            ((or (equal c #\|) (equal c #\"))
             (atom-end s (+ i 1) (- left 1) c))
            (t (atom-end s (+ i 1) (- left 1) nil))))))

(defun find-char (s i left wanted)
  (declare (xargs :measure (nfix left)))
  (cond ((zp left) nil)
        ((equal (char s i) wanted) i)
        (t (find-char s (+ 1 i) (- left 1) wanted))))

; A character is #\ and its one byte, whatever that byte is. The space
; of a complex rational is part of its atom.
(defun token-end (s i end)
  (cond ((and (< (+ i 1) end)
              (equal (char s i) #\#)
              (equal (char s (+ i 1)) #\\))
         (if (< (+ i 2) end)
             (+ i 3)
           (compiler-error "Unfinished character at byte ~x0." i)))
        ((and (< (+ i 2) end)
              (equal (char s i) #\#)
              (equal (char s (+ i 1)) #\C)
              (equal (char s (+ i 2)) #\())
         (let ((j (find-char s (+ i 3) (- end (+ i 3)) #\))))
           (if j (+ j 1) (compiler-error "Unclosed complex rational at byte ~x0." i))))
        (t (atom-end s i (- end i) nil))))

; After an element of a list come whitespace or the list's closing
; parenthesis; after a form, whitespace or the end of the text.
(defun read-after (s i end in-list)
  (if (if (< i end)
          (let ((c (char s i)))
            (or (whitespace-start-p c) (and in-list (equal c #\)))))
        (not in-list))
      i
    (compiler-error "Missing separator at byte ~x0." i)))

; Inside a string, \" stands for " and \\ for \; inside bars, \| stands
; for | and \\ for \. Every other character is written as its own byte.
(defun decode-characters (s i left delimiter chars)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (coerce (reverse-onto chars nil) 'string)
    (let ((c (char s i)))
      (cond ((equal c delimiter)
             (compiler-error "Unexpected delimiter at byte ~x0." i))
            ((not (equal c #\\))
             (decode-characters s (+ i 1) (- left 1) delimiter (cons c chars)))
            ((< left 2)
             (compiler-error "Truncated escape at byte ~x0." i))
            (t
             (let ((next (char s (+ i 1))))
               (if (or (equal next delimiter) (equal next #\\))
                   (decode-characters s (+ i 2) (- left 2) delimiter (cons next chars))
                 (compiler-error "An escape of a character that is written as itself at byte ~x0." i))))))))

(defun decode-part (s i end)
  (let ((delimiter (char s i)))
    (if (or (equal delimiter #\|) (equal delimiter #\"))
        (let* ((start (+ i 1))
               (last (- end 1))
               (n (- last start)))
          (cond ((or (< n 0) (not (equal (char s last) delimiter)))
                 (compiler-error "Invalid delimited text: ~x0." s))
                ((find-char s start n #\\)
                 (decode-characters s start n delimiter nil))
                ((find-char s start n delimiter)
                 (compiler-error "Invalid delimited text: ~x0." s))
                (t (subseq s start last))))
      (subseq s i end))))

(defun plain-symbol-char-p (c)
  (let ((n (char-code c)))
    (or (and (<= 65 n) (<= n 90))
        (and (<= 48 n) (<= n 57))
        (member-equal c '(#\- #\+ #\* #\/ #\< #\= #\> #\! #\?
                          #\$ #\% #\& #\_ #\^ #\~ #\. #\@)))))

(defun plain-symbol-part-p (s i left)
  (declare (xargs :measure (nfix left)))
  (or (zp left)
      (and (plain-symbol-char-p (char s i))
           (plain-symbol-part-p s (+ i 1) (- left 1)))))

(defun decode-symbol-part (s i end)
  (if (equal (char s i) #\|)
      (let* ((part (decode-part s i end))
             (n (length part)))
        (if (and (< 0 n) (plain-symbol-part-p part 0 n))
            (compiler-error "A symbol part between bars that needs none: ~x0." s)
          part))
    (if (and (< i end) (plain-symbol-part-p s i (- end i)))
        (subseq s i end)
      (compiler-error "Invalid symbol part: ~x0." s))))

; The closing bar of a part between bars that begins before I.
(defun bar-end (s i left)
  (declare (xargs :measure (nfix left)))
  (cond ((zp left) nil)
        ((equal (char s i) #\|) i)
        ((equal (char s i) #\\) (bar-end s (+ i 2) (- left 2)))
        (t (bar-end s (+ i 1) (- left 1)))))

(defun symbol-separator (s)
  (and (stringp s)
       (let* ((n (length s))
              (first (char s 0))
              (i (cond ((equal first #\|)
                        (let ((end (bar-end s 1 (- n 1))))
                          (and end (+ end 1))))
                       ((plain-symbol-char-p first) (find-char s 0 n #\:)))))
         (and i (< (+ i 2) n) (equal (char s i) #\:)
              (equal (char s (+ i 1)) #\:) i))))

; The text of a number, as spec/formats.md, section 2, gives it: an
; integer, with no plus sign, no leading zero and no negative zero, or a
; fraction in lowest terms whose denominator is greater than 1.
(defun digits-p (s i left)
  (declare (xargs :measure (nfix left)))
  (or (zp left)
      (let ((n (char-code (char s i))))
        (and (<= 48 n) (<= n 57)
             (digits-p s (+ i 1) (- left 1))))))

(defun digits-value (s i left value)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      value
    (digits-value s (+ i 1) (- left 1)
                  (+ (* 10 value) (- (char-code (char s i)) 48)))))

(defun natural-text-p (s i end)
  (and (< i end)
       (digits-p s i (- end i))
       (or (equal end (+ i 1)) (not (equal (char s i) #\0)))))

(defun integer-text-p (s i end)
  (if (and (< i end) (equal (char s i) #\-))
      (and (natural-text-p s (+ i 1) end)
           (not (equal (char s (+ i 1)) #\0)))
    (natural-text-p s i end)))

(defun integer-text-value (s i end)
  (if (equal (char s i) #\-)
      (- (digits-value s (+ i 1) (- end (+ i 1)) 0))
    (digits-value s i (- end i) 0)))

(defun number-text-p (s i end)
  (let ((slash (find-char s i (- end i) #\/)))
    (if slash
        (and (integer-text-p s i slash)
             (natural-text-p s (+ slash 1) end)
             (let ((num (integer-text-value s i slash))
                   (den (integer-text-value s (+ slash 1) end)))
               (and (not (equal num 0)) (< 1 den)
                    (equal (denominator (/ num den)) den))))
      (integer-text-p s i end))))

; A run of plain characters that is not the text of a number is no bare
; symbol when ACL2 could read it otherwise: when it holds a digit and
; begins with a digit, +, -, ., ^ or _, which covers every potential
; number of Common Lisp, or when it is made only of dots. Such a symbol is
; written with its package.
(defun some-digit-p (s i left)
  (declare (xargs :measure (nfix left)))
  (and (not (zp left))
       (let ((n (char-code (char s i))))
         (or (and (<= 48 n) (<= n 57))
             (some-digit-p s (+ i 1) (- left 1))))))

(defun dots-p (s i left)
  (declare (xargs :measure (nfix left)))
  (or (zp left)
      (and (equal (char s i) #\.)
           (dots-p s (+ i 1) (- left 1)))))

(defun number-like-text-p (s i end)
  (or (and (some-digit-p s i (- end i))
           (let ((c (char s i)))
             (or (member-equal c '(#\+ #\- #\. #\^ #\_))
                 (let ((n (char-code c)))
                   (and (<= 48 n) (<= n 57))))))
      (dots-p s i (- end i))))

; The reader of program text holds the current package as its state:
; T when there is none, or the pair of the text that begins every symbol
; of the current package P, "P::" as spec/formats.md writes the package
; part and a table from the text of each name part that P imports to the
; text of the symbol it imports. A bare symbol is a name part written
; alone. It means the symbol of that name that P imports, if there is
; one, and otherwise the symbol of that name in P. Its text is the text
; of that symbol, so that what follows the reader sees only symbols
; written with their packages.
(defun read-bare-symbol (part terms)
  (if (car terms)
      (or (table-tree-get part (cadr terms))
          (coerce (reverse-onto (reverse-onto (coerce (car terms) 'list) nil)
                                (coerce part 'list))
                  'string))
    (compiler-error "A bare symbol, with no current package: ~x0." part)))

; The table of the symbols whose texts are IMPORTS, by the texts of their
; name parts.
(defun read-import-table (imports table)
  (if (atom imports)
      table
    (let* ((text (car imports))
           (split (symbol-separator text)))
      (read-import-table (cdr imports)
                         (if split
                             (table-tree-put (subseq text (+ split 2) (length text)) text table)
                           table)))))

; The characters of a part between bars, in reverse order onto ACC.
(defun bar-part-chars (chars acc)
  (if (atom chars)
      acc
    (bar-part-chars (cdr chars)
                    (if (or (equal (car chars) #\|) (equal (car chars) #\\))
                        (list* (car chars) #\\ acc)
                      (cons (car chars) acc)))))

; The text that begins every symbol of the package named NAME: NAME
; itself when it is not empty and every character of it is plain, and
; otherwise NAME between bars; then the two colons.
(defun package-prefix (name)
  (let* ((n (length name))
         (chars (coerce name 'list))
         (reversed (if (and (< 0 n) (plain-symbol-part-p name 0 n))
                       (reverse-onto chars nil)
                     (cons #\| (bar-part-chars chars (list #\|))))))
    (coerce (reverse-onto (list* #\: #\: reversed) nil) 'string)))

; The latest package statement among FORMS that declares the package whose
; name has the text TEXT visible.
(defun read-visible-package (text forms)
  (cond ((atom forms) nil)
        ((and (equal (caar forms) "package") (equal (cadar forms) text)) (car forms))
        (t (read-visible-package text (cdr forms)))))

; The statement (in-package "NAME") sets the current package for the
; forms after it. NAME must name a package that a package statement before
; it declares; a package declared only by hidden-package statements cannot be
; current. The statement is not passed on to what follows the reader.
(defun read-in-package-p (form terms)
  (and terms (equal (car form) "in-package")))

(defun read-in-package (form forms startup-packages)
  (let* ((text (cadr form))
         (package-statement (and (stringp text) (not (cddr form)) (equal (char text 0) #\")
                                 (or (read-visible-package text forms)
                                     (read-visible-package text startup-packages)))))
    (if package-statement
        (list (package-prefix (decode-part text 0 (length text)))
              (read-import-table (caddr package-statement) nil))
      (compiler-error "An in-package statement that names no visible package declared before it: ~x0."
                      form))))

(defun read-declared-package-p (name packages)
  (and (consp packages)
       (or (equal name (cadar packages))
           (read-declared-package-p name (cdr packages)))))

; The reader keeps the current package prefix and imports, the hidden
; prefixes, the startup mode flag, and the installed package declarations.
(defun read-next-terms (form forms terms)
  (let ((head (car form)) (name (cadr form)) (hidden (caddr terms))
        (startup (cadddr terms)) (startup-packages (cddddr terms)))
    (cond ((read-in-package-p form terms)
           (let ((package (read-in-package form forms startup-packages)))
             (list* (car package) (cadr package) hidden startup startup-packages)))
          ((and terms (stringp name) (equal (char name 0) #\")
                (member-equal head '("package" "hidden-package")))
           (if (read-declared-package-p name startup-packages)
               (compiler-error "An ordinary event redeclares an initial package: ~x0." name)
             (let* ((prefix (package-prefix (decode-part name 0 (length name))))
                    (hidden (cond ((equal head "package") (remove-equal prefix hidden))
                                  ((read-visible-package name forms) hidden)
                                  (t (add-to-set-equal prefix hidden)))))
               (list* (car terms) (cadr terms) hidden startup startup-packages))))
          (t terms))))

; The text of an atom that is a datum. A string, a character or a
; complex rational, a symbol written with its package, a number, and the
; dot of a dotted list keep the text they are written with; a bare symbol
; is given the text of its symbol. Every atom's text is checked again
; when the data builder makes its datum.
(defun read-atom (s i j terms)
  (let ((c (char s i))
        (text (subseq s i j)))
    (cond ((or (equal c #\") (equal c #\#) (equal text ".")
               (symbol-separator text))
           text)
          ((equal c #\|)
           (if (equal (bar-end s (+ i 1) (- j (+ i 1))) (- j 1))
               (read-bare-symbol text terms)
             (compiler-error "Invalid symbol: ~x0." text)))
          ((plain-symbol-part-p s i (- j i))
           (cond ((number-text-p s i j) text)
                 ((number-like-text-p s i j)
                  (compiler-error "Neither a number nor a bare symbol: ~x0." text))
                 (t (read-bare-symbol text terms))))
          (t (compiler-error "Not the text of a datum: ~x0." text)))))

(defun read-event-head-p (frames)
  (and (member-eq (caar frames) '(:form :startup-form :function-form))
       (not (cdar frames))))

; Change the case of the ASCII letters in the given range.
(defun read-event-case (chars first last shift acc)
  (if (atom chars)
      (coerce (reverse-onto acc nil) 'string)
    (let* ((byte (car chars))
           (code (char-code byte))
           (byte (if (and (<= first code) (<= code last)) (code-char (+ code shift)) byte)))
      (read-event-case (cdr chars) first last shift (cons byte acc)))))

; The lexical event word, whose home is either COMMON-LISP or ACL2.
(defun read-event-head (s i j terms)
  (let* ((acl2 (and (<= (+ i 6) j) (equal (subseq s i (+ i 6)) "ACL2::")))
         (common (and (<= (+ i 13) j) (equal (subseq s i (+ i 13)) "COMMON-LISP::")))
         (start (cond (acl2 (+ i 6)) (common (+ i 13)) (t i)))
         (word (read-event-case (coerce (subseq s start j) 'list) 65 90 32 nil))
         (cl-event (member-equal word '("defun" "in-package" "defmacro")))
         (home (if cl-event "COMMON-LISP::" "ACL2::")))
    (cond (acl2 word)
          (common (and cl-event word))
          ((and terms (not (car terms))) word)
          ((car terms)
           (let ((name (read-event-case (coerce word 'list) 97 122 -32 nil)))
             (and (equal (read-bare-symbol name terms) (concatenate 'string home name)) word)))
          (t nil))))

; A token that names a symbol in a hidden package cannot be read.
(defun read-hidden-symbol-p (text hidden)
  (and hidden
       (let ((split (symbol-separator text)))
         (and split (member-equal (subseq text 0 (+ split 2)) hidden)))))

; The head of an event has the event's lexical spelling. The other
; atoms are read as data in the current package.
(defun read-token (s i j frames terms)
  (let* ((event (read-event-head-p frames))
         (item (if event (read-event-head s i j terms) (read-atom s i j terms))))
    (if (and (caddr terms)
             (read-hidden-symbol-p (if event (subseq s i j) item) (caddr terms)))
        (compiler-error "Symbol is in a hidden package: ~x0." (subseq s i j))
      item)))

(defun read-unquote (form)
  (and (equal (car form) *quote-name*)
       (consp (cdr form)) (not (cddr form))
       (cadr form)))

; The list after COMMON-LISP::QUOTE in a term is a quoted datum, and so
; is every list inside it. None of them is a term.
(defun read-list-role (frames terms)
  (let* ((frame (car frames))
         (role (car frame))
         (items (cdr frame)))
    (cond ((not terms) nil)
          ((not frame) (if (cadddr terms) :startup-form :form))
          ((eq role :term)
           (cond ((not items) :lambda)
                 ((and (equal (car items) *quote-name*) (not (cdr items))) :quote)
                 ((and (equal (car items) "COMMON-LISP::LET") (not (cdr items)))
                  :let-bindings)
                 ((and (equal (car items) "ACL2::MV-LET") (not (cdr items))) nil)
                 (t :term)))
          ((eq role :let-bindings) :let-binding)
          ((and (eq role :let-binding) (consp items)) :term)
          ((or (eq role :quote) (eq role :quoted)) :quoted)
          ((eq role :mutual-form) :function-form)
          ((and (or (eq role :defun-form) (eq role :function-form))
                (consp (cddr items))) :term)
          ((and (eq role :lambda) (consp (cdr items)))
           :term)
          (t nil))))

(defun read-push (item frames)
  (let ((role (if (and (member-eq (caar frames) '(:form :startup-form)) (not (cdar frames)))
                  (cond ((member-equal item '("defun" "defund")) :defun-form)
                        ((equal item "mutual-recursion") :mutual-form)
                        ((equal item "table") :table-form)
                        (t (caar frames)))
                (caar frames))))
    (cons (cons role (cons item (cdar frames))) (cdr frames))))

; The canonical text of a datum whose atoms are given by their texts:
; the elements of a list separated by single spaces, and the dot of a
; dotted list an element like the others. The characters are written in
; reverse order onto CHARS.
(mutual-recursion
 (defun datum-chars (datum chars)
   (declare (xargs :measure (+ 1 (* 2 (acl2-count datum)))))
   (if (consp datum)
       (cons #\) (datum-list-chars (cdr datum) (datum-chars (car datum) (cons #\( chars))))
     (reverse-onto (coerce datum 'list) chars)))
 (defun datum-list-chars (items chars)
   (declare (xargs :measure (* 2 (acl2-count items))))
   (if (atom items)
       chars
     (datum-list-chars (cdr items) (datum-chars (car items) (cons #\Space chars))))))

(defun datum-text (datum)
  (coerce (reverse-onto (datum-chars datum nil) nil) 'string))

(defun read-xargs-rulers (options rulers)
  (cond ((atom (cdr options)) rulers)
        ((equal (car options) "KEYWORD::RULER-EXTENDERS") (cadr options))
        (t (read-xargs-rulers (cddr options) rulers))))

(defun read-declared-rulers (declarations rulers)
  (if (atom declarations)
      rulers
    (read-declared-rulers (cdr declarations)
                          (if (equal (caar declarations) "ACL2::XARGS")
                              (read-xargs-rulers (cdar declarations) rulers)
                            rulers))))

; The ruler extenders followed by the body of a function event.
(defun read-function-body (forms rulers)
  (cond ((atom forms) nil)
        ((equal (caar forms) "COMMON-LISP::DECLARE")
         (read-function-body (cdr forms) (read-declared-rulers (cdar forms) rulers)))
        ((atom (cdr forms)) (cons rulers (car forms)))
        (t nil)))

(defun read-function-event (form)
  (let ((body (read-function-body (cdddr form) *nil-name*)))
    (and (member-equal (car form) '("defun" "defund")) body
         (list (car body) (list (cadr form) (caddr form) (cdr body))))))

(defun read-mutual-definitions (functions rulers)
  (cond ((atom functions) nil)
        ((and (consp (car functions)) (equal (caar functions) rulers))
         (cons (cadar functions) (read-mutual-definitions (cdr functions) rulers)))
        (t (list nil))))

(defun read-program-setting (key value)
  (cond ((equal key "KEYWORD::ENTRY") (list "entry" (read-unquote value)))
        ((and (equal key "KEYWORD::TARGET") (equal value "KEYWORD::LINUX"))
         '("target" "linux"))
        ((and (equal key "KEYWORD::TARGET") (equal value "KEYWORD::X64"))
         '("target" "x64"))
        ((equal key "KEYWORD::HEAP-LIMIT") (list "heap-limit" value))
        (t nil)))

(defun read-table-event (form)
  (let ((table (cadr form)) (key (caddr form)) (value (cadddr form)))
    (cond ((and (equal table "ACL2::BOYMOO-PROGRAM")
                (consp (cdddr form)) (not (cddddr form)))
           (read-program-setting key value))
          ((and (equal table "ACL2::BADGE-TABLE") (equal key "KEYWORD::BADGE-USERFN-STRUCTURE")
                (equal (cddddr form) '("KEYWORD::PUT"))
                (consp value)
                (equal (car value) "ACL2::PUT-BADGE-USERFN-STRUCTURE-TUPLE-IN-ALIST"))
           (cons "warrant-badge" (cdr form)))
          (t nil))))

; Ordinary DEFPKG uses symbol-name order. Startup packages carry the
; initial world's recorded order.
(defun read-ordered-imports-p (imports previous)
  (cond ((atom imports) (not imports))
        (t (let* ((text (car imports))
                  (split (symbol-separator text))
                  (name (and split (decode-symbol-part text (+ split 2) (length text))))
                  (old-length (length previous))
                  (new-length (length name))
                  (common (if (< old-length new-length) old-length new-length)))
             (and name
                  (or (not previous)
                      (table-string-less previous name 0 common)
                      (and (< old-length new-length)
                           (equal previous (subseq name 0 old-length))))
                  (read-ordered-imports-p (cdr imports) name))))))

(defun read-uppercase-package-p (chars)
  (if (atom chars)
      t
    (let ((code (char-code (car chars))))
      (and (not (or (and (<= 97 code) (<= code 122))
                    (and (<= 224 code) (<= code 246))
                    (<= 248 code)))
           (read-uppercase-package-p (cdr chars))))))

(defun read-reserved-package-p (name)
  (let* ((prefix "ACL2_*1*_")
         (size (length prefix)))
    (or (equal name "LISP")
        (and (<= size (length name)) (equal (subseq name 0 size) prefix)))))

(defun read-package-event (form ordered)
  (let* ((name (cadr form))
         (package (and (stringp name) (equal (char name 0) #\")
                       (decode-part name 0 (length name))))
         (imports (read-unquote (caddr form)))
         (options (cdddr form)))
    (cond ((not package) nil)
          ((equal package "") (compiler-error "An empty package name: ~x0." name))
          ((read-reserved-package-p package)
           (compiler-error "A package name is reserved by ACL2: ~x0." name))
          ((not (read-uppercase-package-p (coerce package 'list)))
           (compiler-error "A package name must be in upper case: ~x0." name))
          ((or (equal imports *nil-name*)
               (and (consp imports) (or (not ordered) (read-ordered-imports-p imports nil))))
           (cond ((not options) (list "package" name imports))
                 ((equal options '("COMMON-LISP::NIL" "COMMON-LISP::NIL" "COMMON-LISP::T"))
                  (list "hidden-package" name imports))
                 (t nil)))
          (t nil))))

(defun read-context-event-p (head)
  (member-equal head '("defthm" "defaxiom" "defmacro" "local" "in-theory" "encapsulate"
                       "defchoose" "set-ignore-ok" "set-irrelevant-formals-ok"
                       "warrant-badge")))

(defun read-stobj-function-name (prefix name)
  (concatenate 'string prefix
               (if (plain-symbol-part-p name 0 (length name))
                   name
                 (coerce (reverse-onto
                          (cons #\| (bar-part-chars (coerce name 'list) (list #\|))) nil)
                         'string))))

(defun read-fieldless-stobj (form)
  (let* ((symbol (cadr form))
         (split (and (stringp symbol) (symbol-separator symbol))))
    (and split (not (cddr form))
         (let* ((prefix (subseq symbol 0 (+ split 2)))
                (name (decode-symbol-part symbol (+ split 2) (length symbol)))
                (size (length name)))
           (and (not (member-equal prefix '("COMMON-LISP::" "KEYWORD::")))
                (not (equal symbol "ACL2::STATE"))
                (not (and (< 0 size)
                          (or (equal (char name 0) #\&)
                              (and (equal (char name 0) #\*)
                                   (equal (char name (- size 1)) #\*)))))
                (not (and (<= 5 size) (equal (subseq name 0 5) "{WGS}")))
                (list "fieldless-stobj" *nil-name*
                      (list (read-stobj-function-name prefix (concatenate 'string name "P"))
                            (list symbol)
                            (list "COMMON-LISP::EQUAL" symbol (list *quote-name* *nil-name*)))
                      (list (read-stobj-function-name prefix (concatenate 'string "CREATE-" name))
                            *nil-name* (list *quote-name* *nil-name*))))))))

(defun read-other-event (form startup)
  (let ((head (car form)))
    (cond ((equal head "defpkg") (read-package-event form (not startup)))
          ((equal head "defattach")
           (let ((first (cadr form)))
             (if (and (consp first) (equal (len first) 2)
                      (equal (cddr form) '("KEYWORD::SYSTEM-OK" "COMMON-LISP::T")))
                 (cons "attach" first)
               (cons "attach" (cdr form)))))
          ((equal head "set-bogus-mutual-recursion-ok")
           (and (member-equal (cdr form) '(("COMMON-LISP::NIL") ("COMMON-LISP::T")
                                           ("KEYWORD::WARN")))
                form))
          ((equal head "verify-termination") form)
          ((equal head "defstobj") (read-fieldless-stobj form))
          ((and startup (equal head "defconst"))
           (cond ((equal (cadr form) "ACL2::*BOYMOO-INITIAL-NAMES*")
                  (let ((names (read-unquote (caddr form))))
                    (cond ((equal names *nil-name*) '("startup-names"))
                          ((consp names) (cons "startup-names" names))
                          (t nil))))
                 ((equal (cadr form) "ACL2::*BOYMOO-INITIAL-UPGRADES*")
                  (let ((records (read-unquote (caddr form))))
                    (cond ((equal records *nil-name*) '("startup-upgrades"))
                          ((consp records) (cons "startup-upgrades" records))
                          (t nil))))
                 (t form)))
          ((or (equal head "in-package") (read-context-event-p head)) form)
          (t nil))))

; The logic value of MV is a proper list of its results.
(defun read-multiple-values (results)
  (if (consp results)
      (list "COMMON-LISP::CONS" (car results) (read-multiple-values (cdr results)))
    (list *quote-name* *nil-name*)))

; Translated lambdas explicitly pass their captured variables as arguments.
(mutual-recursion
 (defun read-term-variables (term bound variables)
   (declare (xargs :measure (acl2-count term)))
   (cond ((atom term) (if (member-equal term bound) variables
                       (add-to-set-equal term variables)))
         ((equal (car term) *quote-name*) variables)
         (t (read-argument-variables (cdr term) bound variables))))
 (defun read-argument-variables (args bound variables)
   (declare (xargs :measure (acl2-count args)))
   (if (atom args)
       variables
     (read-argument-variables (cdr args) bound
                              (read-term-variables (car args) bound variables)))))

(defun read-state-let (term)
  (let* ((bindings (cadr term))
         (binding (car bindings))
         (body (caddr term)))
    (if (and (equal (length term) 3) (equal (length bindings) 1)
             (equal (length binding) 2) (equal (car binding) "ACL2::STATE"))
        (let* ((name (car binding))
               (captures (read-term-variables body (list name) nil)))
          (cons (list "COMMON-LISP::LAMBDA" (cons name captures) body)
                (cons (cadr binding) captures)))
      (compiler-error "Invalid STATE binding: ~x0." term))))

(defun natural-number-digits (n digits fuel)
  (declare (xargs :measure (nfix fuel)))
  (if (or (zp fuel) (not (natp n)) (< n 10))
      (cons (code-char (+ 48 (nfix n))) digits)
    (natural-number-digits (floor n 10)
                           (cons (code-char (+ 48 (mod n 10))) digits)
                           (- fuel 1))))

(defun read-natural-text (n)
  (coerce (natural-number-digits n nil (+ 1 (nfix n))) 'string))

; ACL2 tries MV, then MV0, MV1 and the remaining decimal suffixes.
(defun read-result-name (avoid name suffix fuel)
  (declare (xargs :measure (nfix fuel)))
  (cond ((not (member-equal name avoid)) name)
        ((zp fuel) (compiler-error "No fresh name for MV-LET: ~x0." avoid))
        (t (read-result-name avoid
                             (concatenate 'string "ACL2::MV" (read-natural-text suffix))
                             (+ 1 suffix) (- fuel 1)))))

(defun read-result-projections (formals results index ignored tail)
  (if (atom formals)
      tail
    (let ((term (list "ACL2::MV-NTH" (list *quote-name* (read-natural-text index)) results)))
      (cons (if (member-equal (car formals) ignored) (list "ACL2::HIDE" term) term)
            (read-result-projections (cdr formals) results (+ 1 index) ignored tail)))))

; A valid declaration returns T followed by the ignored variables.
(defun read-mv-declarations (clauses formals ignored)
  (cond ((not clauses) (cons t ignored))
        ((and (consp clauses)
              (member-equal (caar clauses) '("COMMON-LISP::IGNORE" "COMMON-LISP::IGNORABLE"))
              (subsetp-equal (cdar clauses) formals))
         (read-mv-declarations (cdr clauses) formals
                               (if (equal (caar clauses) "COMMON-LISP::IGNORE")
                                   (append (cdar clauses) ignored)
                                 ignored)))
        (t nil)))

(defun read-mv-let (term)
  (let* ((formals (cadr term))
         (value (caddr term))
         (last (cdddr term))
         (declarations (cond ((equal (length last) 1) (list t))
                             ((and (equal (length last) 2)
                                   (equal (caar last) "COMMON-LISP::DECLARE"))
                              (read-mv-declarations (cdar last) formals nil)))))
    (if (and (consp (cdr formals)) declarations)
        (let* ((body (if (cdr last) (cadr last) (car last)))
               (captures (read-term-variables body formals nil))
               (avoid (read-term-variables value nil captures))
               (results (read-result-name avoid "ACL2::MV" 0 (+ 1 (len avoid))))
               (projections (read-result-projections formals results 0 (cdr declarations) captures))
               (inner (cons (list "COMMON-LISP::LAMBDA" (append formals captures) body)
                            projections)))
          (cons (list "COMMON-LISP::LAMBDA" (cons results captures) inner)
                (cons value captures)))
      (compiler-error "Invalid MV-LET binding: ~x0." term))))

(defun read-term-item (item)
  (cond ((equal (car item) "ACL2::MV")
         (if (consp (cddr item))
             (read-multiple-values (cdr item))
           (compiler-error "MV needs at least two results: ~x0." item)))
        ((equal (car item) "ACL2::MV-LET") (read-mv-let item))
        ((equal (car item) "COMMON-LISP::LET") (read-state-let item))
        (t item)))

; A closed list: its elements in order, or, for a quoted datum, its
; canonical text, which is how the data builder finds the datum.
(defun read-item (frame)
  (let ((item (reverse-onto (cdr frame) nil)))
    (case (car frame)
      (:quote (datum-text item))
      (:term (read-term-item item))
      (:function-form (read-function-event item))
      (:defun-form (let ((function (read-function-event item)))
                     (and function (cons "define" function))))
      (:mutual-form (let ((functions (cdr item)))
                      (list* "define" (caar functions)
                             (read-mutual-definitions functions (caar functions)))))
      (:table-form (read-table-event item))
      (:form (read-other-event item nil))
      (:startup-form (read-other-event item t))
      (otherwise item))))

(defun read-passive-event-p (item terms)
  (or (read-in-package-p item terms)
      (and (cadddr terms) (equal (car item) "defconst"))
      (and terms (read-context-event-p (car item)))))

; Each open list holds its grammatical role and its elements in reverse
; order. The parser returns decoded forms in reverse order. TERMS is
; NIL when the text is one datum, and otherwise holds the current
; package and hidden package prefixes of the program reader.
(defun read-forms (s i end frames forms terms fuel)
  (declare (xargs :measure (nfix fuel)))
  (cond ((<= end i)
         (if (consp frames) (compiler-error "Unclosed list at byte ~x0." i) forms))
        ((zp fuel) (compiler-error "The reader did not advance at byte ~x0." i))
        (t
         (let ((c (char s i)))
           (cond ((whitespace-start-p c)
                  (let ((j (whitespace-end s i (- end i) nil)))
                    (if (or (not (consp frames))
                            (and (consp (cdar frames)) (< j end)
                                 (not (equal (char s j) #\)))))
                        (read-forms s j end frames forms terms (- fuel 1))
                      (compiler-error "Unexpected whitespace at byte ~x0." i))))
                 ((equal c #\()
                  (let ((role (read-list-role frames terms)))
                    (read-forms s (+ i 1) end (cons (list role) frames) forms terms
                                (- fuel 1))))
                 ((equal c #\))
                  (if (not (consp (cdar frames)))
                      (compiler-error "Unexpected closing parenthesis at byte ~x0." i)
                    (let ((item (read-item (car frames))))
                      (if (consp (cdr frames))
                          (read-forms s (read-after s (+ i 1) end t) end
                                      (read-push item (cdr frames))
                                      forms terms (- fuel 1))
                        (read-forms s (read-after s (+ i 1) end nil) end nil
                                    (if (read-passive-event-p item terms) forms (cons item forms))
                                    (read-next-terms item forms terms)
                                    (- fuel 1))))))
                 ((consp frames)
                  (let ((j (token-end s i end)))
                    (read-forms s (read-after s j end t) end
                                (read-push (read-token s i j frames terms) frames)
                                forms terms (- fuel 1))))
                 (t (compiler-error "Expected a form at byte ~x0." i)))))))

; Whether TERM, or one of TERMS, calls one of NAMES, in the bodies of its
; lambdas too.  The tests are written (if A t B) rather than (or A B), which
; translates to (if A A B) and would evaluate a true A twice, once at each
; level of nesting.
(mutual-recursion
 (defun read-clique-call-p (term names)
   (declare (xargs :measure (acl2-count term)))
   (and (consp term)
        (not (equal (car term) *quote-name*))
        (if (if (consp (car term))
                (read-clique-call-p (caddar term) names)
              (member-equal (car term) names))
            t
          (read-clique-arguments-call-p (cdr term) names))))
 (defun read-clique-arguments-call-p (terms names)
   (declare (xargs :measure (acl2-count terms)))
   (and (consp terms)
        (if (read-clique-call-p (car terms) names)
            t
          (read-clique-arguments-call-p (cdr terms) names)))))

(defun read-clique-callers-p (definitions names)
  (or (atom definitions)
      (and (read-clique-call-p (caddar definitions) names)
           (read-clique-callers-p (cdr definitions) names))))

(defun read-executable-events (forms permissive upgrades acc)
  (if (atom forms)
      acc
    (let* ((form (car forms)) (head (car form)) (definitions (cddr form)))
      (cond ((equal head "set-bogus-mutual-recursion-ok")
             (read-executable-events (cdr forms) (not (equal (cadr form) *nil-name*)) upgrades acc))
            ((equal head "verify-termination")
             (if (assoc-equal (cdr form) upgrades)
                 (read-executable-events (cdr forms) permissive upgrades acc)
               (compiler-error "No matching initial-world function to reclassify: ~x0." form)))
            ((equal head "fieldless-stobj")
             (read-executable-events (cdr forms) permissive upgrades
                                     (cons (cons "define" (cdr form)) acc)))
            ((and (equal head "define") (consp (cdr definitions)) (not permissive)
                  (not (read-clique-callers-p definitions (strip-cars definitions))))
             (compiler-error "A member of MUTUAL-RECURSION calls none of its functions: ~x0."
                             (strip-cars definitions)))
            (t (read-executable-events (cdr forms) permissive upgrades (cons form acc)))))))

(defun read-program (s)
  (let ((n (length s)))
    (read-executable-events (reverse-onto (read-forms s 0 n nil nil t n) nil) nil nil nil)))

(defun read-startup (s)
  (let ((n (length s)))
    (read-executable-events
     (reverse-onto (read-forms s 0 n nil nil '(nil nil nil t) n) nil) t nil nil)))

(defun read-startup-hidden (packages all-packages)
  (if (atom packages)
      nil
    (let ((name (cadar packages))
          (rest (read-startup-hidden (cdr packages) all-packages)))
      (if (and (equal (caar packages) "hidden-package")
               (not (read-visible-package name all-packages)))
          (cons (package-prefix (decode-part name 0 (length name))) rest)
        rest))))

(defun read-startup-upgrades (forms)
  (cond ((atom forms) nil)
        ((equal (caar forms) "startup-upgrades") (cdar forms))
        (t (read-startup-upgrades (cdr forms)))))

(defun read-program-with-world (s startup-packages startup-upgrades)
  (let ((n (length s))
        (terms (list* nil nil (read-startup-hidden startup-packages startup-packages)
                      nil startup-packages)))
    (read-executable-events (reverse-onto (read-forms s 0 n nil nil terms n) nil)
                            nil startup-upgrades nil)))
