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
; part, and a table from the text of each name part that P imports to the
; text of the symbol it imports. A bare symbol is a name part written
; alone. It means the symbol of that name that P imports, if there is
; one, and otherwise the symbol of that name in P. Its text is the text
; of that symbol, so that what follows the reader sees only symbols
; written with their packages.
(defun read-bare-symbol (part terms)
  (if (consp terms)
      (or (table-tree-get part (cdr terms))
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

(defun read-in-package (form forms)
  (let* ((text (cadr form))
         (package-statement (and (stringp text) (not (cddr form)) (equal (char text 0) #\")
                                 (read-visible-package text forms))))
    (if package-statement
        (cons (package-prefix (decode-part text 0 (length text)))
              (read-import-table (caddr package-statement) nil))
      (compiler-error "An in-package statement that names no visible package declared before it: ~x0."
                      form))))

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

; The first element of a form is its word, and the compiler's form
; (target linux) names its target by a word. Every other atom is a datum.
(defun read-token (s i j frames terms)
  (let ((frame (car frames)))
    (if (and (eq (car frame) :form)
             (or (not (cdr frame)) (equal (cdr frame) '("target"))))
        (subseq s i j)
      (read-atom s i j terms))))

; The list after COMMON-LISP::QUOTE in a term is a quoted datum, and so
; is every list inside it. None of them is a term.
(defun read-list-role (frames terms)
  (let* ((frame (car frames))
         (role (car frame))
         (items (cdr frame)))
    (cond ((not terms) nil)
          ((not frame) :form)
          ((eq role :term)
           (cond ((not items) :lambda)
                 ((and (equal (car items) *quote-name*) (not (cdr items))) :quote)
                 (t :term)))
          ((or (eq role :quote) (eq role :quoted)) :quoted)
          ((and (eq role :define-form) (consp (cdr items))) :definition)
          ((and (or (eq role :definition) (eq role :lambda))
                (consp (cdr items)))
           :term)
          (t nil))))

(defun read-push (item frames)
  (let ((role (if (and (eq (caar frames) :form) (not (cdar frames))
                       (equal item "define"))
                  :define-form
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

; A closed list: its elements in order, or, for a quoted datum, its
; canonical text, which is how the data builder finds the datum.
(defun read-item (frame)
  (let ((item (reverse-onto (cdr frame) nil)))
    (if (eq (car frame) :quote) (datum-text item) item)))

; Each open list holds its grammatical role and its elements in reverse
; order. The parser returns completed forms in reverse order, without
; the in-package statements. TERMS is NIL when the text is one datum,
; whose lists are not terms, and is otherwise the state of the reader of
; program text (read-bare-symbol).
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
                                    (if (read-in-package-p item terms) forms (cons item forms))
                                    (if (read-in-package-p item terms)
                                        (read-in-package item forms)
                                      terms)
                                    (- fuel 1))))))
                 ((consp frames)
                  (let ((j (token-end s i end)))
                    (read-forms s (read-after s j end t) end
                                (read-push (read-token s i j frames terms) frames)
                                forms terms (- fuel 1))))
                 (t (compiler-error "Expected a form at byte ~x0." i)))))))

(defun read-program (s)
  (let ((n (length s)))
    (read-forms s 0 n nil nil t n)))
