; Boymoo, the checker: the reader of spec/formats.md, sections 1 and 2.
;
; An input is a string, a sequence of forms with whitespace between them
; (check.lisp finds where each form begins and ends).  A form is read here
; from its opening parenthesis to its closing one, in one pass, with an
; explicit stack for the lists it holds, against the packages declared
; before it and the current package, and is refused unless it is a text of
; its word and data: whitespace only where the format allows it, each
; atom in the one text of spec/formats.md, section 2, or a bare symbol,
; and every symbol on it existing (spec/language.md, section 2).
;
; How a symbol is held.  The packages of an input are not packages of the
; runner, nor of ACL2 when the checker runs inside it.  So the symbol whose
; text is P::N is held as the symbol of the package BOYMOO whose name is
; that text, which is unique (spec/formats.md, section 2); and the symbols
; COMMON-LISP::NIL and COMMON-LISP::T are held as NIL and T themselves, so
; that lists end with NIL and the primitives that give T or NIL give the
; checker's own.  Two symbols of an input are the same exactly when the
; symbols that hold them are.  A bare symbol is held as the symbol it
; stands for, so a form with bare symbols reads as the same data as the
; form that writes each of them with its package.

(in-package "BOYMOO")

(include-book "base")

; ---------------------------------------------------------------------------
; Packages, as the reader needs them
;
; The table of packages is a trie from the characters of a package's name to
; its record: its imports, a trie from the characters of each import's name
; to the list of that import, whether it is hidden, and the statements that
; declared it.  The value in the trie of imports is a list, never NIL, so
; that an import held as NIL, COMMON-LISP::NIL, is found as present: a
; package that imports it has no symbol named NIL of its own.

(defmacro prec-imports (r) `(car ,r))
(defmacro prec-trie (r) `(car (cdr ,r)))
(defmacro prec-hidden (r) `(car (cdr (cdr ,r))))
(defmacro prec-statements (r) `(car (cdr (cdr (cdr ,r)))))

(defun guard-sized-clause-p (c)
  (declare (xargs :guard t))
  (and (consp c)
       (true-listp (car c))
       (guard-natural-list-p (cdr c))
       (equal (len (car c)) (len (cdr c)))))

(defun guard-name-record-p (entry)
  (declare (xargs :guard t))
  (and (true-listp entry)
       (equal (len entry) 3)
       (or (not (car entry)) (natp (car entry)))
       (or (not (cadr entry)) (guard-sized-clause-p (cadr entry)))
       (true-listp (caddr entry))))

(mutual-recursion
 (defun guard-trie-p (node kind)
   (declare (xargs :guard t :measure (acl2-count node)))
   (if (consp node)
       (and (guard-trie-value-p (car node) kind)
            (guard-trie-kids-p (cdr node) kind))
     (equal node nil)))

 (defun guard-trie-kids-p (kids kind)
   (declare (xargs :guard t :measure (acl2-count kids)))
   (if (consp kids)
       (and (consp (car kids))
            (characterp (car (car kids)))
            (guard-trie-p (cdr (car kids)) kind)
            (guard-trie-kids-p (cdr kids) kind))
     (equal kids nil)))

 (defun guard-trie-value-p (value kind)
   (declare (xargs :guard t :measure (acl2-count value)))
   (or (equal value nil)
       (case kind
         (:import
          (and (consp value) (symbolp (car value)) (equal (cdr value) nil)))
         (:package
          (and (consp value)
               (consp (cdr value))
               (true-listp value)
               (equal (len value) 4)
               (symbol-listp (prec-imports value))
               (guard-trie-p (prec-trie value) :import)
               (booleanp (prec-hidden value))
               (true-listp (prec-statements value))))
         (:name (guard-name-record-p value))
         (:special (equal value t))
         (otherwise nil)))))

(defconst *nil-text* (coerce "COMMON-LISP::NIL" 'list))
(defconst *t-text* (coerce "COMMON-LISP::T" 'list))

; The symbol that holds the symbol whose text is TEXT.
(defun text-symbol (text)
  (declare (xargs :guard (character-listp text)))
  (if (equal text *nil-text*)
      nil
    (if (equal text *t-text*)
        t
      (intern-in-package-of-symbol (coerce text 'string) 'boymoo))))

; The text of the symbol that S holds.
(defun sym-text (s)
  (declare (xargs :guard (symbolp s)))
  (if (equal s nil)
      *nil-text*
    (if (equal s t)
        *t-text*
      (coerce (symbol-name s) 'list))))

; ---------------------------------------------------------------------------
; Characters

; A plain character: A to Z, a digit, or one of -+*/<=>!?$%&_^~.@
(defun plain-char-p (c)
  (declare (xargs :guard t))
  (if (characterp c)
      (let ((n (char-code c)))
        (if (< n 65)
            (if (< n 48)
                (member-p n '(33 36 37 38 42 43 45 46 47))
              (if (< n 58) t (member-p n '(60 61 62 63 64))))
          (if (< n 91) t (member-p n '(94 95 126)))))
    nil))

(defun all-plain-p (cs)
  (declare (xargs :guard t))
  (if (consp cs)
      (if (plain-char-p (car cs)) (all-plain-p (cdr cs)) nil)
    t))

; A byte that may stand in a text outside its strings, parts between bars
; and characters, other than the line feed: from 32 to 126.
(defun text-char-p (c)
  (declare (xargs :guard t))
  (if (characterp c)
      (let ((n (char-code c)))
        (and (< 31 n) (< n 127)))
    nil))

; A character that begins whitespace: a space, a line feed, or the
; semicolon that begins a comment.
(defun space-char-p (c)
  (declare (xargs :guard t))
  (or (equal c #\Space) (equal c #\Newline) (equal c #\;)))

; ---------------------------------------------------------------------------
; Whitespace (spec/formats.md, section 1): a run of spaces, line feeds and
; comments.  A comment begins with a semicolon outside a string and outside
; bars, and runs up to the next line feed, which is whitespace too, or to
; the end of the text; each of its bytes is from 32 to 126.

; The rest of CS after the whitespace at its start; COMMENT says that CS
; begins inside a comment.  The whitespace ends at the first character
; that is not whitespace.  A byte of a comment that is not from 32 to 126
; ends it too: it is then the first character of the rest, and fails there,
; since no datum, word or parenthesis begins with it.
(defun skip-space (cs comment)
  (declare (xargs :guard t))
  (if (consp cs)
      (let ((c (car cs)))
        (if comment
            (if (equal c #\Newline)
                (skip-space (cdr cs) nil)
              (if (text-char-p c) (skip-space (cdr cs) t) cs))
          (if (if (equal c #\Space) t (equal c #\Newline))
              (skip-space (cdr cs) nil)
            (if (equal c #\;) (skip-space (cdr cs) t) cs))))
    cs))

; ---------------------------------------------------------------------------
; Runs, quoted text and the parts of symbols
;
; Each function below returns NIL if the text is refused, and otherwise a
; cons whose last cdr is the rest of the form.

; The longest run of plain characters at the start of CS: (RUN . REST),
; RUN reversed onto ACC.
(defun lex-plain (cs acc)
  (declare (xargs :guard t))
  (if (and (consp cs) (plain-char-p (car cs)))
      (lex-plain (cdr cs) (cons (car cs) acc))
    (cons acc cs)))

; The text after an opening quote CLOSE, a double quote or a bar, up to and
; with the closing one: (DEC RAW . REST), where DEC is the characters
; written and RAW their text, both reversed onto what was given.  CLOSE is
; written as a backslash and CLOSE, the backslash as two backslashes, and
; every other character, of any code from 0 to 255, as itself; a backslash
; followed by anything else is refused.
(defun lex-quoted (cs close dec raw)
  (declare (xargs :guard (characterp close)))
  (if (consp cs)
      (let ((c (car cs)))
        (if (equal c close)
            (cons dec (cons raw (cdr cs)))
          (if (equal c #\\)
              (if (and (consp (cdr cs))
                       (or (equal (car (cdr cs)) close)
                           (equal (car (cdr cs)) #\\)))
                  (lex-quoted (cdr (cdr cs)) close
                              (cons (car (cdr cs)) dec)
                              (cons (car (cdr cs)) (cons c raw)))
                nil)
            (if (characterp c)
                (lex-quoted (cdr cs) close (cons c dec) (cons c raw))
              nil))))
    nil))

; A part of a symbol, its package name or its name: a run of plain
; characters that is not empty, or a text between bars that could not be
; written plain.  The result is (DEC RAW . REST), with DEC the characters
; of the part and RAW its text.
(defun lex-part (cs)
  (declare (xargs :guard t
                  :verify-guards nil))
  (if (consp cs)
      (if (equal (car cs) #\|)
          (let ((r (lex-quoted (cdr cs) #\| nil nil)))
            (if r
                (let ((dec (rev (car r))))
                  (if (and (consp dec) (all-plain-p dec))
                      nil
                    (cons dec
                          (cons (cons #\| (rev-onto (car (cdr r)) (list #\|)))
                                (cdr (cdr r))))))
              nil))
        (let ((r (lex-plain cs nil)))
          (if (consp (car r))
              (let ((run (rev (car r))))
                (cons run (cons run (cdr r))))
            nil)))
    nil))

; After the package part P, a result of LEX-PART: the two colons, the name,
; and the symbol, which must exist.  The result is (SYMBOL . REST).
(defun lex-symbol-rest (p pkgs)
  (declare (xargs :guard (and (consp p)
                             (consp (cdr p))
                             (character-listp (car (cdr p)))
                             (true-listp (trie-get (car p) pkgs)))
                  :verify-guards nil))
  (let ((rest (cdr (cdr p))))
    (if (and (consp rest) (equal (car rest) #\:)
             (consp (cdr rest)) (equal (car (cdr rest)) #\:))
        (let ((n (lex-part (cdr (cdr rest)))))
          (if n
              (let ((rec (trie-get (car p) pkgs)))
                (if (and rec (not (prec-hidden rec))
                         (not (trie-get (car n) (prec-trie rec))))
                    (cons (text-symbol
                           (app (car (cdr p))
                                (cons #\: (cons #\: (car (cdr n))))))
                          (cdr (cdr n)))
                  nil))
            nil))
      nil)))

; A bare symbol: the name part P, a result of LEX-PART, without a package
; (spec/formats.md, section 2).  CUR is the current package: NIL when there
; is none, and otherwise (NAME . TEXT), the characters of the package's
; name and the text of that name as a part of a symbol.  The symbol is the
; one of that name that the package imports, if it imports one, and
; otherwise the one of that name in the package, which exists exactly when
; the package is declared.  With no current package, a bare symbol is
; refused.  The result is (SYMBOL . REST).
(defun lex-bare (p pkgs cur)
  (declare (xargs :guard (and (consp p)
                             (consp (cdr p))
                             (character-listp (car (cdr p)))
                             (or (equal cur nil)
                                 (and (consp cur)
                                      (character-listp (cdr cur))
                                      (true-listp (trie-get (car cur) pkgs)))))
                  :verify-guards nil))
  (if (consp cur)
      (let ((rec (trie-get (car cur) pkgs)))
        (if rec
            (let ((found (trie-get (car p) (prec-trie rec))))
              (cons (if found
                        (total-car found)
                      (text-symbol
                       (app (cdr cur) (cons #\: (cons #\: (car (cdr p)))))))
                    (cdr (cdr p))))
          nil))
    nil))

; ---------------------------------------------------------------------------
; Numbers

; The value of a run of digits after N, or NIL if a character is no digit.
(defun digits-value (cs n)
  (declare (xargs :guard (integerp n)))
  (if (consp cs)
      (if (characterp (car cs))
          (let ((c (char-code (car cs))))
            (if (and (< 47 c) (< c 58))
                (digits-value (cdr cs) (+ (* 10 n) (- c 48)))
              nil))
        nil)
    n))

; A positive number: a digit from 1 to 9, then digits.
(defun positive-value (cs)
  (declare (xargs :guard t))
  (if (and (consp cs) (not (equal (car cs) #\0)))
      (digits-value cs 0)
    nil))

; An integer: 0, a positive number, or - and a positive number.
(defun integer-value (cs)
  (declare (xargs :guard t))
  (if (equal cs '(#\0))
      0
    (if (and (consp cs) (equal (car cs) #\-))
        (let ((v (positive-value (cdr cs))))
          (if v (- v) nil))
      (positive-value cs))))

; (BEFORE . AFTER) at the first slash of CS, or (CS . :NONE).
(defun split-slash (cs acc)
  (declare (xargs :guard t))
  (if (consp cs)
      (if (equal (car cs) #\/)
          (cons (rev acc) (cdr cs))
        (split-slash (cdr cs) (cons (car cs) acc)))
    (cons (rev acc) :none)))

; The rational that a run of plain characters writes, in a list, or NIL.
; A fraction is an integer other than 0, a slash, and a positive number
; above 1, with no common factor: so its denominator in lowest terms is the
; one written, which the primitives compute without a division here.
(defun number-value (run)
  (declare (xargs :guard t
                  :verify-guards nil))
  (let ((s (split-slash run nil)))
    (if (equal (cdr s) :none)
        (let ((v (integer-value run)))
          (if v (list v) nil))
      (let ((num (integer-value (car s)))
            (den (positive-value (cdr s))))
        (if (and num den (not (equal num 0)) (< 1 den))
            (let ((q (* num (/ den))))
              (if (equal (denominator q) den) (list q) nil))
          nil)))))

; After #: a character, #\ and the character itself, of any code from 0
; to 255, after which must stand a space, a line feed, a semicolon or a
; closing parenthesis, which ends the atom; or a complex rational, #C( a
; rational, a space, a rational other than 0, and ).
(defun lex-sharp (cs)
  (declare (xargs :guard t
                  :verify-guards nil))
  (if (and (consp cs) (equal (car cs) #\\))
      (if (and (consp (cdr cs)) (characterp (car (cdr cs)))
               (consp (cdr (cdr cs)))
               (or (space-char-p (car (cdr (cdr cs))))
                   (equal (car (cdr (cdr cs))) #\))))
          (cons (car (cdr cs)) (cdr (cdr cs)))
        nil)
    (if (and (consp cs) (equal (car cs) #\C)
             (consp (cdr cs)) (equal (car (cdr cs)) #\())
        (let* ((r1 (lex-plain (cdr (cdr cs)) nil))
               (re (number-value (rev (car r1))))
               (rest1 (cdr r1)))
          (if (and re (consp rest1) (equal (car rest1) #\Space))
              (let* ((r2 (lex-plain (cdr rest1) nil))
                     (im (number-value (rev (car r2))))
                     (rest2 (cdr r2)))
                (if (and im (not (equal (car im) 0))
                         (consp rest2) (equal (car rest2) #\)))
                    (cons (complex (car re) (car im)) (cdr rest2))
                  nil))
            nil))
      nil)))

; A run of plain characters that is no number and yet no bare symbol: one
; that holds a digit and begins with a digit, +, -, ., ^ or _, or one made
; only of dots.  ACL2 reads some such runs as numbers other than the one
; their text would give here, refuses others, and leaves the rest to the
; Lisp under it; so they are refused, and a symbol of such a name is
; written with its package.
(defun digit-char-in-p (cs)
  (declare (xargs :guard t))
  (if (consp cs)
      (if (and (characterp (car cs))
               (< 47 (char-code (car cs))) (< (char-code (car cs)) 58))
          t
        (digit-char-in-p (cdr cs)))
    nil))

(defun dots-p (cs)
  (declare (xargs :guard t))
  (if (consp cs)
      (if (equal (car cs) #\.) (dots-p (cdr cs)) nil)
    t))

(defun number-like-p (run)
  (declare (xargs :guard t))
  (if (consp run)
      (if (dots-p run)
          t
        (and (digit-char-in-p run)
             (let ((c (car run)))
               (or (digit-char-in-p (list c))
                   (member-p c '(#\+ #\- #\. #\^ #\_))))))
    nil))

; ---------------------------------------------------------------------------
; Atoms
;
; The first character decides the kind: a double quote begins a string, #
; a character or a complex rational.  Anything else begins with a part of
; a symbol, a run of plain characters or a text between bars: if a colon
; follows the part, it is the package name of a symbol, after which two
; colons must stand; a run of plain characters that is the text of an
; integer or a fraction is that number; a run that NUMBER-LIKE-P holds is
; refused; and any other part is the name of a bare symbol, read with the
; current package CUR.  The result is (ATOM . REST).
(defun lex-atom (cs pkgs cur)
  (declare (xargs :guard (and (let ((p (lex-part cs)))
                               (or (not p) (true-listp (trie-get (car p) pkgs))))
                             (or (equal cur nil)
                                 (and (consp cur)
                                      (character-listp (cdr cur))
                                      (true-listp (trie-get (car cur) pkgs)))))
                  :verify-guards nil))
  (if (consp cs)
      (let ((c (car cs)))
        (if (equal c #\")
            (let ((r (lex-quoted (cdr cs) #\" nil nil)))
              (if r (cons (coerce (rev (car r)) 'string) (cdr (cdr r))) nil))
          (if (equal c #\#)
              (lex-sharp (cdr cs))
            (if (equal c #\|)
                (let ((p (lex-part cs)))
                  (if p
                      (if (and (consp (cdr (cdr p)))
                               (equal (car (cdr (cdr p))) #\:))
                          (lex-symbol-rest p pkgs)
                        (lex-bare p pkgs cur))
                    nil))
              (if (plain-char-p c)
                  (let ((r (lex-plain cs nil)))
                    (if (and (consp (cdr r)) (equal (car (cdr r)) #\:))
                        (let ((run (rev (car r))))
                          (lex-symbol-rest (cons run (cons run (cdr r))) pkgs))
                      (let ((v (number-value (rev (car r)))))
                        (if v
                            (cons (car v) (cdr r))
                          (let ((run (rev (car r))))
                            (if (number-like-p run)
                                nil
                              (lex-bare (cons run (cons run (cdr r))) pkgs cur)))))))
                nil)))))
    nil))

; ---------------------------------------------------------------------------
; That each step of the reader consumes characters, for the termination of
; the loop below.

(local
 (defthm len-cdr-shorter
   (implies (consp x) (< (len (cdr x)) (len x)))
   :rule-classes :linear))

(local
 (defthm lex-plain-shorter
   (<= (len (cdr (lex-plain cs acc))) (len cs))
   :rule-classes :linear))

(local
 (defthm lex-plain-shorter-strict
   (implies (and (consp cs) (plain-char-p (car cs)))
            (< (len (cdr (lex-plain cs acc))) (len cs)))
   :rule-classes :linear))

(local
 (defthm lex-quoted-shorter
   (implies (lex-quoted cs close dec raw)
            (< (len (cdr (cdr (lex-quoted cs close dec raw)))) (len cs)))
   :rule-classes :linear))

(local
 (defthm lex-part-shorter
   (implies (lex-part cs)
            (< (len (cdr (cdr (lex-part cs)))) (len cs)))
   :rule-classes :linear))

(local
 (defthm lex-symbol-rest-shorter
   (implies (lex-symbol-rest p pkgs)
            (< (len (cdr (lex-symbol-rest p pkgs))) (len (cdr (cdr p)))))
   :rule-classes :linear))

(local
 (defthm lex-sharp-shorter
   (implies (lex-sharp cs)
            (< (len (cdr (lex-sharp cs))) (len cs)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (disable number-value lex-plain rev)))))

(local
 (defthm lex-bare-shorter
   (implies (lex-bare p pkgs cur)
            (equal (cdr (lex-bare p pkgs cur)) (cdr (cdr p))))))

(local
 (defthm lex-atom-shorter
   (implies (lex-atom cs pkgs cur)
            (< (len (cdr (lex-atom cs pkgs cur))) (len cs)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (disable number-value lex-plain rev lex-quoted
                                       lex-part lex-symbol-rest lex-sharp
                                       lex-bare)))))

(local
 (defthm skip-space-shorter
   (<= (len (skip-space cs comment)) (len cs))
   :rule-classes :linear))

(local
 (defthm skip-space-shorter-strict
   (implies (and (consp cs) (space-char-p (car cs)))
            (< (len (skip-space cs nil)) (len cs)))
   :rule-classes :linear))

(local
 (defthm skip-space-after-dot-shorter
   (implies (and (consp cs) (space-char-p (car cs)))
            (< (len (skip-space (cdr (skip-space cs nil)) comment)) (len cs)))
   :rule-classes :linear
   :hints (("Goal" :use ((:instance skip-space-shorter
                                    (cs (cdr (skip-space cs nil))))
                         (:instance skip-space-shorter-strict))
            :do-not-induct t
            :in-theory (disable skip-space-shorter skip-space-shorter-strict
                                skip-space)))))

(local (in-theory (disable lex-atom skip-space space-char-p)))

; ---------------------------------------------------------------------------
; Forms

(defun guard-reader-frames-p (stack)
  (declare (xargs :guard t))
  (if (consp stack)
      (and (true-listp (car stack))
           (guard-reader-frames-p (cdr stack)))
    (equal stack nil)))

(defun guard-reader-stack-p (stack)
  (declare (xargs :guard t))
  (and (consp stack) (guard-reader-frames-p stack)))

; The current package of a reader: NIL, or the characters of a package's
; name and its text as a part of a symbol.
(defun guard-current-package-p (cur)
  (declare (xargs :guard t))
  (or (equal cur nil)
      (and (consp cur)
           (character-listp (car cur))
           (character-listp (cdr cur)))))

; A dot alone: a dot after which stands no plain character and no colon,
; so that it begins neither a longer run nor a package name.
(defun lone-dot-p (cs)
  (declare (xargs :guard t))
  (and (consp cs)
       (equal (car cs) #\.)
       (not (and (consp (cdr cs))
                 (or (plain-char-p (car (cdr cs)))
                     (equal (car (cdr cs)) #\:))))))

; The data of a form after its word.  STACK holds a frame for each list
; still open, the elements read so far in reverse, and last the frame of the
; form itself, which holds the word.  ELEM says that an element must come
; next, and so that whitespace has just been read or a list opened;
; otherwise an element or the word has just been read, after which come
; whitespace or a closing parenthesis.  The result is (ELEMENTS . REST) when
; the form closes, where REST is what follows its closing parenthesis.
;
; Inside a list, a dot alone that stands between whitespace after an
; element is the dot of a list whose last cdr is not NIL: an atom other
; than NIL follows it after whitespace, and then the closing parenthesis.
; Anywhere else, among them the data of the form itself, which are a true
; list, a dot alone is read as an atom, and refused as a run made only of
; dots (LEX-ATOM).
(defun parse-loop (cs stack elem pkgs cur)
  (declare (xargs :guard (and (guard-reader-stack-p stack)
                              (guard-trie-p pkgs :package)
                              (guard-current-package-p cur))
                  :verify-guards nil
                  :measure (len cs)
                  :hints (("Goal" :use ((:instance skip-space-shorter-strict))))))
  (if (consp cs)
      (if elem
          (if (equal (car cs) #\()
              (parse-loop (cdr cs) (cons nil stack) t pkgs cur)
            (let ((r (lex-atom cs pkgs cur)))
              (if r
                  (parse-loop (cdr r) (cons (cons (car r) (car stack)) (cdr stack))
                              nil pkgs cur)
                nil)))
        (if (equal (car cs) #\))
            (if (consp (cdr stack))
                (parse-loop (cdr cs)
                            (cons (cons (rev (car stack)) (car (cdr stack)))
                                  (cdr (cdr stack)))
                            nil pkgs cur)
              (cons (rev (car stack)) (cdr cs)))
          (if (space-char-p (car cs))
              (let ((rest (skip-space cs nil)))
                (if (and (consp (cdr stack)) (lone-dot-p rest))
                    (if (and (consp (cdr rest)) (space-char-p (car (cdr rest))))
                        (let ((r (lex-atom (skip-space (cdr rest) nil) pkgs cur)))
                          (if (and r (car r)
                                   (consp (cdr r)) (equal (car (cdr r)) #\)))
                              (parse-loop (cdr (cdr r))
                                          (cons (cons (rev-onto (car stack) (car r))
                                                      (car (cdr stack)))
                                                (cdr (cdr stack)))
                                          nil pkgs cur)
                            nil))
                      nil)
                  (parse-loop rest stack t pkgs cur)))
            nil)))
    nil))

; A word: one or more of the letters a to z and the hyphen.  The result is
; (WORD . REST), the word reversed onto ACC.
(defun lex-word (cs acc)
  (declare (xargs :guard t))
  (if (and (consp cs) (characterp (car cs))
           (let ((n (char-code (car cs))))
             (if (equal n 45) t (and (< 96 n) (< n 123)))))
      (lex-word (cdr cs) (cons (car cs) acc))
    (cons acc cs)))

; The form CS, its characters from its opening parenthesis to its closing
; one, as the list of its word and its data; or NIL if it is refused.
; WORDS is an association list from the characters of each word that may
; stand here to the keyword that names it.  CUR is the current package
; (above).
(defun parse-form (cs words pkgs cur)
  (declare (xargs :guard (and (guard-trie-p pkgs :package)
                              (guard-current-package-p cur))
                  :verify-guards nil))
  (if (and (consp cs) (equal (car cs) #\())
      (let* ((r (lex-word (cdr cs) nil))
             (w (pair-of (rev (car r)) words)))
        (if w
            (let ((p (parse-loop (cdr r) (list (list (cdr w))) nil pkgs cur)))
              (if (and p (equal (cdr p) nil)) (car p) nil))
          nil))
    nil))
