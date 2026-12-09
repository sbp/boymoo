; read.lisp: the reader of structured proof text.
;
; A structured proofs text is read as ACL2 reads ACL2 Light, for the
; subset of its syntax that the language has (structured/SPEC.md,
; section 3): whitespace and line comments; lists, without dotted
; tails; integers in decimal with an optional sign; strings with the
; escapes \" and \\; symbols, upper-cased, with a package written
; PKG::NAME and a keyword written :NAME; and 'X, read as (QUOTE X).
; Everything else that ACL2's reader would take differently is a syntax
; error: bars, backslashes outside strings, #, backquote and comma,
; dotted lists, and numbers other than integers. The text of macro
; definitions (structured/SPEC.md, section 4.1) is read in the same way,
; with backquote and comma too: `X is read as (:BACKQUOTE X . :END), ,X as
; (:COMMA X . :END) and ,@X as (:COMMA-AT X . :END). These are dotted
; lists, which the reader never makes from text, so that no datum of the
; text can be taken for them.
;
; Symbols are made in the checker's representation by K-INTERN, with the
; packages of the world. A bare symbol is read in the current package,
; which (in-package "PKG") sets for the forms after it and which is
; "ACL2" at the start.
;
; The reader gives each top-level form as an entry (DATUM . WHERE).
; WHERE records the byte offsets of the form's parts in the text: for an
; atom, its offset; for a list, (OFFSET . WHERES), WHERES being the
; WHEREs of its elements in order. Errors carry offsets, which errors.lisp
; turns into line numbers.

(in-package "BOYMOO-STRUCTURED")

(program)

; == Bytes ==

; The code of the byte at POS of TEXT, or -1 at END.
(defun rd-byte (text pos end)
  (if (< pos end) (char-code (char text pos)) -1))

; Whether byte B is whitespace: space, tab, line feed, page or return.
(defun rd-white-p (b)
  (if (equal b 32) t
    (if (equal b 10) t
      (if (equal b 9) t
        (if (equal b 13) t
          (equal b 12))))))

; Whether byte B ends a token: whitespace, a parenthesis, a quote,
; backquote, comma, string delimiter, comment or the end of the text.
(defun rd-terminator-p (b)
  (if (rd-white-p b) t
    (if (equal b 40) t
      (if (equal b 41) t
        (if (equal b 39) t
          (if (equal b 96) t
            (if (equal b 44) t
              (if (equal b 34) t
                (if (equal b 59) t
                  (equal b -1))))))))))

; The syntax error at WHERE with MESSAGE.
(defun rd-syntax (where message)
  (err-make :syntax where message nil))

; The upper-case form of the character C, for the letters a to z.
(defun rd-upcase (c)
  (let ((n (char-code c)))
    (if (and (<= 97 n) (<= n 122))
        (code-char (- n 32))
      c)))

; == Whitespace and comments ==

; The offset of the line feed that ends the line at POS, or END.
(defun rd-line-end (text pos end)
  (if (< pos end)
      (if (equal (char-code (char text pos)) 10)
          pos
        (rd-line-end text (+ pos 1) end))
    end))

; The offset of the first byte at or after POS that is neither
; whitespace nor in a line comment.
(defun rd-skip (text pos end)
  (let ((b (rd-byte text pos end)))
    (if (rd-white-p b)
        (rd-skip text (+ pos 1) end)
      (if (equal b 59)
          (rd-skip text (rd-line-end text pos end) end)
        pos))))

; == Tokens ==

; The characters of the token from POS, upper-cased, after ACC in
; reverse order: (MV ERROR CHARS STOP).
(defun rd-token-chars (text pos end acc)
  (let ((b (rd-byte text pos end)))
    (cond ((rd-terminator-p b) (mv nil (revappend acc nil) pos))
          ((if (equal b 124) t (equal b 92))
           (mv (rd-syntax pos "bars and backslashes in symbols are not part of the language")
               nil pos))
          (t (rd-token-chars text (+ pos 1) end
                             (cons (rd-upcase (char text pos)) acc))))))

; Whether C is a decimal digit.
(defun rd-digit-p (c)
  (and (<= 48 (char-code c)) (<= (char-code c) 57)))

; The run of decimal digits at the start of CS added to VALUE:
; (MV VALUE COUNT REST), COUNT being the number of digits.
(defun rd-digit-run (cs value count)
  (if (and (consp cs) (rd-digit-p (car cs)))
      (rd-digit-run (cdr cs)
                    (+ (* 10 value) (- (char-code (car cs)) 48))
                    (+ count 1))
    (mv value count cs)))

; The token CS as a number: (MV KIND VALUE), KIND being :INTEGER for an
; integer in decimal with an optional sign, :OTHER for a spelling that
; ACL2 reads as another number (a ratio or a decimal point after the
; digits), and NIL for a symbol.
(defun rd-number (cs)
  (let* ((sign (if (consp cs)
                   (cond ((equal (car cs) #\-) -1)
                         ((equal (car cs) #\+) 1)
                         (t nil))
                 nil))
         (digits (if sign (cdr cs) cs)))
    (mv-let (value count rest)
      (rd-digit-run digits 0 0)
      (cond ((equal count 0) (mv nil nil))
            ((endp rest) (mv :integer (* (if sign sign 1) value)))
            ((if (equal (car rest) #\/) t (equal (car rest) #\.))
             (mv :other nil))
            (t (mv nil nil))))))

; == Symbols ==

; The characters of CS before the first colon, in reverse order after
; BEFORE, those after the colon or the pair of colons, and the number of
; colons: (MV BEFORE AFTER COLONS), COLONS being 0 when there is none.
(defun rd-colon-split (cs before)
  (if (endp cs)
      (mv before nil 0)
    (if (equal (car cs) #\:)
        (if (and (consp (cdr cs)) (equal (car (cdr cs)) #\:))
            (mv before (cdr (cdr cs)) 2)
          (mv before (cdr cs) 1))
      (rd-colon-split (cdr cs) (cons (car cs) before)))))

; Whether WORLD declares the package named PKG.
(defun rd-package-p (pkg world)
  (if (boymoo-checker::find-package pkg (boymoo-checker::world-packages world))
      t
    nil))

; The error for a package that WORLD does not declare.
(defun rd-no-package (pkg where)
  (err-make :name where (concatenate 'string "no package is named " pkg) nil))

; The symbol NAME of package PKG: (MV ERROR SYMBOL).
(defun rd-intern (name pkg world where)
  (cond ((equal name "")
         (mv (rd-syntax where "a symbol needs a name") nil))
        ((rd-package-p pkg world) (mv nil (k-intern name pkg world)))
        (t (mv (rd-no-package pkg where) nil))))

; The symbol that the token CS names, a bare one in package PKG.
(defun rd-symbol (cs pkg world where)
  (mv-let (before after colons)
    (rd-colon-split cs nil)
    (cond ((equal colons 0)
           (rd-intern (coerce cs 'string) pkg world where))
          ((member #\: after)
           (mv (rd-syntax where "a symbol has at most one package marker") nil))
          ((endp before)
           (rd-intern (coerce after 'string) "KEYWORD" world where))
          (t (rd-intern (coerce after 'string)
                        (coerce (revappend before nil) 'string)
                        world where)))))

; The integer or symbol of the token at POS: (MV ERROR DATUM WHERE STOP).
(defun rd-token (text pos end pkg world)
  (mv-let (err cs stop)
    (rd-token-chars text pos end nil)
    (if err
        (mv err nil nil stop)
      (mv-let (kind value)
        (rd-number cs)
        (cond ((equal kind :integer) (mv nil value pos stop))
              ((equal kind :other)
               (mv (rd-syntax pos "the only numbers of the language are integers in decimal")
                   nil nil stop))
              ((and (consp cs) (endp (cdr cs)) (equal (car cs) #\.))
               (mv (rd-syntax pos "dotted lists are not part of the language")
                   nil nil stop))
              (t (mv-let (err sym)
                   (rd-symbol cs pkg world pos)
                   (mv err sym pos stop))))))))

; == Data ==

(mutual-recursion

; The datum at or after POS, with symbols read in package PKG:
; (MV ERROR DATUM WHERE STOP). With BQ, backquote and comma are read.
(defun rd-datum (text pos end pkg world bq)
  (let* ((pos (rd-skip text pos end))
         (b (rd-byte text pos end)))
    (cond ((equal b 40)
           (rd-list text (+ pos 1) end pkg world pos nil nil bq))
          ((equal b 39)
           (mv-let (err d w stop)
             (rd-datum text (+ pos 1) end pkg world bq)
             (if err
                 (mv err nil nil stop)
               (mv nil (list 'quote d) (list pos pos w) stop))))
          ((and bq (if (equal b 96) t (equal b 44)))
           (let* ((at (and (equal b 44) (equal (rd-byte text (+ pos 1) end) 64)))
                  (head (cond ((equal b 96) :backquote) (at :comma-at) (t :comma))))
             (mv-let (err d w stop)
               (rd-datum text (+ pos (if at 2 1)) end pkg world bq)
               (if err
                   (mv err nil nil stop)
                 (mv nil (cons head (cons d :end)) (list pos pos w) stop)))))
          ((equal b 34)
           (let ((r (boymoo-checker::read-delimited-text text (+ pos 1) end 34)))
             (if r
                 (mv nil (car r) pos (cdr r))
               (mv (rd-syntax pos "a string is not closed, or has an escape other than \\\" and \\\\")
                   nil nil pos))))
          ((equal b 41)
           (mv (rd-syntax pos "a close parenthesis without an open one")
               nil nil pos))
          ((equal b -1)
           (mv (rd-syntax pos "the text ends where a form should begin")
               nil nil pos))
          ((equal b 35)
           (mv (rd-syntax pos "# is not part of the language") nil nil pos))
          ((if (equal b 96) t (equal b 44))
           (mv (rd-syntax pos "backquote and comma are not part of the language")
               nil nil pos))
          (t (rd-token text pos end pkg world)))))

; The rest of the list that opened at START, after the elements ITEMS
; and their WHEREs WHERES, both in reverse order.
(defun rd-list (text pos end pkg world start items wheres bq)
  (let* ((pos (rd-skip text pos end))
         (b (rd-byte text pos end)))
    (cond ((equal b 41)
           (mv nil (revappend items nil) (cons start (revappend wheres nil))
               (+ pos 1)))
          ((equal b -1)
           (mv (rd-syntax start "a list is not closed") nil nil pos))
          (t
           (mv-let (err d w stop)
             (rd-datum text pos end pkg world bq)
             (if err
                 (mv err nil nil stop)
               (rd-list text stop end pkg world start
                        (cons d items) (cons w wheres) bq)))))))
)

; == Forms ==

; Whether X is a symbol other than NIL whose name is NAME, in any
; package.
(defun rd-named-p (x name)
  (if (symbolp x)
      (if x (equal (k-symbol-name x) name) nil)
    nil))

; The package that the form D makes current, after which PKG was:
; (MV ERROR PACKAGE).
(defun rd-next-package (d pkg world where)
  (if (and (consp d) (rd-named-p (car d) "IN-PACKAGE"))
      (if (and (consp (cdr d)) (stringp (car (cdr d))) (endp (cdr (cdr d))))
          (if (rd-package-p (car (cdr d)) world)
              (mv nil (car (cdr d)))
            (mv (rd-no-package (car (cdr d)) where) pkg))
        (mv (rd-syntax where "the form is (in-package \"PKG\")") pkg))
    (mv nil pkg)))

; The entries of the forms from POS, after the entries ACC in reverse
; order: (MV ERROR ENTRIES). Reading stops at the first error.
(defun rd-forms (text pos end pkg world acc bq)
  (let ((pos (rd-skip text pos end)))
    (if (< pos end)
        (mv-let (err d w stop)
          (rd-datum text pos end pkg world bq)
          (if err
              (mv err (revappend acc nil))
            (mv-let (err next)
              (rd-next-package d pkg world pos)
              (if err
                  (mv err (revappend acc nil))
                (rd-forms text stop end next world
                          (cons (cons d w) acc) bq)))))
      (mv nil (revappend acc nil)))))

; The entries (DATUM . WHERE) of the structured text TEXT[START, END),
; read with the packages of WORLD: (MV ERROR ENTRIES). On an error,
; ENTRIES holds the forms read before it.
(defun rd-text (text start end world)
  (rd-forms text start end "ACL2" world nil nil))

; The position of the next line of TEXT, from POS, that begins with an
; open parenthesis, or END.
(defun rd-next-form-line (text pos end)
  (cond ((<= end pos) end)
        ((and (equal (rd-byte text pos end) 40)
              (equal (rd-byte text (- pos 1) end) 10))
         pos)
        (t (rd-next-form-line text (+ pos 1) end))))

; The entries of the macro definitions from POS, read with backquote and
; comma, after the entries ACC in reverse order. A form that cannot be
; read is passed over, from where it begins to the next line that begins
; with an open parenthesis, so that one definition the language cannot
; read hides no other (structured/SPEC.md, section 4.1).
(defun rd-macro-forms (text pos end pkg world acc)
  (let ((pos (rd-skip text pos end)))
    (if (< pos end)
        (mv-let (err d w stop)
          (rd-datum text pos end pkg world t)
          (if err
              (rd-macro-forms text (rd-next-form-line text (+ pos 1) end) end pkg world acc)
            (mv-let (err next)
              (rd-next-package d pkg world pos)
              (rd-macro-forms text stop end (if err pkg next) world
                              (cons (cons d w) acc)))))
      (revappend acc nil))))

; The entries of the macro definitions TEXT[START, END): (MV NIL ENTRIES).
(defun rd-macro-text (text start end world)
  (mv nil (rd-macro-forms text start end "ACL2" world nil)))
