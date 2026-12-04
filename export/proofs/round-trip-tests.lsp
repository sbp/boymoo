; These tests use the package declarations in the ACL2 session's world.

(in-package "ACL2")

(f-put-global 'rt-startup-packages (global-val 'known-package-alist (w state)) state)
(ld "package.lsp" :ld-error-action :error)
(include-book "core"
              :uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)
(include-book "round-trip-native"
              :uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)

; ACL2 records the annotations of the certificates it reads on inclusion.
(defun rt-test-book-annotations (name entries)
  (cond ((endp entries) nil)
        ((equal name (caddr (car entries))) (cadddr (car entries)))
        (t (rt-test-book-annotations name (cdr entries)))))

(defun rt-test-certificates-p (names entries)
  (if (endp names)
      t
    (and (equal (rt-test-book-annotations (car names) entries)
                '((:skipped-proofsp) (:axiomsp) (:ttags)))
         (rt-test-certificates-p (cdr names) entries))))

(assert-event
 (rt-test-certificates-p
  '("canon" "core" "base" "read" "round-trip-text" "round-trip-numbers"
    "round-trip-symbols" "round-trip-atoms" "round-trip" "round-trip-lexical"
    "round-trip-packages" "round-trip-converse" "round-trip-native")
  (global-val 'include-book-alist (w state))))
(value-triple (cw "~%ROUND-TRIP-OK certificates~%"))

(defun rt-test-guards-p (names wrld)
  (if (endp names)
      t
    (and (eq (getpropc (car names) 'symbol-class nil wrld)
             :common-lisp-compliant)
         (rt-test-guards-p (cdr names) wrld))))

(assert-event
 (rt-test-guards-p
  '(bm-plain-charp bm-all-plain bm-escaped bm-part bm-nat bm-int
    bm-rat bm-obj bm-tail bm-args bm-form)
  (w state)))
(value-triple (cw "~%ROUND-TRIP-OK printer-guards~%"))

; Convert each package declaration to the reader's package record, with
; its imports in reader form and indexed by their names.
(defun rt-test-import-index (imports index)
  (if (consp imports)
      (rt-test-import-index (cdr imports)
                            (boymoo::trie-put
                             (coerce (symbol-name (car imports)) 'list)
                             (list (rt-datum-form (car imports)))
                             index))
    index))

(defun rt-test-package-table (entries)
  (if (consp entries)
      (let* ((entry (car entries))
             (imports (package-entry-imports entry))
             (record (list (rt-datum-form imports)
                           (rt-test-import-index imports nil)
                           (package-entry-hidden-p entry)
                           nil)))
        (boymoo::trie-put (coerce (package-entry-name entry) 'list)
                          record
                          (rt-test-package-table (cdr entries))))
    nil))

(defconst *rt-test-words*
  (list (cons (coerce "theorem" 'list) :theorem)
        (cons (coerce "hidden-package" 'list) :hidden-package)
        (cons (coerce "reserve" 'list) :reserve)))

(defun rt-test-form (word args pkgs)
  (and (rt-word-p word)
       (rt-word-admitted-p word *rt-test-words*)
       (true-listp args)
       (rt-format-datum-p args)
       (or (null args) (rt-declarations-cover-written-symbols-p args pkgs))
       (or (null args) (rt-written-symbols-pass-index-p args pkgs))
       (let* ((text (coerce (bm-form word args) 'list))
              (read (boymoo::parse-form text *rt-test-words* pkgs nil))
              (read-args (cdr read)))
         (and (equal read (cons (cdr (boymoo::pair-of
                                       (coerce word 'list) *rt-test-words*))
                               (rt-datum-form args)))
              (equal (rt-form-word text) word)
              (rt-reader-list-in-table-p read-args pkgs)
              (rt-native-names-p read-args)
              (equal (rt-native-datum read-args) args)))))

; At startup, check every hypothesis on the native data of a form,
; and check equality and inequality of pairs in the datum domain.
(assert-event
 (let* ((pkgs (rt-test-package-table (@ rt-startup-packages)))
        (empty-name (intern-in-package-of-symbol "" 'len))
        (quoted-name (intern-in-package-of-symbol
                      (coerce (list #\| #\: #\\ (code-char 255)) 'string) 'len))
        (args (list 0 -19 3/7 #C(-1/2 3/7) (code-char 255)
                    (coerce (list #\" #\\ #\Newline (code-char 128)) 'string)
                    (list nil t 'len) (cons 17 quoted-name)
                    empty-name 'car))
        (other (cons 1 (cdr args))))
   (and (not (boymoo::pair-of nil *rt-test-words*))
        (rt-compatible-package-table-p pkgs)
        (rt-test-form "theorem" nil pkgs)
        (rt-test-form "theorem" args pkgs)
        (rt-test-form "hidden-package" (list "EXAMPLE" (list 'len)) pkgs)
        (rt-format-datum-p other)
        (equal (rt-datum-form args) (rt-datum-form (append args nil)))
        (not (equal (rt-datum-form args) (rt-datum-form other)))
        (not (equal (rt-datum-form 'len) (rt-datum-form 'car)))
        (equal (rt-datum-form 'car) 'boymoo::|COMMON-LISP::CAR|)
        (not (rt-declared-symbol-p "ACL2" "CAR" pkgs))
        (not (rt-symbol-passes-index-p "ACL2" "CAR" pkgs))
        (not (rt-declared-symbol-p "" "NIL" pkgs)))))
(value-triple (cw "~%ROUND-TRIP-OK startup-world~%"))

; The printer writes the text of one form, from its opening parenthesis
; to its closing one; the file writer's line feed after it is whitespace
; between forms, which the form does not hold.
(assert-event
 (let ((cs (coerce (bm-form "theorem" nil) 'list)))
   (and (equal (bm-form "theorem" nil) "(theorem)")
        (equal (boymoo::parse-form cs *rt-test-words* nil nil) '(:theorem))
        (not (boymoo::parse-form (append cs '(#\Newline)) *rt-test-words* nil nil)))))
(value-triple (cw "~%ROUND-TRIP-OK whole-form~%"))

; A form laid out with runs of whitespace and comments reads as the same
; word and data as the printer's text of those data.
(assert-event
 (let* ((pkgs (rt-test-package-table (@ rt-startup-packages)))
        (args (list (list 1 'car "a;b") (cons 2 3)))
        (printed (coerce (bm-form "theorem" args) 'list))
        (laid-out (coerce (concatenate 'string
                                       "(theorem   (1" (string #\Newline)
                                       "  COMMON-LISP::CAR ; a note" (string #\Newline)
                                       " \"a;b\")" (string #\Newline)
                                       "  (2  .  3))")
                          'list)))
   (and (equal (boymoo::parse-form laid-out *rt-test-words* pkgs nil)
               (boymoo::parse-form printed *rt-test-words* pkgs nil))
        (equal (boymoo::parse-form printed *rt-test-words* pkgs nil)
               (cons :theorem (rt-datum-form args))))))
(value-triple (cw "~%ROUND-TRIP-OK layout~%"))

; Empty keys can be supplied to the parser directly. Format words and
; package declarations have nonempty names.
(assert-event
 (let* ((empty-words (list (cons nil :theorem)))
        (empty-pkgs (boymoo::trie-put nil (list nil nil nil nil) nil))
        (empty-word '(#\( #\)))
        (empty-package (coerce "(theorem ||::X)" 'list)))
   (and (not (rt-word-p (rt-form-word empty-word)))
        (equal (boymoo::parse-form empty-word empty-words nil nil) '(:theorem))
        (equal (boymoo::parse-form empty-package *rt-test-words* empty-pkgs nil)
               '(:theorem boymoo::|\|\|::X|))
        (not (rt-native-names-p '(boymoo::|\|\|::X|)))
        (not (rt-compatible-package-table-p empty-pkgs)))))
(value-triple (cw "~%ROUND-TRIP-OK empty-table-keys~%"))

(defun rt-test-refuses-forms-p (forms pkgs)
  (if (consp forms)
      (and (not (boymoo::parse-form (coerce (car forms) 'list) *rt-test-words* pkgs nil))
           (rt-test-refuses-forms-p (cdr forms) pkgs))
    t))

(assert-event
 (rt-test-refuses-forms-p
  '("(theorem -0)" "(theorem 01)" "(theorem 2/4)" "(theorem #C(3 0))"
    "(theorem \"\\41\")" "(theorem \"\\q\")" "(theorem #\\41)"
    "(theorem |ACL2|::LEN)" "(theorem ())"
    "(theorem (1 . COMMON-LISP::NIL))" "(theorem (1 . (2)))" "(theorem ( 1))"
    "(theorem 1 )" "(theorem #C(1  2))" "(theorem LEN)" "(theorem .)")
  (rt-test-package-table (@ rt-startup-packages))))
(value-triple (cw "~%ROUND-TRIP-OK noncanonical-text~%"))

; The ACL2 declaration imports NIL and CAR. The two qualified names
; belong to COMMON-LISP, so both spellings with prefix ACL2 are refused.
(assert-event
 (let* ((pkgs (rt-test-package-table (@ rt-startup-packages)))
        (record (boymoo::trie-get (coerce "ACL2" 'list) pkgs)))
   (and (rt-package-index-of-its-imports-p "ACL2" pkgs)
        (equal (boymoo::trie-get (coerce "NIL" 'list) (boymoo::prec-trie record))
               (list nil))
        (not (rt-declared-symbol-p "ACL2" "NIL" pkgs))
        (not (rt-symbol-passes-index-p "ACL2" "NIL" pkgs))
        (rt-test-refuses-forms-p '("(theorem ACL2::NIL)" "(theorem ACL2::CAR)") pkgs)
        (rt-test-form "theorem" (list :nil nil 'car) pkgs))))
(value-triple (cw "~%ROUND-TRIP-OK acl2-package-imports~%"))

; A declaration in the reader's table can differ from the ACL2 package
; of the same name. This declaration has an empty import index.
(assert-event
 (let* ((pkgs (boymoo::trie-put (coerce "BOYMOO" 'list) (list nil nil nil nil) nil))
        (text (coerce "(reserve BOYMOO::CAR)" 'list))
        (read (boymoo::parse-form text *rt-test-words* pkgs nil)))
   (and (rt-package-index-of-its-imports-p "BOYMOO" pkgs)
        (equal read '(:reserve boymoo::|BOYMOO::CAR|))
        (equal (rt-native-symbol "BOYMOO" "CAR") 'car)
        (not (rt-native-names-p (cdr read)))
        (not (rt-compatible-package-table-p pkgs)))))
(value-triple (cw "~%ROUND-TRIP-OK native-import-conflict~%"))

; These distributed books are listed in export/books.txt.
(include-book "arithmetic/rationals" :dir :system :uncertified-okp nil)
(include-book "std/osets/top" :dir :system :uncertified-okp nil)
(include-book "std/strings/pretty" :dir :system :uncertified-okp nil)

(assert-event
 (let* ((pkgs (rt-test-package-table (global-val 'known-package-alist (w state))))
        (args (list 'set::in (cons 'str::print-atom 'car)
                    (list (intern-in-package-of-symbol "A::B" 'str::print-atom)
                          #C(5/3 -4) #\Space))))
   (and (not (find-package-entry "SET" (@ rt-startup-packages)))
        (not (find-package-entry "STR" (@ rt-startup-packages)))
        (rt-compatible-package-table-p pkgs)
        (rt-test-form "theorem" args pkgs))))
(value-triple (cw "~%ROUND-TRIP-OK world-with-books~%"))

; The same owned name is readable in a visible package and is refused
; when the declaration is hidden or missing.
(assert-event
 (let* ((package (coerce "BM-HIDDEN" 'list))
        (imports (list 'boymoo::|COMMON-LISP::CAR|))
        (index (boymoo::trie-put (coerce "CAR" 'list) (list (car imports)) nil))
        (hidden (boymoo::trie-put package (list imports index t nil) nil))
        (visible (boymoo::trie-put package (list imports index nil nil) nil))
        (owned (coerce "(theorem BM-HIDDEN::FOO)" 'list))
        (imported (coerce "(theorem BM-HIDDEN::CAR)" 'list)))
   (and (equal (boymoo::parse-form owned *rt-test-words* visible nil)
               '(:theorem boymoo::|BM-HIDDEN::FOO|))
        (not (boymoo::parse-form owned *rt-test-words* nil nil))
        (not (boymoo::parse-form owned *rt-test-words* hidden nil))
        (not (boymoo::parse-form imported *rt-test-words* visible nil))
        (not (boymoo::parse-form imported *rt-test-words* hidden nil)))))
(value-triple (cw "~%ROUND-TRIP-OK hidden-reader-package~%"))
