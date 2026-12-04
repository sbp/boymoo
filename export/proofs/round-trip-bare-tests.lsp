; Check the hypotheses and compare the two readings on ACL2 data.

(in-package "ACL2")

(f-put-global 'rt-bare-startup-packages (global-val 'known-package-alist (w state)) state)
(ld "package.lsp" :ld-error-action :error)
(include-book "check"
              :uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)
(include-book "round-trip-native"
              :uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)
(include-book "round-trip-bare-text"
              :uncertified-okp nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)

(program)

(defconst *rt-bare-test-words*
  (append boymoo::*statement-words*
          (boymoo::word-table '("theorem" "reserve" "set-ignore-ok"
                                "set-irrelevant-formals-ok")
                              '(:theorem :reserve :set-ignore-ok
                                :set-irrelevant-formals-ok))))

(defun rt-bare-test-certificate (name entries)
  (cond ((endp entries) nil)
        ((equal name (caddr (car entries))) (cadddr (car entries)))
        (t (rt-bare-test-certificate name (cdr entries)))))

(defun rt-bare-test-certificates-p (names entries)
  (or (endp names)
      (and (equal (rt-bare-test-certificate (car names) entries)
                  '((:skipped-proofsp) (:axiomsp) (:ttags)))
           (rt-bare-test-certificates-p (cdr names) entries))))

(assert-event
 (rt-bare-test-certificates-p
  '("terms" "rules" "admit" "check" "round-trip-bare-lexical"
    "round-trip-bare-packages" "round-trip-bare-form" "round-trip-bare-text-scan"
    "round-trip-bare-text-print" "round-trip-bare-text")
  (global-val 'include-book-alist (w state))))
(value-triple (cw "~%ROUND-TRIP-OK bare-certificates~%"))

(defun rt-bare-test-guards-p (names wrld)
  (or (endp names)
      (and (eq (getpropc (car names) 'symbol-class nil wrld) :common-lisp-compliant)
           (rt-bare-test-guards-p (cdr names) wrld))))

(assert-event
 (rt-bare-test-guards-p
  '(bm-digit-charp bm-has-digit-p bm-only-dots-p bm-bare-name-p bm-bare-symbol-p
    bm-atom-in bm-obj-in bm-tail-in bm-args-in bm-form-in)
  (w state)))
(value-triple (cw "~%ROUND-TRIP-OK bare-printer-guards~%"))

; Use the checker's own package-record constructor with ACL2's declarations.
(defun rt-bare-test-package-table (entries reader-world)
  (if (consp entries)
      (let ((entry (car entries)))
        (rt-bare-test-package-table
         (cdr entries)
         (boymoo::declare-package
          (coerce (package-entry-name entry) 'list)
          (rt-datum-form (package-entry-imports entry))
          (package-entry-hidden-p entry) nil reader-world)))
    (boymoo::w-pkgs reader-world)))

(defun rt-bare-test-current-p (pkg entries pkgs)
  (and (find-non-hidden-package-entry pkg entries)
       (boymoo::guard-trie-p pkgs :package)
       (rt-visible-current-package-p pkg pkgs)
       (rt-current-package-imports-agree-p pkg pkgs)
       (boymoo::guard-current-package-p (rt-current-package pkg))
       (equal (boymoo::in-package-current (list :in-package pkg) pkgs)
              (rt-current-package pkg))))

(defun rt-bare-test-lookups-p (pkg word args pkgs)
  (and (rt-word-p word)
       (rt-word-admitted-p word *rt-bare-test-words*)
       (true-listp args)
       (rt-format-datum-p args)
       (or (null args)
           (and (rt-written-symbols-pass-index-p args pkgs)
                (rt-written-symbols-readable-in-p pkg args pkgs)))))

(defun rt-bare-test-parse (text pkgs cur)
  (boymoo::parse-form (coerce text 'list) *rt-bare-test-words* pkgs cur))

(defun rt-bare-test-form-p (pkg word args pkgs)
  (and (rt-bare-test-lookups-p pkg word args pkgs)
       (or (null args) (rt-declarations-cover-written-symbols-p args pkgs))
       (let ((expected
              (cons (cdr (boymoo::pair-of (coerce word 'list) *rt-bare-test-words*))
                    (rt-datum-form args))))
         (and (equal (rt-bare-test-parse (bm-form word args) pkgs nil) expected)
              (equal (rt-bare-test-parse (bm-form-in pkg word args) pkgs
                                         (rt-current-package pkg))
                     expected)))))

(defun rt-bare-test-name-cases-p (cases pkgs)
  (or (endp cases)
      (let* ((case (car cases))
             (symbol (intern-in-package-of-symbol (car case) (pkg-witness "ACL2")))
             (args (list symbol)))
        (and (equal (bm-form-in "ACL2" "reserve" args)
                    (concatenate 'string "(reserve " (cadr case) ")"))
             (rt-bare-test-form-p "ACL2" "reserve" args pkgs)
             (rt-bare-test-name-cases-p (cdr cases) pkgs)))))

(assert-event
 (let* ((entries (@ rt-bare-startup-packages))
        (pkgs (rt-bare-test-package-table entries (boymoo::initial-world)))
        (args (list nil t 'len 'car :len (cons 'car 'len) (list nil t)
                    0 -19 3/7 #C(-1/2 3/7) (code-char 255)
                    (coerce (list #\" #\\ #\Newline (code-char 128)) 'string)
                    (intern-in-package-of-symbol
                     (coerce (list #\; #\( #\Newline #\| #\\ (code-char 0)) 'string)
                     'len))))
   (and (rt-bare-test-current-p "ACL2" entries pkgs)
        (rt-bare-test-form-p "ACL2" "theorem" nil pkgs)
        (rt-bare-test-form-p "ACL2" "theorem" args pkgs)
        (equal (bm-form-in "ACL2" "theorem" (take 7 args))
               "(theorem NIL T LEN CAR KEYWORD::LEN (CAR . LEN) (NIL T))")
        (rt-bare-test-name-cases-p
         '(("" "||") ("abc" "|abc|") ("a|b\\c" "|a\\|b\\\\c|")
           ("1 A" "|1 A|") ("X1" "X1") ("A.B" "A.B") ("+" "+") ("-" "-")
           (".X" ".X") ("0" "ACL2::0") ("2/3" "ACL2::2/3") ("1+" "COMMON-LISP::1+")
           ("+5" "ACL2::+5") ("-FOO1" "ACL2::-FOO1") (".1" "ACL2::.1")
           ("^1" "ACL2::^1") ("_1" "ACL2::_1") ("." "ACL2::.") ("..." "ACL2::..."))
         pkgs))))
(value-triple (cw "~%ROUND-TRIP-OK bare-startup-world~%"))

; Missing or spurious imports fail the agreement check. A hidden
; record cannot be named by an in-package form.
(assert-event
 (let* ((entries (@ rt-bare-startup-packages))
        (pkgs (rt-bare-test-package-table entries (boymoo::initial-world)))
        (name (coerce "ACL2" 'list))
        (record (boymoo::trie-get name pkgs))
        (imports (boymoo::prec-imports record))
        (index (boymoo::prec-trie record))
        (missing (boymoo::trie-put
                  name (list imports (boymoo::trie-put '(#\N #\I #\L) nil index) nil nil)
                  pkgs))
        (extra (boymoo::trie-put
                name (list imports
                           (boymoo::trie-put '(#\L #\E #\N) (list (rt-datum-form :len)) index)
                           nil nil)
                pkgs))
        (hidden (boymoo::trie-put name (list imports index t nil) pkgs)))
   (and (not (rt-current-package-imports-agree-p "ACL2" missing))
        (not (rt-current-package-imports-agree-p "ACL2" extra))
        (not (rt-visible-current-package-p "ACL2" hidden))
        (not (boymoo::in-package-current '(:in-package "ACL2") hidden))
        (not (rt-written-symbols-readable-in-p "ACL2" (list nil) missing))
        (equal (rt-bare-test-parse (bm-form-in "ACL2" "reserve" (list nil))
                                   missing (rt-current-package "ACL2"))
               '(:reserve boymoo::|ACL2::NIL|))
        (equal (rt-bare-test-parse (bm-form "reserve" (list nil)) missing nil)
               '(:reserve nil))
        (rt-bare-test-form-p "ACL2" "reserve" (list 'car) extra))))
(value-triple (cw "~%ROUND-TRIP-OK bare-package-lookups~%"))

; The checker finds the forms in a text and carries the current package.
(assert-event
 (let* ((pkgs (rt-bare-test-package-table (@ rt-bare-startup-packages)
                                         (boymoo::initial-world)))
        (words (acons (coerce "in-package-more" 'list) :following-word
                      *rt-bare-test-words*))
        (nl (string #\Newline))
        (args (list (cons 'car (intern-in-package-of-symbol
                               (coerce (list #\) #\; #\Newline) 'string) 'len))))
        (input (list (list "theorem" args) (list "in-package-more" (list 'len))))
        (text (rt-printed-acl2-text input))
        (forms (boymoo::text-forms text))
        (first (boymoo::next-form forms words pkgs nil))
        (second (boymoo::next-form (cadr first) words pkgs (cddr first))))
   (and (rt-acl2-text-inputs-p input words pkgs)
        (equal text (concatenate 'string "(in-package \"ACL2\")" nl
                                  (bm-form-in "ACL2" "theorem" args) nl
                                  (bm-form-in "ACL2" "in-package-more" (list 'len)) nl))
        (equal (car first) (cons :theorem (rt-datum-form args)))
        (equal (car second) (cons :following-word (rt-datum-form (list 'len))))
        (equal (cddr second) (rt-current-package "ACL2"))
        (null (cadr second))
        (equal (rt-read-split-text forms words pkgs nil)
               (rt-printed-text-results input words))
        (null (rt-read-split-text (boymoo::text-forms (rt-printed-acl2-text nil))
                                  words pkgs nil)))))
(value-triple (cw "~%ROUND-TRIP-OK bare-in-package-text~%"))

(defun rt-bare-test-word-for-tag (tag words)
  (cond ((endp words) nil)
        ((equal tag (cdar words)) (coerce (caar words) 'string))
        (t (rt-bare-test-word-for-tag tag (cdr words)))))

; The package compatibility test and successful reading of the
; canonical spelling supply the declaration condition by
; rt-accepted-form-with-compatible-packages-reads-back.
(defun rt-bare-test-export-forms (forms pkgs source-current print-current count)
  (if (boymoo::forms-remain-p forms pkgs)
      (let* ((step (boymoo::next-form forms *rt-bare-test-words* pkgs source-current))
             (source (car step)))
        (if source
            (let ((word (rt-bare-test-word-for-tag (car source) *rt-bare-test-words*))
                  (args (rt-native-datum (cdr source))))
              (if (and (rt-bare-test-lookups-p "ACL2" word args pkgs)
                       (equal (rt-datum-form args) (cdr source))
                       (equal (rt-bare-test-parse (bm-form word args) pkgs nil) source)
                       (equal (rt-bare-test-parse (bm-form-in "ACL2" word args) pkgs print-current)
                              source))
                  (rt-bare-test-export-forms
                   (cadr step) pkgs (cddr step) print-current (1+ count))
                (list :reprint (1+ count) word)))
          (list :source (1+ count))))
    count))

(defun rt-bare-test-export-file (file entries state)
  (declare (xargs :stobjs state))
  (let ((text (read-file-into-string file))
        (pkgs (rt-bare-test-package-table entries (boymoo::initial-world))))
    (if (and (stringp text)
             (rt-bare-test-current-p "ACL2" entries pkgs)
             (not (boymoo::pair-of nil *rt-bare-test-words*))
             (rt-compatible-package-table-p pkgs))
        (rt-bare-test-export-forms (boymoo::text-forms text) pkgs nil
                                   (rt-current-package "ACL2") 0)
      :input)))

(assert-event
 (let* ((pkgs (rt-bare-test-package-table (@ rt-bare-startup-packages)
                                         (boymoo::initial-world)))
        (input (list (list "reserve" (list 'car)) (list "reserve" (list nil))))
        (cur (rt-current-package "ACL2"))
        (bare (boymoo::text-forms (rt-printed-acl2-text input)))
        (canonical (boymoo::text-forms
                    (concatenate 'string (bm-form "reserve" (list 'car))
                                 (string #\Newline) (bm-form "reserve" (list nil))))))
   (and (equal (rt-bare-test-export-forms bare pkgs nil cur 0) 2)
        (equal (rt-bare-test-export-forms canonical pkgs nil cur 0) 2))))
(value-triple (cw "~%ROUND-TRIP-OK bare-export-spellings~%"))

(assert-event
 (let ((file (@ rt-bare-library)))
   (or (not file)
       (let ((result (rt-bare-test-export-file file (@ rt-bare-startup-packages) state)))
         (prog2$ (cw "~%ROUND-TRIP-FORMS bare-library ~x0~%" result)
                 (posp result))))))
(value-triple (and (@ rt-bare-library) (cw "~%ROUND-TRIP-OK bare-library~%")))

; Test the ACL2 and SET current packages in a world with distributed books.
(include-book "arithmetic/rationals" :dir :system :uncertified-okp nil)
(include-book "std/osets/top" :dir :system :uncertified-okp nil)
(include-book "std/strings/pretty" :dir :system :uncertified-okp nil)

(assert-event
 (let* ((entries (global-val 'known-package-alist (w state)))
        (pkgs (rt-bare-test-package-table entries (boymoo::initial-world)))
        (args (list 'set::in (cons 'str::print-atom 'car)
                    (list (intern-in-package-of-symbol "A::B" 'str::print-atom)
                          #C(5/3 -4) #\Space))))
   (and (not (find-package-entry "SET" (@ rt-bare-startup-packages)))
        (rt-bare-test-current-p "ACL2" entries pkgs)
        (rt-bare-test-current-p "SET" entries pkgs)
        (rt-bare-test-form-p "ACL2" "theorem" args pkgs)
        (rt-bare-test-form-p "SET" "theorem" args pkgs)
        (equal (bm-form-in "SET" "theorem" (list 'set::in))
               "(theorem IN)"))))
(value-triple (cw "~%ROUND-TRIP-OK bare-world-with-books~%"))

(assert-event
 (let ((file (@ rt-bare-book)))
   (or (not file)
       (let ((result (rt-bare-test-export-file
                      file (global-val 'known-package-alist (w state)) state)))
         (prog2$ (cw "~%ROUND-TRIP-FORMS bare-book ~x0~%" result)
                 (posp result))))))
(value-triple (and (@ rt-bare-book) (cw "~%ROUND-TRIP-OK bare-book~%")))
