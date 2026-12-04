; Data from serialized events and trace records, read with ACL2's readtable.
; export/readback.lsp uses this reader to compare data with ACL2's world.
; checks/admission.py checks event admission in a fresh ACL2 session.
; Load the data reader from the root of the repository:
;
;   (ld "checks/acl2-read.lsp")
;
; (bm-acl2-read-text NAME) reads the file NAME.  It returns :missing if
; the file cannot be opened, and otherwise the list of the forms of the
; text, in order, each (WORD . DATA): WORD is the word of the form, a
; string, and DATA the list of its data.  If form N of the text cannot be
; read, the list ends with (:error N WHY KIND), WHY a string, and nothing
; after that form is read.  KIND is :UNDECLARED if the form names a package
; that no statement declares, :IMPORTS if it is a package statement whose
; imports hold two symbols of one name, and NIL for any other error.  A
; text with an error of the first two kinds breaks a rule that ACL2 keeps
; as well: a symbol exists only in a declared package (spec/language.md,
; section 2), and no two imports of a package have one name
; (spec/logic.md, section 6).  Forms are counted as spec/formats.md,
; section 1, counts them.  The statement (in-package "NAME") is not
; counted and is not in the list: it sets the current package for the rest
; of the text, as ACL2's IN-PACKAGE does, to a package that is declared and
; not hidden, and an error in it is an error of the form after it.
;
; (bm-acl2-read-terms NAME) reads the file NAME as a runner reads its
; standard input: a text of terms, each a datum, with in-package statements
; between them.  It returns the list of the terms, each read as the data of
; a form are, and ends it with (:error N WHY KIND) as above.
;
; How a form is read.  ACL2 reads with the reader of the Lisp under it,
; with ACL2's readtable, in the current package: READ-OBJECT does that, and
; then refuses any object that is not an object of ACL2's logic, a symbol
; of a package that ACL2 keeps hidden among them.  This reader obtains
; those symbols for data comparison when the package is available in
; the Lisp world. Calling the Lisp reader needs a trust tag.
;
; Each text begins with no current package.  The Lisp reader always has
; one, so a text is read at first in a package that ACL2 does not know and
; that imports nothing, and a symbol of that package, a bare symbol read
; before any in-package statement, is refused.  The word of a form is read
; as a symbol too; only its name is kept, in lower case.
;
; Packages.  A symbol in the data must be of a package that ACL2 knows, or
; of one that a package or hidden-package statement of a text read since
; the last (bm-acl2-read-reset) declares.  When such a statement declares a
; package that ACL2 does not know, the package is made in the Lisp under
; ACL2, with the imports that the statement lists and no others, as ACL2's
; DEFPKG makes a package, so that the forms after it are read as ACL2 reads
; them once the package exists.  (bm-acl2-read-reset) deletes every
; package so made.

(in-package "ACL2")

(program)

(defun bm-acl2-read-text (name)
  (declare (ignore name))
  :missing)

(defun bm-acl2-read-terms (name)
  (declare (ignore name))
  :missing)

(defun bm-acl2-read-reset ()
  nil)

(defttag :bm-acl2-read)

(progn!
 (set-raw-mode t)

 ; The packages made from statements, each (NAME . HIDDEN), latest first.
 (defvar *bm-acl2-read-made* nil)

 ; Each package, as a package of the Lisp, that a symbol of the data has
 ; been found to be allowed in, mapped to T.
 (defvar *bm-acl2-read-allowed* (make-hash-table :test 'eq))

 ; The package in which a text is read before its first in-package
 ; statement.
 (defun bm-acl2-read-no-package ()
   (or (find-package "BOYMOO-NO-CURRENT-PACKAGE")
       (make-package "BOYMOO-NO-CURRENT-PACKAGE" :use nil)))

 ; :OPEN or :HIDDEN for a package that ACL2 knows or that a statement
 ; declared, and NIL for any other.
 (defun bm-acl2-read-status (name)
   (let ((entry (find-package-entry
                 name
                 (global-val 'known-package-alist (w *the-live-state*))))
         (made (assoc-equal name *bm-acl2-read-made*)))
     (cond (entry (if (package-entry-hidden-p entry) :hidden :open))
           (made (if (cdr made) :hidden :open))
           (t nil))))

 ; A message of the Lisp, with every character whose code is not below
 ; 256 replaced by a question mark.
 (defun bm-acl2-read-chars (x)
   (map 'string
        (lambda (c) (if (< (char-code c) 256) c #\?))
        (format nil "~a" x)))

 ; The text of an error of the Lisp reader, without the stream it names.
 (defun bm-acl2-read-condition (c)
   (bm-acl2-read-chars (if (typep c 'simple-condition)
                           (apply #'format nil
                                  (simple-condition-format-control c)
                                  (simple-condition-format-arguments c))
                         (type-of c))))

 ; Why the atom X may not stand in the data of a form, or NIL.
 (defun bm-acl2-read-bad-atom (x)
   (cond ((symbolp x)
          (let ((p (symbol-package x)))
            (cond ((null p) "a symbol is in no package")
                  ((eq p (bm-acl2-read-no-package))
                   (format nil "the bare symbol ~a stands where no in-package statement has set the current package"
                           (bm-acl2-read-chars (symbol-name x))))
                  ((gethash p *bm-acl2-read-allowed*) nil)
                  ((bm-acl2-read-status (package-name p))
                   (setf (gethash p *bm-acl2-read-allowed*) t)
                   nil)
                  (t (format nil "the symbol ~a is in a package that ACL2 does not know"
                             (bm-acl2-read-chars (symbol-name x)))))))
         ((bad-lisp-atomp x)
          (format nil "ACL2 refuses an object that is not one of its logic: ~a"
                  (bm-acl2-read-chars (prin1-to-string x))))
         (t nil)))

 (defun bm-acl2-read-bad-object (x)
   (cond ((consp x)
          (loop for tail on x
                thereis (bm-acl2-read-bad-object (car tail))
                finally (return (bm-acl2-read-bad-object tail))))
         (t (bm-acl2-read-bad-atom x))))

 ; The package statement (WORD NAME IMPORTS) declares the package NAME.  If
 ; neither ACL2 nor an earlier statement declares it, it is made.  The first
 ; statement that declares a package gives its imports, and a package
 ; statement after a hidden-package statement makes the package one that
 ; is not hidden (spec/logic.md, section 6).  Returns NIL, or why the
 ; package cannot be made: a string, or (:IMPORTS . STRING) when two of the
 ; imports have one name.
 (defun bm-acl2-read-declare (word data)
   (let ((name (car data))
         (imports (cadr data)))
     (cond ((not (and (= (length data) 2)
                      (stringp name)
                      (true-listp imports)
                      (every #'symbolp imports)))
            nil)
           ((bm-acl2-read-status name)
            (let ((made (assoc-equal name *bm-acl2-read-made*)))
              (when (and made (equal word "package"))
                (setf (cdr made) nil))
              nil))
           ((find-package name)
            (format nil "the package ~a is a package of the Lisp under ACL2"
                    (bm-acl2-read-chars name)))
           (t (handler-case
                  (let ((p (make-package name :use nil)))
                    (push (cons name (equal word "hidden-package"))
                          *bm-acl2-read-made*)
                    (import imports p)
                    nil)
                (package-error ()
                  (cons :imports
                        (format nil "the package ~a imports two symbols of one name"
                                (bm-acl2-read-chars name))))
                (error (c)
                  (format nil "the package ~a cannot be made: ~a"
                          (bm-acl2-read-chars name) (bm-acl2-read-chars c))))))))

 ; Reconstructs the package declared by a DEFPKG event.
 (defun bm-acl2-read-package-record (word data)
   (when (equal word "defpkg")
     (let ((imports (cadr data))
           (options (cddr data)))
       (when (and (consp imports)
                  (eq (car imports) 'quote)
                  (consp (cdr imports))
                  (null (cddr imports))
                  (or (null options) (equal options '(nil nil t))))
         (bm-acl2-read-declare (if options "hidden-package" "package")
                               (list (car data) (cadr imports)))))))

 ; Sets the current package for the statement (in-package . DATA), or
 ; returns why it cannot.
 (defun bm-acl2-read-in-package (data)
   (cond ((not (and (consp data) (null (cdr data)) (stringp (car data))))
          "an in-package statement does not have one string as its datum")
         ((not (eq (bm-acl2-read-status (car data)) :open))
          (format nil "in-package names ~a, which is not a package that is declared and not hidden"
                  (bm-acl2-read-chars (car data))))
         (t (setq *package* (find-package (car data)))
            nil)))

 ; The forms of the text of the file NAME, or with TERMS its terms.
 (defun bm-acl2-read-objects (name terms)
   (clrhash *bm-acl2-read-allowed*)
   (with-open-file (stream name :direction :input
                                :external-format :iso-8859-1
                                :if-does-not-exist nil)
     (if (null stream)
         :missing
       (let ((*readtable* *acl2-readtable*)
             (*read-base* 10)
             (*read-eval* t)
             (*read-suppress* nil)
             (*read-object-comma-count* 0)
             (*package* (bm-acl2-read-no-package))
             (eof (cons nil nil))
             (forms nil)
             (n 0))
         (flet ((fail (why &optional kind)
                  (return-from bm-acl2-read-objects
                    (nreverse (cons (if (consp why)
                                        (list :error (+ n 1) (cdr why) (car why))
                                      (list :error (+ n 1) why kind))
                                    forms)))))
           (loop
            (let ((obj (handler-case (read stream nil eof nil)
                         (end-of-file ()
                           (fail "the text ends inside a form"))
                         (package-error (c)
                           (fail (format nil "ACL2's reader refuses the form: ~a"
                                         (bm-acl2-read-condition c))
                                 (let ((p (package-error-package c)))
                                   (and (stringp p)
                                        (not (bm-acl2-read-status p))
                                        :undeclared))))
                         (error (c)
                           (fail (format nil "ACL2's reader refuses the form: ~a"
                                         (bm-acl2-read-condition c)))))))
              (cond
               ((eq obj eof) (return (nreverse forms)))
               ((and (consp obj)
                     (symbolp (car obj))
                     (equal (symbol-name (car obj)) "IN-PACKAGE"))
                (let ((why (bm-acl2-read-in-package (cdr obj))))
                  (when why (fail why))))
               (terms
                (let ((why (bm-acl2-read-bad-object obj)))
                  (when why (fail why))
                  (push obj forms)
                  (incf n)))
               ((not (consp obj))
                (fail "an atom stands where a form must begin"))
               ((not (symbolp (car obj)))
                (fail "a form does not begin with a word"))
               ((not (true-listp obj))
                (fail "the data of a form are not a list"))
               (t
                (let ((word (string-downcase (symbol-name (car obj))))
                      (data (cdr obj)))
                  (let ((why (or (bm-acl2-read-bad-object data)
                                 (bm-acl2-read-package-record word data))))
                    (when why (fail why))
                    (push (cons word data) forms)
                    (incf n))))))))))))

 (defun bm-acl2-read-text (name)
   (bm-acl2-read-objects name nil))

 (defun bm-acl2-read-terms (name)
   (bm-acl2-read-objects name t))

 (defun bm-acl2-read-reset ()
   (dolist (made *bm-acl2-read-made*)
     (let ((p (find-package (car made))))
       (when p (delete-package p))))
   (setq *bm-acl2-read-made* nil)
   (clrhash *bm-acl2-read-allowed*)
   nil))

(defttag nil)

(logic)
