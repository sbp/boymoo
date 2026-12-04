; The obligations of termination that the checker computes, given as data
; for the comparison of review/termination/run.sh with ACL2's measure
; conjectures.  It is no part of the checker: it is not exported with it
; and not counted in its size.  It calls the checker's own functions:
; TEXT-FORMS finds the forms of a text, NEXT-FORM reads each form after the
; in-package forms before it, PARSE-FORM reads a form of the tool's own, ADMIT
; admits it, FINISH ends a statement as a skip entry does, and
; MEASURE-ENTRY reads a measure entry for a define that has obligations and
; computes them with TERMINATION-OBLIGATIONS (checker/read.lisp,
; checker/check.lisp and checker/admit.lisp).  So the clauses are those
; that the checker would ask a proof of, given the same forms.
;
; review/termination/one.sh loads it with LD, after the book
; build/checker/acl2/check.

(in-package "BOYMOO")

; Its functions are in program mode, so that loading it proves nothing in
; the world of the book that was included before it.
(program)

(defconst *measure-words* (word-table '("measure") '(:measure)))

(defconst *clause-words* (word-table '("clause") '(:clause)))

; GIVEN is a trie from the characters of the text of the name of a
; function, as spec/formats.md writes it, to a list (M C1 ... Cn) of
; forms, each the list of its characters from its opening parenthesis to
; its closing one: M the form (measure F M1 ... Mk) for the definition of
; that function, and each Ci a form (clause L1 ... Lp), one of the clauses
; that it is compared with.  They are written with every symbol with its
; package, so they are read with no current package.

; The clauses of the forms CS, as the checker reads them in a world whose
; packages are PKGS, or :UNREADABLE.
(defun read-clauses (cs pkgs)
  (if (consp cs)
      (let ((line (parse-form (car cs) *clause-words* pkgs nil))
            (rest (read-clauses (cdr cs) pkgs)))
        (if (and line (not (equal rest :unreadable)))
            (cons (cdr line) rest)
          :unreadable))
    nil))

; The record of the pending define P, whose functions are entered in W but
; not yet in use: (F RESULT CLAUSES), where F is the text of the name of
; its first function; RESULT is the list of the clauses that the checker
; computes as its obligations of termination from the measure entry that
; GIVEN holds for F, or a string that says why there are none; and CLAUSES
; are the clauses that GIVEN holds for F, as the checker reads them.
(defun define-record (p w given)
  (let* ((f (symbol-name (pending-name p)))
         (g (trie-get (coerce f 'list) given)))
    (if (consp g)
        (let ((m (parse-form (car g) *measure-words* (w-pkgs w) nil))
              (clauses (read-clauses (cdr g) (w-pkgs w))))
          (if m
              (let ((r (measure-entry (cdr m) p nil w)))
                (list f (if (stringp r) r (car (cdr (car r)))) clauses))
            (list f "the measure entry cannot be read" clauses)))
      (list f "no measure is given for its first function" nil))))

; The pending definition of LINE if its bodies call its functions.
(defun startup-pending (line)
  (let ((data (cdr line)))
    (if (and (equal (car line) :define)
             (consp data)
             (defs-shape-p (cdr data))
             (calls-list-p (def-bodies (cdr data)) (def-names (cdr data))))
        (list :define (car data) (cdr data))
      nil)))

; The records of the define statements among FORMS, a list from
; TEXT-FORMS, that have obligations, reversed onto ACC, for the forms read
; from form N + 1 of the book in the world W, with
; the current package CUR; the result is (ACC . W), W the world after them.
; A record is (N F RESULT CLAUSES), N the number of the form, counted as a
; verdict counts it, and the rest as for DEFINE-RECORD.  A statement that
; repeats an earlier one gives (N :REPEAT).  A form that cannot be read or
; admitted gives (N :REFUSED REASON) and ends the walk.  The in-package
; forms set the current package and are not counted, as in the checker's
; RUN.
(defun obligation-records (forms n cur w given acc)
  (if (core-forms-remain-p forms (w-pkgs w) cur)
      (let* ((next (next-core-form forms *statement-words* cur w))
             (original (car next))
             (line (core-event-data original w))
             (rest (car (cdr next)))
             (cur (cdr (cdr next)))
             (n (+ 1 n)))
        (if line
            (if (repeat-p line original w)
                (obligation-records rest n cur w given
                                    (cons (list n :repeat) acc))
              (let ((r (admit line original :statements w)))
                (if (stringp r)
                    (cons (cons (list n :refused r) acc) w)
                  (let ((w2 (car r))
                        (p (cdr r)))
                    (if p
                        (obligation-records
                         rest n cur (finish p w2) given
                         (if (equal (car p) :define)
                             (cons (cons n (define-record p w2 given)) acc)
                           acc))
                      (obligation-records rest n cur w2 given acc))))))
          (cons (cons (list n :refused *unreadable*) acc) w)))
    (cons acc w)))

; The termination records of the startup definitions, as LOAD-GROUND
; reads them. Their obligations use the same measure entries as ordinary
; definitions. The checker installs the startup definitions directly.
(defun startup-records (forms n cur w given acc)
  (if (core-forms-remain-p forms (w-pkgs w) cur)
      (let* ((next (next-core-form forms *ground-words* cur w))
             (line (ground-event-data (car next) w))
             (rest (car (cdr next)))
             (cur (cdr (cdr next)))
             (n (+ 1 n))
             (pending (startup-pending line)))
        (startup-records rest n cur w given
                         (if pending (cons (cons n (define-record pending w given)) acc) acc)))
    acc))

; The checker's world after it installs the ground theory and the
; initial-world library, or a string if either cannot be read. GROUND
; and LIBRARY are the source texts.
; It is the same for every book, so a run over many books may compute it
; once and keep it in a file (TT-WRITE-WORLD in compare.lsp).
(defun library-world (ground library)
  (let ((g (load-ground (text-forms ground) nil (initial-world))))
    (if (equal g :bad)
        "the ground theory could not be read"
      (let ((w (load-ground (text-forms library) nil g)))
        (if (equal w :bad)
            "the initial-world library could not be read"
          w)))))

; The records for the statements of a book, BOOK, a string of its bytes,
; read in W, the result of LIBRARY-WORLD: (NIL NIL RECORDS), or the string
; that W is.
(defun book-records (w book given)
  (if (stringp w)
      w
    (list nil nil
          (rev (car (obligation-records (text-forms book) 0 nil
                                        w given nil))))))

; The records for the ground theory and the library, when BOOK is NIL; or
; for the statements of a book, after the library (BOOK-RECORDS).  GROUND,
; LIBRARY and BOOK are strings of the bytes of each.  The result is
; (GROUND LIBRARY BOOK), each a list of records in the order of the forms,
; or a string if the ground theory or the library cannot be read.
(defun all-records (ground library book given)
  (if book
      (book-records (library-world ground library) book given)
    (let ((w (library-world ground library)))
      (if (stringp w)
          w
        (list (rev (startup-records (text-forms ground) 0 nil w given nil))
              (rev (startup-records (text-forms library) 0 nil w given nil))
              nil)))))
