; This script confirms that ACL2's own reader reads each text of ACL2 Core
; of the repository, and each file that the exporter writes, as the same
; data that the canonicaliser reads in it (spec/formats.md, section 2:
; every text of ACL2 Core is a text that ACL2 reads as the same data).
; checks/run.sh runs it from the root of the repository:
;
;   acl2 < checks/acl2-reads.lsp
;
; It ends ACL2 with exit status 0 if no text disagrees, as below, and at
; least one agrees; otherwise with status 1.  It writes OUT.txt, and its
; scratch files into the directory OUT/.
;
; Three settings choose what it reads and where it writes.  Each is a
; state global that the forms before this script may assign; if none
; does, the setting has the default given:
;
;   bm-reads-out     OUT above; "build/acl2-reads".
;   bm-reads-part    which groups, below: :texts, those of the texts of the
;                    repository; :library, that of the exporter's library;
;                    :books, those of the exporter's books; or :all, every
;                    group; :all.
;   bm-reads-shard   (K N), with 0 < K <= N, to take only the groups of the
;                    part numbered I, counting from 1, for which I - K is a
;                    multiple of N, so that N runs with K from 1 to N take
;                    each group once; or NIL, for every group of the part;
;                    NIL.
;
; For example, checks/run.sh runs the second of four shares of the groups
; of the books by
;
;   { echo '(assign bm-reads-part :books)'
;     echo "(assign bm-reads-shard '(2 4))"
;     cat checks/acl2-reads.lsp; } | acl2
;
; The texts come in groups.  A group is a list of files, read in order, in
; which the package and hidden-package statements of each file are in
; force in the files after it, and may have files of context before them,
; which are read but not compared:
;
;   - spec/ground.txt; spec/example/statements.txt and proofs.txt;
;     checks/expected/facts.txt; checks/expected/edge.txt;
;     canonicaliser/package.core and canonicaliser.core;
;     bootstrap/light-to-core.core;
;     compiler/test-symbols.txt; each file of compiler/bench/; and each
;     text NAME.txt of canonicaliser/test/accept/ and
;     canonicaliser/test/reject/, after NAME.p as context if there is one;
;   - for each directory of checker/cases/ and checker-js/cases/, its
;     library.txt, library-proofs.txt, statements.txt and proofs.txt, in
;     that order, those that exist and are not empty;
;   - if the exporter has written them, build/export/library.statements,
;     .program, .notes and .readback; and for each book named in
;     build/export/books.list, its .statements, .program, .aids, .notes
;     and .readback, after the package and hidden-package statements of
;     the library as context, which ACL2 reads from
;     build/export/library.statements and the printer writes into
;     OUT/library-packages.txt.
;
; The first two kinds are the part :texts, the library's group the part
; :library, and the books' groups the part :books.  A part with no group
; that agrees fails, so that the part :library or :books fails when the
; exporter has not written its files.
;
; For each group, ACL2 reads its files with checks/acl2-read.lsp, and the
; printer of the formats (checks/canon.lisp) writes what it read as
; canonical text; the canonicaliser (canonicaliser/canonicalise.sh) writes
; the canonical text of the same files; and the two must be the same
; bytes.  When the canonicaliser refuses a group, each file of it is taken
; alone, with the files before it as context (canonicalise.sh -p), up to
; the first that the canonicaliser refuses.  The packages of
; spec/ground.txt are ACL2's own, so ACL2 knows them, and the canonicaliser
; always reads spec/ground.txt first.
;
; A text that the canonicaliser refuses is not a text of ACL2 Core, and
; nothing is required of ACL2's reading of it.  The canonicaliser refuses,
; besides every text that breaks the rules of spec/formats.md, a symbol
; written with its package where the package is not declared or imports a
; symbol of that name (spec/language.md, section 2), such as ACL2::CAR,
; which ACL2 reads as COMMON-LISP::CAR; and a package or hidden-package
; statement two of whose imports have one name, which ACL2 refuses.  Nor is
; anything required of a form that is not one of ACL2 Core for a reason
; that the canonicaliser does not test, as a checker does: in the inputs of
; a case of checker/cases or checker-js/cases, the form at which the case's
; verdict.txt says that the checkers reject it, and every form that the
; checkers do not reach because of it; or a form that ACL2 refuses to read
; for a reason that makes it no form of ACL2 Core.  Such a text is counted
; apart, as not-core, and named in the log, with the form and the reason.
;
; This script writes every run of the canonicaliser that it needs into
; the shell script OUT/run.sh and runs that once; running it from ACL2
; needs a trust tag.
;
; OUT.txt holds these forms:
;
;   (agree N)               N texts that both read as the same data
;   (refused N)             N texts that the canonicaliser refuses
;   (not-core N)            N texts that hold a form that is not one of
;                           ACL2 Core for a reason that the canonicaliser
;                           does not test, as above, before which both
;                           read the same data
;   (disagree FILE N WHY)   form N of FILE, which ACL2 reads otherwise
;                           than the canonicaliser, or cannot read

(in-package "ACL2")

(ld "checks/version.lsp")
(ld "checks/canon.lsp")
(ld "checks/acl2-read.lsp")

(program)
(set-state-ok t)

(defttag :bm-acl2-reads)

(assign bm-reads-status 1)

; The settings, as constants.

(make-event
 (list 'defconst '*bm-reads-out*
       (if (boundp-global 'bm-reads-out state)
           (f-get-global 'bm-reads-out state)
         "build/acl2-reads")))

(make-event
 (list 'defconst '*bm-reads-part*
       (if (boundp-global 'bm-reads-part state)
           (f-get-global 'bm-reads-part state)
         :all)))

(make-event
 (list 'defconst '*bm-reads-shard*
       (list 'quote
             (if (boundp-global 'bm-reads-shard state)
                 (f-get-global 'bm-reads-shard state)
               nil))))

; The file of OUT/ named NAME.

(defun bm-out-file (name)
  (concatenate 'string *bm-reads-out* "/" name))

;;; ACL2's reading

; The strings TEXTS, a list of N strings, one after another.  The halves
; are joined in turn, so that each byte is copied about log2(N) times;
; ACL2's STRING-APPEND-LST copies the rest of the list once for each
; string, which takes time and memory that grow with the square of the
; number of strings.

(defun bm-append-all (texts n)
  (cond ((endp texts) "")
        ((endp (cdr texts)) (car texts))
        (t (let ((h (floor n 2)))
             (string-append (bm-append-all (take h texts) h)
                            (bm-append-all (nthcdr h texts) (- n h)))))))

; The canonical text of FORMS, each (WORD . DATA), each followed by a line
; feed; and the list of the lengths of those texts.

(defun bm-forms-text (forms texts lengths)
  (cond ((endp forms)
         (mv (bm-append-all (reverse texts) (len texts)) (reverse lengths)))
        (t (let ((s (concatenate 'string
                                 (bm-form (car (car forms)) (cdr (car forms)))
                                 (coerce (list #\Newline) 'string))))
             (bm-forms-text (cdr forms) (cons s texts)
                            (cons (length s) lengths))))))

; ACL2's reading of each file of FILES, in order, in a fresh world of
; packages: a list of (FILE TEXT LENGTHS) for each file that it reads
; without error, and then (FILE :error N WHY KIND) for the first that it
; does not, if any.

(defun bm-acl2-texts (files)
  (cond ((endp files) nil)
        (t (let ((forms (bm-acl2-read-text (car files))))
             (cond ((eq forms :missing)
                    (list (list (car files) :error 0 "the file cannot be read" nil)))
                   ((assoc-eq :error forms)
                    (list (cons (car files) (assoc-eq :error forms))))
                   (t (mv-let (text lengths)
                        (bm-forms-text forms nil nil)
                        (cons (list (car files) text lengths)
                              (bm-acl2-texts (cdr files))))))))))

;;; Comparison

; The number, counted from 1, of the form whose text, of the lengths
; LENGTHS, holds the byte at position I of their concatenation.

(defun bm-form-at (i lengths n)
  (cond ((endp lengths) n)
        ((< i (car lengths)) n)
        (t (bm-form-at (- i (car lengths)) (cdr lengths) (+ n 1)))))

(defun bm-first-difference (a b i)
  (cond ((or (<= (length a) i) (<= (length b) i)) i)
        ((eql (char a i) (char b i)) (bm-first-difference a b (+ i 1)))
        (t i)))

; Compares ACL2's reading R of one file, (FILE TEXT LENGTHS) or (FILE
; :error N WHY KIND), with the canonicaliser's text C of it.  Returns NIL
; if they agree, and otherwise (FILE N WHY NOT-CORE): form N of FILE
; differs, for the reason WHY, and NOT-CORE is true if ACL2 refuses it for
; a reason that makes it a form that is not one of ACL2 Core.

(defun bm-compare (r c)
  (cond ((eq (cadr r) :error)
         (list (car r) (caddr r)
               (concatenate 'string "ACL2 cannot read it: " (cadddr r))
               (and (car (cddddr r)) t)))
        ((equal (cadr r) c) nil)
        (t (list (car r)
                 (bm-form-at (bm-first-difference (cadr r) c 0) (caddr r) 1)
                 "ACL2 reads the form as other data than the canonicaliser"
                 nil))))

; Compares READINGS, ACL2's readings of the files of a group, with C, the
; canonicaliser's text of them all, one after another, cut at the lengths
; of ACL2's texts.  Returns a list of results, one for each file up to the
; first that differs, which is the last: NIL for a file that agrees.

(defun bm-compare-all (readings c i)
  (cond ((endp readings) nil)
        (t (let* ((r (car readings))
                  (n (if (eq (cadr r) :error) 0 (length (cadr r))))
                  (j (if (endp (cdr readings))
                         (length c)
                       (min (length c) (+ i n))))
                  (d (bm-compare r (subseq c i j))))
             (if d
                 (list d)
               (cons nil (bm-compare-all (cdr readings) c j)))))))

;;; The verdicts of the cases

; Whether the string P begins, or ends, the string S.

(defun bm-prefix-p (p s)
  (and (<= (length p) (length s))
       (equal (subseq s 0 (length p)) p)))

(defun bm-suffix-p (p s)
  (and (<= (length p) (length s))
       (equal (subseq s (- (length s) (length p)) (length s)) p)))

; The order in which the checkers read the inputs of a case: the library
; and its proofs together, then the statements and the proofs together.

(defun bm-input-rank (file)
  (cond ((or (bm-suffix-p "/library.txt" file)
             (bm-suffix-p "/library-proofs.txt" file))
         1)
        (t 2)))

; The verdict of a case whose directory is DIR, from its file verdict.txt,
; a line "rejected INPUT N": (FILE . N), FILE the name of the input file,
; or NIL if the case is not rejected.

(defun bm-word-end (s i)
  (if (and (< i (length s))
           (not (member (char s i) '(#\Space #\Newline))))
      (bm-word-end s (+ i 1))
    i))

(defun bm-decimal (s i j v)
  (cond ((<= j i) v)
        ((and (char<= #\0 (char s i)) (char<= (char s i) #\9))
         (bm-decimal s (+ i 1) j (+ (* 10 v) (- (char-code (char s i)) 48))))
        (t nil)))

(defun bm-verdict (dir state)
  (let ((s (read-file-into-string (concatenate 'string dir "verdict.txt"))))
    (if (and (stringp s) (bm-prefix-p "rejected " s))
        (let* ((i (length "rejected "))
               (j (bm-word-end s i))
               (k (bm-word-end s (+ j 1)))
               (n (and (< (+ j 1) k) (bm-decimal s (+ j 1) k 0))))
          (and n (cons (concatenate 'string dir (subseq s i j) ".txt") n)))
      nil)))

; Whether the difference D, (FILE N WHY NOT-CORE), lies where the
; checkers' verdict V of the case rejects a form or reads no further.

(defun bm-beyond-verdict-p (d v)
  (and v
       (let ((file (car d)) (n (cadr d)) (vfile (car v)) (vn (cdr v)))
         (or (and (equal file vfile) (<= vn n))
             (and (not (equal file vfile))
                  (<= (bm-input-rank vfile) (bm-input-rank file)))))))

;;; The runs of the canonicaliser

; The scratch file of group K, and of its file I if I is not NIL, with
; the extension EXT.

(defun bm-scratch (k i ext)
  (concatenate 'string *bm-reads-out* "/"
               (coerce (explode-nonnegative-integer k 10 nil) 'string)
               (if i
                   (concatenate 'string "-"
                                (coerce (explode-nonnegative-integer i 10 nil)
                                        'string))
                 "")
               ext))

(defun bm-quoted-files (flag files)
  (cond ((endp files) "")
        (t (concatenate 'string " " flag "'" (car files) "'"
                        (bm-quoted-files flag (cdr files))))))

; The lines of the shell script that run the canonicaliser on the files
; TEXTS, with the files CONTEXT before them, writing the output, the
; errors and the exit status into the scratch files of group K and file I.

(defun bm-run-lines (context texts k i)
  (list (concatenate 'string
                     "sh canonicaliser/canonicalise.sh"
                     (bm-quoted-files "-p " context)
                     (bm-quoted-files "" texts)
                     " > " (bm-scratch k i ".txt")
                     " 2> " (bm-scratch k i ".err"))
        (concatenate 'string "echo $? > " (bm-scratch k i ".status"))))

; The runs of each file of FILES alone, numbered from I, with the files of
; DONE before it.

(defun bm-file-runs (done files k i)
  (cond ((endp files) nil)
        (t (append (bm-run-lines (reverse done) (list (car files)) k i)
                   (bm-file-runs (cons (car files) done) (cdr files) k (+ i 1))))))

; The runs for the groups GROUPS, numbered from K: each group as a whole,
; and each file of it alone if the canonicaliser refuses the whole.  A
; group is (CONTEXT FILES VERDICT): the files of CONTEXT are read first,
; and are context for FILES, which are compared; VERDICT is the verdict of
; the case whose inputs FILES are, or NIL.

(defun bm-group-runs (groups k)
  (cond ((endp groups) nil)
        (t (let ((context (car (car groups)))
                 (files (cadr (car groups))))
             (append (bm-run-lines context files k nil)
                     (if (consp (cdr files))
                         (append (list (concatenate 'string
                                                    "if [ \"$(cat "
                                                    (bm-scratch k nil ".status")
                                                    ")\" != 0 ]")
                                       "then")
                                 (bm-file-runs (reverse context) files k 1)
                                 (list "fi"))
                       nil)
                     (bm-group-runs (cdr groups) (+ k 1)))))))

; Whether the run whose scratch files are those of group K and file I
; succeeded; and its output.

(defun bm-run-output (k i state)
  (let ((status (read-file-into-string (bm-scratch k i ".status"))))
    (and (equal status (coerce (list #\0 #\Newline) 'string))
         (read-file-into-string (bm-scratch k i ".txt")))))

;;; The groups

; Each file of FILES alone, numbered from I, up to the first that the
; canonicaliser refuses or that differs.  READINGS are ACL2's readings of
; FILES.  Returns (mv agree refused results), RESULTS the difference
; found, in a list, if any.

(defun bm-file-by-file (files readings k i agree state)
  (cond ((endp files) (mv agree 0 nil))
        (t (let ((c (bm-run-output k i state)))
             (cond ((null c) (mv agree (len files) nil))
                   ((endp readings)
                    (bm-file-by-file (cdr files) nil k (+ i 1) agree state))
                   (t (let ((d (bm-compare (car readings) c)))
                        (if d
                            (mv agree 0 (list d))
                          (bm-file-by-file (cdr files) (cdr readings) k (+ i 1)
                                           (+ agree 1) state)))))))))

; The first reading among READINGS that is an error, or NIL.

(defun bm-error-reading (readings)
  (cond ((endp readings) nil)
        ((eq (cadr (car readings)) :error) (car readings))
        (t (bm-error-reading (cdr readings)))))

; The outcome of the group GROUP, numbered K: (mv agree refused not-core
; disagreements), the last a list of forms (disagree FILE N WHY).  If
; ACL2 cannot read a file of the context that the canonicaliser reads,
; that file differs.

(defun bm-group (group k state)
  (let* ((context (car group))
         (files (cadr group))
         (verdict (caddr group))
         (all (prog2$ (bm-acl2-read-reset) (bm-acl2-texts (append context files))))
         (bad-context (bm-error-reading (take (min (len context) (len all)) all)))
         (readings (nthcdr (len context) all))
         (c (bm-run-output k nil state)))
    (mv-let (agree refused results)
      (cond ((and bad-context c) (mv 0 0 (list (bm-compare bad-context ""))))
            (bad-context (mv 0 (len files) nil))
            (c (let ((rs (bm-compare-all readings c 0)))
                 (mv (- (len rs) (if (car (last rs)) 1 0))
                     0
                     (remove-eq nil rs))))
            ((endp (cdr files)) (mv 0 1 nil))
            (t (bm-file-by-file files readings k 1 0 state)))
      (let ((d (car results)))
        (cond ((null d) (mv agree refused 0 nil))
              ((or (cadddr d) (bm-beyond-verdict-p d verdict))
               (prog2$ (cw "acl2-reads: not-core ~s0 form ~x1: ~s2~%"
                           (car d) (cadr d) (caddr d))
                       (mv agree refused 1 nil)))
              (t (mv agree refused 0
                     (list (bm-form "disagree"
                                    (list (car d) (cadr d) (caddr d)))))))))))

(defun bm-groups (groups k agree refused not-core bad state)
  (cond ((endp groups) (mv agree refused not-core (reverse bad)))
        (t (mv-let (a r n d)
             (bm-group (car groups) k state)
             (bm-groups (cdr groups) (+ k 1) (+ agree a) (+ refused r)
                        (+ not-core n) (revappend d bad) state)))))

;;; The files

; Whether the file NAME can be opened and holds at least one byte.

(defun bm-nonempty-p (name state)
  (mv-let (chan state)
    (open-input-channel name :byte state)
    (if (null chan)
        (mv nil state)
      (mv-let (byte state)
        (read-byte$ chan state)
        (pprogn (close-input-channel chan state)
                (mv (and byte t) state))))))

(defun bm-existing (names acc state)
  (cond ((endp names) (mv (reverse acc) state))
        (t (mv-let (ok state)
             (bm-nonempty-p (car names) state)
             (bm-existing (cdr names) (if ok (cons (car names) acc) acc)
                          state)))))

; The lines of the string S from position I, each without its line feed.
; S is a list of names of files, one on each line, that a shell command
; wrote; no name holds a line feed.

(defun bm-lines (s i acc)
  (if (<= (length s) i)
      (reverse acc)
    (let ((j (or (search (coerce (list #\Newline) 'string) s :start2 i)
                 (length s))))
      (bm-lines s (+ j 1) (if (< i j) (cons (subseq s i j) acc) acc)))))

; The names that the shell command CMD writes, one on each line, by way
; of the file OUT.

(defun bm-shell-lines (cmd out state)
  (prog2$ (sys-call "sh" (list "-c" (concatenate 'string cmd " > " out)))
          (let ((s (read-file-into-string out)))
            (if (stringp s) (bm-lines s 0 nil) nil))))

(defun bm-case-groups (dirs acc state)
  (cond ((endp dirs) (mv (reverse acc) state))
        (t (mv-let (files state)
             (bm-existing (list (concatenate 'string (car dirs) "library.txt")
                                (concatenate 'string (car dirs) "library-proofs.txt")
                                (concatenate 'string (car dirs) "statements.txt")
                                (concatenate 'string (car dirs) "proofs.txt"))
                          nil state)
             (bm-case-groups (cdr dirs)
                             (if files
                                 (cons (list nil files (bm-verdict (car dirs) state))
                                       acc)
                               acc)
                             state)))))

; A group for each of the files NAMES alone, with the file NAME.p as its
; context if the file is NAME.txt and NAME.p exists, as the canonicaliser's
; tests give a text its context.

(defun bm-single-groups (names acc state)
  (cond ((endp names) (mv (reverse acc) state))
        (t (let* ((name (car names))
                  (p (and (bm-suffix-p ".txt" name)
                          (concatenate 'string
                                       (subseq name 0 (- (length name) 4))
                                       ".p"))))
             (mv-let (context state)
               (bm-existing (if p (list p) nil) nil state)
               (bm-single-groups (cdr names)
                                 (cons (list context (list name) nil) acc)
                                 state))))))

; The package and hidden-package statements of the library, as ACL2 reads
; them, written by the printer into the file PACKAGES, the context of each
; book's files: (mv written state).

(defun bm-package-forms (forms)
  (cond ((endp forms) nil)
        ((member-equal (car (car forms)) '("package" "hidden-package"))
         (cons (bm-form (car (car forms)) (cdr (car forms)))
               (bm-package-forms (cdr forms))))
        (t (bm-package-forms (cdr forms)))))

(defun bm-write-library-packages (packages state)
  (let ((forms (prog2$ (bm-acl2-read-reset)
                       (bm-acl2-read-text "build/export/library.statements"))))
    (if (or (eq forms :missing) (assoc-eq :error forms))
        (mv nil state)
      (pprogn (bm-write-file (bm-package-forms forms) packages state)
              (mv t state)))))

(defun bm-book-groups (books packages acc state)
  (cond ((endp books) (mv (reverse acc) state))
        (t (let ((p (concatenate 'string "build/export/books/" (car books))))
             (mv-let (files state)
               (bm-existing (list (concatenate 'string p ".statements")
                                  (concatenate 'string p ".program")
                                  (concatenate 'string p ".aids")
                                  (concatenate 'string p ".notes")
                                  (concatenate 'string p ".readback"))
                            nil state)
               (bm-book-groups (cdr books) packages
                               (if files
                                   (cons (list (list packages) files nil) acc)
                                 acc)
                               state))))))

; The groups of the texts of the repository.

(defun bm-text-groups (state)
  (let ((singles (bm-shell-lines "ls compiler/bench/*.program canonicaliser/test/accept/*.txt canonicaliser/test/reject/*.txt"
                                 (bm-out-file "singles.list") state))
        (dirs (bm-shell-lines "ls -d checker/cases/*/ checker-js/cases/*/"
                              (bm-out-file "cases.list") state)))
    (mv-let (singles state)
      (bm-single-groups singles nil state)
      (mv-let (cases state)
        (bm-case-groups dirs nil state)
        (mv (append (list (list nil (list "spec/ground.txt") nil)
                          (list nil (list "spec/example/statements.txt"
                                          "spec/example/proofs.txt")
                                nil)
                          (list nil (list "checks/expected/facts.txt") nil)
                          (list nil (list "checks/expected/edge.txt") nil)
                          (list nil (list "canonicaliser/package.core"
                                          "canonicaliser/canonicaliser.core")
                                nil)
                          (list nil (list "bootstrap/light-to-core.core") nil)
                          (list nil (list "compiler/test-symbols.txt") nil))
                    singles
                    cases)
            state)))))

; The groups of the exporter's files that the part PART takes, :library or
; :books or both (:all), of those that the exporter has written.

(defun bm-export-groups (part state)
  (let ((packages (bm-out-file "library-packages.txt")))
    (mv-let (library state)
      (bm-existing (list "build/export/library.statements"
                         "build/export/library.program"
                         "build/export/library.notes"
                         "build/export/library.readback")
                   nil state)
      (mv-let (written state)
        (if (and (member-eq part '(:all :books))
                 (equal (take 2 library) (list "build/export/library.statements"
                                               "build/export/library.program")))
            (bm-write-library-packages packages state)
          (mv nil state))
        (mv-let (books state)
          (if written
              (bm-book-groups (bm-shell-lines "cat build/export/books.list 2> /dev/null"
                                              (bm-out-file "books.list") state)
                              packages nil state)
            (mv nil state))
          (mv (append (if (and library (member-eq part '(:all :library)))
                          (list (list nil library nil))
                        nil)
                      books)
              state))))))

; The groups of GROUPS, numbered from I, that the shard SHARD, (K N) or
; NIL, takes.

(defun bm-shard-groups (groups shard i)
  (cond ((endp groups) nil)
        ((or (null shard)
             (equal (mod (- i (car shard)) (cadr shard)) 0))
         (cons (car groups) (bm-shard-groups (cdr groups) shard (+ i 1))))
        (t (bm-shard-groups (cdr groups) shard (+ i 1)))))

; The groups that the settings choose.

(defun bm-all-groups (state)
  (mv-let (texts state)
    (if (member-eq *bm-reads-part* '(:all :texts))
        (bm-text-groups state)
      (mv nil state))
    (mv-let (exports state)
      (if (member-eq *bm-reads-part* '(:all :library :books))
          (bm-export-groups *bm-reads-part* state)
        (mv nil state))
      (mv (bm-shard-groups (append texts exports) *bm-reads-shard* 1)
          state))))

;;; The check

(defun bm-acl2-reads (state)
  (prog2$
   (sys-call "sh" (list "-c" (concatenate 'string
                                          "rm -rf '" *bm-reads-out*
                                          "' '" *bm-reads-out* ".txt"
                                          "' && mkdir -p '" *bm-reads-out* "'")))
   (mv-let (groups state)
     (bm-all-groups state)
     (pprogn
      (bm-write-file (append (list "#!/bin/sh"
                                   "# Written by checks/acl2-reads.lsp."
                                   ""
                                   "if [ -z \"$BOYMOO_SUITE\" ]"
                                   "then"
                                   "  make -s -f runner/Makefile > /dev/null || exit 2"
                                   "fi"
                                   "RUNNER=build/runner/boymoo-run"
                                   "export RUNNER"
                                   "")
                             (bm-group-runs groups 1))
                     (bm-out-file "run.sh") state)
      (prog2$
       (sys-call "sh" (list (bm-out-file "run.sh")))
       (mv-let (agree refused not-core bad)
         (bm-groups groups 1 0 0 0 nil state)
         (pprogn
          (bm-write-file (append (list (bm-form "agree" (list agree))
                                       (bm-form "refused" (list refused))
                                       (bm-form "not-core" (list not-core)))
                                 bad)
                         (concatenate 'string *bm-reads-out* ".txt") state)
          (f-put-global 'bm-reads-status
                        (if (and (null bad) (< 0 agree)) 0 1)
                        state)
          (prog2$ (cw "acl2-reads: ~x0 agree, ~x1 refused, ~x2 not-core, ~x3 disagree~%"
                      agree refused not-core (len bad))
                  (value :done)))))))))

(bm-acl2-reads state)

(good-bye (@ bm-reads-status))
