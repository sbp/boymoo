; driver.lisp: the entry of the structured proof compiler. It reads the
; input frame (structured/src/INTERFACE.md, section 5.1), builds the
; world of the ground theory, the library and the prelude, reads and
; translates the structured text, pairs each proof with its statement by
; name, walks the book's statements in order, emits before each entry
; the local definitions and lemmas it needs, and returns the output of
; INTERFACE.md, section 5.2.
;
; Reading and translation use the world after every statement of the
; book (each admitted as if proved), so that every package and function
; of the book is known; each proof is elaborated in the world at its
; statement, where the checker will check it.
;
; The option words of the first field are those of INTERFACE.md and
; source=NAME, the name of the structured text in reports.

(in-package "BOYMOO-STRUCTURED")

(program)

; == Items ==

(defun dr-kind (item) (car item))
(defun dr-pos (item) (cadr item))
(defun dr-name (item) (caddr item))

; The items of ITEMS of kind KIND named NAME.
(defun dr-named (kind name items)
  (if (consp items)
      (if (and (equal (dr-kind (car items)) kind)
               (equal (dr-name (car items)) name))
          (cons (car items) (dr-named kind name (cdr items)))
        (dr-named kind name (cdr items)))
    nil))

; Whether ITEM is a local entry: a define or a lemma.
(defun dr-local-p (item)
  (member-eq (dr-kind item) '(:define :lemma)))

; The local items of ITEMS.
(defun dr-locals (items)
  (if (consp items)
      (if (dr-local-p (car items))
          (cons (car items) (dr-locals (cdr items)))
        (dr-locals (cdr items)))
    nil))

; The local item named NAME, or NIL.
(defun dr-local (name locals)
  (if (consp locals)
      (if (equal (dr-name (car locals)) name)
          (car locals)
        (dr-local name (cdr locals)))
    nil))

; The labels that the parsed form X declares: those of its assumptions,
; steps and case splits (translate.lisp), after ACC.
(defun dr-labels (x acc)
  (cond ((atom x) acc)
        ((and (equal (car x) :assume) (consp (cdr x)) (consp (cddr x)))
         (dr-labels (cdr x) (append (strip-cars (caddr x)) acc)))
        ((and (equal (car x) :step) (consp (cdr x)) (consp (cddr x)) (consp (cdddr x)))
         (dr-labels (cdr x) (cons (cadddr x) acc)))
        ((and (equal (car x) :cases) (consp (cdr x)) (consp (cddr x)))
         (dr-labels (cdr x) (cons (caddr x) acc)))
        (t (dr-labels (cdr x) (dr-labels (car x) acc)))))

; The names of the local items LOCALS that occur in X, in order of first
; occurrence after the reversed ACC, each once; a name that X declares as
; a label is the label's, not the local item's.
(defun dr-uses-but (x locals labels acc)
  (cond ((consp x) (dr-uses-but (cdr x) locals labels (dr-uses-but (car x) locals labels acc)))
        ((and (symbolp x) x (dr-local x locals) (not (member-equal x acc))
              (not (member-equal x labels)))
         (cons x acc))
        (t acc)))

(defun dr-uses (x locals acc)
  (dr-uses-but x locals (dr-labels x nil) acc))

; The local items before position POS, in source order.
(defun dr-locals-before (pos locals)
  (if (consp locals)
      (if (< (dr-pos (car locals)) pos)
          (cons (car locals) (dr-locals-before pos (cdr locals)))
        (dr-locals-before pos (cdr locals)))
    nil))

(mutual-recursion

; ORDER, the reversed names of the local entries to emit, extended by
; the local NAME after the entries it uses; DONE are the names already
; emitted, STACK the names being visited. (MV ERRORS ORDER).
(defun dr-need (name locals done stack order)
  (cond ((or (member-equal name done) (member-equal name order)) (mv nil order))
        ((member-equal name stack)
         (let ((item (dr-local name locals)))
           (mv (list (err-in (err-make :name (dr-pos item)
                                       "a lemma or definition uses itself, directly or through others"
                                       nil)
                             name "0" nil))
               order)))
        (t (let* ((item (dr-local name locals))
                  (uses (remove-equal name (reverse (dr-uses (cdddr item) locals nil)))))
             (mv-let (errs order)
               (dr-need-all uses locals done (cons name stack) order)
               (mv errs (cons name order)))))))

(defun dr-need-all (names locals done stack order)
  (if (consp names)
      (mv-let (errs order)
        (dr-need (car names) locals done stack order)
        (mv-let (errs2 order)
          (dr-need-all (cdr names) locals done stack order)
          (mv (append errs errs2) order)))
    (mv nil order)))
)

(defun dr-names (items)
  (if (consp items) (cons (dr-name (car items)) (dr-names (cdr items))) nil))

; The names of the local entries to emit before ITEM, in order: those
; written before it and those it uses, each after the entries it uses.
(defun dr-needed (item locals done)
  (mv-let (errs order)
    (dr-need-all (append (dr-names (dr-locals-before (dr-pos item) locals))
                         (reverse (dr-uses (cdddr item) locals nil)))
                 locals done nil nil)
    (mv errs (reverse order))))

; == The state of the walk ==
;
; A state is (WORLD OUT ERRORS DONE PAIRED FAILED OPTIONS): the world,
; the entries written so far in reverse order, the reports in reverse
; order, the names of the local entries handled, the proofs paired, the
; names of the local entries that failed, and the option words (the step
; mode and traces, structured/SPEC.md, section 12). A failed lemma is admitted to
; the world but not written; every entry that uses it, directly or
; through other local entries, is written as (skip) for a statement and
; not at all for a lemma, and is not reported again (structured/SPEC.md,
; section 13.2).

(defun dr-state (world out errs done paired failed options)
  (list world out errs done paired failed options))
(defun dr-world (st) (nth 0 st))
(defun dr-out (st) (nth 1 st))
(defun dr-errs (st) (nth 2 st))
(defun dr-done (st) (nth 3 st))
(defun dr-paired (st) (nth 4 st))
(defun dr-failed (st) (nth 5 st))
(defun dr-options (st) (nth 6 st))
(defun dr-steps-p (st) (member-equal "steps" (nth 6 st)))
(defun dr-trace-p (st) (if (member-equal "trace" (nth 6 st)) t nil))

; The element of the options OPTIONS that is a list tagged TAG, or NIL.
(defun dr-tagged (tag options)
  (if (consp options)
      (if (and (consp (car options)) (equal (car (car options)) tag))
          (car options)
        (dr-tagged tag (cdr options)))
    nil))

; The settings that elaborate.lisp takes: (TRACE . TRANSITIVITIES), the
; transitivity declarations being kept among the options tagged
; :TRANSITIVITIES.
(defun dr-settings (st)
  (cons (dr-trace-p st) (cdr (dr-tagged :transitivities (nth 6 st)))))

; The declarations (R1 R2 R FACT) of the transitivity items of ITEMS.
(defun dr-transitivities (items)
  (if (consp items)
      (if (equal (car (car items)) :transitivity)
          (cons (cddr (car items)) (dr-transitivities (cdr items)))
        (dr-transitivities (cdr items)))
    nil))

(defun dr-with-world (st world)
  (dr-state world (dr-out st) (dr-errs st) (dr-done st) (dr-paired st)
            (dr-failed st) (dr-options st)))
(defun dr-emit (st text)
  (dr-state (dr-world st) (cons text (dr-out st)) (dr-errs st) (dr-done st)
            (dr-paired st) (dr-failed st) (dr-options st)))
(defun dr-report (st errs)
  (dr-state (dr-world st) (dr-out st) (revappend errs (dr-errs st)) (dr-done st)
            (dr-paired st) (dr-failed st) (dr-options st)))
(defun dr-mark-done (st name)
  (dr-state (dr-world st) (dr-out st) (dr-errs st) (cons name (dr-done st))
            (dr-paired st) (dr-failed st) (dr-options st)))
(defun dr-mark-paired (st item)
  (dr-state (dr-world st) (dr-out st) (dr-errs st) (dr-done st)
            (cons item (dr-paired st)) (dr-failed st) (dr-options st)))
(defun dr-mark-failed (st name)
  (dr-state (dr-world st) (dr-out st) (dr-errs st) (dr-done st)
            (dr-paired st) (cons name (dr-failed st)) (dr-options st)))

; Whether ITEM uses a local entry that failed.
(defun dr-uses-failed-p (item locals st)
  (intersectp-equal (dr-uses (cdddr item) locals nil) (dr-failed st)))

; == Local entries ==

; Whether the errors ES are all holes.
(defun dr-holes-only-p (es)
  (if (consp es)
      (if (equal (err-class (car es)) :hole) (dr-holes-only-p (cdr es)) nil)
    t))

; The report of a construction's failure F in the form NAME: a fault of
; the compiler, not of the text.
(defun dr-fault (name f)
  (err-in (err-make :justification nil
                    (concatenate 'string "the compiler could not write the proof: "
                                 (if (stringp (cadr f)) (cadr f) ""))
                    nil)
          name "0" nil))

; The report for an entry NAME that the checker's own test of the
; compiled proof rejects: it exceeds the checker's room
; (structured/SPEC.md, section 13.1), or the compiler is at fault.
(defun dr-budget (name)
  (err-in (err-make :budget nil
                    "the checker's own test rejects the compiled proof: it exceeds the checker's room of 2^26, or the compiler is at fault; split the proof into lemmas"
                    nil)
          name "0" nil))

; The report for an entry NAME whose compiled proof PF the checker's own
; test rejects, toward the goal clause GOAL: of class :FAULT when PF's
; clause is not included in the goal, which only a fault of the compiler
; can cause, and otherwise of class :BUDGET.
(defun dr-rejected (name pf goal)
  (if (and (pf-p pf) (k-included-p (pf-clause pf) goal))
      (dr-budget name)
    (err-in (err-make :fault nil
                      "the compiler is at fault: its proof does not reach the goal"
                      (list (cons "clause" (if (pf-p pf) (pf-clause pf) nil))
                            (cons "goal" goal)))
            name "0" nil)))

; The state after the local definition ITEM.
(defun dr-local-define (item st)
  (let* ((name (dr-name item))
         (definition (list name (nth 3 item) (nth 4 item)))
         (world (dr-world st))
         (admitted (k-admit-local (list :define nil definition) world)))
    (cond ((or (not admitted) (cdr admitted))
           (dr-mark-failed
            (dr-report st (list (err-in (err-make :name (dr-pos item)
                                                  "the checker does not admit the definition; a local definition must be new and not recursive"
                                                  nil)
                                        name "0" nil)))
            name))
          (t (dr-with-world (dr-emit st (emit-define nil (list definition) "ACL2" world))
                            (car admitted))))))

; The state after the local lemma ITEM.
(defun dr-local-lemma (item locals st)
  (let* ((name (dr-name item))
         (formula (nth 3 item))
         (clause (k-clause-form formula))
         (world (dr-world st))
         (admitted (k-admit-lemma name clause world)))
    (cond
     ((not admitted)
      (dr-mark-failed
       (dr-report st (list (err-in (err-make :name (dr-pos item)
                                             "the checker does not admit the lemma; its name must be new"
                                             nil)
                                   name "0" nil)))
       name))
     ((dr-uses-failed-p item locals st)
      (dr-mark-failed (dr-with-world st admitted) name))
     (t
      (mv-let (errs pf)
        (el-body (nth 4 item) formula clause name world (dr-settings st))
        (cond
         ((not (el-traces-only-p errs))
          (dr-mark-failed (dr-with-world (dr-report st errs) admitted) name))
         ((dr-steps-p st)
          (let ((r (emit-steps pf clause "ACL2" world)))
            (if (pf-fail-p r)
                (dr-mark-failed (dr-with-world (dr-report st (list (dr-fault name r)))
                                               admitted)
                                name)
              (dr-with-world
               (dr-emit (dr-emit (dr-report st errs) (car r))
                        (emit-lemma name (caddr r) clause "ACL2" (cadr r)))
               (k-admit-lemma name clause (cadr r))))))
         (t (let ((datum (emit-proof pf clause world)))
              (if (emit-check datum clause world)
                  (dr-with-world
                   (dr-emit (dr-report st errs)
                            (emit-lemma name datum clause "ACL2" world))
                   admitted)
                (dr-mark-failed (dr-with-world (dr-report st (cons (dr-rejected name pf clause)
                                                                   errs))
                                               admitted)
                                name))))))))))

; The state after the local entries named NAMES.
(defun dr-emit-locals (names locals st)
  (if (consp names)
      (let ((item (dr-local (car names) locals)))
        (dr-emit-locals (cdr names) locals
                        (dr-mark-done (if (equal (dr-kind item) :define)
                                          (dr-local-define item st)
                                        (dr-local-lemma item locals st))
                                      (car names))))
    st))

; == Statements ==

; The state after the pending theorem PENDING, proved by ITEM.
(defun dr-theorem (pending item locals st)
  (mv-let (nerrs names)
    (dr-needed item locals (dr-done st))
    (let* ((st (dr-emit-locals names locals (dr-report st nerrs)))
           (world (dr-world st))
           (formula (k-theorem-formula pending))
           (name (dr-name item))
           (failed (dr-uses-failed-p item locals st)))
      (mv-let (errs pf)
        (if failed
            (mv nil nil)
          (el-body (nth 3 item) formula (list formula) name world (dr-settings st)))
        (let ((st (dr-report st errs))
              (holes (and (el-hole-p errs) (el-holes-only-p errs) (pf-p pf))))
          (cond
           ((or failed (el-failures-p errs))
            (dr-with-world (dr-emit st (emit-skip)) (k-skip pending world)))
           ((and (el-hole-p errs) (not (pf-p pf)))
            ; Holes whose chain left no proof, as a draft term ? does
            ; (SPEC.md, 12.3): the statement is skipped.
            (dr-with-world (dr-emit st (emit-skip)) (k-skip pending world)))
           ((or holes (dr-steps-p st))
            ; The step mode, and a proof with holes (SPEC.md, 12.2 and
            ; 12.3): each step a lemma, then the entry, (skip) for holes.
            (let ((r (emit-steps pf (list formula) "ACL2" world)))
              (cond ((pf-fail-p r)
                     (dr-with-world (dr-emit (dr-report st (list (dr-fault name r)))
                                             (emit-skip))
                                    (k-skip pending world)))
                    (holes
                     (dr-with-world (dr-emit (dr-emit st (car r)) (emit-skip))
                                    (k-skip pending (cadr r))))
                    (t
                     (dr-with-world (dr-emit (dr-emit st (car r))
                                             (emit-by (list (caddr r)) "ACL2" (cadr r)))
                                    (k-finish pending (cadr r)))))))
           (t
            (let ((datum (emit-proof pf (list formula) world)))
              (if (emit-check datum (list formula) world)
                  (dr-with-world
                   (dr-emit st (emit-by (list datum) "ACL2" world))
                   (k-finish pending world))
                (dr-with-world
                 (dr-emit (dr-report st (list (dr-rejected name pf (list formula))))
                          (emit-skip))
                 (k-skip pending world)))))))))))

; The state after the pending recursive definition PENDING, whose
; termination ITEM proves.
(defun dr-termination (pending item locals st)
  (mv-let (nerrs names)
    (dr-needed item locals (dr-done st))
    (let* ((st (dr-emit-locals names locals (dr-report st nerrs)))
           (world (dr-world st)))
      (mv-let (errs text)
        (el-termination-entry item pending (k-pending-definitions pending) world
                              (dr-settings st))
        (let ((st (dr-report st errs)))
          (if (el-failures-p errs)
              (dr-with-world (dr-emit st (emit-skip)) (k-skip pending world))
            (dr-with-world (dr-emit st text) (k-finish pending world))))))))

; The pairing error MESSAGE about NAME at POS.
(defun dr-pairing (name pos message)
  (err-in (err-make :pairing pos
                    (concatenate 'string message " " (err-symbol-text name))
                    nil)
          name "0" nil))

; The state after the pending statement PENDING, admitted into WORLD.
(defun dr-pending (pending world items locals st)
  (let* ((name (k-pending-name pending))
         (kind (k-pending-kind pending))
         (item-kind (if (equal kind :theorem) :proof :termination))
         (found (dr-named item-kind name items))
         (st (dr-with-world st world)))
    (cond
     ((equal kind :constrain)
      (dr-with-world (dr-emit (dr-report st (list (dr-pairing name nil "this version cannot prove the constraint")))
                              (emit-skip))
                     (k-skip pending world)))
     ((atom found)
      (dr-with-world (dr-emit (dr-report st (list (dr-pairing name nil "no proof is given for the statement")))
                              (emit-skip))
                     (k-skip pending world)))
     ((consp (cdr found))
      (dr-with-world (dr-emit (dr-report (dr-mark-paired (dr-mark-paired st (car found))
                                                         (cadr found))
                                         (list (dr-pairing name (dr-pos (cadr found))
                                                           "a second proof is given for the statement")))
                              (emit-skip))
                     (k-skip pending world)))
     ((equal kind :theorem)
      (dr-theorem pending (car found) locals (dr-mark-paired st (car found))))
     (t (dr-termination pending (car found) locals (dr-mark-paired st (car found)))))))

; The state after the statements at CURSOR.
(defun dr-walk (cursor items locals st)
  (let* ((world (dr-world st))
         (next (k-next cursor world)))
    (cond
     ((equal (car next) :end) st)
     ((equal (car next) :error)
      (dr-report st (list (err-make :syntax nil
                                    (concatenate 'string "the checker cannot read statement "
                                                 (err-integer-text (cadr next)))
                                    nil))))
     (t
      (let ((prepared (k-prepare (cadr next) world)))
        (cond
         ((not prepared)
          (dr-report st (list (err-make :pairing nil
                                        (concatenate 'string "the checker rejects statement "
                                                     (err-integer-text (caddr next)))
                                        nil))))
         ((not (cdr prepared))
          (dr-walk (cadddr next) items locals (dr-with-world st (car prepared))))
         (t (dr-walk (cadddr next) items locals
                     (dr-pending (cdr prepared) (car prepared) items locals st)))))))))

; The names of the local items LOCALS not among DONE, in source order.
(defun dr-leftover-names (locals done)
  (if (consp locals)
      (if (member-equal (dr-name (car locals)) done)
          (dr-leftover-names (cdr locals) done)
        (cons (dr-name (car locals)) (dr-leftover-names (cdr locals) done)))
    nil))

; The state ST with the reports of the local entries that no statement's
; entry carried, elaborated in the world after the last statement so
; that their errors are reported. No pending statement remains to carry
; them, so they are not written (spec/formats.md, section 7), and the
; state's output is not used.
(defun dr-check-leftovers (locals st)
  (let ((names (dr-leftover-names locals (dr-done st))))
    (if (consp names)
        (mv-let (errs order)
          (dr-need-all names locals (dr-done st) nil nil)
          (dr-emit-locals (reverse order) locals (dr-report st errs)))
      st)))

; The pairing errors of the proofs and terminations of ITEMS that name
; no statement.
(defun dr-unpaired (items paired)
  (if (consp items)
      (let ((item (car items)))
        (if (and (member-eq (dr-kind item) '(:proof :termination))
                 (not (member-equal item paired)))
            (cons (dr-pairing (dr-name item) (dr-pos item)
                              "no statement with obligations is named")
                  (dr-unpaired (cdr items) paired))
          (dr-unpaired (cdr items) paired)))
    nil))

; The world after every statement at CURSOR, each admitted as if proved.
(defun dr-final-world (cursor world)
  (let ((next (k-next cursor world)))
    (if (equal (car next) :event)
        (let ((prepared (k-prepare (cadr next) world)))
          (if prepared
              (dr-final-world (cadddr next)
                              (if (cdr prepared)
                                  (k-skip (cdr prepared) (car prepared))
                                (car prepared)))
            world))
      world)))

; == Locating errors found while reading ==
;
; An error that translation finds carries only its offset. Its form and
; step are found from the offsets that the reader records: the form,
; element or step that holds an offset is the last one that begins at
; or before it.

; The index, from N, of the last of the WHERES that begins at or before
; OFFSET, or LAST when none after N does.
(defun dr-last-before (offset wheres n last)
  (if (consp wheres)
      (if (<= (tr-pos (car wheres)) offset)
          (dr-last-before offset (cdr wheres) (+ n 1) n)
        last)
    last))

; The text of the path of the step that holds OFFSET in the step forms
; XS, whose WHEREs are WS, numbered from 1, after the path text PREFIX.
(mutual-recursion
(defun dr-step-path (offset xs ws prefix)
  (let ((i (dr-last-before offset ws 0 nil)))
    (if (not i)
        (if (equal prefix "") "0" prefix)
      (let* ((x (nth i xs))
             (w (nth i ws))
             (path (concatenate 'string prefix (if (equal prefix "") "" ".")
                                (err-integer-text (+ i 1))))
             (head (tr-head x))
             (elems (if (consp w) (cdr w) nil)))
        (cond ((and (equal head "CALC") (consp x))
               (let ((e (dr-last-before offset elems 0 nil)))
                 (if (and e (<= 2 e))
                     (concatenate 'string path "/"
                                  (err-integer-text (+ 1 (floor (- e 2) 3))))
                   path)))
              ((and (member-equal head '("CASES" "INDUCT")) (consp x))
               (dr-case-path offset (cdr x) (cdr elems) path 1))
              (t path))))))

; The path of OFFSET among the elements XS of a cases or induct step,
; whose WHEREs are WS, counting its case forms from C.
(defun dr-case-path (offset xs ws path c)
  (if (and (consp xs) (consp ws))
      (let ((x (car xs))
            (w (car ws)))
        (if (and (consp x) (tr-named-p (car x) "CASE"))
            (if (and (<= (tr-pos w) offset)
                     (or (atom (cdr ws)) (< offset (tr-pos (car (cdr ws))))))
                (dr-step-path offset (cdr (cdr x))
                              (if (consp w) (cdr (cdr (cdr w))) nil)
                              (concatenate 'string path "." (err-integer-text c)))
              (dr-case-path offset (cdr xs) (cdr ws) path (+ c 1)))
          (dr-case-path offset (cdr xs) (cdr ws) path c)))
    path))
)

; The number of header elements before the body of a top-level form
; whose head is HEAD, or NIL for a form with no steps.
(defun dr-body-start (head)
  (cond ((equal head "PROOF") 2)
        ((equal head "LEMMA") 3)
        ((equal head "TERMINATION") 4)
        (t nil)))

(defun dr-entry-wheres (entries)
  (if (consp entries)
      (cons (cdr (car entries)) (dr-entry-wheres (cdr entries)))
    nil))

; The error E with the context of the form and step that hold its
; offset, among the ENTRIES.
(defun dr-locate (e entries)
  (if (or (err-context e) (not (err-where e)))
      e
    (let* ((offset (err-where e))
           (i (dr-last-before offset (dr-entry-wheres entries) 0 nil)))
      (if (not i)
          e
        (let* ((entry (nth i entries))
               (d (car entry))
               (w (cdr entry))
               (name (if (and (consp d) (consp (cdr d)) (tr-name-p (cadr d)))
                         (cadr d)
                       nil))
               (k (dr-body-start (tr-head d))))
          (cond ((not name) e)
                ((or (not k) (not (consp w)) (< offset (tr-pos (tr-nth-where k w))))
                 (err-in e name "0" nil))
                ((eq (nth k d) :by) (err-in e name "1" nil))
                (t (err-in e name
                           (dr-step-path offset (nthcdr k d) (nthcdr k (cdr w)) "")
                           nil))))))))

(defun dr-locate-all (es entries)
  (if (consp es)
      (cons (dr-locate (car es) entries) (dr-locate-all (cdr es) entries))
    nil))

; == Output ==

(defun dr-join (strings)
  (if (consp strings)
      (concatenate 'string (car strings) (dr-join (cdr strings)))
    ""))

; The number of the errors ES that are not holes.
(defun dr-error-count (es)
  (if (consp es)
      (+ (if (member-eq (err-class (car es)) (quote (:hole :trace))) 0 1)
         (dr-error-count (cdr es)))
    0))

; The output of INTERFACE.md, section 5.2.
(defun dr-output (errs proofs report)
  (let ((n (dr-error-count errs)))
    (concatenate 'string
                 (if (equal n 0) "ok" (concatenate 'string "errors " (err-integer-text n)))
                 (err-newline)
                 (err-integer-text (length proofs)) (err-newline)
                 proofs report)))

; The value of the option word source=NAME among WORDS, or "source".
(defun dr-source-name (words)
  (if (consp words)
      (let ((w (car words)))
        (if (and (< 7 (length w)) (equal (subseq w 0 7) "source="))
            (subseq w 7 (length w))
          (dr-source-name (cdr words))))
    "source"))

; The compiler's entry: the output for the input frame TEXT.
(defun main (text)
  (let ((fields (k-frame-fields text 9)))
    (if (not fields)
        (dr-output (list (err-make :syntax nil "" nil)) ""
                   (concatenate 'string "invalid input frame" (err-newline)))
      (let* ((options (k-options (car fields)))
             (source (dr-source-name options))
             (world (k-input-world (member-equal "audit" options)
                                   (nth 1 fields) (nth 2 fields) (nth 3 fields)
                                   (nth 4 fields) (nth 5 fields))))
        (if (stringp world)
            (dr-output (list (err-make :syntax nil "" nil)) ""
                       (concatenate 'string "the inputs are rejected: " world
                                    (err-newline)))
          (let* ((missing (k-require-prelude world))
                 (statements (nth 6 fields))
                 (src (nth 7 fields))
                 (stext (car src))
                 (start (cadr src))
                 (final (dr-final-world (k-cursor statements) world)))
            (if missing
                (dr-output (list (err-make :name nil "" nil)) ""
                           (err-report (err-make :name nil
                                                 "the prelude's facts are missing from the world"
                                                 (list (cons "missing" missing)))
                                       source stext start))
              (mv-let (rerr entries)
                (rd-text stext start (cddr src) final)
                (mv-let (merr macro-entries)
                  (let ((mac (nth 8 fields)))
                    (rd-macro-text (car mac) (cadr mac) (cddr mac) final))
                (cond
                 (rerr
                  (dr-output (list rerr) "" (err-report rerr source stext start)))
                 (merr
                  (let ((mac (nth 8 fields)))
                    (dr-output (list merr) ""
                               (err-report merr "macros" (car mac) (cadr mac)))))
                 (t
                  (mv-let (terrs items)
                    (tr-text entries macro-entries final)
                    (if terrs
                        (let ((terrs (dr-locate-all terrs entries)))
                          (dr-output terrs "" (err-reports terrs source stext start)))
                      (let* ((locals (dr-locals items))
                             (st (dr-walk (k-cursor statements) items locals
                                          (dr-state world nil nil nil nil nil
                                                    (cons (cons :transitivities
                                                                (dr-transitivities items))
                                                          options))))
                             (errs (append (reverse (dr-errs (dr-check-leftovers locals st)))
                                           (dr-unpaired items (dr-paired st)))))
                        (dr-output errs
                                   (concatenate 'string (emit-in-package "ACL2")
                                                (dr-join (reverse (dr-out st))))
                                   (err-reports errs source stext start))))))))))))))))
