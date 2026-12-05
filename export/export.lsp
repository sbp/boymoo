; The shell of the exporter of PLAN.md, step 2.  export/book.sh loads it
; into ACL2 after the world to be exported is in place and after the books
; build/export/acl2/canon and build/export/acl2/guards, which
; export/certify.sh certifies, and calls
; BX-EXPORT-LIBRARY or BX-EXPORT-BOOK.  The core decides every form that
; is written; the shell does what needs the state of the session:
;
;   - it takes the world from the session;
;   - it translates the bodies of functions in program mode that the world
;     does not store, which the core asks for (BX-TRANSLATION-REQUESTS),
;     with ACL2's TRANSLATE-CMP, and hands the results to the core;
;   - it reads the local events of each book from the book's source, for
;     the prover's aids, and hands the core the directory of ACL2's books
;     and the directory in which ACL2 runs, by which books are named;
;   - it writes the statements and programs as ACL2 events. The reports
;     and prover aids are printed as tool data. Each file begins with
;     (in-package "ACL2"). BM-FORM-IN of checks/canon.lisp prints its
;     forms with the symbols that ACL2 can read in that package.
;
; The shell is in program mode. EC-CALL checks a core entry's guard
; before running its guard-verified Lisp code.

(in-package "ACL2")

(program)
(set-state-ok t)

;;; Translation

; The pair (FN . (:ok . TERM)), or (FN . (:error . MESSAGE)), for the body
; BODY of the function FN in program mode.  Calls of functions that ACL2
; holds untouchable are allowed, as when ACL2 built itself.

(defun bx-translate (fn body wrld)
  (mv-let (erp val)
    (translate-cmp body t nil t 'bx-translate wrld
                   (default-state-vars nil :temp-touchable-fns t
                                       :temp-touchable-vars t))
    (if erp
        (cons fn (cons :error (fms-to-string "~@0" (list (cons #\0 val)))))
      (cons fn (cons :ok val)))))

(defun bx-translations (requests wrld)
  (cond ((endp requests) nil)
        (t (cons (bx-translate (car (car requests)) (cdr (car requests)) wrld)
                 (bx-translations (cdr requests) wrld)))))

;;; The local events of the books, for the prover's aids

; The local events of a list of forms read from a book: those at the top
; level, and those inside ENCAPSULATE, PROGN and a DEFSECTION.

(defun bx-skip-keywords (forms)
  (cond ((and (consp forms) (keywordp (car forms)) (consp (cdr forms)))
         (bx-skip-keywords (cddr forms)))
        (t forms)))

(defun bx-locals (forms)
  (cond ((atom forms) nil)
        (t (let ((form (car forms)))
             (append
              (cond ((atom form) nil)
                    ((eq (car form) 'local) (list (cadr form)))
                    ((eq (car form) 'encapsulate) (bx-locals (cddr form)))
                    ((member-eq (car form) '(progn progn!)) (bx-locals (cdr form)))
                    ((and (symbolp (car form))
                          (member-equal (symbol-name (car form))
                                        '("DEFSECTION" "DEFSECTION-PROGN"))
                          (consp (cdr form)))
                     (bx-locals (bx-skip-keywords (cddr form))))
                    (t nil))
              (bx-locals (cdr forms)))))))

(defun bx-read-forms (channel acc state)
  (mv-let (eofp obj state)
    (read-object channel state)
    (if eofp
        (mv (reverse acc) state)
      (bx-read-forms channel (cons obj acc) state))))

; The forms of the book whose source is the file FILE, read in the package
; its first form names.  Returns (mv forms state), with FORMS :error if
; the file cannot be opened.

(defun bx-book-forms (file state)
  (mv-let (channel state)
    (open-input-channel file :object state)
    (if (null channel)
        (mv :error state)
      (mv-let (eofp first state)
        (read-object channel state)
        (if eofp
            (pprogn (close-input-channel channel state) (mv nil state))
          (let ((pkg (case-match first
                       (('in-package (& . &)) nil)
                       (('in-package name) name)
                       (& nil)))
                (old (current-package state)))
            (if (and (stringp pkg)
                     (find-package-entry pkg (known-package-alist state)))
                (mv-let (erp val state)
                  (set-current-package pkg state)
                  (declare (ignore erp val))
                  (mv-let (forms state)
                    (bx-read-forms channel nil state)
                    (mv-let (erp val state)
                      (set-current-package old state)
                      (declare (ignore erp val))
                      (pprogn (close-input-channel channel state)
                              (mv (cons first forms) state)))))
              (mv-let (forms state)
                (bx-read-forms channel nil state)
                (pprogn (close-input-channel channel state)
                        (mv (cons first forms) state))))))))))

(defun bx-local-items (name events)
  (cond ((endp events) nil)
        (t (cons (list "local" (list name (car events)))
                 (bx-local-items name (cdr events))))))

; The logic definitions introduced with their rules disabled. Scan the
; source contexts that introduce exported definitions, including cliques.

(defun bx-disabled-definitions (forms acc)
  (if (endp forms)
      acc
    (let ((form (car forms)))
      (bx-disabled-definitions
       (cdr forms)
       (cond ((atom form) acc)
             ((member-eq (car form) '(defund defund-nx))
              (add-to-set-eq (cadr form) acc))
             ((and (member-eq (car form) '(defund-inline defund-notinline))
                   (symbolp (cadr form)))
              (add-to-set-eq (add-suffix (cadr form)
                                        (if (eq (car form) 'defund-inline)
                                            *inline-suffix*
                                          *notinline-suffix*))
                             acc))
             ((member-eq (car form) '(progn progn! mutual-recursion))
              (bx-disabled-definitions (cdr form) acc))
             ((eq (car form) 'encapsulate)
              (bx-disabled-definitions (cddr form) acc))
             ((and (symbolp (car form))
                   (member-equal (symbol-name (car form)) '("DEFSECTION" "DEFSECTION-PROGN")))
              (bx-disabled-definitions (bx-skip-keywords (cddr form)) acc))
             (t acc))))))

; Read the local events, disabled definitions, and source read errors of
; the books in FILES: (mv locals disabled notes state).

(defun bx-local-forms (files locals disabled notes state)
  (cond ((endp files) (mv (reverse locals) disabled (reverse notes) state))
        (t (mv-let (forms state)
             (bx-book-forms (car files) state)
             (let ((name (ec-call
                          (bx-book-name (car files) (system-books-dir state)
                                        (cbd)))))
               (if (eq forms :error)
                   (bx-local-forms (cdr files) locals disabled
                                   (cons (ec-call
                                          (bx-note "source of a book not read" name))
                                         notes)
                                   state)
                 (bx-local-forms (cdr files)
                                 (revappend (bx-local-items name (bx-locals forms))
                                            locals)
                                 (bx-disabled-definitions forms disabled)
                                 notes state)))))))

; A redundant :? measure records the measured variables alone. Recover the
; explicit measure from the local definition on which redundancy depends.

(defun bx-source-definition-termination (form relation wrld)
  (let* ((name (cadr form))
         (source (car (fetch-dcl-field :measure (butlast (cdddr form) 1)))))
    (and source
         (equal (caddr form) (getpropc name 'formals nil wrld))
         (let ((body (bx-translate name (car (last form)) wrld))
               (measure (bx-translate name source wrld)))
           (and (eq (cadr body) :ok)
                (eq (cadr measure) :ok)
                (equal (cddr body) (getpropc name 'unnormalized-body nil wrld))
                (list name (cddr measure) relation))))))

(defun bx-redundant-source-measures (forms wrld)
  (if (endp forms)
      nil
    (let* ((form (car forms))
           (rest (bx-redundant-source-measures (cdr forms) wrld)))
      (cond ((atom form) rest)
            ((member-eq (car form) '(defun defn))
             (let* ((just (getpropc (cadr form) 'justification nil wrld))
                    (stored (and just (access justification just :measure)))
                    (entry (and (consp stored) (eq (car stored) :?)
                                (bx-source-definition-termination
                                 form (access justification just :rel) wrld))))
               (if entry (cons entry rest) rest)))
            ((eq (car form) 'mutual-recursion)
             (append (bx-redundant-source-measures (cdr form) wrld) rest))
            (t rest)))))

(defun bx-system-book-forms (book state)
  (bx-book-forms (concatenate 'string (system-books-dir state) book ".lisp") state))

(defun bx-euclid-source-termination (locals wrld state)
  (if (member-equal '("local" ("projects/numbers/euclid" (include-book "support/euclid"))) locals)
      (mv-let (forms state)
        (bx-system-book-forms "projects/numbers/support/euclid" state)
        (mv (and (not (eq forms :error)) (bx-redundant-source-measures forms wrld)) state))
    (mv nil state)))

; EXPO reuses a definition proved in a local book. Its measure constructs old
; ACL2 ordinals, and that proof uses the relation selected in the local book.

(defun bx-expo-source-relation (forms relation wrld)
  (if (endp forms)
      nil
    (let ((form (car forms)))
      (cond ((and (consp form) (eq (car form) 'set-well-founded-relation))
             (bx-expo-source-relation (cdr forms) (cadr form) wrld))
            ((and (consp form) (eq (car form) 'defund) (eq (cadr form) 'expo))
             (and (eq relation 'e0-ord-<)
                  (bx-source-definition-termination form relation wrld)))
            (t (bx-expo-source-relation (cdr forms) relation wrld))))))

(defun bx-expo-source-termination (locals wrld state)
  (if (member-equal '("local" ("rtl/rel9/arithmetic/expo" (include-book "expo-proofs"))) locals)
      (mv-let (forms state)
        (bx-system-book-forms "rtl/rel9/arithmetic/expo-proofs" state)
        (let ((entry (and (not (eq forms :error)) (bx-expo-source-relation forms nil wrld))))
          (mv (and entry (list entry)) state)))
    (mv nil state)))

(defun bx-book-termination-options (locals wrld state)
  (mv-let (euclid state)
    (bx-euclid-source-termination locals wrld state)
    (mv-let (expo state)
      (bx-expo-source-termination locals wrld state)
      (mv (append euclid expo) state))))

;;; Writing

; The package that every file written is read in.  It is declared by the
; ground theory and is not hidden, so that an in-package statement may
; name it at the start of every text (spec/formats.md, section 2).

(defconst *bx-text-package* "ACL2")

(defun bx-unused-definition-formals (def)
  (set-difference-eq (cadr def) (all-vars (caddr def))))

(defun bx-call-result-count (name state-result-p wrld)
  (let ((results (getpropc name 'stobjs-out nil wrld)))
    (and (consp (cdr results)) (subsetp-eq results '(nil state))
         (iff state-result-p (member-eq 'state results))
         (len results))))

; A multiple-value return is stored as a proper CONS list. Write native
; MV at the return positions of a native multiple-result signature.

(defun bx-result-terms (term)
  (case-match term
    (('quote nil) (mv t nil))
    (('cons value next)
     (mv-let (ok rest)
       (bx-result-terms next)
       (mv ok (cons value rest))))
    (& (mv nil nil))))

(defun bx-mv-result (term n)
  (cond ((or (variablep term) (fquotep term)) term)
        ((eq (ffn-symb term) 'if)
         (list 'if (fargn term 1) (bx-mv-result (fargn term 2) n)
               (bx-mv-result (fargn term 3) n)))
        ((eq (ffn-symb term) 'return-last)
         (list 'return-last (fargn term 1)
               (if (equal (fargn term 1) ''mbe1-raw)
                   (bx-mv-result (fargn term 2) n)
                 (fargn term 2))
               (bx-mv-result (fargn term 3) n)))
        ((flambda-applicationp term)
         (cons (list 'lambda (lambda-formals (ffn-symb term))
                     (bx-mv-result (lambda-body (ffn-symb term)) n))
               (fargs term)))
        (t (mv-let (ok values)
             (bx-result-terms term)
             (if (and ok (= (len values) n)) (cons 'mv values) term)))))

(defun bx-source-result-count (term state-result-p wrld)
  (cond ((or (variablep term) (fquotep term)) nil)
        ((flambda-applicationp term)
         (bx-source-result-count (lambda-body (ffn-symb term)) state-result-p wrld))
        ((eq (ffn-symb term) 'if)
         (or (bx-source-result-count (fargn term 2) state-result-p wrld)
             (bx-source-result-count (fargn term 3) state-result-p wrld)))
        ((eq (ffn-symb term) 'return-last)
         (bx-source-result-count (fargn term 3) state-result-p wrld))
        ((and state-result-p (eq (ffn-symb term) 'cons))
         (mv-let (ok values)
           (bx-result-terms term)
           (and ok (consp (cdr values)) (member-eq 'state values) (len values))))
        (t (bx-call-result-count (ffn-symb term) state-result-p wrld))))

; ACL2 translates MV-LET to an outer lambda that receives the value list
; and an inner lambda that binds each MV-NTH in order. Free variables of
; the body pass through both lambdas unchanged. An ignored projection is
; wrapped in HIDE.

(defun bx-mv-projections (vars actuals mv-var index n)
  (cond ((>= index n) (mv (equal vars actuals) nil))
        ((and (consp vars) (consp actuals))
         (let* ((expected (list 'mv-nth (kwote index) mv-var))
                (hidden (equal (car actuals) (list 'hide expected))))
           (if (or hidden (equal (car actuals) expected))
               (mv-let (ok ignored)
                 (bx-mv-projections (cdr vars) (cdr actuals) mv-var (1+ index) n)
                 (mv ok (if hidden (cons (car vars) ignored) ignored)))
             (mv nil nil))))
        (t (mv nil nil))))

(defun bx-mv-bindings (formals actuals body state-p wrld)
  (if (and (consp formals) (consp actuals)
           (equal (cdr formals) (cdr actuals)) (lambda-applicationp body))
      (let* ((inner (lambda-formals (ffn-symb body)))
             (state-count (and state-p (bx-source-result-count (car actuals) t wrld)))
             (n (or state-count (bx-source-result-count (car actuals) nil wrld))))
        (if n
            (mv-let (ok ignored)
              (bx-mv-projections inner (fargs body) (car formals) 0 n)
              (let ((names (and ok (take n inner))))
                (if (and names (iff state-count (member-eq 'state names)))
                    (mv names ignored n)
                  (mv nil nil nil))))
          (mv nil nil nil)))
    (mv nil nil nil)))

(defun bx-binding-declaration (names ignored)
  (let ((ignorable (set-difference-eq names ignored)))
    (cons 'declare
          (append (and ignored (list (cons 'ignore ignored)))
                  (and ignorable (list (cons 'ignorable ignorable)))))))

; The translated multi-formal lambda of a one-binding STATE LET also
; passes the body variables through unchanged.

(defun bx-let-state-value (formals actuals)
  (cond ((or (endp formals) (endp actuals)) nil)
        ((eq (car formals) 'state)
         (and (not (eq (car actuals) 'state)) (equal (cdr formals) (cdr actuals))
              (car actuals)))
        ((eq (car formals) (car actuals))
         (bx-let-state-value (cdr formals) (cdr actuals)))
        (t nil)))

(mutual-recursion
 (defun bx-native-term (term state-p multiple-p wrld)
   (cond ((or (variablep term) (fquotep term)) term)
         ((eq (ffn-symb term) 'if)
          (list 'if (bx-native-term (fargn term 1) state-p nil wrld)
                (bx-native-term (fargn term 2) state-p multiple-p wrld)
                (bx-native-term (fargn term 3) state-p multiple-p wrld)))
         ((eq (ffn-symb term) 'return-last)
          (list 'return-last (bx-native-term (fargn term 1) state-p nil wrld)
                (bx-native-term (fargn term 2) state-p
                                (and multiple-p (equal (fargn term 1) ''mbe1-raw)) wrld)
                (bx-native-term (fargn term 3) state-p multiple-p wrld)))
         ((eq (ffn-symb term) 'mv-list)
          (list 'mv-list (bx-native-term (fargn term 1) state-p nil wrld)
                (bx-native-term (fargn term 2) state-p t wrld)))
         ((flambda-applicationp term)
          (let* ((formals (lambda-formals (ffn-symb term)))
                 (body (lambda-body (ffn-symb term)))
                 (actuals (fargs term))
                 (state-value (and state-p (consp (cdr formals))
                                   (bx-let-state-value formals actuals))))
            (mv-let (names ignored n)
              (bx-mv-bindings formals actuals body state-p wrld)
              (cond (names
                     (list 'mv-let names
                           (bx-native-term (bx-mv-result (car actuals) n) state-p t wrld)
                           (bx-binding-declaration names ignored)
                           (bx-native-term (lambda-body (ffn-symb body)) state-p multiple-p wrld)))
                    (state-value
                     (list 'let
                           (list (list 'state (bx-native-term state-value state-p nil wrld)))
                           (bx-native-term body state-p multiple-p wrld)))
                    (t (cons (list 'lambda formals (bx-native-term body state-p multiple-p wrld))
                             (bx-native-args actuals state-p wrld)))))))
         (t (let* ((name (ffn-symb term))
                   (call (cons name (bx-native-args (fargs term) state-p wrld)))
                   (count (and (not multiple-p) (bx-call-result-count name nil wrld))))
              (if count
                  (list '(lambda (boymoo-mv-list-data) boymoo-mv-list-data)
                        (list 'mv-list (kwote count) call))
                call)))))
 (defun bx-native-args (args state-p wrld)
   (if (endp args)
       nil
     (cons (bx-native-term (car args) state-p nil wrld)
           (bx-native-args (cdr args) state-p wrld)))))

(defun bx-fieldless-stobj (name wrld)
  (and name
       (let ((event (get-event name wrld)))
         (and (eq (car event) 'defstobj) (null (cddr event)) (cadr event)))))

(defun bx-native-stobjs (places wrld)
  (cond ((endp places) nil)
        ((or (eq (car places) 'state) (bx-fieldless-stobj (car places) wrld))
         (cons (car places) (bx-native-stobjs (cdr places) wrld)))
        (t (bx-native-stobjs (cdr places) wrld))))

(defun bx-native-definitions (defs rulers program boot-hi measures measure-hints attach-targets wrld)
  (if (endp defs)
      nil
    (let* ((name (caar defs))
           (formals (cadar defs))
           (ignored (bx-unused-definition-formals (car defs)))
           (program-p (and program (bx-programp name wrld)))
           (non-executable (and boot-hi (getpropc name 'non-executablep nil wrld)))
           (inputs (getpropc name 'stobjs-in nil wrld))
           (stobjs (cond (boot-hi (bx-native-stobjs inputs wrld))
                         ((and program (member-eq 'state inputs)) '(state))
                         (t nil)))
           (state-p (member-eq 'state stobjs))
           ; ACL2 treats single-threaded objects and multiple values as ordinary logical
           ; operands in the body of a logic-mode non-executable definition.
           (native-body-p (and boot-hi (not (eq non-executable t))))
           (results (getpropc name 'stobjs-out nil wrld))
           (count (and (consp (cdr results))
                       (subsetp-eq results (cons nil (bx-native-stobjs results wrld)))
                       (len results)))
           (body (if (and native-body-p count) (bx-mv-result (caddar defs) count)
                   (caddar defs)))
           (just (and (not program-p) (getpropc name 'justification nil wrld)))
           (measure (assoc-eq name measures))
           (xargs (append (list :ruler-extenders rulers)
                          (and program-p (list :mode :program))
                          (and (or (eq non-executable t)
                                   (and program-p (eq non-executable :program)))
                               (list :non-executable non-executable))
                          (and stobjs (list :stobjs (if (cdr stobjs) stobjs (car stobjs))))
                          (and just
                               (list :measure (if measure (cadr measure)
                                                (access justification just :measure))
                                     :well-founded-relation (if measure (caddr measure)
                                                              (access justification just :rel))))
                          (let ((hints (and (not program-p) (cdr (assoc-eq name measure-hints)))))
                            (and hints (list :hints hints)))
                          (cond ((and (member-eq 'witness-eval-restriction-default attach-targets)
                                      (member-eq name '(magic-ev magic-ev-lst)))
                                 (list :guard (getpropc name 'guard ''t wrld) :verify-guards nil))
                                ((member-eq name attach-targets)
                                 (list :guard (getpropc name 'guard ''t wrld) :verify-guards t))
                                ((and boot-hi (or stobjs (eq non-executable t)))
                                 (list :verify-guards nil))
                                (t nil)))))
      (cons (list 'defun name formals
                  (list* 'declare (cons 'xargs xargs)
                         (and ignored (list (cons 'ignorable ignored))))
                  (if native-body-p (bx-native-term body state-p count wrld) body))
            (bx-native-definitions (cdr defs) rulers program boot-hi
                                   measures measure-hints attach-targets wrld)))))

(defun bx-signature-places (stobjs)
  (if (endp stobjs)
      nil
    (cons (or (car stobjs) '*) (bx-signature-places (cdr stobjs)))))

(defun bx-state-signature-p (inputs outputs)
  (or (member-eq 'state inputs) (member-eq 'state outputs)))

(defun bx-native-signatures (pairs attached wrld)
  (if (endp pairs)
      nil
    (let* ((name (caar pairs))
           (inputs (getpropc name 'stobjs-in nil wrld))
           (outputs (getpropc name 'stobjs-out nil wrld))
           (guard (getpropc name 'guard ''t wrld))
           (state-p (bx-state-signature-p inputs outputs))
           (args (if state-p (bx-signature-places inputs)
                   (make-list (cadar pairs) :initial-element '*)))
           (results (if (or state-p (consp (cdr outputs)))
                        (bx-signature-places outputs)
                      '(*))))
      (cons (list* (cons name args) '=>
                   (if (consp (cdr results)) (cons 'mv results) (car results))
                   (and (member-eq name attached) (not (equal guard ''t))
                        (list :formals (formals name wrld) :guard guard)))
            (bx-native-signatures (cdr pairs) attached wrld)))))

(defun bx-witness-formals (arity)
  (if (zp arity)
      nil
    (cons (intern$ (concatenate 'string "BOYMOO-WITNESS-"
                                (coerce (explode-nonnegative-integer arity 10 nil) 'string))
                   "ACL2")
          (bx-witness-formals (1- arity)))))

; The local definitions that can serve as witnesses for a signature.

(defun bx-witness-defs (locals acc)
  (if (endp locals)
      acc
    (let ((event (cadr (cadar locals))))
      (bx-witness-defs (cdr locals)
                       (if (and (consp event) (eq (car event) 'defun))
                           (acons (cadr event) event acc)
                         acc)))))

(defun bx-witness-xargs (args)
  (if (endp args)
      nil
    (if (or (member-eq (car args) '(:guard :measure :well-founded-relation :ruler-extenders))
            (and (eq (car args) :stobjs)
                 (or (eq (cadr args) 'state)
                     (and (consp (cadr args)) (member-eq 'state (cadr args))))))
        (list* (car args) (cadr args) (bx-witness-xargs (cddr args)))
      (bx-witness-xargs (cddr args)))))

(defun bx-witness-declarations (declarations)
  (if (endp declarations)
      nil
    (let ((spec (car declarations))
          (rest (bx-witness-declarations (cdr declarations))))
      (case (car spec)
        ((ignore ignorable) (cons spec rest))
        (xargs (let ((args (bx-witness-xargs (cdr spec))))
                 (if args (cons (cons 'xargs args) rest) rest)))
        (otherwise rest)))))

(defun bx-witness-declare (forms)
  (if (endp forms)
      nil
    (let ((specs (and (consp (car forms)) (eq (caar forms) 'declare)
                      (bx-witness-declarations (cdar forms)))))
      (if specs
          (cons (cons 'declare specs) (bx-witness-declare (cdr forms)))
        (bx-witness-declare (cdr forms))))))

(defun bx-witness-state-formals (formals inputs)
  (if (endp formals)
      nil
    (cons (or (car inputs) (car formals))
          (bx-witness-state-formals (cdr formals) (cdr inputs)))))

(defun bx-default-witness (name arity wrld)
  (let* ((inputs (getpropc name 'stobjs-in nil wrld))
         (outputs (getpropc name 'stobjs-out nil wrld))
         (state-p (bx-state-signature-p inputs outputs))
         (ordinary (bx-witness-formals arity))
         (formals (if state-p (bx-witness-state-formals ordinary inputs) ordinary))
         (ignored (if state-p (set-difference-eq formals inputs) formals))
         (decls (append (and state-p (list (list 'xargs :stobjs (remove-eq nil inputs))))
                        (and ignored (list (cons 'ignore ignored)))))
         (result (if (consp (cdr outputs))
                     (cons 'mv outputs)
                   (and state-p (car outputs)))))
    (list* 'defun name formals
           (append (and decls (list (cons 'declare decls))) (list result)))))

; A witness that tests the two Boolean constants verifies its guards
; directly. The guards of other witnesses can call that predicate.

(defun bx-witness-verification (formals body declarations)
  (let ((variable (car formals))
        (guards (fetch-dcl-field :guard declarations)))
    (and (consp formals) (endp (cdr formals))
         (or (null guards) (equal guards '(t)))
         (equal (fetch-dcl-field :verify-guards declarations) '(t))
         (equal body (list 'or (list 'equal variable t) (list 'equal variable nil)))
         '((declare (xargs :verify-guards t))))))

(defun bx-native-witnesses (pairs witnesses wrld)
  (if (endp pairs)
      nil
    (let* ((name (caar pairs))
           (arity (cadar pairs))
           (definition (cdr (assoc-eq name witnesses)))
           (args (and (consp definition) (caddr definition))))
      (cons (list 'local
                  (if (and definition (true-listp args) (equal (len args) arity))
                      (let ((declarations (butlast (cdddr definition) 1)))
                        (list* 'defun name args
                               (append (bx-witness-declare declarations)
                                       (bx-witness-verification args (car (last definition)) declarations)
                                       (last definition))))
                    (bx-default-witness name arity wrld)))
            (bx-native-witnesses (cdr pairs) witnesses wrld)))))

(defun bx-native-formulas (formulas)
  (if (endp formulas)
      nil
    (cons (list 'defthm (caar formulas) (cadar formulas) :rule-classes nil)
          (bx-native-formulas (cdr formulas)))))

; SYNP's evaluation form is data in a theorem with no rule classes. An
; identity application preserves the data when a function it mentions
; is unavailable in the statement document's ACL2 world.

(defun bx-synp-unavailable-p (names known initial)
  (and (consp names)
       (or (and (not (hons-get (car names) known))
                (not (function-symbolp (car names) initial)))
           (bx-synp-unavailable-p (cdr names) known initial))))

(mutual-recursion
 (defun bx-statement-term (term known initial)
   (cond ((or (variablep term) (fquotep term)) term)
         ((and (eq (ffn-symb term) 'synp)
               (quotep (fargn term 3))
               (pseudo-termp (unquote (fargn term 3)))
               (bx-synp-unavailable-p (all-fnnames (unquote (fargn term 3))) known initial))
          (list 'synp (fargn term 1) (fargn term 2)
                (list '(lambda (boymoo-synp-data) boymoo-synp-data) (fargn term 3))))
         ((flambda-applicationp term)
          (cons (list 'lambda (lambda-formals (ffn-symb term))
                      (bx-statement-term (lambda-body (ffn-symb term)) known initial))
                (bx-statement-terms (fargs term) known initial)))
         (t (cons (ffn-symb term) (bx-statement-terms (fargs term) known initial)))))
 (defun bx-statement-terms (terms known initial)
   (if (endp terms)
       nil
     (cons (bx-statement-term (car terms) known initial)
           (bx-statement-terms (cdr terms) known initial)))))

(defun bx-statement-formulas (formulas known initial)
  (if (endp formulas)
      nil
    (cons (list (caar formulas) (bx-statement-term (cadar formulas) known initial))
          (bx-statement-formulas (cdr formulas) known initial))))

(defun bx-statement-context (statements known initial)
  (if (endp statements)
      (prog2$ (fast-alist-free known) nil)
    (let* ((form (car statements))
           (word (car form))
           (args (cadr form))
           (known (bx-add-names (bx-introduced form) known)))
      (cons (cond ((member-equal word '("theorem" "axiom"))
                   (list word (list (car args) (bx-statement-term (cadr args) known initial))))
                  ((equal word "constrain")
                   (list word (list (car args) (bx-statement-formulas (cadr args) known initial))))
                  (t form))
            (bx-statement-context (cdr statements) known initial)))))

(defun bx-native-theorem-rule-class (name boot-hi wrld)
  (and boot-hi (eq name 'e0-ordinal-well-founded-cnf)
       (let ((rune (cddr (assoc-eq 'e0-ord-< (global-val 'well-founded-relation-alist wrld)))))
         (and (eq (car rune) :well-founded-relation) (eq (cadr rune) name)
              :well-founded-relation))))

(defun bx-native-upgrade (name wrld)
  (and (getpropc name 'predefined nil wrld)
       (member-eq name '(body signature-fns access-event-tuple-namex compute-stobj-flags
                         get-brr-local ens-maybe-brr cancel-dot-dots our-merge-pathnames
                         directory-of-absolute-pathname expand-tilde-to-user-home-dir
                         extend-pathname+ extend-pathname))
       (cons name (and (eq name 'cancel-dot-dots)
                       '((declare (xargs :verify-guards nil)))))))

; The warrant constraint needs its choice witness, its definition witness
; and its theorem hints. The certified world stores the native encapsulate.
(defun bx-native-warrant (signatures attached wrld)
  (and (consp (cdr signatures))
       (let ((warrant (caadr signatures)))
         (and (member-eq warrant attached)
              (warrant-function-namep warrant wrld)
              (let ((event (get-event warrant wrld)))
                (and (eq (car event) 'encapsulate) (cdr event)))))))

(defun bx-warrant-registration (warrant wrld)
  (and (warrant-function-namep warrant wrld)
       (let ((fn (warrant-name-inverse warrant)))
         (list 'badge-table :badge-userfn-structure
               `(put-badge-userfn-structure-tuple-in-alist
                 (make-badge-userfn-structure-tuple ',fn t ',(get-badge fn wrld))
                 (cdr (assoc :badge-userfn-structure (table-alist 'badge-table world)))
                 'defwarrant)
               :put))))

(defun bx-native-event (form program boot-hi witnesses measures measure-hints attach-sources attach-targets wrld)
  (let ((word (car form))
        (args (cadr form)))
    (cond ((member-equal word '("package" "hidden-package"))
           (list "defpkg"
                 (append (list (car args) (kwote (cadr args)))
                         (and (equal word "hidden-package") (list nil nil t)))))
          ((equal word "define")
           (let ((upgrade (and boot-hi (bx-native-upgrade (caadr args) wrld))))
             (if upgrade
                 (list "verify-termination" upgrade)
               (let ((definitions (bx-native-definitions (cdr args) (car args)
                                                         program boot-hi measures measure-hints attach-targets wrld)))
                 (if (endp (cdr definitions))
                     (list "defun" (cdar definitions))
                   (list "mutual-recursion" definitions))))))
          ((equal word "theorem")
           (list "defthm" (append args (list :rule-classes
                                            (bx-native-theorem-rule-class (car args) boot-hi wrld)))))
          ((equal word "axiom")
           (list "defaxiom" (append args (list :rule-classes nil))))
          ((equal word "constrain")
           (list "encapsulate"
                 (or (and boot-hi program (bx-native-warrant (car args) attach-sources wrld))
                     (cons (bx-native-signatures (car args) attach-sources wrld)
                           (append (bx-native-witnesses (car args)
                                                        (and (cadr args) witnesses) wrld)
                                   (bx-native-formulas (cadr args)))))))
          ((equal word "choose")
           (list "defchoose" (append (take 4 args)
                                    (and (car (cddddr args)) (list :strengthen t)))))
          ((equal word "reserve")
           (list "defmacro" (list (car args) nil nil)))
          ((equal word "attach")
           (list "defattach"
                 (if (and boot-hi (getpropc (car args) 'predefined nil wrld))
                     (list args :system-ok t)
                   args)))
          (t (er hard? 'bx-native-event "Unknown event kind ~x0." word)))))

(mutual-recursion
 (defun bx-unused-lambda-p (term)
   (cond ((or (variablep term) (fquotep term)) nil)
         ((flambdap (ffn-symb term))
          (or (set-difference-eq (lambda-formals (ffn-symb term))
                                 (all-vars (lambda-body (ffn-symb term))))
              (bx-unused-lambda-p (lambda-body (ffn-symb term)))
              (bx-unused-lambda-list-p (fargs term))))
         (t (bx-unused-lambda-list-p (fargs term)))))
 (defun bx-unused-lambda-list-p (terms)
   (and (consp terms)
        (or (bx-unused-lambda-p (car terms))
            (bx-unused-lambda-list-p (cdr terms))))))

; The terms of the statements and definitions to be printed as events.

(defun bx-event-terms (form)
  (let ((word (car form))
        (args (cadr form)))
    (cond ((equal word "define") (bx-bodies (cdr args)))
          ((equal word "constrain") (strip-cadrs (cadr args)))
          ((member-equal word '("theorem" "axiom")) (list (cadr args)))
          ((equal word "choose") (list (cadddr args)))
          (t nil))))

(defun bx-native-ignore-setting (forms)
  (cond ((endp forms) nil)
        ((bx-unused-lambda-list-p (bx-event-terms (car forms)))
         (list (list "set-ignore-ok" (list t))))
        (t (bx-native-ignore-setting (cdr forms)))))

(defun bx-native-formal-properties (defs attach-targets wrld)
  (if (endp defs)
      (mv nil nil nil)
    (mv-let (guards measures ignorables)
      (bx-native-formal-properties (cdr defs) attach-targets wrld)
      (let* ((name (caar defs))
             (just (getpropc name 'justification nil wrld))
             (guard (if (member-eq name attach-targets)
                        (getpropc name 'guard ''t wrld)
                      ''t)))
        (mv (cons guard guards)
            (cons (and just (access justification just :measure)) measures)
            (cons (bx-unused-definition-formals (car defs)) ignorables))))))

(defun bx-native-irrelevant-setting (forms attach-targets wrld)
  (if (endp forms)
      nil
    (if (equal (caar forms) "define")
        (let ((defs (cdadar forms)))
          (mv-let (guards measures ignorables)
            (bx-native-formal-properties defs attach-targets wrld)
            (if (irrelevant-non-lambda-slots-clique
                 (strip-cars defs) (strip-cadrs defs) guards nil measures nil
                 ignorables (bx-bodies defs))
                (list (list "set-irrelevant-formals-ok" (list t)))
              (bx-native-irrelevant-setting (cdr forms) attach-targets wrld))))
      (bx-native-irrelevant-setting (cdr forms) attach-targets wrld))))

(defun bx-native-settings (forms attach-targets wrld)
  (append (bx-native-ignore-setting forms)
          (bx-native-irrelevant-setting forms attach-targets wrld)))

(defun bx-program-disabled-names (names disabled wrld)
  (if (endp names)
      nil
    (let ((rest (bx-program-disabled-names (cdr names) disabled wrld)))
      (if (and (member-eq (car names) disabled) (not (bx-programp (car names) wrld)))
          (cons (car names) rest)
        rest))))

(defun bx-native-events (forms program boot-hi witnesses measures measure-hints supports disabled
                               theory-events attach-sources attach-targets wrld)
  (if (endp forms)
      nil
    (let* ((form (car forms))
           (defs (and (equal (car form) "define") (cdadr form)))
           (names (strip-cars defs))
           (support (cdr (assoc-eq (car names) supports)))
           (inactive (and disabled (bx-program-disabled-names names disabled wrld)))
           (permissive (and boot-hi (consp (cdr defs))
                            (chk-mutual-recursion-bad-names names names (bx-bodies defs))))
           (registration (and boot-hi (equal (car form) "attach")
                              (bx-warrant-registration (caadr form) wrld)))
           (name (or (car names) (and (equal (car form) "reserve") (caadr form))))
           (stobj (and boot-hi (bx-fieldless-stobj name wrld)))
           (native (cond (stobj
                          (and (eq name (defstobj-fnname stobj :recognizer :top nil))
                               (list "defstobj" (list stobj))))
                         (t (bx-native-event form program boot-hi witnesses measures measure-hints
                                             attach-sources attach-targets wrld)))))
      (append support
              (and permissive (list (list "set-bogus-mutual-recursion-ok" (list t))))
              (and registration (list (list "table" registration)))
              (and native (list native))
              (and permissive (list (list "set-bogus-mutual-recursion-ok" (list nil))))
              (and inactive (list (list "in-theory" (list (cons 'disable inactive)))))
              (and names (cdr (assoc-eq (car names) theory-events)))
              (bx-native-events (cdr forms) program boot-hi witnesses measures measure-hints
                                supports disabled theory-events attach-sources attach-targets wrld)))))

(defun bx-program-context (statements attached)
  (if (endp statements)
      nil
    (let* ((statement (car statements))
           (word (car statement))
           (rest (bx-program-context (cdr statements) attached)))
      (cond ((equal word "constrain")
             (let ((signatures (caadr statement)))
               (cons (if (or (intersectp-eq (strip-cars signatures) attached)
                             (equal (strip-cars signatures) '(pk pk-k pk-badguy)))
                         statement
                       (list "constrain" (list signatures nil)))
                     rest)))
            ((member-equal word '("package" "hidden-package" "define" "choose"))
             (cons statement rest))
            (t rest)))))

; A theory hint can use a name ACL2 already holds or a program definition
; introduced before the definition whose measure it guides.

(defun bx-program-hint-names-p (names definitions event-number boot-hi wrld)
  (if (consp names)
      (and (symbolp (car names))
           (let ((number (getpropc (car names) 'absolute-event-number nil wrld)))
             (and (integerp number)
                  (or (<= number boot-hi)
                      (and (< number event-number) (hons-get (car names) definitions)))))
           (bx-program-hint-names-p (cdr names) definitions event-number boot-hi wrld))
    (null names)))

; Preserve explicit definition-rune disabling in the certified world.
; Each directive follows the last preceding logic definition that the
; native program retains.

(defun bx-program-definition-runes-p (runes definitions number boot-hi wrld)
  (if (endp runes)
      t
    (let ((rune (car runes)))
      (case-match rune
        ((':definition name)
         (and (bx-program-hint-names-p (list name) definitions number boot-hi wrld)
              (bx-program-definition-runes-p (cdr runes) definitions number boot-hi wrld)))
        (& nil)))))

(defun bx-program-event-anchor (event definitions wrld)
  (and (member-eq (bx-ev-type event) '(defun defuns))
       (let* ((names (bx-ev-namex event))
              (name (if (consp names) (car names) names))
              (declaration (cdr (hons-get name definitions))))
         (and declaration (not (bx-programp name wrld))
              (car (bx-introduced declaration))))))

(defun bx-program-theory-context (events anchor definitions boot-hi wrld)
  (if (endp events)
      nil
    (let* ((event (car events))
           (last-name (or (bx-program-event-anchor event definitions wrld) anchor))
           (rest (bx-program-theory-context (cdr events) last-name definitions boot-hi wrld)))
      (if (and (eq (bx-ev-type event) 'in-theory) (not (eq (car event) 'local)))
          (let ((form (bx-ev-form event)))
            (case-match form
              (('in-theory ('disable . runes))
               (if (and (consp runes)
                        (bx-program-definition-runes-p runes definitions (bx-ev-number event) boot-hi wrld))
                   (acons anchor (cons (list "in-theory" (list (cons 'disable runes)))
                                       (cdr (assoc-eq anchor rest)))
                          rest)
                 rest))
              (& rest)))
        rest))))

(defun bx-program-theory-hints-p (hints definitions event-number boot-hi wrld)
  (if (consp hints)
      (let ((hint (car hints)))
        (and (case-match hint
               ((& ':in-theory ('e/d enable disable))
                (and (bx-program-hint-names-p enable definitions event-number boot-hi wrld)
                     (bx-program-hint-names-p disable definitions event-number boot-hi wrld)))
               ((& ':in-theory (op . names))
                (and (member-eq op '(enable disable))
                     (bx-program-hint-names-p names definitions event-number boot-hi wrld)))
               (& nil))
             (bx-program-theory-hints-p (cdr hints) definitions event-number boot-hi wrld)))
    (null hints)))

(defun bx-program-measure-hints (aids definitions supports boot-hi wrld)
  (if (endp aids)
      nil
    (let* ((args (cadar aids))
           (name (car args))
           (hints (cadr args))
           (rest (bx-program-measure-hints (cdr aids) definitions supports boot-hi wrld)))
      (if (and (equal (caar aids) "hints") (hons-get name definitions)
               (consp hints)
               (or (assoc-eq name supports)
                   (bx-program-theory-hints-p hints definitions
                                              (getpropc name 'absolute-event-number 0 wrld)
                                              boot-hi wrld)))
          (acons name hints rest)
        rest))))

; Place each checker termination lemma immediately before the function
; whose admission uses it. The export can contain these functions together
; in a book, so select the lemmas by their names.
(defun bx-checker-support-events (names locals)
  (if (endp locals)
      nil
    (let ((event (cadr (cadar locals)))
          (rest (bx-checker-support-events names (cdr locals))))
      (if (and (consp event) (eq (car event) 'defthm)
               (symbolp (cadr event))
               (equal (symbol-package-name (cadr event)) "BOYMOO-CHECKER")
               (member-equal (symbol-name (cadr event)) names))
          (cons (list "local" (list event)) rest)
        rest))))

(defun bx-checker-program-support (fn locals)
  (let ((names (cdr (assoc-equal
                     (symbol-name fn)
                     '(("SKIP-LAYOUT"
                        "END-OF-COMMENT-INTEGER" "END-OF-COMMENT-LOWER-BOUND")
                       ("READ-COUNT-GROUPS"
                        "COUNT-CERTIFICATE-REST-BOUND" "COUNT-SELECTOR-REST-BOUND"))))))
    (and names (bx-checker-support-events names locals))))

(defun bx-program-support-events (book locals)
  (if (endp locals)
      nil
    (let* ((args (cadar locals))
           (event (cadr args))
           (rest (bx-program-support-events book (cdr locals))))
      (if (and (equal (car args) book) (consp event)
               (or (member-eq (car event) '(defthm in-theory))
                   (and (eq (car event) 'encapsulate) (null (cadr event)))))
          (cons (list "local" (list event)) rest)
        rest))))

(defun bx-program-local-theorem (name classes hints wrld)
  (let ((formula (getpropc name 'theorem nil wrld)))
    (and formula
         (list (list "local" (list (list 'defthm name formula
                                         :rule-classes classes :hints hints)))))))

(defun bx-set-insert-support (fn wrld)
  (let ((hints (list (list "Goal" :in-theory
                           (list 'enable
                                 (intern-in-package-of-symbol "TAIL$INLINE" fn)
                                 (intern-in-package-of-symbol "SFIX$INLINE" fn)
                                 (intern-in-package-of-symbol "EMPTYP$INLINE" fn)
                                 (intern-in-package-of-symbol "SETP" fn))))))
    (append (bx-program-local-theorem (intern-in-package-of-symbol "TAIL-COUNT" fn)
                                       '((:rewrite) (:linear)) hints wrld)
            (bx-program-local-theorem (intern-in-package-of-symbol "TAIL-COUNT-BUILT-IN" fn)
                                       :built-in-clause hints wrld))))

(defun bx-set-union-support (fn wrld)
  (let ((measure (intern-in-package-of-symbol "FAST-MEASURE" fn)))
    (and (function-symbolp measure wrld)
         (list (list "local" (list (list 'in-theory (list 'enable measure))))))))

(defun bx-split-list-support (fn wrld)
  (let ((name (intern-in-package-of-symbol "SPLIT-LIST-1-COUNT" fn))
        (split (intern-in-package-of-symbol "SPLIT-LIST-1" fn)))
    (bx-program-local-theorem name '((:rewrite) (:linear))
                              (list (list "Goal" :in-theory (list 'enable split))) wrld)))

(defun bx-local-source-theorems (book names locals)
  (if (endp locals)
      nil
    (let* ((args (cadar locals))
           (event (cadr args))
           (rest (bx-local-source-theorems book names (cdr locals)))
           (name (and (equal (car args) book) (consp event)
                      (eq (car event) 'defthm)
                      (cdr (assoc-eq (cadr event) names)))))
      (if name
          (cons (list "local" (list (list* 'defthm name (cddr event)))) rest)
        rest))))

(defun bx-condense-factors-support (locals wrld)
  (let ((names '((foo-1 . boymoo-how-many-factors-lower-bound)
                 (foo-2 . boymoo-but-nth-decreases)
                 (foo-3 . boymoo-how-many-factors-integer))))
    (and (new-namep 'boymoo-how-many-factors-lower-bound wrld)
         (new-namep 'boymoo-but-nth-decreases wrld)
         (new-namep 'boymoo-how-many-factors-integer wrld)
         (bx-local-source-theorems "arithmetic-5/lib/basic-ops/common" names locals))))

(defun bx-program-support (name locals wrld)
  (cond ((equal (symbol-package-name name) "BOYMOO-CHECKER")
         (bx-checker-program-support name locals))
        ((eq name 'condense-factors) (bx-condense-factors-support locals wrld))
        ((and (equal (symbol-package-name name) "DM")
              (equal (symbol-name name) "PIGEONHOLE-INDUCTION"))
         (bx-program-local-theorem (intern-in-package-of-symbol "LEN-REMOVE1" name)
                                   :rewrite nil wrld))
        ((equal (symbol-package-name name) "SET")
         (cond ((equal (symbol-name name) "INSERT") (bx-set-insert-support name wrld))
               ((equal (symbol-name name) "FAST-UNION") (bx-set-union-support name wrld))
               (t nil)))
        ((and (equal (symbol-package-name name) "STR")
              (equal (symbol-name name) "SPLIT-LIST*"))
         (bx-split-list-support name wrld))
        (t nil)))

(defun bx-program-supports (definitions locals wrld)
  (if (endp definitions)
      nil
    (let* ((name (caadr (cadar definitions)))
           (support (bx-program-support name locals wrld))
           (rest (bx-program-supports (cdr definitions) locals wrld)))
      (if support (acons name support rest) rest))))

; The source of the set sorting library supplies the local length lemmas.
; Its inline function is named by the function symbol of the native program.

(defun bx-set-sort-section (forms)
  (if (endp forms)
      nil
    (let ((form (car forms)))
      (if (and (consp form) (symbolp (car form)) (symbolp (cadr form))
               (equal (symbol-name (car form)) "DEFSECTION")
               (equal (symbol-name (cadr form)) "HALVE-LIST-THMS"))
          (bx-skip-keywords (cddr form))
        (bx-set-sort-section (cdr forms))))))

(defun bx-replace-proof-symbols (substitutions form)
  (cond ((consp form)
         (cons (bx-replace-proof-symbols substitutions (car form))
               (bx-replace-proof-symbols substitutions (cdr form))))
        ((symbolp form) (or (cdr (assoc-eq form substitutions)) form))
        (t form)))

(defun bx-set-sort-events (forms names theory substitutions)
  (if (endp forms)
      nil
    (let* ((form (car forms))
           (event (if (and (consp form) (eq (car form) 'local)) (cadr form) form))
           (rest (bx-set-sort-events (cdr forms) names theory substitutions)))
      (if (or (equal event theory)
              (and (consp event) (eq (car event) 'defthm) (member-eq (cadr event) names)))
          (cons (list "local" (list (bx-replace-proof-symbols substitutions event))) rest)
        rest))))

(defun bx-set-sort-support (boot-hi wrld state)
  (let* ((entry (find-package-entry "SET" (known-package-alist state)))
         (name (and entry (not (package-entry-hidden-p entry))
                    (intern$ "MERGESORT-EXEC" "SET")))
         (number (and name (getpropc name 'absolute-event-number nil wrld))))
    (if (and (integerp number) (< boot-hi number))
        (mv-let (forms state)
          (bx-book-forms (concatenate 'string (system-books-dir state) "std/osets/sort.lisp") state)
          (if (eq forms :error)
              (mv nil nil state)
            (let* ((aux (intern-in-package-of-symbol "HALVE-LIST-AUX" name))
                   (half (intern-in-package-of-symbol "HALVE-LIST" name))
                   (inline (intern-in-package-of-symbol "HALVE-LIST$INLINE" name))
                   (enable (intern-in-package-of-symbol "ENABLE" name))
                   (e/d (intern-in-package-of-symbol "E/D" name))
                   (first (intern-in-package-of-symbol "HALVE-LIST-LEN-1" name))
                   (second (intern-in-package-of-symbol "HALVE-LIST-LEN-2" name))
                   (names (list (intern-in-package-of-symbol "HALVE-LIST-AUX-WHEN-NOT-CONSP" name)
                                (intern-in-package-of-symbol "HALVE-LIST-AUX-WHEN-NOT-CONSP-OF-CDR" name)
                                (intern-in-package-of-symbol "HALVE-LIST-AUX-LEN-1" name)
                                (intern-in-package-of-symbol "HALVE-LIST-AUX-LEN-2" name)
                                first second))
                   (aliases (list (cons half inline) (cons enable 'enable) (cons e/d 'e/d)))
                   (events (bx-set-sort-events (bx-set-sort-section forms) names
                                               (list 'in-theory (list enable aux)) aliases)))
              (if (equal (len events) (1+ (len names)))
                  (mv (list (cons name events))
                      (list (cons name (list (list "Goal" :use
                                                  (list (list :instance first) (list :instance second))))))
                      state)
                (mv nil nil state)))))
      (mv nil nil state))))

; A nonnegative quotient is bounded by the corresponding ratio. The
; conversions and list splits use this fact to prove their measures.

(defconst *bx-decimal-measure-proofs*
  '((defthm boymoo-reciprocal-times-negative
      (implies (and (acl2-numberp j) (not (equal j 0)))
               (equal (* (/ j) (- j)) -1))
      :hints (("Goal" :use ((:instance inverse-of-* (x j))
                           (:instance commutativity-of-* (x j) (y (/ j)))
                           (:instance distributivity (x (/ j)) (y j) (z (- j)))))))
    (defthm boymoo-nonnegative-integer-quotient-upper-bound
      (implies (and (natp i) (posp j))
               (<= (nonnegative-integer-quotient i j) (/ i j)))
      :hints (("Goal" :induct (nonnegative-integer-quotient i j)
               :in-theory (enable nonnegative-integer-quotient nfix ifix)))
      :rule-classes nil)
    (defthm boymoo-nonnegative-floor-upper-bound
      (implies (and (rationalp x) (<= 0 x) (rationalp y) (< 0 y))
               (<= (floor x y) (/ x y)))
      :hints (("Goal" :in-theory (e/d (floor) (nonnegative-integer-quotient rational-implies2))
               :use ((:instance boymoo-nonnegative-integer-quotient-upper-bound
                                (i (numerator (/ x y))) (j (denominator (/ x y))))
                     (:instance rational-implies2 (x (/ x y))))))
      :rule-classes nil)
    (defthm boymoo-nonnegative-floor-is-natural
      (implies (and (rationalp x) (<= 0 x) (rationalp y) (< 0 y))
               (and (integerp (floor x y)) (<= 0 (floor x y))))
      :hints (("Goal" :in-theory (e/d (floor) (nonnegative-integer-quotient rational-implies2))))
      :rule-classes :type-prescription)
    (defthm boymoo-nonnegative-truncate-is-floor
      (implies (and (rationalp x) (<= 0 x) (rationalp y) (< 0 y))
               (equal (truncate x y) (floor x y)))
      :hints (("Goal" :in-theory (e/d (floor truncate) (nonnegative-integer-quotient)))))
    (defthm boymoo-decimal-floor-decrease
      (implies (not (zp n))
               (o< (acl2-count (floor n 10)) (acl2-count n)))
      :hints (("Goal" :in-theory (disable floor)
               :use (:instance boymoo-nonnegative-floor-upper-bound (x n) (y 10))))
      :rule-classes nil)))

(defconst *bx-sort-measure-proofs*
  '((defthm boymoo-denominator-times-ratio
      (implies (rationalp q)
               (equal (* (denominator q) q) (numerator q)))
      :hints (("Goal"
               :in-theory (disable rational-implies2 associativity-of-* inverse-of-*)
               :use ((:instance rational-implies1 (x q))
                     (:instance rational-implies2 (x q))
                     (:instance inverse-of-* (x (denominator q)))
                     (:instance associativity-of-*
                                (x (denominator q)) (y (/ (denominator q))) (z (numerator q))))))
      :rule-classes nil)
    (defthm boymoo-numerator-at-least-denominator
      (implies (and (rationalp q) (<= 1 q))
               (<= (denominator q) (numerator q)))
      :hints (("Goal" :cases ((equal q 1))
               :in-theory (disable distributivity rational-implies2)
               :use ((:instance rational-implies1 (x q))
                     boymoo-denominator-times-ratio
                     (:instance distributivity (x (denominator q)) (y q) (z -1))
                     (:instance positive (x (denominator q)) (y (- q 1))))))
      :rule-classes nil)
    (defthm boymoo-nonnegative-quotient-positive
      (implies (and (natp i) (posp j) (<= j i))
               (< 0 (nonnegative-integer-quotient i j)))
      :hints (("Goal" :expand ((nonnegative-integer-quotient i j))
               :in-theory (e/d (ifix nfix) (nonnegative-integer-quotient))))
      :rule-classes nil)
    (defthm boymoo-floor-positive-above-one
      (implies (and (rationalp x) (rationalp y) (< 0 y) (<= 1 (/ x y)))
               (< 0 (floor x y)))
      :hints (("Goal" :in-theory (e/d (floor) (nonnegative-integer-quotient))
               :use ((:instance boymoo-numerator-at-least-denominator (q (/ x y)))
                     (:instance boymoo-nonnegative-quotient-positive
                                (i (numerator (/ x y))) (j (denominator (/ x y)))))))
      :rule-classes nil)
    (defthm boymoo-floor-half-decreases
      (implies (and (integerp n) (< 1 n))
               (and (< 0 (floor n 2)) (< (floor n 2) n)))
      :hints (("Goal" :in-theory (disable floor)
               :use ((:instance boymoo-nonnegative-floor-upper-bound (x n) (y 2))
                     (:instance boymoo-floor-positive-above-one (x n) (y 2)))))
      :rule-classes nil)
    (defthm boymoo-len-of-take
      (implies (natp n) (equal (len (take n x)) n))
      :hints (("Goal" :induct (take n x) :in-theory (enable take))))
    (defthm boymoo-len-of-nthcdr
      (implies (natp n) (equal (len (nthcdr n x)) (nfix (- (len x) n))))
      :hints (("Goal" :induct (nthcdr n x) :in-theory (enable nthcdr))))
    (defthm boymoo-ash-minus-one
      (implies (integerp n) (equal (ash n -1) (floor n 2)))
      :hints (("Goal" :in-theory (enable ash floor))))))

(defconst *bx-remove-measure-proofs*
  '((defthm boymoo-remove-equal-count
      (<= (len (remove-equal key xs)) (len xs))
      :rule-classes (:rewrite :linear)
      :hints (("Goal" :induct (remove-equal key xs))))
    (defthm boymoo-remove-equal-decrease
      (implies (member-equal key xs)
               (< (len (remove-equal key xs)) (len xs)))
      :rule-classes (:rewrite :linear)
      :hints (("Goal" :induct (remove-equal key xs))))))

; The arithmetic library's proof context establishes the ordinal measure
; and its two decreases. Only those three facts leave the encapsulation.

(defconst *bx-power-of-two-measure-body*
  '(if (if (not (rationalp x)) (not (rationalp x)) (not (< '0 x)))
       '0
     (if (< x '1)
         (cons (cons '1 '1) (floor (unary-/ x) '1))
       (floor x '1))))

(defconst *bx-power-of-two-proof-context*
  '(encapsulate nil
     (local (include-book "arithmetic-5/support/top" :dir :system))
     (local (defthm boymoo-positive-quotient-bounds
              (implies (and (integerp i) (<= 0 i) (integerp j) (< 0 j))
                       (and (<= (nonnegative-integer-quotient i j) (/ i j))
                            (< (+ (/ i j) -1) (nonnegative-integer-quotient i j))))
              :hints (("Subgoal *1/1''"
                       :use (:instance normalize-<-/-to-*-3-3 (x 1) (z j) (y i))))
              :rule-classes ((:linear :trigger-terms ((nonnegative-integer-quotient i j))))))
     (local (defthm boymoo-floor-near-ratio
              (implies (and (rationalp x) (rationalp y))
                       (and (< (+ (/ x y) -1) (floor x y))
                            (<= (floor x y) (/ x y))))
              :rule-classes ((:linear :trigger-terms ((floor x y))))))
     (local (defthm boymoo-floor-half-of-positive-rational
              (implies (and (rationalp x) (<= 2 x))
                       (< (floor (* 1/2 x) 1) (floor x 1)))
              :hints (("Goal" :in-theory (disable floor)))
              :rule-classes :linear))
     (defthm boymoo-power-of-two-ordinal
       (o-p (power-of-2-measure x))
       :hints (("Goal" :in-theory (disable floor)))
       :rule-classes nil)
     (defthm boymoo-power-of-two-double-decreases
       (implies (and (rationalp x) (< 0 x) (< x 1))
                (o< (power-of-2-measure (* 2 x)) (power-of-2-measure x)))
       :hints (("Goal" :in-theory (e/d (normalize-<-/-to-*-1 normalize-<-/-to-*-2) (floor))
                :use (:instance boymoo-floor-half-of-positive-rational (x (/ x)))))
       :rule-classes nil)
     (defthm boymoo-power-of-two-halve-decreases
       (implies (and (rationalp x) (<= 2 x))
                (o< (power-of-2-measure (* 1/2 x)) (power-of-2-measure x)))
       :hints (("Goal" :in-theory (disable floor)))
       :rule-classes nil)))

(defun bx-local-proof-events (proofs)
  (if (endp proofs)
      nil
    (cons (list "local" (list (car proofs))) (bx-local-proof-events (cdr proofs)))))

; The named system books prove these termination theorems. Their statements
; depend only on functions from the initial ACL2 world. A local inclusion
; supplies the proof of the theorem that is visible in the program. Floor
; wrappers can be expanded to state the theorem with initial-world functions.

(defconst *bx-source-termination-books*
  '(("arithmetic-3/floor-mod/floor-mod" "ACL2" "FLOOR-INDUCT-FN" "MOD-INDUCT-FN")
    ("arithmetic-3/floor-mod/mod-expt-fast" "ACL2" "MOD-EXPT-FAST-1")
    ("arithmetic-5/lib/floor-mod/mod-expt-fast" "ACL2" "MOD-EXPT-FAST-1")
    ("arithmetic-5/lib/basic-ops/common" "ACL2" "PRIME-FACTORS-2")
    ("arithmetic-5/lib/floor-mod/floor-mod" "ACL2" "FLOOR-REC" "MOD-REC")
    ("ihs/logops-lemmas" "ACL2" "LOGCDR-INDUCTION-1" "LOGCDR-INDUCTION-2" "LOGCDR-INDUCTION-3")
    ("misc/mult" "ACL2" "LOGCDR-LOGCDR-INDUCTION")
    ("misc/radix" "RADIX" "ILOG")
    ("misc/symbol-btree" "ACL2" "SYMBOL-ALIST-TO-BTREE-AUX" "MERGE-SORT-SYMBOL-ALIST-<")
    ("projects/numbers/pratt" "DM" "FAST-MOD-EXPT-MUL")
    ("projects/numbers/support/pratt" "DM" "FAST-MOD-EXPT-MUL")
    ("rtl/rel9/arithmetic/induct" "ACL2" "LOG-INDUCT" "LOGAND-THREE-ARGS-INDUCT"
     "LOG-INDUCT-ALLOWS-NEGATIVES")
    ("std/strings/isort" "STR" "ISTR-MERGESORT-FIXNUM" "ISTR-MERGESORT-INTEGERS" "ISTR-SORT")))

(defun bx-source-termination-book (name entries books)
  (if (endp entries)
      nil
    (let ((entry (car entries)))
      (if (and (equal (symbol-package-name name) (cadr entry))
               (member-equal (symbol-name name) (cddr entry))
               (member-equal (car entry) books))
          (car entry)
        (bx-source-termination-book name (cdr entries) books)))))

(defun bx-source-termination-floor-wrapper (name book)
  (cond ((equal book "rtl/rel9/arithmetic/induct") 'fl)
        ((member-equal book '("projects/numbers/pratt" "projects/numbers/support/pratt"))
         (intern-in-package-of-symbol "FL" name))
        (t nil)))

(defun bx-source-termination-formula (name book floor-wrapper wrld)
  (let ((formula (termination-theorem name wrld)))
    (cond ((eq (car formula) :failed) nil)
          ((member-equal book '("ihs/logops-lemmas" "misc/mult"))
           (sublis-fn-simple '((logcdr$inline lambda (i) (floor (ifix i) '2))) formula))
          (floor-wrapper
           (sublis-fn-simple (list (cons floor-wrapper '(lambda (x) (floor x '1)))) formula))
          (t formula))))

(defun bx-source-termination-theory (book floor-wrapper)
  (cond ((member-equal book '("ihs/logops-lemmas" "misc/mult"))
         '(e/d ((:definition logcdr$inline) (:definition ifloor$inline)) (floor)))
        (floor-wrapper
         (list 'e/d (list (list :definition floor-wrapper)) '(floor)))
        (t nil)))

(defun bx-source-termination-context (aids definitions books boot-hi wrld)
  (if (endp aids)
      (mv nil nil)
    (mv-let (proofs hints)
      (bx-source-termination-context (cdr aids) definitions books boot-hi wrld)
      (let* ((aid (car aids))
             (name (caadr aid))
             (book (and (equal (car aid) "measure")
                        (hons-get name definitions)
                        (bx-source-termination-book name *bx-source-termination-books* books)))
             (floor-wrapper (bx-source-termination-floor-wrapper name book))
             (formula (and book (bx-source-termination-formula name book floor-wrapper wrld)))
             (theory (bx-source-termination-theory book floor-wrapper))
             (lemma (and formula
                         (bx-program-hint-names-p (all-fnnames formula) definitions boot-hi boot-hi wrld)
                         (intern-in-package-of-symbol
                          (concatenate 'string "BOYMOO-TERMINATION-OF-"
                                       (symbol-package-name name) "-" (symbol-name name))
                          'acl2::x))))
        (if (and lemma (new-namep lemma wrld))
            (mv (cons (list "local"
                            (list (list 'encapsulate nil
                                        (list 'local (list 'include-book book :dir :system
                                                           :uncertified-okp nil :skip-proofs-okp nil))
                                        (list 'defthm lemma formula :rule-classes nil
                                              :hints (list (list "Goal" :use (list :termination-theorem name)
                                                                 :in-theory theory :do-not-induct t))))))
                      proofs)
                (acons name (list (list "Goal" :use lemma :in-theory theory :do-not-induct t)) hints))
          (mv proofs hints))))))

(defun bx-program-prelude (events proofs)
  (if (and (consp events) (equal (caar events) "defpkg"))
      (cons (car events) (bx-program-prelude (cdr events) proofs))
    (append proofs events)))

(defun bx-arithmetic-measure-kind (name sort-proofs-available)
  (cond ((eq name 'nat-to-charlist1) :floor)
        ((and sort-proofs-available
              (member-eq name '(comparable-mergesort <<-sort)))
         :list-sort)
        ((and sort-proofs-available
              (member-eq name '(fast-comparable-mergesort-fixnums
                                fast-comparable-mergesort-integers
                                <<-mergesort-fixnum <<-mergesort-integers)))
         :length-sort)
        ((equal (symbol-package-name name) "STR")
         (cond ((equal (symbol-name name) "BASIC-NAT-TO-DEC-CHARS") :floor)
               ((member-equal (symbol-name name) '("NAT-TO-DEC-STRING-SIZE-SLOW"
                                                   "NAT-TO-DEC-STRING-SIZE$INLINE"))
                :truncate)
               ((equal (symbol-name name) "BASIC-NAT-TO-BIN-CHARS") 1/2)
               ((member-equal (symbol-name name) '("BASIC-NAT-TO-OCT-CHARS" "NAT-TO-OCT-STRING-SIZE-AUX"))
                1/8)
               ((member-equal (symbol-name name) '("BASIC-NAT-TO-HEX-CHARS" "NAT-TO-HEX-STRING-SIZE-AUX"))
                1/16)
               (t nil)))
        (t nil)))

(defun bx-sort-measure-kind-p (kind)
  (member-eq kind '(:list-sort :length-sort)))

(defun bx-sort-measure-hints (kind formals)
  (let* ((list-p (eq kind :list-sort))
         (length-term (if list-p (list 'len (car formals)) (cadr formals)))
         (theory (if list-p '(e/d (the-check) (ash floor take nthcdr))
                   '(e/d (the-check) (ash floor)))))
    (list (list "Goal" :in-theory theory :use
                (list :instance 'boymoo-floor-half-decreases (list 'n length-term))))))

(defun bx-decimal-measure-hints (kind formal)
  (let* ((truncatep (eq kind :truncate))
         (theory (if truncatep '(disable floor truncate) '(disable floor)))
         (instances (cons (list :instance 'boymoo-decimal-floor-decrease (list 'n formal))
                          (and truncatep
                               (list (list :instance 'boymoo-nonnegative-truncate-is-floor
                                           (list 'x formal) '(y 10)))))))
    (list (list "Goal" :in-theory theory :use instances))))

(defun bx-arithmetic-measure-hints (kind formals)
  (cond ((bx-sort-measure-kind-p kind) (bx-sort-measure-hints kind formals))
        ((rationalp kind)
         (list (list "Goal" :in-theory '(e/d (ash) (floor)) :use
                     (list :instance 'boymoo-nonnegative-floor-upper-bound
                           (list 'x (list 'binary-* kind (car formals))) '(y 1)))))
        (t (bx-decimal-measure-hints kind (car formals)))))

(defun bx-arithmetic-measure-context (definitions common-supplied sort-supplied sort-proofs-available)
  (if (endp definitions)
      (mv nil nil)
    (let* ((definition (cadr (cadar definitions)))
           (name (car definition))
           (formals (cadr definition))
           (kind (bx-arithmetic-measure-kind name sort-proofs-available))
           (sort-p (bx-sort-measure-kind-p kind)))
      (mv-let (support hints)
        (bx-arithmetic-measure-context (cdr definitions) (or common-supplied kind)
                                       (or sort-supplied sort-p) sort-proofs-available)
        (if kind
            (let ((proofs (append (and (not common-supplied) *bx-decimal-measure-proofs*)
                                  (and sort-p (not sort-supplied) *bx-sort-measure-proofs*))))
              (mv (if proofs (acons name (bx-local-proof-events proofs) support) support)
                  (acons name (bx-arithmetic-measure-hints kind formals) hints)))
          (mv support hints))))))

(defun bx-local-proof-names-fresh-p (proofs wrld)
  (if (endp proofs)
      t
    (let* ((event (car proofs))
           (proof (if (and (consp event) (eq (car event) 'local)) (cadr event) event)))
      (and (or (atom proof) (not (member-eq (car proof) '(defthm defun)))
               (new-namep (cadr proof) wrld))
           (bx-local-proof-names-fresh-p (cdr proofs) wrld)))))

(defun bx-power-of-two-context-p (definitions wrld)
  (let ((just (getpropc 'power-of-2-helper 'justification nil wrld)))
    (and (hons-get 'power-of-2-helper definitions)
         (hons-get 'power-of-2-measure definitions)
         just
         (equal (access justification just :measure) '(power-of-2-measure x))
         (eq (access justification just :rel) 'o<)
         (equal (getpropc 'power-of-2-measure 'unnormalized-body nil wrld)
                *bx-power-of-two-measure-body*)
         (bx-local-proof-names-fresh-p (cddr *bx-power-of-two-proof-context*) wrld))))

(defun bx-proof-package-aliases (names anchor)
  (if (endp names)
      nil
    (acons (car names) (intern-in-package-of-symbol (symbol-name (car names)) anchor)
           (bx-proof-package-aliases (cdr names) anchor))))

; The Euclid books use the least-divisor bounds to prove that the recursive
; quotients decrease. The bounds about ordinary arithmetic can be proved
; before the projected Euclid definitions.

(defconst *bx-euclid-quotient-proofs*
  '(encapsulate nil
     (local (include-book "arithmetic-5/support/top" :dir :system :uncertified-okp nil
                          :skip-proofs-okp nil))
     (defthm boymoo-prime-quotient-count
       (implies (and (integerp n) (< 1 n) (integerp p) (<= 2 p) (integerp (/ n p)))
                (o< (acl2-count (/ n p)) (acl2-count n)))
       :hints (("Goal" :in-theory (enable natp) :nonlinearp t))
       :rule-classes nil)
     (defthm boymoo-absolute-prime-quotient
       (implies (and (integerp d) (< 1 (abs d)) (integerp p) (<= 2 p))
                (o< (nfix (abs (/ d p))) (nfix (abs d))))
       :hints (("Goal" :in-theory (enable abs natp) :nonlinearp t))
       :rule-classes nil)))

(defconst *bx-euclid-measure-hints*
  '((prime-fact
     ("Goal" :in-theory (e/d (divides least-prime-divisor) (least-divisor))
      :use ((:instance least-divisor-divides (k 2))
            (:instance boymoo-prime-quotient-count (p (least-divisor 2 n))))))
    (prime-fact-induct
     ("Goal" :in-theory (e/d (divides least-prime-divisor) (least-divisor))
      :use ((:instance least-divisor-divides (k 2))
            (:instance boymoo-prime-quotient-count (p (least-divisor 2 n))))))
    (divides-product-divides-factor-induct
     ("Goal" :in-theory (e/d (least-prime-divisor abs) (least-divisor))
      :use ((:instance least-divisor-divides (k 2) (n (abs d)))
            (:instance boymoo-absolute-prime-quotient (p (least-divisor 2 (abs d)))))))
    (product-rel-prime-divides-induct
     ("Goal" :in-theory (e/d (least-prime-divisor abs) (least-divisor))
      :use ((:instance least-divisor-divides (k 2) (n (abs x)))
            (:instance boymoo-absolute-prime-quotient (d x) (p (least-divisor 2 (abs x)))))))))

(defun bx-euclid-proof-context (definitions books wrld)
  (if (or (member-equal "projects/numbers/euclid" books)
          (member-equal "projects/numbers/support/euclid" books))
      (let* ((anchor (intern$ "LEAST-PRIME-DIVISOR" "DM"))
             (aliases (bx-proof-package-aliases
                       '(divides divides-self least-divisor least-divisor-divides least-prime-divisor
                         prime-fact prime-fact-induct divides-product-divides-factor-induct
                         product-rel-prime-divides-induct)
                       anchor))
             (hints (bx-replace-proof-symbols aliases *bx-euclid-measure-hints*)))
        (if (and (hons-get anchor definitions)
                 (or (hons-get (caar hints) definitions)
                     (hons-get (caadr hints) definitions)
                     (hons-get (caaddr hints) definitions))
                 (bx-local-proof-names-fresh-p (cdddr *bx-euclid-quotient-proofs*) wrld))
            (let ((proofs (append
                           (bx-program-local-theorem
                            (cdr (assoc-eq 'divides-self aliases)) :rewrite
                            (bx-replace-proof-symbols aliases
                                                      '(("Goal" :in-theory (enable divides))))
                            wrld)
                           (bx-program-local-theorem
                            (cdr (assoc-eq 'least-divisor-divides aliases)) nil
                            (bx-replace-proof-symbols
                             aliases '(("Goal" :induct (least-divisor k n)
                                        :in-theory (e/d (least-divisor) (divides)))))
                            wrld))))
              (mv (bx-local-proof-events (list *bx-euclid-quotient-proofs*))
                  (list (cons anchor proofs)) hints))
          (mv nil nil nil)))
    (mv nil nil nil)))

; The natural-order comparison of digit runs uses the parser's remaining
; length and its digit count in the two termination arguments.

(defconst *bx-natural-order-list-proofs*
  '((defthm boymoo-parse-nat-rest-length
      (<= (len (mv-nth 2 (parse-nat-from-charlist x val n))) (len x))
      :hints (("Goal" :induct (parse-nat-from-charlist x val n)
               :in-theory (e/d (parse-nat-from-charlist)
                               (dec-digit-char-p$inline dec-digit-char-value$inline))))
      :rule-classes :linear)
    (defthm boymoo-parse-nat-consumes-digit
      (implies (and (consp x) (dec-digit-char-p$inline (car x)))
               (< (len (mv-nth 2 (parse-nat-from-charlist x val n))) (len x)))
      :hints (("Goal" :expand ((parse-nat-from-charlist x val n))
               :in-theory (disable parse-nat-from-charlist
                                   dec-digit-char-p$inline dec-digit-char-value$inline)))
      :rule-classes :linear)))

(defconst *bx-natural-order-string-proofs*
  '((defthm boymoo-car-nthcdr
      (equal (car (nthcdr n x)) (nth n x))
      :hints (("Goal" :induct (nthcdr n x))))
    (defthm boymoo-parse-digit-count-natural
      (natp (mv-nth 1 (parse-nat-from-charlist x val n)))
      :hints (("Goal" :induct (parse-nat-from-charlist x val n)
               :in-theory (e/d (parse-nat-from-charlist)
                               (dec-digit-char-p$inline dec-digit-char-value$inline))))
      :rule-classes :type-prescription)
    (defthm boymoo-parse-digit-count-lower-bound
      (<= (nfix n) (mv-nth 1 (parse-nat-from-charlist x val n)))
      :hints (("Goal" :induct (parse-nat-from-charlist x val n)
               :in-theory (e/d (parse-nat-from-charlist)
                               (dec-digit-char-p$inline dec-digit-char-value$inline))))
      :rule-classes :linear)
    (defthm boymoo-parse-digit-count-positive
      (implies (dec-digit-char-p$inline (car x))
               (< 0 (mv-nth 1 (parse-nat-from-charlist x val n))))
      :hints (("Goal" :expand ((parse-nat-from-charlist x val n))
               :in-theory (e/d (dec-digit-char-p$inline)
                               (parse-nat-from-charlist dec-digit-char-value$inline))))
      :rule-classes :linear)
    (defthm boymoo-parse-string-digit-progress
      (implies (and (stringp x) (natp n) (< n (length x))
                    (dec-digit-char-p$inline (char x n)))
               (posp (mv-nth 1 (parse-nat-from-string x 0 0 n (length x)))))
      :hints (("Goal" :in-theory (e/d (parse-nat-from-string explode$inline char)
                                     (parse-nat-from-charlist dec-digit-char-p$inline))))
      :rule-classes :type-prescription)))

(defun bx-natural-order-proof-context (definitions books wrld)
  (if (member-equal "std/strings/strnatless" books)
      (let* ((list-order (intern$ "CHARLISTNAT<" "STR"))
             (string-order (intern$ "STRNAT<-AUX" "STR"))
             (aliases (bx-proof-package-aliases
                       '(dec-digit-char-p$inline dec-digit-char-value$inline
                         parse-nat-from-charlist parse-nat-from-string xn yn
                         charlistnat< strnat<-aux)
                       list-order)))
        (if (and (hons-get list-order definitions)
                 (hons-get string-order definitions)
                 (bx-local-proof-names-fresh-p *bx-natural-order-list-proofs* wrld)
                 (bx-local-proof-names-fresh-p *bx-natural-order-string-proofs* wrld))
            (mv (list (cons list-order
                            (bx-local-proof-events (bx-replace-proof-symbols
                                                    aliases *bx-natural-order-list-proofs*)))
                      (cons string-order
                            (bx-local-proof-events (bx-replace-proof-symbols
                                                    aliases *bx-natural-order-string-proofs*))))
                (bx-replace-proof-symbols
                 aliases
                 '((charlistnat<
                    ("Goal" :in-theory (disable parse-nat-from-charlist dec-digit-char-p$inline)
                     :use (:instance boymoo-parse-nat-consumes-digit (val 0) (n 0))))
                   (strnat<-aux
                    ("Goal" :in-theory (disable parse-nat-from-string dec-digit-char-p$inline)
                     :use ((:instance boymoo-parse-string-digit-progress
                                      (n (nfix xn)) (x (if (stringp x) x "")))
                           (:instance boymoo-parse-string-digit-progress
                                      (n (nfix yn)) (x (if (stringp y) y "")))))))))
          (mv nil nil)))
    (mv nil nil)))

; These are the ordinal forms of POWER2P-MEASURE and EXPO-MEASURE.
; The embedding orders a positive exponent followed by a natural part.

(defconst *bx-e0-measure-relation*
  '(encapsulate nil
     (defun boymoo-e0-measure-p (x)
       (if (consp x)
           (and (posp (car x)) (natp (cdr x)))
         (natp x)))
     (defun boymoo-e0-measure-to-ordinal (x)
       (if (consp x)
           (make-ord (car x) 1 (cdr x))
         x))
     (defthm boymoo-e0-measure-well-founded
       (and (implies (boymoo-e0-measure-p x)
                     (o-p (boymoo-e0-measure-to-ordinal x)))
            (implies (and (boymoo-e0-measure-p x)
                          (boymoo-e0-measure-p y)
                          (e0-ord-< x y))
                     (o< (boymoo-e0-measure-to-ordinal x)
                         (boymoo-e0-measure-to-ordinal y))))
       :hints (("Goal" :in-theory (enable e0-ord-< o< o-p)))
       :rule-classes :well-founded-relation)))

(defconst *bx-e0-measure-arithmetic*
  '((encapsulate nil
      (local (include-book "rtl/rel9/arithmetic/fl" :dir :system :uncertified-okp nil
                           :skip-proofs-okp nil))
      (defthm boymoo-floor-one-natp
        (implies (and (rationalp x) (<= 0 x)) (natp (floor x 1)))
        :hints (("Goal" :use (:instance fl-non-negative-integer-type-prescription)
                 :in-theory (e/d ((:definition fl)) (floor floor-fl))))
        :rule-classes :type-prescription)
      (defthm boymoo-floor-one-halved
        (implies (and (rationalp x) (<= 2 x))
                 (< (floor (* 1/2 x) 1) (floor x 1)))
        :hints (("Goal" :in-theory (e/d ((:definition fl)) (floor floor-fl))
                 :use ((:instance fl-def-linear-part-1 (x (* 1/2 x)))
                       (:instance fl-def-linear-part-2))))
        :rule-classes nil))
    (encapsulate nil
      (local (include-book "rtl/rel9/arithmetic/power2p" :dir :system :uncertified-okp nil
                           :skip-proofs-okp nil))
      (defthm boymoo-floor-one-doubled-reciprocal
        (implies (and (rationalp x) (< 0 x) (< (* 2 x) 1))
                 (< (floor (/ (* 2 x)) 1) (floor (/ x) 1)))
        :hints (("Goal" :in-theory (e/d (fl power2p-measure e0-ord-<) (floor))
                 :use (:termination-theorem power2p)))
        :rule-classes nil))))

(defun bx-e0-measure-proof-context (definitions books wrld)
  (if (and (hons-get 'power2p definitions)
           (member-equal "rtl/rel9/arithmetic/power2p" books)
           (bx-local-proof-names-fresh-p (cddr *bx-e0-measure-relation*) wrld)
           (bx-local-proof-names-fresh-p (cdddar *bx-e0-measure-arithmetic*) wrld)
           (bx-local-proof-names-fresh-p (cdddr (cadr *bx-e0-measure-arithmetic*)) wrld))
      (mv (bx-local-proof-events *bx-e0-measure-arithmetic*)
          (list (cons 'power2p (bx-local-proof-events (list *bx-e0-measure-relation*))))
          '((power2p
             ("Goal" :in-theory (e/d (fl power2p-measure e0-ord-<) (floor))
              :use (boymoo-floor-one-halved boymoo-floor-one-doubled-reciprocal)))
            (expo
             ("Goal" :in-theory (e/d (fl expo-measure e0-ord-<) (floor))
              :use (boymoo-floor-one-halved boymoo-floor-one-doubled-reciprocal)))))
    (mv nil nil nil)))

; The printer counts the fields of fixed instructions. Two inductions
; follow the recursive calls of the fixers and the counting functions.

(defconst *bx-printer-fix-proofs*
  '(encapsulate nil
     (local
      (defun boymoo-pinst-fix-induct (x list-p)
        (declare (xargs :measure (acl2-count x)
                        :hints (("Goal" :in-theory (enable pinst-kind$inline)))))
        (if list-p
            (if (consp x)
                (list (boymoo-pinst-fix-induct (car x) nil)
                      (boymoo-pinst-fix-induct (cdr x) t))
              nil)
          (case (pinst-kind$inline x)
            (:quote (boymoo-pinst-fix-induct (cddr x) nil))
            (:wide (boymoo-pinst-fix-induct (cdddr x) t))
            (:keypair (boymoo-pinst-fix-induct (cdddr x) nil))
            (:indent (list (boymoo-pinst-fix-induct (caddr x) nil)
                           (boymoo-pinst-fix-induct (cdddr x) t)))
            (:special-term (list (boymoo-pinst-fix-induct (cadadr x) nil)
                                 (boymoo-pinst-fix-induct (caddr x) t)
                                 (boymoo-pinst-fix-induct (cddddr x) t)))
            (otherwise nil)))))
     (local
      (defthm boymoo-pflat-fix-idempotent
        (equal (pflat-fix$inline (pflat-fix$inline x)) (pflat-fix$inline x))
        :hints (("Goal" :in-theory (enable pflat-fix$inline pos-fix posp
                                          prod-cons$inline prod-car$inline prod-cdr$inline)))))
     (local
      (defthm boymoo-pinst-prod-car
        (equal (car (prod-cons$inline a b)) a)
        :hints (("Goal" :in-theory (enable prod-cons$inline)))))
     (local
      (defthm boymoo-pinst-prod-cdr
        (equal (cdr (prod-cons$inline a b)) b)
        :hints (("Goal" :in-theory (enable prod-cons$inline)))))
     (local
      (defthm boymoo-pinst-fixes-idempotent
        (if list-p
            (equal (pinstlist-fix$inline (pinstlist-fix$inline x)) (pinstlist-fix$inline x))
          (equal (pinst-fix$inline (pinst-fix$inline x)) (pinst-fix$inline x)))
        :hints (("Goal" :induct (boymoo-pinst-fix-induct x list-p)
                 :in-theory (e/d (pinst-fix$inline pinstlist-fix$inline pinst-kind$inline
                                  prod-car$inline prod-cdr$inline pos-fix posp)
                                 (pflat-fix$inline prod-cons$inline))))
        :rule-classes nil))
     (defthm boymoo-pinst-fix-idempotent
       (equal (pinst-fix$inline (pinst-fix$inline x)) (pinst-fix$inline x))
       :hints (("Goal" :in-theory nil
                :use (:instance boymoo-pinst-fixes-idempotent (list-p nil)))))
     (defthm boymoo-pinstlist-fix-idempotent
       (equal (pinstlist-fix$inline (pinstlist-fix$inline x)) (pinstlist-fix$inline x))
       :hints (("Goal" :in-theory nil
                :use (:instance boymoo-pinst-fixes-idempotent (list-p t)))))))

(defconst *bx-printer-count-proofs*
  '(encapsulate nil
     (local
      (defun boymoo-pinst-count-induct (x list-p)
        (declare (xargs :measure (acl2-count (if list-p (pinstlist-fix$inline x)
                                               (pinst-fix$inline x)))
                        :hints (("Goal" :use (:termination-theorem pinst-count nil)
                                 :in-theory nil :do-not-induct t))))
        (if list-p
            (if (consp x)
                (list (boymoo-pinst-count-induct (car x) nil)
                      (boymoo-pinst-count-induct (cdr x) t))
              nil)
          (case (pinst-kind$inline x)
            (:quote (boymoo-pinst-count-induct (pinst-quote->guts$inline x) nil))
            (:wide (boymoo-pinst-count-induct (pinst-wide->rest$inline x) t))
            (:keypair (boymoo-pinst-count-induct (pinst-keypair->value$inline x) nil))
            (:indent (list (boymoo-pinst-count-induct (pinst-indent->first$inline x) nil)
                           (boymoo-pinst-count-induct (pinst-indent->rest$inline x) t)))
            (:special-term (list (boymoo-pinst-count-induct (pinst-special-term->first$inline x) nil)
                                 (boymoo-pinst-count-induct (pinst-special-term->init-args$inline x) t)
                                 (boymoo-pinst-count-induct (pinst-special-term->body-args$inline x) t)))
            (otherwise nil)))))
     (local
      (defthm boymoo-pinst-counts-natural
        (if list-p (natp (pinstlist-count x)) (natp (pinst-count x)))
        :hints (("Goal" :induct (boymoo-pinst-count-induct x list-p)
                 :in-theory (e/d (natp pinst-count pinstlist-count)
                                 (pinst-fix$inline pinstlist-fix$inline))))
        :rule-classes nil))
     (defthm boymoo-pinst-count-natural
       (natp (pinst-count x))
       :hints (("Goal" :use (:instance boymoo-pinst-counts-natural (list-p nil))))
       :rule-classes :type-prescription)
     (defthm boymoo-pinstlist-count-natural
       (natp (pinstlist-count x))
       :hints (("Goal" :use (:instance boymoo-pinst-counts-natural (list-p t))))
       :rule-classes :type-prescription)))

; PPR1 recurses on the arguments and body of a special form. TAKE and
; NTHCDR bound their counts by the count of the source argument list.

(defconst *bx-printer-call-proofs*
  '((defthm boymoo-printer-nthcdr-count
      (<= (acl2-count (nthcdr n x)) (acl2-count x))
      :hints (("Goal" :induct (nthcdr n x) :in-theory (enable nthcdr acl2-count)))
      :rule-classes :linear)
    (defthm boymoo-printer-take-subterm-count
      (implies (and (natp n) (<= n (len x)))
               (and (<= (acl2-count (car (take n x))) (acl2-count x))
                    (<= (acl2-count (cdr (take n x))) (acl2-count x))))
      :hints (("Goal" :in-theory (disable (:definition take) (:definition acl2-count))
               :use ((:instance acl2-count-take (i n) (l x))
                     (:instance acl2-count-car-cdr-linear (x (take n x))))))
      :rule-classes :linear)))

(defun bx-printer-call-proof-support (ppr1 aliases wrld)
  (append (bx-program-local-theorem
           (intern-in-package-of-symbol "TRUE-LIST-FIX-REDUCES-ACL2-COUNT" ppr1) :linear nil wrld)
          (bx-program-local-theorem (intern-in-package-of-symbol "ACL2-COUNT-TAKE" ppr1) :linear nil wrld)
          (bx-program-local-theorem 'acl2-count-of-consp-positive :linear
                                    '(("Goal" :in-theory (enable acl2-count))) wrld)
          (bx-local-proof-events (bx-replace-proof-symbols aliases *bx-printer-call-proofs*))
          (bx-program-local-theorem
           (intern-in-package-of-symbol "RETURN-TYPE-OF-SPECIAL-TERM-NUM" ppr1)
           :type-prescription
           (bx-replace-proof-symbols aliases '(("Goal" :in-theory (enable special-term-num)))) wrld)))

(defun bx-printer-proof-context (definitions books wrld)
  (if (member-equal "std/strings/pretty" books)
      (let* ((count (intern$ "PINST-COUNT" "STR"))
             (flat (intern$ "PRINT-FLAT" "STR"))
             (column (intern$ "PRINT-COLUMN" "STR"))
             (ppr1 (intern$ "PPR1" "STR"))
             (aliases (append
                       (bx-proof-package-aliases
                        '(pinst-count pinstlist-count print-column ppr1 pinst-kind-possibilities
                          pinst-kind$inline pinst-fix$inline pinstlist-fix$inline pflat-fix$inline
                          pinst-quote->guts$inline pinst-wide->rest$inline pinst-keypair->value$inline
                          pinst-indent->first$inline pinst-indent->rest$inline
                          pinst-special-term->first$inline pinst-special-term->init-args$inline
                          pinst-special-term->body-args$inline acl2-count-take special-term-num
                          obj-size printconfig->flat-right-margin$inline pinst->width evisceratedp$inline)
                        count)
                       (bx-proof-package-aliases '(prod-cons$inline prod-car$inline prod-cdr$inline)
                                                 (intern$ "PROD-CONS$INLINE" "STD")))))
        (if (and (hons-get count definitions) (hons-get flat definitions)
                 (hons-get column definitions)
                 (bx-local-proof-names-fresh-p (cddr *bx-printer-fix-proofs*) wrld)
                 (bx-local-proof-names-fresh-p (cddr *bx-printer-count-proofs*) wrld))
            (mv (list
                 (cons count
                       (bx-local-proof-events
                        (list (bx-replace-proof-symbols aliases *bx-printer-fix-proofs*))))
                 (cons flat
                       (append
                        (bx-program-local-theorem 'o-p-of-two-nats-measure :rewrite
                                                  '(("Goal" :in-theory (enable two-nats-measure o-p))) wrld)
                        (bx-program-local-theorem
                         'o<-of-two-nats-measure :rewrite
                         '(("Goal" :in-theory (e/d (two-nats-measure o<) (nfix))
                            :cases ((< (nfix a) (nfix c)) (< (nfix b) (nfix d))))) wrld)))
                 (cons column
                       (append
                        (bx-local-proof-events
                         (list (bx-replace-proof-symbols aliases *bx-printer-count-proofs*)))
                        (bx-program-local-theorem
                         (cdr (assoc-eq 'pinst-kind-possibilities aliases)) nil
                         (bx-replace-proof-symbols
                          aliases '(("Goal" :in-theory (enable pinst-kind$inline)))) wrld)))
                 (cons ppr1 (and (hons-get ppr1 definitions)
                                 (bx-local-proof-names-fresh-p *bx-printer-call-proofs* wrld)
                                 (bx-printer-call-proof-support ppr1 aliases wrld))))
                (bx-replace-proof-symbols
                 aliases
                 '((pinst-count
                    ("Goal" :do-not-induct t
                     :expand ((pinst-fix$inline x) (pinstlist-fix$inline x))
                     :in-theory (e/d (prod-cons$inline prod-car$inline prod-cdr$inline)
                                     (pinst-fix$inline pinstlist-fix$inline
                                      pinst-kind$inline pflat-fix$inline))))
                   (print-column
                    ("Goal" :expand ((pinst-count x) (pinstlist-count x))
                     :use pinst-kind-possibilities
                     :in-theory (e/d (the-check)
                                     (pinst-count pinstlist-count pinst-kind$inline
                                      pinst-fix$inline pinstlist-fix$inline))
                     :do-not-induct t))
                   (ppr1
                    ("Goal" :do-not-induct t
                     :in-theory (disable two-nats-measure (:executable-counterpart two-nats-measure)
                                         o< o-p min max (:definition acl2-count) member-equal
                                         (:definition take) (:definition nthcdr)
                                         (:definition special-term-num) obj-size
                                         printconfig->flat-right-margin$inline pinst->width evisceratedp$inline))))))
          (mv nil nil)))
    (mv nil nil)))

; The multiplier's counter is an eight-bit register. Its decrement is
; truncated with LOGHEAD. The other instruction updates preserve it.

(defconst *bx-multloop-byte-bound*
  '(encapsulate nil
     (local (include-book "ihs/logops-lemmas" :dir :system :uncertified-okp nil
                          :skip-proofs-okp nil))
     (defthm boymoo-byte-mod-bound
       (implies (natp y) (<= (mod y 256) y))
       :hints (("Goal" :use (:instance loghead-leq (size 8) (i y))
                :in-theory (e/d (loghead$inline imod$inline expt2$inline) (mod floor))))
       :rule-classes nil)))

(defconst *bx-multloop-counter-proofs*
  '((defthm boymoo-multloop-register-x
      (and (equal (x (line3 st)) (x st))
           (equal (x (line5 st)) (x st))
           (equal (x (line6 st)) (x st))
           (equal (x (line7 st)) (x st))
           (equal (x (line8 st)) (x st))
           (equal (x (line9 st)) (loghead$inline 8 (+ -1 (x st)))))
      :hints (("Goal" :in-theory (disable loghead$inline logcdr$inline
                                         logcar$inline logapp logbit$inline))))
    (defthm boymoo-multloop-decrease
      (implies (posp n)
               (o< (nfix (loghead$inline 8 (+ -1 n))) (nfix n)))
      :hints (("Goal" :use (:instance boymoo-byte-mod-bound (y (+ -1 n)))
               :in-theory (e/d (loghead$inline imod$inline expt2$inline) (mod floor)))))))

(defun bx-multloop-proof-context (definitions books wrld)
  (if (and (hons-get 'multloop definitions)
           (member-equal "misc/mult" books)
           (bx-local-proof-names-fresh-p (cdddr *bx-multloop-byte-bound*) wrld)
           (bx-local-proof-names-fresh-p *bx-multloop-counter-proofs* wrld))
      (mv (bx-local-proof-events (list *bx-multloop-byte-bound*))
          (list (cons 'multloop (bx-local-proof-events *bx-multloop-counter-proofs*)))
          '((multloop
             ("Goal" :do-not-induct t
              :use (:instance boymoo-multloop-decrease (n (x st)))
              :in-theory (disable x line3 line5 line6 line7 line8 line9 cflg zflg loghead$inline)))))
    (mv nil nil nil)))

; The measure for NEW-SYMBOL1 decreases as its index advances. The proof
; uses the injectivity of the decimal suffix to account for the removed symbol.
; The local proof uses the library's arithmetic facts.

(defconst *bx-symbol-decimal-proofs*
  '(encapsulate nil
     (local (include-book "ihs/quotient-remainder-lemmas" :dir :system :uncertified-okp nil
                          :skip-proofs-okp nil))
     (defthm boymoo-floor-ten-natp
       (implies (natp n) (natp (floor n 10)))
       :rule-classes :type-prescription)
     (defthm boymoo-mod-ten-natp
       (implies (natp n) (natp (mod n 10)))
       :rule-classes :type-prescription)
     (defthm boymoo-floor-ten-upper-bound
       (implies (natp n) (<= (floor n 10) (* 1/10 n)))
       :hints (("Goal" :in-theory (e/d (natp) (floor))
                :use (:instance floor-bounded-by-/ (x n) (y 10))))
       :rule-classes :linear)
     (defthm boymoo-mod-ten-bound
       (implies (natp n) (< (mod n 10) 10))
       :hints (("Goal" :in-theory (e/d (natp) (mod))
                :use (:instance mod-bounded-by-modulus (x n) (y 10))))
       :rule-classes :linear)
     (defthm boymoo-decimal-equality
       (implies (and (natp n) (natp m)
                     (equal (floor n 10) (floor m 10))
                     (equal (mod n 10) (mod m 10)))
                (equal n m))
       :hints (("Goal" :in-theory (e/d (natp) (floor mod))
                :use ((:instance floor-mod-elim (x n) (y 10))
                      (:instance floor-mod-elim (x m) (y 10)))))
       :rule-classes ((:forward-chaining
                       :trigger-terms ((equal (mod n 10) (mod m 10))))))
     (defthm boymoo-floor-ten-zero
       (implies (and (natp n) (equal (floor n 10) 0))
                (equal (mod n 10) n))
       :hints (("Goal" :in-theory (e/d (natp) (floor mod))
                :use (:instance floor-mod-elim (x n) (y 10))))
       :rule-classes :rewrite)
     (defthm boymoo-floor-ten-zero-limit
       (implies (and (natp n) (equal (floor n 10) 0)) (< n 10))
       :hints (("Goal" :in-theory (e/d (natp) (floor))
                :use (:instance floor-bounded-by-/ (x n) (y 10))))
       :rule-classes ((:linear :trigger-terms ((floor n 10)))))
     (defthm boymoo-floor-ten-positive-when-divisible
       (implies (and (not (zp n)) (equal (mod n 10) 0))
                (not (zp (floor n 10))))
       :hints (("Goal" :in-theory (disable floor mod)
                :use (:instance floor-mod-elim (x n) (y 10)))))))

(defconst *bx-new-symbol-measure-proof-order*
  '((local (in-theory (e/d (char-of-digit nat-to-charlist1 nat-to-charlist
                            nat-to-str symbol-n new-symbol1-measure)
                           (floor))))
    char-of-digit-unique
    char-of-digit-equals-const
    (local (in-theory (disable char-of-digit mod)))
    n2cu-ind
    nat-to-charlist1-unique
    (local
     (defthm boymoo-nat-to-charlist1-nonempty
       (iff (nat-to-charlist1 n) (not (zp n)))
       :hints (("Goal" :expand ((nat-to-charlist1 n))))))
    nat-to-charlist1-not-single-0
    (local
     (defthm boymoo-character-listp-of-nat-to-charlist1
       (character-listp (nat-to-charlist1 n))
       :hints (("Goal" :induct (nat-to-charlist1 n)
                :in-theory (enable char-of-digit nat-to-charlist1)))
       :rule-classes :type-prescription))
    (local (in-theory (disable nat-to-charlist1)))
    nat-to-charlist-unique
    rcu-ind
    len-revappend
    revappend-charlists-unique
    reverse-charlists-unique
    character-listp-reverse
    (local (in-theory (disable reverse)))
    coerce-unique-1
    coerce-unique-2
    (local
     (defthm boymoo-character-listp-of-nat-to-charlist
       (character-listp (nat-to-charlist n))
       :hints (("Goal" :in-theory (enable nat-to-charlist)))
       :rule-classes :type-prescription))
    (local (in-theory (disable nat-to-charlist)))
    (local
     (defthm boymoo-stringp-of-nat-to-str
       (stringp (nat-to-str n))
       :hints (("Goal" :in-theory (enable nat-to-str reverse)))
       :rule-classes :type-prescription))
    (local (in-theory (enable reverse)))
    nat-to-str-unique
    (local (in-theory (disable nat-to-str)))
    append-unique
    intern-in-package-of-symbol-unique
    symbol-n-unique-n
    (local (in-theory (disable symbol-n)))
    nfix-when-natp
    member-remove
    remove-prev-ind
    remove-commute
    new-symbol1-measure-of-remove-prev
    new-symbol1-measure-decr-with-increasing-n))

(defun bx-find-source-proof (name forms)
  (if (endp forms)
      nil
    (let* ((form (car forms))
           (event (if (and (consp form) (eq (car form) 'local)) (cadr form) form))
           (proof (and (consp event)
                       (cond ((member-eq (car event) '(defun defthm defthmd))
                              (and (eq (cadr event) name) event))
                             ((eq (car event) 'define)
                              (bx-find-source-proof name (cdr (member-eq '/// (cddr event)))))
                             ((eq (car event) 'encapsulate)
                              (bx-find-source-proof name (cddr event)))
                             ((and (symbolp (car event))
                                   (equal (symbol-name (car event)) "DEFSECTION"))
                              (bx-find-source-proof name (bx-skip-keywords (cddr event))))
                             (t nil)))))
      (or proof (bx-find-source-proof name (cdr forms))))))

(defun bx-ordered-source-proofs (order forms)
  (if (endp order)
      nil
    (let* ((entry (car order))
           (event (if (consp entry) entry (bx-find-source-proof entry forms)))
           (rest (bx-ordered-source-proofs (cdr order) forms)))
      (if (or (not event) (eq rest :error))
          :error
        (cons (if (or (consp entry) (endp (cdr order))) event (list 'local event)) rest)))))

(defun bx-book-proof-support (books boot-hi wrld state)
  (mv-let (support hints state)
    (bx-set-sort-support boot-hi wrld state)
    (if (and (member-equal "clause-processors/generalize" books)
             (bx-local-proof-names-fresh-p (cdddr *bx-symbol-decimal-proofs*) wrld)
             (bx-local-proof-names-fresh-p *bx-new-symbol-measure-proof-order* wrld))
        (mv-let (forms state)
          (bx-system-book-forms "clause-processors/generalize" state)
          (let ((events (and (not (eq forms :error))
                             (bx-ordered-source-proofs *bx-new-symbol-measure-proof-order* forms))))
            (if (consp events)
                (mv (bx-local-proof-events (list *bx-symbol-decimal-proofs*))
                    (acons 'new-symbol1
                           (bx-local-proof-events (list (list* 'encapsulate nil events)))
                           support)
                    (acons 'new-symbol1
                           '(("Goal" :in-theory (disable nfix symbol-n (:definition new-symbol1-measure))
                              :use new-symbol1-measure-decr-with-increasing-n))
                           hints)
                    state)
              (mv nil support hints state))))
      (mv nil support hints state))))

; The evaluator guards used by the witness attachment follow from the
; length and result type of its list evaluation and the alist constructor.

(defconst *bx-witness-evaluator-guards*
  '(encapsulate nil
     (local
      (defthm len-of-magic-ev-lst
        (mv-let (err val) (magic-ev-lst x alist state hard-errp aokp)
          (implies (not err) (equal (len val) (len x))))))
     (local
      (defthm true-listp-magic-ev-lst
        (mv-let (err val) (magic-ev-lst x alist state hard-errp aokp)
          (implies (not err) (true-listp val)))
        :hints (("Goal" :induct (len x)
                 :expand ((magic-ev-lst x alist state hard-errp aokp))))))
     (local
      (defthm symbol-alistp-pairlis
        (implies (symbol-listp keys) (symbol-alistp (pairlis$ keys vals)))))
     (verify-guards magic-ev
       :hints ((and stable-under-simplificationp '(:expand ((pseudo-termp x))))))))

(defconst *bx-bit-scan-proofs*
  '((defthm scan-for-bit-bound
      (implies (scan-for-bit start val n)
               (< (scan-for-bit start val n) (nfix start)))
      :hints (("Goal" :in-theory (e/d (scan-for-bit) (logbitp))))
      :rule-classes :linear)
    (defthm scan-for-bit-returns-natp
      (implies (scan-for-bit start val n) (natp (scan-for-bit start val n)))
      :hints (("Goal" :in-theory (e/d (scan-for-bit) (logbitp))))
      :rule-classes :rewrite)
    (in-theory (disable scan-for-bit))))

(defun bx-bit-scan-proof-support (definitions books wrld)
  (and (member-equal "centaur/bitops/equal-by-logbitp" books)
       (let* ((scan (intern$ "BIT-SCAN-REC" "BITOPS"))
              (aliases (bx-proof-package-aliases
                        '(scan-for-bit scan-for-bit-bound scan-for-bit-returns-natp) scan))
              (proofs (bx-replace-proof-symbols aliases *bx-bit-scan-proofs*)))
         (and (hons-get scan definitions)
              (bx-local-proof-names-fresh-p proofs wrld)
              (list (cons scan (bx-local-proof-events proofs)))))))

(defun bx-program-definition-proofs (def-forms definitions locals books targets wrld)
  (mv-let (arithmetic-support arithmetic-hints)
    (if (bx-local-proof-names-fresh-p *bx-decimal-measure-proofs* wrld)
        (bx-arithmetic-measure-context def-forms nil nil
                                      (bx-local-proof-names-fresh-p *bx-sort-measure-proofs* wrld))
      (mv nil nil))
    (let* ((power-p (bx-power-of-two-context-p definitions wrld))
           (power-support (and power-p
                               (list (cons 'power-of-2-helper
                                           (bx-local-proof-events (list *bx-power-of-two-proof-context*))))))
           (power-hints (and power-p
                             '((power-of-2-helper
                                ("Goal" :in-theory (disable power-of-2-measure)
                                 :use (boymoo-power-of-two-ordinal
                                       boymoo-power-of-two-double-decreases
                                       boymoo-power-of-two-halve-decreases))))))
           (remove-p (and (hons-get 'new-symbol1-measure definitions)
                          (bx-local-proof-names-fresh-p *bx-remove-measure-proofs* wrld)))
           (remove-support (and remove-p
                                (list (cons 'new-symbol1-measure
                                            (bx-local-proof-events *bx-remove-measure-proofs*)))))
           (remove-hints (and remove-p
                              '((new-symbol1-measure
                                 ("Goal" :in-theory (disable symbol-n remove-equal member-equal))))))
           (pathname-support (and (hons-get 'cancel-dot-dots definitions)
                                  (list (cons 'cancel-dot-dots
                                              (bx-program-support-events "system/extend-pathname" locals)))))
           (witness-support
            (and (member-eq 'witness-eval-restriction-default targets)
                 (member-equal "clause-processors/magic-ev" books)
                 (list (cons 'witness-eval-restriction-default
                             (bx-local-proof-events (list *bx-witness-evaluator-guards*))))))
           (supports (append pathname-support witness-support arithmetic-support power-support remove-support
                             (bx-bit-scan-proof-support definitions books wrld)
                             (bx-program-supports def-forms locals wrld)))
           (condense-hints
            (and (assoc-eq 'condense-factors supports)
                 '((condense-factors
                    ("Goal" :in-theory (disable how-many-factors but-nth
                                                boymoo-how-many-factors-lower-bound
                                                boymoo-but-nth-decreases)
                     :do-not-induct t
                     :use ((:instance boymoo-how-many-factors-lower-bound
                                      (list factors) (ans 0))
                           (:instance boymoo-but-nth-decreases
                                      (count (1- (how-many-factors (car factors) factors 0))))))))))
           (pk-hints
            (and (member-equal "tools/k-induction" books)
                 (getpropc 'natp-pk-badguy 'theorem nil wrld)
                 (getpropc 'pk-badguy-range 'theorem nil wrld)
                 '((pk-induction ("Goal" :use (natp-pk-badguy pk-badguy-range)))))))
      (mv supports (append arithmetic-hints power-hints remove-hints condense-hints pk-hints)))))

(defun bx-program-proof-context (def-forms definitions locals aids books targets boot-hi wrld)
  (mv-let (source-proofs source-hints)
    (bx-source-termination-context aids definitions books boot-hi wrld)
    (mv-let (definition-support definition-hints)
      (bx-program-definition-proofs def-forms definitions locals books targets wrld)
      (mv-let (euclid-proofs euclid-support euclid-hints)
        (bx-euclid-proof-context definitions books wrld)
        (mv-let (natural-order-support natural-order-hints)
          (bx-natural-order-proof-context definitions books wrld)
          (mv-let (ordinal-proofs ordinal-support ordinal-hints)
            (bx-e0-measure-proof-context definitions books wrld)
            (mv-let (printer-support printer-hints)
              (bx-printer-proof-context definitions books wrld)
              (mv-let (mult-proofs mult-support mult-hints)
                (bx-multloop-proof-context definitions books wrld)
                (mv (append source-proofs euclid-proofs ordinal-proofs mult-proofs)
                    (append definition-support euclid-support natural-order-support
                            ordinal-support printer-support mult-support)
                    (append source-hints definition-hints euclid-hints natural-order-hints
                            ordinal-hints printer-hints mult-hints))))))))))

; Preserve the order of the logical definitions and their constrained
; signatures. Keep the constraint formulas required by proofs and
; attachments. Program-mode definitions and attachments follow.

(defun bx-native-program (statements progs witnesses locals disabled aids events books measures
                                      extra-proofs extra-support extra-hints boot-hi wrld)
  (let* ((attachments (bx-words '("attach") progs))
         (pairs (strip-cadrs attachments))
         (sources (strip-cars pairs))
         (context (bx-program-context statements sources))
         (forms (append context (bx-program-only (bx-words '("define") progs) wrld)
                        attachments))
         (targets (append (strip-cadrs pairs)
                          (and (equal (cadr (assoc-eq 'finalize-event-user pairs))
                                      'finalize-event-user-memoize)
                               '(clear-memoize-table-lst))
                          (and (member-equal "centaur/bitops/equal-by-logbitp" books)
                               (member-eq (intern$ "EQBYLBP-SOLVE-FOR-VAR-DEFAULT" "BITOPS")
                                          (strip-cadrs pairs))
                               (list (intern$ "EQBYLBP-IS-VAR" "BITOPS")))))
         (def-forms (bx-words '("define") forms))
         (definitions (bx-index def-forms nil))
         (theories (bx-program-theory-context events nil definitions boot-hi wrld)))
    (mv-let (proofs proof-support proof-hints)
      (bx-program-proof-context def-forms definitions locals aids books targets boot-hi wrld)
      (let* ((supports (append extra-support proof-support))
             (hints (append extra-hints proof-hints
                            (bx-program-measure-hints aids definitions supports boot-hi wrld))))
        (prog2$ (fast-alist-free definitions)
                (append (bx-native-settings forms targets wrld)
                        (cdr (assoc-eq nil theories))
                        (bx-program-prelude
                         (bx-native-events forms t boot-hi witnesses measures hints supports disabled theories
                                           sources targets wrld)
                         (append proofs extra-proofs))))))))

; The text of each form (WORD ARGS) of FORMS, read in that package.

(defun bx-text-forms (forms)
  (cond ((endp forms) nil)
        (t (cons (bm-form-in *bx-text-package* (car (car forms)) (cadr (car forms)))
                 (bx-text-forms (cdr forms))))))

(defun bx-write-forms (forms chan state)
  (cond ((endp forms) state)
        (t (pprogn (princ$ (car forms) chan state)
                   (newline chan state)
                   (bx-write-forms (cdr forms) chan state)))))

; Writes FORMS, each (WORD ARGS), to the file FILE: the statement
; (in-package "ACL2"), then the text of each form, each followed by a line
; feed.  The text is not canonical text, since a symbol is written bare
; wherever it can be; the canonicaliser gives the canonical text of the
; same forms (spec/formats.md, section 2).

(defun bx-write-file (forms file state)
  (mv-let (chan state)
    (open-output-channel file :character state)
    (cond ((null chan)
           (prog2$ (er hard 'bx-write-file "Cannot write ~x0" file) state))
          (t (pprogn (bx-write-forms (cons (bm-form "in-package" (list *bx-text-package*))
                                           (bx-text-forms forms))
                                     chan state)
                     (close-output-channel chan state))))))

; A literal from a hidden package cannot occur in an ordinary ACL2 text.
; Check the event arguments with the visibility that their declarations
; establish in that text.

(defun bx-hidden-packages (entries)
  (if (endp entries)
      nil
    (let ((rest (bx-hidden-packages (cdr entries))))
      (if (package-entry-hidden-p (car entries))
          (cons (package-entry-name (car entries)) rest)
        rest))))

(defun bx-hidden-literal (obj names)
  (cond ((consp obj)
         (or (bx-hidden-literal (car obj) names)
             (bx-hidden-literal (cdr obj) names)))
        ((and (symbolp obj) (member-equal (symbol-package-name obj) names)) obj)
        (t nil)))

(defun bx-hidden-event (forms names n)
  (if (endp forms)
      nil
    (let* ((word (caar forms))
           (args (cadar forms))
           (literal (and names (bx-hidden-literal args names))))
      (cond (literal (list n word literal))
            ((equal word "defpkg")
             (bx-hidden-event (cdr forms)
                              (if (nth 4 args)
                                  (add-to-set-equal (car args) names)
                                (remove-equal (car args) names))
                              (1+ n)))
            (t (bx-hidden-event (cdr forms) names (1+ n)))))))

;;; The two entries

; The library: the events numbered at most HI, the end of the world ACL2
; starts with.  Writes PREFIX.statements, PREFIX.program and PREFIX.notes.

(defun bx-export-library (ground-fns hi prefix state)
  (let* ((wrld (w state))
         (translations (bx-translations (ec-call (bx-translation-requests 0 hi wrld))
                                        wrld)))
    (mv-let (stmts progs notes)
      (ec-call (bx-library-forms ground-fns hi translations wrld))
      (pprogn
       (bx-write-file (bx-native-events stmts nil nil nil nil nil nil nil nil nil nil wrld)
                      (concatenate 'string prefix ".statements") state)
       (bx-write-file (bx-native-events (append (bx-words '("package" "hidden-package") stmts) progs)
                                        t nil nil nil nil nil nil nil nil nil wrld)
                      (concatenate 'string prefix ".program") state)
       (bx-write-file notes (concatenate 'string prefix ".notes") state)
       (value (list (len stmts) (len notes)))))))

; A book: the events numbered above LO and at most HI, which including it
; added to the world ACL2 starts with, whose last event is numbered
; BOOT-HI.  Writes PREFIX.statements, PREFIX.program, PREFIX.aids and
; PREFIX.notes.

(defun bx-source-book-names (files books-dir cbd)
  (if (endp files)
      nil
    (cons (ec-call (bx-book-name (car files) books-dir cbd))
          (bx-source-book-names (cdr files) books-dir cbd))))

(defun bx-unresolved-termination-measure (aids definitions measures)
  (if (endp aids)
      nil
    (let* ((aid (car aids))
           (name (caadr aid))
           (measure (cadadr aid)))
      (if (and (equal (car aid) "measure") (consp measure) (eq (car measure) :?)
               (hons-get name definitions) (not (assoc-eq name measures)))
          name
        (bx-unresolved-termination-measure (cdr aids) definitions measures)))))

(defun bx-export-book (ground-fns boot-hi lo hi prefix state)
  (let* ((wrld (w state))
         (events (ec-call (bx-events wrld lo hi nil)))
         (files (remove-duplicates-equal (ec-call (bx-book-files events))))
         (books (bx-source-book-names files (system-books-dir state) (cbd)))
         (translations (bx-translations (ec-call (bx-translation-requests lo hi wrld))
                                        wrld)))
    (mv-let (locals disabled local-notes state)
      (bx-local-forms files nil nil nil state)
      (mv-let (stmts progs notes aids)
        (ec-call (bx-book-export-forms ground-fns boot-hi lo hi translations
                                       (system-books-dir state) (cbd) wrld))
        (mv-let (measures state)
          (bx-book-termination-options locals wrld state)
          (mv-let (extra-proofs extra-support extra-hints state)
            (bx-book-proof-support books boot-hi wrld state)
            (let* ((definitions (bx-index (bx-words '("define") stmts) nil))
                   (unresolved (let ((name (bx-unresolved-termination-measure aids definitions measures)))
                                 (prog2$ (fast-alist-free definitions) name))))
              (if unresolved
                  (er soft 'bx-export-book
                      "The definition of ~x0 has a redundant measure with no concrete source measure."
                      unresolved)
                (let* ((witnesses (bx-witness-defs locals nil))
                       (document (bx-statement-context stmts nil (bx-world-at boot-hi wrld)))
                       (statements (append
                                    (bx-native-settings stmts nil wrld)
                                    (bx-native-events document nil boot-hi witnesses measures
                                                      nil nil nil nil nil nil wrld)))
                       (program (bx-native-program stmts progs witnesses locals disabled aids events
                                                   books measures extra-proofs extra-support extra-hints boot-hi wrld))
                       (hidden (bx-hidden-packages (known-package-alist state)))
                       (bad-statement (bx-hidden-event statements hidden 1))
                       (bad-program (bx-hidden-event program hidden 1))
                       (bad (or bad-statement bad-program)))
                  (if bad
                      (er soft 'bx-export-book
                          "Form ~x0 (~s1) of the ~s2 contains a literal of a hidden package, ~x3."
                          (car bad) (cadr bad) (if bad-statement "statements" "program") (caddr bad))
                    (pprogn
                     (bx-write-file (append locals aids)
                                    (concatenate 'string prefix ".aids") state)
                     (bx-write-file statements (concatenate 'string prefix ".statements") state)
                     (bx-write-file program (concatenate 'string prefix ".program") state)
                     (bx-write-file (append notes
                                            (ec-call
                                             (bx-note-forms (ec-call (bx-select :note local-notes)))))
                                    (concatenate 'string prefix ".notes") state)
                     (value (list (len stmts) (len notes) (+ (len locals) (len aids)))))))))))))))
