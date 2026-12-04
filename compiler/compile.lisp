(in-package "BOYMOO-COMPILER")

(include-book "emit")
(include-book "x64-emit")
(include-book "proofs/rega-check")
(include-book "simplify")
(include-book "lower")
(include-book "expand")
(include-book "rt-qir")
(include-book "opt")
(include-book "macos")
(include-book "linux")
(include-book "runtime")
(include-book "x64")
(include-book "x64-runtime")

(set-verify-guards-eagerness 0)

; The driver of the many-pass compiler: program text to an executable,
; through the passes of compiler/DESIGN.md, section 2.
;
; The target is NIL for aarch64 macOS, the default, :LINUX for aarch64
; Linux, and :X64 for x86-64 Linux. The program's target table setting
; supplies its target. The passes up to P7 are the same for
; every target; P8 takes the target's registers (rega.lisp), and P9, the
; runtime, the system's routines, the assembler and the writer of the
; executable are the target's.

; The decoded forms with the first x64 target setting removed, and
; whether there was one. INDEX-FORMS recognizes the Linux setting.
(defun x64-target-forms (forms acc)
  (cond ((atom forms) (mv nil (reverse-onto acc nil)))
        ((equal (car forms) '("target" "x64")) (mv t (reverse-onto acc (cdr forms))))
        (t (x64-target-forms (cdr forms) (cons (car forms) acc)))))

; The target of the input, from the target that INDEX-FORMS gives and
; whether the forms had the x64 target setting. An input may name one target.
(defun input-target (indexed x64)
  (cond ((not x64) indexed)
        (indexed (compiler-error "The input names two targets: ~x0." indexed))
        (t :x64)))

; P6 to P8 for one QIR-M function: the MIR function with homes, for
; TARGET. The register assignment of every function is checked by the
; validator of compiler/proofs/rega-check.lisp, and a function whose
; assignment fails the check stops the compiler.
(defun back-end-function (fn target)
  (let ((mfn (isel-function (abi-function fn))))
    (car (if (eq target :x64)
             (rega-validated-program-for (list mfn) *rega-x64*)
           (rega-validated-program (list mfn))))))

; The functions are taken one at a time through the passes, so that only
; the forms of one function are held at once beside the results.
(defun back-end-functions (fns target acc)
  (if (atom fns)
      acc
    (back-end-functions (cdr fns) target (cons (back-end-function (car fns) target) acc))))

; Every item of the executable: the system's routines, the runtime, the
; entry adapter, the compiled functions, which P9 writes from the MIR
; functions MFNS, and the static block.
(defun program-items (entry mfns data system)
  (let* ((code (emit-items system nil))
         (code (emit-items (runtime-code) code))
         (code (emit-entry-adapter entry code))
         (code (emit-program mfns code)))
    (reverse-onto code (list '(:label "data:static") (list :image (car data) (cdr data))))))

; The same for x86-64, where the static block begins on a word.
(defun x64-program-items (entry mfns data)
  (let* ((code (x64-emit-items (x64-linux-system-code) nil))
         (code (x64-emit-items (x64-runtime-code) code))
         (code (x64-emit-entry-adapter entry code))
         (code (x64-emit-program mfns code)))
    (reverse-onto code (list '(:align 8) '(:label "data:static")
                             (list :image (car data) (cdr data))))))

(defun program-executable (entry mfns data target)
  (if (eq target :x64)
      (mv-let (code location)
        (x64-assemble-image (x64-program-items entry mfns data) "os:main")
        (x64-elf-image-executable code location))
    (let ((linux (eq target :linux)))
      (mv-let (code location)
        (a64-assemble-image (program-items entry mfns data (if linux (linux-system-code) (system-code)))
                            "os:main")
        (if linux
            (elf-image-executable code location)
          (macho-image-executable code location))))))

; An executable from program text, for its static block and entry, and
; QIR-M functions written apart from it: a test of the back end.
(defun compile-qir (text fns)
  (mv-let (x64 forms)
    (x64-target-forms (read-program text) nil)
    (mv-let (defs names attachments sources packages entry target)
      (index-forms forms nil nil nil nil nil nil nil)
      (declare (ignore defs names attachments sources))
      (let ((target (input-target target x64)))
        (mv-let (data constants)
          (data-build forms packages)
          (declare (ignore constants))
          (program-executable entry (reverse-onto (back-end-functions fns target nil) nil) data
                              target))))))

; DEFS without the definition of ENTRY, in their order.
(defun remove-definition (entry defs prefix)
  (cond ((atom defs) (reverse-onto prefix nil))
        ((equal entry (caar defs)) (reverse-onto prefix (cdr defs)))
        (t (remove-definition entry (cdr defs) (cons (car defs) prefix)))))

; The definitions with the entry's. The entry must name a function of one
; argument. A defined function that the entry names itself keeps its
; definition. Otherwise the entry gets a definition that applies what it
; resolves to, through attachments or a routine of the runtime, to the
; input, in place of any definition it had.
(defun entry-definitions (entry defs context)
  (mv-let (target arity routine)
    (resolve-call-info entry context)
    (cond ((and arity (not (equal arity 1)))
           (compiler-error "The entry must name a function of one argument: ~x0." entry))
          ((and arity (equal target entry) (not routine)) defs)
          (t (cons (list entry '("BOYMOO-COMPILER::ENTRY-INPUT")
                         (list target "BOYMOO-COMPILER::ENTRY-INPUT"))
                   (remove-definition entry defs nil))))))

; The passes from L0 to QIR-M. P2 runs when SIMPLIFY is not NIL, and
; P5 when OPTIMIZE is not NIL; each can be left out without changing what
; a program computes.
; P2 for one definition of L1, as simplify-program does it for each,
; with the analysis and the functions to inline of the whole program.
(defun simplify-definition (definition analysis inlinees)
  (let ((next (car (table-tree-get (car definition) analysis))))
    (mv-let (term next)
      (simplify-term (caddr definition) 0 nil nil inlinees *inline-depth* next)
      (declare (ignore next))
      (mv-let (term used)
        (simplify-live-term term nil)
        (declare (ignore used))
        (list (car definition) (cadr definition) term)))))

; P2 (when SIMPLIFY) to P8 for each definition in turn, for TARGET.
; ANALYSIS and INLINEES are P2's, from the whole program.
(defun middle-end-functions (defs simplify analysis inlinees symbols optimize target acc)
  (if (atom defs)
      acc
    (let* ((def (if simplify (simplify-definition (car defs) analysis inlinees) (car defs)))
           (fn (expand-fn (lower-def def) symbols t)))
      (middle-end-functions (cdr defs) simplify analysis inlinees symbols optimize target
                            (cons (back-end-function (if optimize (opt-function fn) fn) target)
                                  acc)))))

(defun rt-functions (fns optimize target acc)
  (if (atom fns)
      acc
    (rt-functions (cdr fns) optimize target
                  (cons (back-end-function (if optimize (opt-function (car fns)) (car fns))
                                           target)
                        acc))))

; P1 to P8: the MIR functions with homes, in the order of the
; definitions, then the routines of the runtime written in QIR. P1 and
; P2's analysis take the whole program; P2 itself and P3 to P8 take one
; function at a time, so that only one function's forms are held at once
; beside the results.
(defun middle-end (defs context simplify optimize target)
  (let* ((l1 (resolve-definitions defs context))
         (analysis (if simplify (simplify-analyze l1 nil) nil))
         (inlinees (if simplify (simplify-inlinees l1 analysis nil) nil))
         (acc (middle-end-functions l1 simplify analysis inlinees
                                    (ex-index-symbols (caddr context) 12 nil) optimize target nil)))
    (reverse-onto (rt-functions (rt-qir-functions) optimize target acc) nil)))

; Whether COMPILE-TEXT runs P2 and P5.
(defconst *simplify-enabled* t)
(defconst *optimize-enabled* t)

; The decoded program in the order returned by the reader.
(defun compile-forms-with (forms simplify optimize)
  (mv-let (x64 forms)
    (x64-target-forms forms nil)
    (mv-let (defs names attachments sources packages entry target)
      (index-forms forms nil nil nil nil nil nil nil)
      (if (not entry)
          (compiler-error "The input needs an entry form: ~x0." nil)
        (let ((resolved (resolve-attachments sources attachments nil (length sources)))
              (target (input-target target x64)))
          (mv-let (data constants)
            (data-build forms packages)
            (let* ((context (list names resolved constants))
                   (defs (entry-definitions entry defs context)))
              (program-executable entry (middle-end defs context simplify optimize target) data
                                  target))))))))

; COMPILE-TEXT-WITH takes the input as a string and gives the
; executable as a string, with P2 and P5 run or not as SIMPLIFY and
; OPTIMIZE say.
(defun compile-text-with (text simplify optimize)
  (compile-forms-with (read-program text) simplify optimize))

(defun compile-text (text)
  (compile-text-with text *simplify-enabled* *optimize-enabled*))

(defun startup-packages (forms)
  (cond ((atom forms) nil)
        ((member-equal (caar forms) '("package" "hidden-package"))
         (cons (car forms) (startup-packages (cdr forms))))
        (t (startup-packages (cdr forms)))))

(defun startup-index-definitions (definitions table)
  (if (atom definitions)
      table
    (let* ((definition (car definitions))
           (name (car definition)))
      (startup-index-definitions
       (cdr definitions)
       (if (consp (index-get name table)) table (index-set name definition table))))))

(defun startup-index-reserved-names (names table)
  (if (atom names)
      table
    (let ((name (car names)))
      (if (symbol-separator name)
          (startup-index-reserved-names (cdr names)
                                       (if (index-get name table) table (index-set name t table)))
        (compiler-error "Invalid reserved startup name: ~x0." name)))))

(defun startup-definition-table (forms table)
  (cond ((atom forms) table)
        ((equal (caar forms) "define")
         (startup-definition-table (cdr forms)
                                   (startup-index-definitions (cddar forms) table)))
        ((equal (caar forms) "startup-names")
         (startup-definition-table (cdr forms)
                                   (startup-index-reserved-names (cdar forms) table)))
        (t (startup-definition-table (cdr forms) table))))

; The function names in a translated term. Quoted data names no calls.
(mutual-recursion
 (defun startup-term-calls (term pending)
   (declare (xargs :measure (+ 1 (* 2 (acl2-count term)))))
   (cond ((atom term) pending)
         ((equal (car term) *quote-name*) pending)
         ((consp (car term))
          (startup-term-calls (caddar term) (startup-argument-calls (cdr term) pending)))
         (t (startup-argument-calls (cdr term) (cons (car term) pending)))))
 (defun startup-argument-calls (terms pending)
   (declare (xargs :measure (* 2 (acl2-count terms))))
   (if (atom terms)
       pending
     (startup-argument-calls (cdr terms) (startup-term-calls (car terms) pending)))))

; Ordinary text cannot define a startup function or introduce a Common
; Lisp function. Its executable definitions supply the initial calls.
(defun startup-ordinary-calls (definitions table pending)
  (if (atom definitions)
      pending
    (let* ((definition (car definitions))
           (name (car definition))
           (split (symbol-separator name)))
      (if (or (index-get name table) (assoc-equal name *jets*)
              (and split (equal (subseq name 0 split) "COMMON-LISP")))
          (compiler-error "An ordinary definition uses an initial or Common Lisp name: ~x0." name)
        (startup-ordinary-calls (cdr definitions) table
                               (startup-term-calls (caddr definition) pending))))))

(defun startup-program-calls (forms table pending)
  (if (atom forms)
      pending
    (let* ((form (car forms))
           (head (car form)))
      (startup-program-calls
       (cdr forms) table
       (cond ((equal head "define") (startup-ordinary-calls (cddr form) table pending))
             ((equal head "entry") (cons (cadr form) pending))
             ((equal head "attach") (cons (caddr form) pending))
             (t pending))))))

(defun startup-attachment-targets (forms)
  (cond ((atom forms) nil)
        ((equal (caar forms) "attach")
         (cons (caddar forms) (startup-attachment-targets (cdr forms))))
        (t (startup-attachment-targets (cdr forms)))))

; Select the closure of the executable startup definitions. The two
; errors stop computation, so calls to them keep the no-value path.
(defun startup-reachable (pending table selected fuel)
  (declare (xargs :measure (nfix fuel)))
  (cond ((atom pending) selected)
        ((zp fuel) (compiler-error "The startup call graph did not finish: ~x0." (car pending)))
        (t (let* ((name (car pending))
                  (definition (index-get name table)))
             (if (or (not (consp definition)) (index-get name selected)
                     (member-equal name '("ACL2::HARD-ERROR" "ACL2::THROW-NONEXEC-ERROR"))
                     (assoc-equal name *primitives*) (assoc-equal name *jets*) (equal name *if-name*))
                 (startup-reachable (cdr pending) table selected (1- fuel))
               (startup-reachable (startup-term-calls (caddr definition) (cdr pending))
                                  table (index-set name t selected) (1- fuel)))))))

(defun startup-select-definitions (definitions selected)
  (cond ((atom definitions) nil)
        ((index-get (caar definitions) selected)
         (cons (car definitions) (startup-select-definitions (cdr definitions) selected)))
        (t (startup-select-definitions (cdr definitions) selected))))

(defun startup-select-forms (forms selected)
  (if (atom forms)
      nil
    (let* ((form (car forms))
           (head (car form)))
      (cond ((equal head "define")
             (let ((definitions (startup-select-definitions (cddr form) selected))
                   (rest (startup-select-forms (cdr forms) selected)))
               (if definitions (cons (list* "define" (cadr form) definitions) rest) rest)))
            ((member-equal head '("package" "hidden-package" "attach"))
             (cons form (startup-select-forms (cdr forms) selected)))
            ((member-equal head '("startup-names" "startup-upgrades"))
             (startup-select-forms (cdr forms) selected))
            (t (compiler-error "Invalid startup event: ~x0." form))))))

; WORLD is native startup source. TEXT is an independent program
; document. Each position of the two texts can supply at most one call
; reference to the startup traversal, plus its first entry.
(defun compile-text-in-world (world text)
  (let* ((startup (read-startup world))
         (forms (read-program-with-world text (startup-packages startup)
                                         (read-startup-upgrades startup)))
         (table (startup-definition-table startup nil))
         (pending (startup-program-calls forms table (startup-attachment-targets startup)))
         (selected (startup-reachable pending table nil (+ 1 (length world) (length text)))))
    (compile-forms-with (append forms (startup-select-forms startup selected))
                        *simplify-enabled* *optimize-enabled*)))
