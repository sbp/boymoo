(in-package "BOYMOO-ISA")

(include-book "module-decode")
(include-book "numeric")
(include-book "wasi")

; The WebAssembly Core Specification 2.0 sections "Instructions" and
; "Invocations" describe execution on validated instructions. The
; instruction sequence in each frame stands at its next instruction.
; Closing an exhausted sequence performs the administrative actions of
; the specification without spending instruction fuel.

; The initial stack suffix after consuming the types in top-first
; order, with the consumed values collected in signature order.
(defun wasm-pop-values-loop (types stack values)
  (cond ((endp types) (mv t values stack))
        ((and (consp stack)
              (wasm-value-has-type-p (car types) (car stack)))
         (wasm-pop-values-loop (cdr types) (cdr stack)
                               (cons (car stack) values)))
        (t (mv nil nil nil))))

; A flag, signature-order prefix values, and the stack below them.
(defun wasm-pop-values (types stack)
  (wasm-pop-values-loop (revappend types nil) stack nil))

; The tail of ITEMS after skipping INDEX elements, or nil past its end.
(defun wasm-indexed-tail (index items)
  (declare (xargs :measure (nfix index)))
  (cond ((endp items) nil)
        ((zp index) items)
        (t (wasm-indexed-tail (1- index) (cdr items)))))

; The suffix of the label stack starting at the function label.
(defun wasm-function-label-suffix (labels)
  (cond ((endp labels) nil)
        ((eq (wasm-label-kind (car labels)) :function) labels)
        (t (wasm-function-label-suffix (cdr labels)))))

; The next nonempty code and its context, obtained by closing exhausted
; labels. On final completion the returned stack contains the results.
(defun wasm-close-labels (code stack labels)
  (declare (xargs :measure (acl2-count labels)))
  (if (or (consp code) (endp labels))
      (mv nil code stack labels)
    (let ((label (car labels)))
      (mv-let (ok results remainder)
          (wasm-pop-values (wasm-label-result-types label) stack)
        (if (and ok (null remainder))
            (wasm-close-labels (wasm-label-after label)
                               (revappend results (wasm-label-outer-stack label))
                               (cdr labels))
          (mv '(:invalid-state :label-results) code stack labels))))))

; The remaining runnable frames, completed invocation results, or a
; stop. A caller receives all results of its completed callee.
(defun wasm-close-frames (frames)
  (declare (xargs :measure (len frames)))
  (if (endp frames)
      (mv nil nil nil)
    (let ((frame (car frames)))
      (mv-let (stop code stack labels)
          (wasm-close-labels (wasm-frame-code frame) (wasm-frame-stack frame)
                             (wasm-frame-labels frame))
        (cond (stop (mv stop nil frames))
              ((consp code)
               (mv nil nil (cons (wasm-frame-with-control code stack labels frame)
                                 (cdr frames))))
              ((consp (cdr frames))
               (let* ((caller (cadr frames))
                      (operands (revappend (revappend stack nil)
                                           (wasm-frame-stack caller))))
                 (wasm-close-frames
                  (cons (wasm-frame-with-stack operands caller) (cddr frames)))))
              (t (mv '(:returned) (revappend stack nil) nil)))))))

; MACHINE after closing exhausted labels and frames, if execution is live.
(defun wasm-ready (machine)
  (let ((frames (wasm-state-frames machine)))
    (if (or (wasm-state-stop machine) (endp frames)
            (consp (wasm-frame-code (car frames))))
        machine
      (mv-let (stop results frames) (wasm-close-frames frames)
        (wasm-state-with-control frames stop results machine)))))

; MACHINE with FRAME replacing its innermost frame.
(defun wasm-replace-frame (frame machine)
  (wasm-state-with-frames (cons frame (cdr (wasm-state-frames machine))) machine))

; MACHINE after continuing its innermost frame with the given operands.
(defun wasm-continue-with-stack (stack frame machine)
  (wasm-replace-frame (wasm-frame-with-stack stack frame) machine))

; A stop for a failed runtime invariant of validated code.
(defun wasm-invalid-state (reason machine)
  (wasm-state-with-stop (list :invalid-state reason) machine))

; An instruction trap with the given reason.
(defun wasm-trap (reason machine)
  (wasm-state-with-stop (list :trap reason) machine))

; The control signature for a block using an inline type or a type index.
(defun wasm-runtime-block-signature (block-type machine)
  (if (natp block-type)
      (wasm-state-type block-type machine)
    (wasm-block-signature block-type nil)))

; Entering a block, loop, or chosen if arm gives its input operands to
; a new label and saves the outer operands and continuation.
(defun wasm-enter-label (kind block-type body frame machine)
  (let* ((signature (wasm-runtime-block-signature block-type machine))
         (parameters (car signature))
         (results (cadr signature)))
    (if (not signature)
        (wasm-invalid-state :block-type machine)
      (mv-let (ok arguments outer-stack)
          (wasm-pop-values parameters (wasm-frame-stack frame))
        (if ok
            (let ((label (wasm-make-label kind parameters results body
                                          (wasm-frame-code frame) outer-stack)))
              (wasm-replace-frame
               (wasm-frame-with-control
                body (revappend arguments nil) (cons label (wasm-frame-labels frame))
                frame)
               machine))
          (wasm-invalid-state :block-arguments machine))))))

; A branch discards all younger labels. It either restarts a loop with
; its input operands or resumes after the target with its result operands.
(defun wasm-branch-to (targets frame machine)
  (if (endp targets)
      (wasm-invalid-state :label-index machine)
    (let ((label (car targets)))
      (mv-let (ok arguments unused)
          (wasm-pop-values (wasm-label-branch-types label) (wasm-frame-stack frame))
        (declare (ignore unused))
        (cond
         ((not ok) (wasm-invalid-state :branch-arguments machine))
         ((eq (wasm-label-kind label) :loop)
          (wasm-replace-frame
           (wasm-frame-with-control (wasm-label-body label) (revappend arguments nil)
                                    targets frame)
           machine))
         (t
          (wasm-replace-frame
           (wasm-frame-with-control
            (wasm-label-after label)
            (revappend arguments (wasm-label-outer-stack label)) (cdr targets) frame)
           machine)))))))

; The branch to a relative depth, with depth zero naming the current label.
(defun wasm-branch (depth frame machine)
  (wasm-branch-to (wasm-indexed-tail depth (wasm-frame-labels frame)) frame machine))

; The frame of a defined function, with initialized locals and its
; implicit function label. An invocation of a host function uses an
; external call at its first instruction position.
(defun wasm-activation (index function arguments)
  (let* ((signature (wasm-runtime-function-signature function))
         (results (cadr signature))
         (labels (list (wasm-make-label :function nil results nil nil nil))))
    (if (wasm-runtime-function-host-name function)
        (wasm-make-frame index nil (list (list :call index))
                         (revappend arguments nil) labels)
      (wasm-make-frame
       index (wasm-make-locals arguments (wasm-runtime-function-locals function))
       (wasm-runtime-function-body function) nil labels))))

; The bits of the typed WASI arguments in signature order.
(defun wasm-host-argument-bits (arguments reversed)
  (if (consp arguments)
      (wasm-host-argument-bits (cdr arguments)
                               (cons (wasm-value-bits (car arguments)) reversed))
    (revappend reversed nil)))

; The host result bits tagged with their declared ABI type.
(defun wasm-host-result-values (bits reversed)
  (if (consp bits)
      (wasm-host-result-values (cdr bits) (cons (cons :i32 (car bits)) reversed))
    (revappend reversed nil)))

; The result of calling a WASI import, using the module's exported
; memory for its pointers and retaining the host's state changes.
(defun wasm-execute-host-call (name arguments results frame machine)
  (let* ((env (wasm-state-env machine))
         (index (wasm-wasi-env-memory-index env))
         (memory (wasm-state-memory index machine)))
    (mv-let (stop bits new-memory new-env)
        (wasm-wasi-call name (wasm-host-argument-bits arguments nil)
                        memory (wasm-memory-byte-limit memory) env)
      (let ((machine (wasm-state-with-env
                      new-env
                      (if memory
                          (wasm-state-with-memory index new-memory machine)
                        machine))))
        (if stop
            (wasm-state-with-stop stop machine)
          (let ((values (wasm-host-result-values bits nil)))
            (if (wasm-values-have-types-p results values)
                (wasm-continue-with-stack
                 (revappend values (wasm-frame-stack frame)) frame machine)
              (wasm-invalid-state :host-results machine))))))))

; The call of a function at INDEX from the given caller frame. The
; argument values are consumed before the new frame begins.
(defun wasm-execute-call (index frame machine)
  (let* ((function (wasm-state-function index machine))
         (signature (wasm-runtime-function-signature function))
         (name (wasm-runtime-function-host-name function)))
    (if (not function)
        (wasm-invalid-state :function-index machine)
      (mv-let (ok arguments tail)
          (wasm-pop-values (car signature) (wasm-frame-stack frame))
        (if (not ok)
            (wasm-invalid-state :call-arguments machine)
          (let ((caller (wasm-frame-with-stack tail frame)))
            (cond
             (name (wasm-execute-host-call name arguments (cadr signature) caller machine))
             ((not (wasm-call-frame-available-p machine))
              (wasm-state-with-stop '(:exhaustion :call-stack) machine))
             (t
              (let ((callee (wasm-frame-with-depth
                             (1+ (wasm-state-call-depth machine))
                             (wasm-activation index function arguments))))
                (wasm-state-with-frames
                 (list* callee caller (cdr (wasm-state-frames machine)))
                 machine))))))))))

; An indirect call selects a nonnull table entry with the expected
; function type, as specified for call_indirect.
(defun wasm-execute-call-indirect (type-index table-index frame machine)
  (let* ((signature (wasm-state-type type-index machine))
         (table (wasm-state-table table-index machine))
         (stack (wasm-frame-stack frame))
         (operand (car stack))
         (slot (wasm-value-bits operand)))
    (cond
     ((not (and signature table (wasm-value-has-type-p :i32 operand)))
      (wasm-invalid-state :call-indirect machine))
     ((>= slot (wasm-table-size table)) (wasm-trap :table-out-of-bounds machine))
     (t
      (let* ((index (wasm-table-function slot table))
             (function (wasm-state-function index machine)))
        (cond ((not index) (wasm-trap :indirect-call-null machine))
              ((not function) (wasm-invalid-state :table-entry machine))
              ((not (equal (wasm-runtime-function-signature function) signature))
               (wasm-trap :indirect-call-type-mismatch machine))
              (t (wasm-execute-call index (wasm-frame-with-stack (cdr stack) frame)
                                    machine))))))))

; The one-instruction effect under "Control Instructions" in the
; WebAssembly Core Specification 2.0. FRAME holds the continuation
; after the current instruction.
(defun wasm-execute-control (instruction frame machine)
  (let* ((op (car instruction))
         (first (cadr instruction))
         (second (caddr instruction))
         (stack (wasm-frame-stack frame))
         (operand (car stack))
         (tail (cdr stack)))
    (case op
      (:unreachable (wasm-trap :unreachable machine))
      (:nop (wasm-replace-frame frame machine))
      ((:block :loop) (wasm-enter-label op first second frame machine))
      (:if
       (if (wasm-value-has-type-p :i32 operand)
           (wasm-enter-label :if first
                             (if (equal (wasm-value-bits operand) 0)
                                 (cadddr instruction)
                               second)
                             (wasm-frame-with-stack tail frame) machine)
         (wasm-invalid-state :if-condition machine)))
      (:br (wasm-branch first frame machine))
      (:br_if
       (if (wasm-value-has-type-p :i32 operand)
           (if (equal (wasm-value-bits operand) 0)
               (wasm-continue-with-stack tail frame machine)
             (wasm-branch first (wasm-frame-with-stack tail frame) machine))
         (wasm-invalid-state :br-if-condition machine)))
      (:br_table
       (if (wasm-value-has-type-p :i32 operand)
           (let ((entry (wasm-indexed-tail (wasm-value-bits operand) first)))
             (wasm-branch (if (consp entry) (car entry) second)
                          (wasm-frame-with-stack tail frame) machine))
         (wasm-invalid-state :br-table-index machine)))
      (:return (wasm-branch-to (wasm-function-label-suffix (wasm-frame-labels frame))
                              frame machine))
      (:call (wasm-execute-call first frame machine))
      (:call_indirect (wasm-execute-call-indirect first second frame machine))
      (otherwise (wasm-invalid-state :control-instruction machine)))))

; The parametric instructions discard a value or choose the earlier
; operand for a nonzero condition, as in "Parametric Instructions".
(defun wasm-execute-parametric (instruction frame machine)
  (let* ((op (car instruction))
         (stack (wasm-frame-stack frame))
         (top (car stack)))
    (if (eq op :drop)
        (if (consp stack)
            (wasm-continue-with-stack (cdr stack) frame machine)
          (wasm-invalid-state :drop-operand machine))
      (let* ((right (cadr stack))
             (left (caddr stack))
             (types (cadr instruction))
             (type (if (eq op :select_t) (car types) (wasm-value-type left))))
        (if (and (wasm-value-has-type-p :i32 top)
                 (wasm-value-has-type-p type left)
                 (wasm-value-has-type-p type right)
                 (or (eq op :select) (equal types (list type))))
            (wasm-continue-with-stack
             (cons (if (equal (wasm-value-bits top) 0) right left) (cdddr stack))
             frame machine)
          (wasm-invalid-state :select-operands machine))))))

; In "Variable Instructions", local.get copies a local to the stack.
; local.set consumes its operand and local.tee retains it after assignment.
(defun wasm-execute-local (op index frame machine)
  (let* ((locals (wasm-frame-locals frame))
         (old (wasm-local-read index locals))
         (stack (wasm-frame-stack frame))
         (value (car stack)))
    (cond ((not old) (wasm-invalid-state :local-index machine))
          ((eq op :local.get)
           (wasm-continue-with-stack (cons old stack) frame machine))
          ((wasm-value-has-type-p (wasm-value-type old) value)
           (let ((frame (wasm-frame-with-locals (wasm-local-write index value locals)
                                                 frame)))
             (wasm-continue-with-stack (if (eq op :local.tee) stack (cdr stack))
                                       frame machine)))
          (t (wasm-invalid-state :local-value machine)))))

; In "Variable Instructions", global.get copies a global and global.set
; updates a mutable global. The declaration determines the value type.
(defun wasm-execute-global (op index frame machine)
  (let* ((global (wasm-state-global index machine))
         (old (wasm-global-value global))
         (stack (wasm-frame-stack frame))
         (value (car stack)))
    (cond ((not global) (wasm-invalid-state :global-index machine))
          ((eq op :global.get)
           (wasm-continue-with-stack (cons old stack) frame machine))
          ((not (wasm-global-mutable-p global))
           (wasm-invalid-state :immutable-global machine))
          ((wasm-value-has-type-p (wasm-value-type old) value)
           (wasm-continue-with-stack
            (cdr stack) frame
            (wasm-state-with-global index (wasm-global-with-value value global) machine)))
          (t (wasm-invalid-state :global-value machine)))))

; Whether this integer load sign-extends its narrower byte range.
(defun wasm-signed-load-p (op)
  (member-eq op '(:i32.load8_s :i32.load16_s
                  :i64.load8_s :i64.load16_s :i64.load32_s)))

; An integer load or store, from "Memory Instructions" in the
; WebAssembly Core Specification 2.0. The immediate offset adds to
; the unsigned i32 address without wrapping, and unaligned access is
; allowed. The hint in the memarg imposes a validation constraint.
(defun wasm-execute-memory-access (instruction encoding frame machine)
  (let* ((op (car instruction))
         (offset (caddr instruction))
         (index (cadddr instruction))
         (type (caddr encoding))
         (size (ash 1 (cadddr encoding)))
         (storep (eq (nth 4 encoding) :store))
         (memory (wasm-state-memory index machine))
         (stack (wasm-frame-stack frame))
         (address (if storep (cadr stack) (car stack)))
         (value (car stack))
         (effective (+ offset (wasm-value-bits address))))
    (cond
     ((not (and memory (natp offset)
                (wasm-value-has-type-p :i32 address)
                (or (not storep) (wasm-value-has-type-p type value))))
      (wasm-invalid-state :memory-access-operands machine))
     ((not (wasm-memory-in-bounds-p effective size memory))
      (wasm-trap :memory-out-of-bounds machine))
     (storep
      (wasm-continue-with-stack
       (cddr stack) frame
       (wasm-state-with-memory
        index (wasm-memory-write effective size (wasm-value-bits value) memory) machine)))
     (t
      (let* ((bits (wasm-memory-read effective size memory))
             (bits (if (wasm-signed-load-p op) (bits-s (* 8 size) bits) bits)))
        (wasm-continue-with-stack (cons (wasm-make-value type bits) (cdr stack))
                                  frame machine))))))

; In "Memory Instructions", memory.size returns the current page count.
; memory.grow consumes a decision if growth fits the applicable limits.
(defun wasm-execute-memory-size (op index frame machine)
  (let* ((memory (wasm-state-memory index machine))
         (stack (wasm-frame-stack frame))
         (delta (car stack)))
    (cond
     ((not memory) (wasm-invalid-state :memory-index machine))
     ((eq op :memory.size)
      (wasm-continue-with-stack
       (cons (wasm-make-value :i32 (wasm-memory-pages memory)) stack) frame machine))
     ((not (wasm-value-has-type-p :i32 delta))
      (wasm-invalid-state :memory-grow-operand machine))
     (t
      (let* ((pages (wasm-value-bits delta))
             (growth (wasm-state-growth machine))
             (eligible (wasm-memory-may-grow-p pages memory))
             (decision (if (consp growth) (car growth) growth))
             (machine (if (and eligible (consp growth))
                          (wasm-state-with-growth (cdr growth) machine)
                        machine)))
        (mv-let (old new-memory) (wasm-memory-grow pages (eq decision t) memory)
          (wasm-continue-with-stack
           (cons (wasm-make-value :i32 old) (cdr stack)) frame
           (wasm-state-with-memory index new-memory machine))))))))

; TREE after the first COUNT bytes of BYTES are written from ADDRESS.
(defun wasm-initialize-tree (address count bytes tree)
  (declare (xargs :measure (nfix count)))
  (if (or (zp count) (endp bytes))
      tree
    (wasm-initialize-tree (1+ address) (1- count) (cdr bytes)
                          (wasm-memory-tree-put address (car bytes) tree))))

; An in-bounds memory.init copies the requested segment range.
(defun wasm-initialize-memory (destination source count bytes memory)
  (if (zp count)
      memory
    (wasm-memory-with-tree
     (wasm-initialize-tree destination count (wasm-indexed-tail source bytes)
                           (wasm-memory-tree memory))
     memory)))

; The destination memory or trap from a bulk memory instruction. Even
; a zero-length instruction checks each endpoint before any write.
(defun wasm-bulk-write (op first-index second-index destination source count
                         memory machine)
  (cond
   ((not (wasm-memory-in-bounds-p destination count memory))
    (mv '(:trap :memory-out-of-bounds) nil))
   ((eq op :memory.copy)
    (let ((source-memory (wasm-state-memory second-index machine)))
      (cond ((not source-memory) (mv '(:invalid-state :memory-index) nil))
            ((not (wasm-memory-in-bounds-p source count source-memory))
             (mv '(:trap :memory-out-of-bounds) nil))
            (t (mv nil (wasm-memory-copy destination source count memory
                                         source-memory))))))
   ((eq op :memory.init)
    (let ((bytes (wasm-state-data first-index machine)))
      (cond ((not (wasm-state-data-index-p first-index machine))
             (mv '(:invalid-state :data-index) nil))
            ((> (+ source count) (length bytes)) (mv '(:trap :data-out-of-bounds) nil))
            (t (mv nil (wasm-initialize-memory destination source count bytes memory))))))
   (t (mv nil (wasm-memory-fill destination count source memory)))))

; Bulk memory instructions take destination, source or fill byte, and
; count in that order. The Core Specification 2.0 sections for
; memory.init, memory.copy, and memory.fill require both checks before
; copying, and memory.copy permits overlapping ranges.
(defun wasm-execute-bulk-memory (instruction frame machine)
  (let* ((op (car instruction))
         (first (cadr instruction))
         (second (caddr instruction))
         (index (if (eq op :memory.init) second first))
         (memory (wasm-state-memory index machine)))
    (mv-let (ok operands tail)
        (wasm-pop-values '(:i32 :i32 :i32) (wasm-frame-stack frame))
      (if (not (and ok memory))
          (wasm-invalid-state :bulk-memory-operands machine)
        (mv-let (stop new-memory)
            (wasm-bulk-write op first second (wasm-value-bits (car operands))
                             (wasm-value-bits (cadr operands))
                             (wasm-value-bits (caddr operands)) memory machine)
          (if stop
              (wasm-state-with-stop stop machine)
            (wasm-continue-with-stack
             tail frame (wasm-state-with-memory index new-memory machine))))))))

; data.drop replaces a declared segment with the empty byte sequence.
(defun wasm-execute-data-drop (index frame machine)
  (if (wasm-state-data-index-p index machine)
      (wasm-replace-frame frame (wasm-state-drop-data index machine))
    (wasm-invalid-state :data-index machine)))

; An integer numeric operation and its operand stack effect.
(defun wasm-execute-integer (op signature frame machine)
  (let* ((parameters (car signature))
         (stack (wasm-frame-stack frame))
         (right (car stack))
         (left (cadr stack)))
    (if (consp (cdr parameters))
        (if (and (wasm-value-has-type-p (car parameters) left)
                 (wasm-value-has-type-p (cadr parameters) right))
            (mv-let (stop result) (wasm-integer-binary op left right)
              (if stop
                  (wasm-state-with-stop stop machine)
                (wasm-continue-with-stack (cons result (cddr stack)) frame machine)))
          (wasm-invalid-state :integer-operands machine))
      (if (wasm-value-has-type-p (car parameters) right)
          (let ((result (wasm-integer-unary op right)))
            (if result
                (wasm-continue-with-stack (cons result (cdr stack)) frame machine)
              (wasm-state-with-stop (list :unsupported op) machine)))
        (wasm-invalid-state :integer-operand machine)))))

; The execution of an integer opcode, with optional memory operands.
(defun wasm-execute-number-or-access (instruction frame machine)
  (let* ((op (car instruction))
         (signature (wasm-find-integer-signature op *wasm-integer-opcode-groups*)))
    (if signature
        (wasm-execute-integer op signature frame machine)
      (let ((encoding (wasm-find-memory-mnemonic op *wasm-memory-opcodes*)))
        (if encoding
            (wasm-execute-memory-access instruction encoding frame machine)
          (wasm-state-with-stop (list :unsupported op) machine))))))

; The effect of the next instruction. FRAME carries the continuation
; after that instruction, and MACHINE carries the state on entry.
(defun wasm-execute-instruction (instruction frame machine)
  (let ((op (car instruction))
        (immediate (cadr instruction)))
    (case op
      ((:unreachable :nop :block :loop :if :br :br_if :br_table :return
        :call :call_indirect)
       (wasm-execute-control instruction frame machine))
      ((:drop :select :select_t) (wasm-execute-parametric instruction frame machine))
      ((:local.get :local.set :local.tee) (wasm-execute-local op immediate frame machine))
      ((:global.get :global.set) (wasm-execute-global op immediate frame machine))
      ((:memory.size :memory.grow) (wasm-execute-memory-size op immediate frame machine))
      ((:memory.copy :memory.fill :memory.init)
       (wasm-execute-bulk-memory instruction frame machine))
      (:data.drop (wasm-execute-data-drop immediate frame machine))
      ((:i32.const :i64.const)
       (let* ((type (if (eq op :i32.const) :i32 :i64))
              (value (wasm-make-value type immediate)))
         (wasm-continue-with-stack (cons value (wasm-frame-stack frame)) frame machine)))
      (otherwise (wasm-execute-number-or-access instruction frame machine)))))

; Begin a function invocation in an idle or normally returned machine.
; Arguments are tagged values in the order of the parameters.
(defun wasm-start-invocation (index arguments machine)
  (let* ((stop (wasm-state-stop machine))
         (function (wasm-state-function index machine))
         (signature (wasm-runtime-function-signature function)))
    (cond
     ((and stop (not (equal stop '(:returned)))) machine)
     ((consp (wasm-state-frames machine)) (wasm-invalid-state :active-invocation machine))
     ((not function) (wasm-invalid-state :function-index machine))
     ((not (wasm-values-have-types-p (car signature) arguments))
      (wasm-invalid-state :invocation-arguments machine))
     ((not (wasm-call-frame-available-p machine))
      (wasm-state-with-stop '(:exhaustion :call-stack) machine))
     (t
      (wasm-ready
       (wasm-state-with-control (list (wasm-activation index function arguments))
                                nil nil machine))))))

; A single instruction, surrounded by cost-free label and frame closes.
; A stopped or idle machine remains as it is.
(defun wasm-step (machine)
  (let* ((machine (wasm-ready machine))
         (frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame)))
    (if (or (wasm-state-stop machine) (endp code))
        machine
      (let ((after (wasm-frame-with-control (cdr code) (wasm-frame-stack frame)
                                           (wasm-frame-labels frame) frame)))
        (wasm-ready (wasm-execute-instruction (car code) after machine))))))

; The stop, final machine and unused budget after at most STEPS
; instructions. A fuel stop leaves the machine ready to continue.
(defun wasm-run (steps machine)
  (declare (xargs :measure (nfix steps)))
  (let ((stop (wasm-state-stop machine)))
    (cond (stop (mv stop machine (nfix steps)))
          ((endp (wasm-state-frames machine)) (mv '(:idle) machine (nfix steps)))
          ((zp steps) (mv '(:fuel) machine 0))
          (t (wasm-run (1- steps) (wasm-step machine))))))

; Invoke function INDEX with ARGUMENTS and at most STEPS instructions.
(defun wasm-invoke (index arguments steps machine)
  (wasm-run steps (wasm-start-invocation index arguments machine)))

; A terminal stop fixes the result of every further step.
(defthm wasm-step-when-stopped
  (implies (wasm-state-stop machine)
           (equal (wasm-step machine) machine)))

; A terminal stop preserves the full unused budget and the machine.
(defthm wasm-run-when-stopped
  (implies (wasm-state-stop machine)
           (and (equal (mv-nth 0 (wasm-run steps machine)) (wasm-state-stop machine))
                (equal (mv-nth 1 (wasm-run steps machine)) machine)
                (equal (mv-nth 2 (wasm-run steps machine)) (nfix steps)))))

; The remaining budget of a run can be carried into its continuation.
(defthmd wasm-run-compose
  (implies (and (natp first-budget) (natp second-budget))
           (equal (wasm-run (+ first-budget second-budget) machine)
                  (let ((first (wasm-run first-budget machine)))
                    (wasm-run (+ (mv-nth 2 first) second-budget) (mv-nth 1 first)))))
  :hints (("Goal" :induct (wasm-run first-budget machine)
                  :in-theory (disable wasm-state-stop wasm-state-frames wasm-step))))

; A frame with a pending instruction is ready to execute it.
(defthm wasm-ready-when-code-present
  (implies (consp (wasm-frame-code (car (wasm-state-frames machine))))
           (equal (wasm-ready machine) machine)))

; A ready machine executes the instruction at the head of its active code.
(defthmd wasm-step-with-code
  (implies (and (not (wasm-state-stop machine))
                (consp (wasm-frame-code (car (wasm-state-frames machine)))))
           (equal (wasm-step machine)
                  (let* ((frame (car (wasm-state-frames machine)))
                         (code (wasm-frame-code frame)))
                    (wasm-ready
                     (wasm-execute-instruction
                      (car code)
                      (wasm-frame-with-control
                       (cdr code) (wasm-frame-stack frame) (wasm-frame-labels frame) frame)
                      machine)))))
  :hints (("Goal" :in-theory (disable wasm-execute-instruction wasm-ready))))

; A live unreachable instruction stops the step with its trap.
(defthm wasm-step-unreachable
  (implies (and (not (wasm-state-stop machine))
                (equal (caar (wasm-frame-code (car (wasm-state-frames machine))))
                       :unreachable))
           (equal (wasm-state-stop (wasm-step machine)) '(:trap :unreachable)))
  :hints (("Goal" :in-theory (disable wasm-close-frames))))

; A no-op consumes its opcode and advances to the same control continuation.
(defthm wasm-execute-nop-effect
  (equal (wasm-execute-instruction '(:nop) frame machine)
         (wasm-replace-frame frame machine)))

; A false conditional branch removes only its condition.
(defthm wasm-execute-br-if-false
  (implies (equal (car (wasm-frame-stack frame)) '(:i32 . 0))
           (equal (wasm-execute-instruction (list :br_if depth) frame machine)
                  (wasm-continue-with-stack (cdr (wasm-frame-stack frame)) frame machine)))
  :hints (("Goal" :in-theory (disable wasm-continue-with-stack wasm-branch))))

; The parametric drop instruction consumes the top value.
(defthm wasm-execute-drop-effect
  (implies (consp (wasm-frame-stack frame))
           (equal (wasm-execute-instruction '(:drop) frame machine)
                  (wasm-continue-with-stack (cdr (wasm-frame-stack frame)) frame machine)))
  :hints (("Goal" :in-theory (disable wasm-continue-with-stack))))

; An integer constant pushes its normalized bit pattern with its own type.
(defthm wasm-execute-integer-constant-effect
  (implies (or (equal op :i32.const) (equal op :i64.const))
           (equal (wasm-execute-instruction (list op bits) frame machine)
                  (wasm-continue-with-stack
                   (cons (wasm-make-value (if (eq op :i32.const) :i32 :i64) bits)
                         (wasm-frame-stack frame))
                   frame machine)))
  :hints (("Goal" :in-theory (disable wasm-continue-with-stack wasm-make-value))))

; A local read pushes the value of the addressed local.
(defthm wasm-execute-local-get-effect
  (implies (wasm-local-read index (wasm-frame-locals frame))
           (equal (wasm-execute-instruction (list :local.get index) frame machine)
                  (wasm-continue-with-stack
                   (cons (wasm-local-read index (wasm-frame-locals frame))
                         (wasm-frame-stack frame))
                   frame machine)))
  :hints (("Goal" :in-theory (disable wasm-local-read wasm-continue-with-stack))))

; A global read pushes the contents of the addressed global.
(defthm wasm-execute-global-get-effect
  (implies (wasm-state-global index machine)
           (equal (wasm-execute-instruction (list :global.get index) frame machine)
                  (wasm-continue-with-stack
                   (cons (wasm-global-value (wasm-state-global index machine))
                         (wasm-frame-stack frame)) frame machine)))
  :hints (("Goal" :in-theory (disable wasm-state-global wasm-continue-with-stack))))

; A block or loop begins with its own label and its declared inputs.
(defthmd wasm-execute-block-or-loop-effect
  (implies (or (eq kind :block) (eq kind :loop))
           (equal (wasm-execute-instruction (list kind type body) frame machine)
                  (wasm-enter-label kind type body frame machine)))
  :hints (("Goal" :in-theory (disable wasm-enter-label))))

; A taken branch to a loop restarts its body with the branch arguments.
(defthmd wasm-branch-to-loop-effect
  (let ((arguments (wasm-pop-values (wasm-label-branch-types label)
                                     (wasm-frame-stack frame))))
    (implies (and (eq (wasm-label-kind label) :loop) (mv-nth 0 arguments))
             (equal (wasm-branch-to (cons label labels) frame machine)
                    (wasm-replace-frame
                     (wasm-frame-with-control (wasm-label-body label)
                                              (revappend (mv-nth 1 arguments) nil)
                                              (cons label labels) frame)
                     machine))))
  :hints (("Goal" :in-theory (disable wasm-pop-values wasm-replace-frame
                                      wasm-frame-with-control))))

; A taken branch leaves a block or function with the target's result operands.
(defthmd wasm-branch-leaving-label-effect
  (let ((arguments (wasm-pop-values (wasm-label-branch-types label)
                                     (wasm-frame-stack frame))))
    (implies (and (not (eq (wasm-label-kind label) :loop)) (mv-nth 0 arguments))
             (equal (wasm-branch-to (cons label labels) frame machine)
                    (wasm-replace-frame
                     (wasm-frame-with-control
                      (wasm-label-after label)
                      (revappend (mv-nth 1 arguments) (wasm-label-outer-stack label))
                      labels frame)
                     machine))))
  :hints (("Goal" :in-theory (disable wasm-pop-values wasm-replace-frame
                                      wasm-frame-with-control))))

; A call to a defined function saves the caller below the activation.
(defthmd wasm-defined-call-frames
  (let* ((function (wasm-state-function index machine))
         (signature (wasm-runtime-function-signature function))
         (arguments (wasm-pop-values (car signature) (wasm-frame-stack frame))))
    (implies (and function (not (wasm-runtime-function-host-name function))
                  (wasm-call-frame-available-p machine)
                  (mv-nth 0 arguments))
             (equal (wasm-state-frames
                     (wasm-execute-instruction (list :call index) frame machine))
                    (list* (wasm-frame-with-depth
                            (1+ (wasm-state-call-depth machine))
                            (wasm-activation index function (mv-nth 1 arguments)))
                           (wasm-frame-with-stack (mv-nth 2 arguments) frame)
                           (cdr (wasm-state-frames machine))))))
  :hints (("Goal" :in-theory (disable wasm-state-function wasm-pop-values
                                      wasm-activation wasm-frame-with-stack wasm-frame-with-depth
                                      wasm-call-frame-available-p wasm-state-call-depth))))

; A well-typed select uses the earlier operand when the condition is nonzero.
(defthmd wasm-execute-select-effect
  (let* ((stack (wasm-frame-stack frame))
         (condition (car stack))
         (right (cadr stack))
         (left (caddr stack))
         (type (wasm-value-type left)))
    (implies (and (wasm-value-has-type-p :i32 condition)
                  (wasm-value-has-type-p type left) (wasm-value-has-type-p type right))
             (equal (wasm-execute-instruction '(:select) frame machine)
                    (wasm-continue-with-stack
                     (cons (if (equal (wasm-value-bits condition) 0) right left)
                           (cdddr stack))
                     frame machine))))
  :hints (("Goal" :in-theory (disable wasm-continue-with-stack wasm-value-has-type-p))))

; Local assignment removes its operand for set and retains it for tee.
(defthmd wasm-execute-local-assignment-effect
  (let* ((locals (wasm-frame-locals frame))
         (old (wasm-local-read index locals))
         (stack (wasm-frame-stack frame))
         (value (car stack)))
    (implies (and (or (eq op :local.set) (eq op :local.tee)) old
                  (wasm-value-has-type-p (wasm-value-type old) value))
             (equal (wasm-execute-instruction (list op index) frame machine)
                    (wasm-continue-with-stack
                     (if (eq op :local.tee) stack (cdr stack))
                     (wasm-frame-with-locals (wasm-local-write index value locals) frame)
                     machine))))
  :hints (("Goal" :in-theory (disable wasm-local-read wasm-local-write
                                      wasm-value-has-type-p wasm-continue-with-stack))))

; A typed assignment consumes its operand and changes the mutable global.
(defthmd wasm-execute-global-set-effect
  (let* ((global (wasm-state-global index machine))
         (type (wasm-value-type (wasm-global-value global)))
         (stack (wasm-frame-stack frame))
         (value (car stack)))
    (implies (and global (wasm-global-mutable-p global)
                  (wasm-value-has-type-p type value))
             (equal (wasm-execute-instruction (list :global.set index) frame machine)
                    (wasm-continue-with-stack
                     (cdr stack) frame
                     (wasm-state-with-global index (wasm-global-with-value value global)
                                             machine)))))
  :hints (("Goal" :in-theory (disable wasm-state-global wasm-value-has-type-p
                                      wasm-continue-with-stack wasm-state-with-global))))

; An eligible integer load replaces the address with its extended value.
(defthmd wasm-execute-integer-load-effect
  (let* ((memory (wasm-state-memory (cadddr instruction) machine))
         (offset (caddr instruction))
         (size (ash 1 (cadddr encoding)))
         (stack (wasm-frame-stack frame))
         (effective (+ offset (wasm-value-bits (car stack))))
         (bits (wasm-memory-read effective size memory)))
    (implies (and (eq (nth 4 encoding) :load) memory (natp offset)
                  (wasm-value-has-type-p :i32 (car stack))
                  (wasm-memory-in-bounds-p effective size memory))
             (equal (wasm-execute-memory-access instruction encoding frame machine)
                    (wasm-continue-with-stack
                     (cons (wasm-make-value
                            (caddr encoding)
                            (if (wasm-signed-load-p (car instruction))
                                (bits-s (* 8 size) bits)
                              bits))
                           (cdr stack))
                     frame machine))))
  :hints (("Goal" :in-theory (disable wasm-state-memory wasm-memory-in-bounds-p
                                      wasm-memory-read wasm-value-has-type-p
                                      wasm-continue-with-stack wasm-make-value ash))))

; An eligible integer store consumes its inputs and writes the selected memory.
(defthmd wasm-execute-integer-store-effect
  (let* ((index (cadddr instruction))
         (memory (wasm-state-memory index machine))
         (offset (caddr instruction))
         (size (ash 1 (cadddr encoding)))
         (stack (wasm-frame-stack frame))
         (effective (+ offset (wasm-value-bits (cadr stack)))))
    (implies (and (eq (nth 4 encoding) :store) memory (natp offset)
                  (wasm-value-has-type-p :i32 (cadr stack))
                  (wasm-value-has-type-p (caddr encoding) (car stack))
                  (wasm-memory-in-bounds-p effective size memory))
             (equal (wasm-execute-memory-access instruction encoding frame machine)
                    (wasm-continue-with-stack
                     (cddr stack) frame
                     (wasm-state-with-memory
                      index (wasm-memory-write effective size (wasm-value-bits (car stack))
                                                memory)
                      machine)))))
  :hints (("Goal" :in-theory (disable wasm-state-memory wasm-memory-in-bounds-p
                                      wasm-memory-write wasm-value-has-type-p
                                      wasm-continue-with-stack wasm-state-with-memory ash))))

; A load or store that exceeds its memory traps before writing anything.
(defthmd wasm-execute-memory-access-out-of-bounds
  (let* ((memory (wasm-state-memory (cadddr instruction) machine))
         (offset (caddr instruction))
         (size (ash 1 (cadddr encoding)))
         (stack (wasm-frame-stack frame))
         (storep (eq (nth 4 encoding) :store))
         (address (if storep (cadr stack) (car stack)))
         (effective (+ offset (wasm-value-bits address))))
    (implies (and memory (natp offset) (wasm-value-has-type-p :i32 address)
                  (or (not storep) (wasm-value-has-type-p (caddr encoding) (car stack)))
                  (not (wasm-memory-in-bounds-p effective size memory)))
             (equal (wasm-execute-memory-access instruction encoding frame machine)
                    (wasm-trap :memory-out-of-bounds machine))))
  :hints (("Goal" :in-theory (disable wasm-state-memory wasm-memory-in-bounds-p
                                      wasm-value-has-type-p wasm-trap ash))))

; memory.size pushes the current number of pages of its memory.
(defthmd wasm-execute-memory-size-effect
  (let ((memory (wasm-state-memory index machine)))
    (implies memory
             (equal (wasm-execute-instruction (list :memory.size index) frame machine)
                    (wasm-continue-with-stack
                     (cons (wasm-make-value :i32 (wasm-memory-pages memory))
                           (wasm-frame-stack frame))
                     frame machine))))
  :hints (("Goal" :in-theory (disable wasm-state-memory wasm-continue-with-stack))))

; A bulk memory operation traps on a destination range outside memory.
(defthm wasm-bulk-write-destination-trap
  (implies (not (wasm-memory-in-bounds-p destination count memory))
           (equal (wasm-bulk-write op first second destination source count memory machine)
                  (list '(:trap :memory-out-of-bounds) nil)))
  :hints (("Goal" :in-theory (disable wasm-memory-in-bounds-p))))

; A unary integer instruction replaces its operand with the computed value.
(defthmd wasm-execute-unary-integer-effect
  (let* ((stack (wasm-frame-stack frame))
         (operand (car stack))
         (result (wasm-integer-unary op operand)))
    (implies (and (not (consp (cdar signature)))
                  (wasm-value-has-type-p (caar signature) operand) result)
             (equal (wasm-execute-integer op signature frame machine)
                    (wasm-continue-with-stack (cons result (cdr stack)) frame machine))))
  :hints (("Goal" :in-theory (disable wasm-integer-unary wasm-value-has-type-p
                                      wasm-continue-with-stack))))

; A binary integer instruction either pushes its result or reports its trap.
(defthmd wasm-execute-binary-integer-effect
  (let* ((stack (wasm-frame-stack frame))
         (left (cadr stack))
         (right (car stack))
         (values (wasm-integer-binary op left right)))
    (implies (and (consp (cdar signature))
                  (wasm-value-has-type-p (caar signature) left)
                  (wasm-value-has-type-p (cadar signature) right))
             (equal (wasm-execute-integer op signature frame machine)
                    (if (mv-nth 0 values)
                        (wasm-state-with-stop (mv-nth 0 values) machine)
                      (wasm-continue-with-stack
                       (cons (mv-nth 1 values) (cddr stack)) frame machine)))))
  :hints (("Goal" :in-theory (disable wasm-integer-binary wasm-value-has-type-p
                                      wasm-state-with-stop wasm-continue-with-stack))))

; The ordinary continuation installs the supplied stack with the frame's
; locals, code, and labels and preserves the machine's store and stop.
(defthm wasm-continue-with-stack-projections
  (let* ((after (wasm-continue-with-stack stack frame machine))
         (running (car (wasm-state-frames after))))
    (and (equal (wasm-frame-stack running) stack)
         (equal (wasm-frame-locals running) (wasm-frame-locals frame))
         (equal (wasm-frame-code running) (wasm-frame-code frame))
         (equal (wasm-frame-labels running) (wasm-frame-labels frame))
         (equal (cdr (wasm-state-frames after)) (cdr (wasm-state-frames machine)))
         (equal (wasm-state-store after) (wasm-state-store machine))
         (equal (wasm-state-stop after) (wasm-state-stop machine))
         (equal (wasm-state-env after) (wasm-state-env machine)))))

; A registered integer opcode dispatches using its validation signature.
(defthmd wasm-execute-integer-from-registry
  (let* ((op (car instruction))
         (signature (wasm-find-integer-signature op *wasm-integer-opcode-groups*)))
    (implies signature
             (equal (wasm-execute-instruction instruction frame machine)
                    (wasm-execute-integer op signature frame machine))))
  :hints (("Goal" :in-theory (disable wasm-execute-integer wasm-execute-control
                                      wasm-execute-parametric wasm-execute-local
                                      wasm-execute-global wasm-execute-memory-size
                                      wasm-execute-bulk-memory wasm-execute-data-drop
                                      wasm-continue-with-stack wasm-make-value))))

; A memory opcode row identifies a scalar integer type and access direction.
(defthmd wasm-memory-opcode-row-shape
  (let ((row (wasm-find-memory-mnemonic op *wasm-memory-opcodes*)))
    (implies row
             (and (wasm-value-width (caddr row))
                  (natp (cadddr row)) (<= (cadddr row) 3)
                  (or (eq (nth 4 row) :load) (eq (nth 4 row) :store))))))

; A registered memory opcode uses the access row checked during validation.
(defthmd wasm-execute-memory-access-from-registry
  (let* ((op (car instruction))
         (row (wasm-find-memory-mnemonic op *wasm-memory-opcodes*)))
    (implies row
             (equal (wasm-execute-instruction instruction frame machine)
                    (wasm-execute-memory-access instruction row frame machine))))
  :hints (("Goal" :in-theory (disable wasm-execute-integer wasm-execute-memory-access
                                      wasm-execute-control wasm-execute-parametric
                                      wasm-execute-local wasm-execute-global
                                      wasm-execute-memory-size wasm-execute-bulk-memory
                                      wasm-execute-data-drop wasm-continue-with-stack
                                      wasm-make-value))))

; With the declared destination and any required source, a bulk write
; returns a memory or traps on a range check.
(defthmd wasm-bulk-write-valid-indices-stop
  (let ((effect (wasm-bulk-write op first second destination source count memory machine)))
    (implies (and (or (not (eq op :memory.copy)) (wasm-state-memory second machine))
                  (or (not (eq op :memory.init)) (wasm-state-data-index-p first machine)))
             (if (mv-nth 0 effect)
                 (eq (car (mv-nth 0 effect)) :trap)
               (consp (mv-nth 1 effect))))))

; A successful pop reconstructs the input stack from its values and suffix.
(local
 (defthm wasm-pop-values-loop-reconstructs
   (let ((popped (wasm-pop-values-loop types stack collected)))
     (implies (mv-nth 0 popped)
              (equal (revappend (mv-nth 1 popped) (mv-nth 2 popped))
                     (revappend collected stack))))
   :hints (("Goal" :induct (wasm-pop-values-loop types stack collected)
                   :in-theory (disable wasm-value-has-type-p acl2::revappend-removal)))))

; The processed prefix and retained suffix constitute the original stack.
(defthmd wasm-pop-values-reconstructs
  (let ((popped (wasm-pop-values parameters stack)))
    (implies (mv-nth 0 popped)
             (equal (revappend (mv-nth 1 popped) (mv-nth 2 popped)) stack)))
  :hints (("Goal" :in-theory (disable wasm-pop-values-loop acl2::revappend-removal))))

; A stack whose full type list is consumed leaves an empty suffix.
(local
 (defthm wasm-pop-values-loop-on-exact-stack
   (implies (wasm-values-have-types-p types stack)
            (equal (wasm-pop-values-loop types stack collected)
                   (list t (revappend stack collected) nil)))
   :hints (("Goal" :induct (wasm-pop-values-loop types stack collected)
                   :in-theory (disable wasm-value-has-type-p acl2::revappend-removal)))))

; The whole result stack of a label becomes its signature-order values.
(defthmd wasm-pop-values-on-exact-stack
  (implies (wasm-values-have-types-p (revappend types nil) stack)
           (equal (wasm-pop-values types stack) (list t (revappend stack nil) nil)))
  :hints (("Goal" :in-theory (disable wasm-pop-values-loop
                                      wasm-values-have-types-p))))

; Administrative completion preserves the store and the frame-limit policy.
(defthm wasm-ready-preserves-store-and-frame-limit
  (let ((ready (wasm-ready machine)))
    (and (equal (wasm-state-store ready) (wasm-state-store machine))
         (equal (wasm-state-frame-limit ready) (wasm-state-frame-limit machine)))))

; An exhausted instruction sequence with well-typed results closes its label.
(defthmd wasm-close-label-on-typed-results
  (let ((label (car labels)))
    (implies (and (endp code) (consp labels)
                  (wasm-values-have-types-p
                   (revappend (wasm-label-result-types label) nil) stack))
             (equal (wasm-close-labels code stack labels)
                    (wasm-close-labels (wasm-label-after label)
                                       (revappend (revappend stack nil)
                                                  (wasm-label-outer-stack label))
                                       (cdr labels)))))
  :hints (("Goal" :expand ((wasm-close-labels code stack labels))
                  :in-theory (e/d (wasm-pop-values-on-exact-stack)
                                  (wasm-pop-values wasm-close-labels
                                   wasm-values-have-types-p)))))

; Entering a structured instruction with its inputs allocates a label
; with the declared branch types and saved continuation.
(defthmd wasm-enter-label-with-inputs
  (let* ((signature (wasm-runtime-block-signature block-type machine))
         (parameters (car signature))
         (results (cadr signature))
         (popped (wasm-pop-values parameters (wasm-frame-stack frame))))
    (implies (and signature (mv-nth 0 popped))
             (equal (wasm-enter-label kind block-type body frame machine)
                    (wasm-replace-frame
                     (wasm-frame-with-control
                      body (revappend (mv-nth 1 popped) nil)
                      (cons (wasm-make-label kind parameters results body
                                              (wasm-frame-code frame) (mv-nth 2 popped))
                            (wasm-frame-labels frame))
                      frame)
                     machine))))
  :hints (("Goal" :in-theory (disable wasm-runtime-block-signature wasm-pop-values
                                      wasm-replace-frame wasm-frame-with-control))))

; The head of the indexed suffix selects the same slot as a static lookup.
(defthmd wasm-indexed-tail-head
  (implies (natp index)
           (equal (car (wasm-indexed-tail index items)) (nth index items)))
  :hints (("Goal" :induct (wasm-indexed-tail index items))))

; A relative depth names a label precisely when it lies in the label list.
(defthmd wasm-indexed-tail-exists
  (implies (natp index)
           (iff (consp (wasm-indexed-tail index items)) (< index (len items))))
  :hints (("Goal" :induct (wasm-indexed-tail index items)
                  :expand ((len items))
                  :do-not '(generalize)
                  :do-not-induct t)))

; A table branch uses its default exactly when the selector is past its table.
(defthmd wasm-execute-br-table-selector
  (let* ((stack (wasm-frame-stack frame))
         (selector (car stack))
         (slot (wasm-value-bits selector)))
    (implies (wasm-value-has-type-p :i32 selector)
             (equal (wasm-execute-instruction (list :br_table depths default) frame machine)
                    (wasm-branch (if (< slot (len depths)) (nth slot depths) default)
                                 (wasm-frame-with-stack (cdr stack) frame) machine))))
  :hints (("Goal" :in-theory (e/d (wasm-indexed-tail-exists wasm-indexed-tail-head)
                                  (wasm-indexed-tail wasm-branch wasm-frame-with-stack)))))

; An activation of a defined function starts at its body with typed
; locals and an empty operand stack under the function label.
(defthmd wasm-defined-activation-fields
  (let ((new (wasm-activation index function arguments)))
    (implies (not (wasm-runtime-function-host-name function))
             (and (equal (wasm-frame-code new) (wasm-runtime-function-body function))
                  (equal (wasm-frame-locals new)
                         (wasm-make-locals arguments (wasm-runtime-function-locals function)))
                  (equal (wasm-frame-stack new) nil)
                  (equal (wasm-frame-labels new)
                         (list (wasm-make-label :function nil
                                                (cadr (wasm-runtime-function-signature function))
                                                nil nil nil)))
                  (equal (wasm-frame-depth new) 1))))
  :hints (("Goal" :in-theory (disable wasm-make-locals))))

; A checked defined call at the embedding's bound stops before allocation.
(defthmd wasm-execute-defined-call-at-frame-limit
  (let* ((function (wasm-state-function index machine))
         (signature (wasm-runtime-function-signature function))
         (arguments (wasm-pop-values (car signature) (wasm-frame-stack frame))))
    (implies (and function (not (wasm-runtime-function-host-name function))
                  (mv-nth 0 arguments) (not (wasm-call-frame-available-p machine)))
             (equal (wasm-execute-instruction (list :call index) frame machine)
                    (wasm-state-with-stop '(:exhaustion :call-stack) machine))))
  :hints (("Goal" :in-theory (disable wasm-state-function wasm-pop-values
                                      wasm-call-frame-available-p wasm-state-with-stop))))

; Administrative return leaves a pending instruction whenever it leaves
; live frames and no stop.
(defthmd wasm-close-frames-live-code
  (let ((closed (wasm-close-frames frames)))
    (implies (and (not (mv-nth 0 closed)) (consp (mv-nth 2 closed)))
             (consp (wasm-frame-code (car (mv-nth 2 closed))))))
  :hints (("Goal" :induct (wasm-close-frames frames)
                  :in-theory (disable wasm-close-labels wasm-frame-with-stack))))

; Popping returned frames keeps depth records consistent in the remaining stack.
(defthmd wasm-close-frames-preserves-depth-records
  (implies (wasm-frame-depths-match-p frames)
           (wasm-frame-depths-match-p (mv-nth 2 (wasm-close-frames frames))))
  :hints (("Goal" :induct (wasm-close-frames frames)
                  :in-theory (disable wasm-close-labels wasm-frame-depth
                                      wasm-frame-with-control wasm-frame-with-stack))))

; A ready machine with live frames can fetch an instruction.
(defthmd wasm-ready-live-code
  (let ((ready (wasm-ready machine)))
    (implies (and (not (wasm-state-stop ready)) (consp (wasm-state-frames ready)))
             (consp (wasm-frame-code (car (wasm-state-frames ready))))))
  :hints (("Goal" :use ((:instance wasm-close-frames-live-code
                                  (frames (wasm-state-frames machine))))
                  :in-theory (disable wasm-close-frames wasm-frame-code))))

; Completing the administrative actions twice gives the same configuration.
(defthmd wasm-ready-idempotent
  (equal (wasm-ready (wasm-ready machine)) (wasm-ready machine))
  :hints (("Goal" :use wasm-ready-live-code
                  :expand ((wasm-ready (wasm-ready machine)))
                  :in-theory (disable wasm-ready wasm-frame-code wasm-close-frames))))

; A successful indirect lookup invokes the selected function, with the
; table selector removed before collecting the function arguments.
(defthmd wasm-indirect-call-with-matching-entry
  (let* ((signature (wasm-state-type type-index machine))
         (table (wasm-state-table table-index machine))
         (stack (wasm-frame-stack frame))
         (selector (car stack))
         (slot (wasm-value-bits selector))
         (index (wasm-table-function slot table))
         (function (wasm-state-function index machine)))
    (implies (and signature table (wasm-value-has-type-p :i32 selector)
                  (< slot (wasm-table-size table)) index function
                  (equal (wasm-runtime-function-signature function) signature))
             (equal (wasm-execute-call-indirect type-index table-index frame machine)
                    (wasm-execute-call index (wasm-frame-with-stack (cdr stack) frame)
                                       machine))))
  :hints (("Goal" :in-theory (disable wasm-state-type wasm-state-table wasm-state-function
                                      wasm-table-function wasm-execute-call
                                      wasm-value-has-type-p wasm-frame-with-stack))))
