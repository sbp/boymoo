(in-package "BOYMOO-ISA")

(include-book "module-decode")

; WebAssembly Core Specification 2.0, Validation, gives instruction typing
; and module validity. A validation stack contains its top value first and
; ends in nil or :polymorphic. The latter represents the base of an
; unreachable control frame. The type :unknown represents a value obtained
; from that base. The atom :invalid represents a failed stack operation.

; This pops an operand of the expected type, or :unknown for any type.
(defun wasm-validation-pop (expected stack)
  (cond
   ((consp stack)
    (if (or (eq expected :unknown)
            (eq (car stack) :unknown)
            (eq expected (car stack)))
        (cdr stack)
      :invalid))
   ((eq stack :polymorphic) :polymorphic)
   (t :invalid)))

; This pops operands given in order from the top of the stack.
(defun wasm-validation-pop-types (types stack)
  (if (endp types)
      stack
    (let ((rest (wasm-validation-pop (car types) stack)))
      (if (eq rest :invalid)
          :invalid
        (wasm-validation-pop-types (cdr types) rest)))))

; This applies a stack effect with operands and results in signature order.
(defun wasm-validation-effect (operands results stack)
  (let ((rest (wasm-validation-pop-types (revappend operands nil) stack)))
    (if (eq rest :invalid)
        :invalid
      (revappend results rest))))

; This checks the result types and absence of surplus values at a frame end.
(defun wasm-validation-results-p (results stack)
  (let ((rest (wasm-validation-pop-types (revappend results nil) stack)))
    (or (null rest) (eq rest :polymorphic))))

; This looks up a local declaration in run-length form.
(defun wasm-validation-group-type (index groups)
  (declare (xargs :measure (acl2-count groups)))
  (if (endp groups)
      nil
    (let ((count (caar groups)))
      (if (< index count)
          (cadar groups)
        (wasm-validation-group-type (- index count) (cdr groups))))))

; This looks up a parameter or local by index. The local context consists of
; the parameter types, the parameter count and the local declaration groups.
(defun wasm-validation-local-type (index locals)
  (let ((parameter-count (cadr locals)))
    (if (< index parameter-count)
        (nth index (car locals))
      (wasm-validation-group-type (- index parameter-count) (caddr locals)))))

; This checks an index against the size of its index space.
(defun wasm-index-in-range-p (index count)
  (and (natp index) (natp count) (< index count)))

; This gives the type of the top stack value, with :unknown at the
; polymorphic base. Operand presence is checked by wasm-validation-pop.
(defun wasm-validation-top (stack)
  (if (consp stack) (car stack) :unknown))

; This checks untyped select as in Validation, Instructions, Parametric
; Instructions. The two candidates must have the same concrete type when
; both are known.
(defun wasm-validation-select (stack)
  (let* ((after-condition (wasm-validation-pop :i32 stack))
         (right-type (wasm-validation-top after-condition))
         (after-right (wasm-validation-pop right-type after-condition))
         (left-type (wasm-validation-top after-right))
         (rest (wasm-validation-pop right-type after-right)))
    (if (eq rest :invalid)
        :invalid
      (cons (if (eq right-type :unknown) left-type right-type) rest))))

; This checks typed select, whose type vector must have exactly one entry.
(defun wasm-validation-typed-select (types stack)
  (if (and (consp types) (null (cdr types))
           (wasm-integer-valtype-p (car types)))
      (let ((type (car types)))
        (wasm-validation-effect (list type type :i32) (list type) stack))
    :invalid))

; This checks that the indexed labels of a branch table agree with its
; default label. Each label is a list containing its operand type list.
(defun wasm-branch-label-types-agree-p (depths default labels)
  (if (endp depths)
      t
    (and (equal default (nth (car depths) labels))
         (wasm-branch-label-types-agree-p (cdr depths) default labels))))

; This checks a branch and replaces its current stack by the polymorphic
; base if control cannot fall through. See Validation, Instructions,
; Control Instructions.
(defun wasm-validation-branch (label conditionalp stack)
  (if (endp label)
      :invalid
    (let* ((types (car label))
           (operands (if conditionalp
                         (cons :i32 (revappend types nil))
                       (revappend types nil)))
           (rest (wasm-validation-pop-types operands stack)))
      (cond
       ((eq rest :invalid) :invalid)
       (conditionalp (revappend types rest))
       (t :polymorphic)))))

; This checks an indexed branch table's selector and all its target labels.
(defun wasm-validation-branch-table (depths default-depth labels stack)
  (let ((default (nth default-depth labels))
        (after-selector (wasm-validation-pop :i32 stack)))
    (if (and (consp default)
             (wasm-branch-label-types-agree-p depths default labels))
        (wasm-validation-branch default nil after-selector)
      :invalid)))

; This checks a call, whose indirect form has a table selector above the
; arguments. The caller supplies a function type resolved from its index.
(defun wasm-validation-call (signature indirectp stack)
  (if (endp signature)
      :invalid
    (let ((args (if indirectp (wasm-validation-pop :i32 stack) stack)))
      (wasm-validation-effect (car signature) (cadr signature) args))))

; This checks an integer load or store using its decoded memory index and
; the alignment bound of its opcode.
(defun wasm-validation-access (instruction row memory-count stack)
  (if (and (<= (cadr instruction) (cadddr row))
           (wasm-index-in-range-p (cadddr instruction) memory-count))
      (let ((type (caddr row)))
        (if (eq (nth 4 row) :load)
            (wasm-validation-effect '(:i32) (list type) stack)
          (wasm-validation-effect (list :i32 type) nil stack)))
    :invalid))

; This checks bulk memory instructions against their memory and data index
; spaces. A data index is available in code only with a data count section.
(defun wasm-validation-bulk-memory (instruction memory-count data-count stack)
  (let ((first-index (cadr instruction))
        (second-index (caddr instruction)))
    (case (car instruction)
      (:data.drop
       (if (wasm-index-in-range-p first-index data-count)
           stack
         :invalid))
      (otherwise
       (if (case (car instruction)
             (:memory.init
              (and (wasm-index-in-range-p first-index data-count)
                   (wasm-index-in-range-p second-index memory-count)))
             (:memory.copy
              (and (wasm-index-in-range-p first-index memory-count)
                   (wasm-index-in-range-p second-index memory-count)))
             (otherwise (wasm-index-in-range-p first-index memory-count)))
           (wasm-validation-effect '(:i32 :i32 :i32) nil stack)
         :invalid)))))

; The module context holds function types, resolved function signatures,
; the table and memory counts, global types, and the optional data count.
; This checks a non-structured instruction and computes the next stack.
(defun wasm-validation-instruction (instruction stack labels context locals results)
  (let ((mnemonic (car instruction))
        (index (cadr instruction)))
    (case mnemonic
      (:unreachable :polymorphic)
      (:nop stack)
      (:br (wasm-validation-branch (nth index labels) nil stack))
      (:br_if (wasm-validation-branch (nth index labels) t stack))
      (:br_table
       (wasm-validation-branch-table index (caddr instruction) labels stack))
      (:return (wasm-validation-branch (list results) nil stack))
      (:call (wasm-validation-call (nth index (cadr context)) nil stack))
      (:call_indirect
       (if (wasm-index-in-range-p (caddr instruction) (caddr context))
           (wasm-validation-call (nth index (car context)) t stack)
         :invalid))
      (:drop (wasm-validation-pop :unknown stack))
      (:select (wasm-validation-select stack))
      (:select_t (wasm-validation-typed-select index stack))
      ((:local.get :local.set :local.tee)
       (let ((type (wasm-validation-local-type index locals)))
         (cond
          ((null type) :invalid)
          ((eq mnemonic :local.get) (cons type stack))
          ((eq mnemonic :local.set) (wasm-validation-pop type stack))
          (t (wasm-validation-effect (list type) (list type) stack)))))
      ((:global.get :global.set)
       (let ((global (nth index (nth 4 context))))
         (cond
          ((null global) :invalid)
          ((eq mnemonic :global.get) (cons (car global) stack))
          ((cadr global) (wasm-validation-pop (car global) stack))
          (t :invalid))))
      ((:memory.size :memory.grow)
       (if (wasm-index-in-range-p index (cadddr context))
           (if (eq mnemonic :memory.size)
               (cons :i32 stack)
             (wasm-validation-effect '(:i32) '(:i32) stack))
         :invalid))
      ((:memory.init :data.drop :memory.copy :memory.fill)
       (wasm-validation-bulk-memory instruction (cadddr context)
                                    (nth 5 context) stack))
      (:i32.const (cons :i32 stack))
      (:i64.const (cons :i64 stack))
      (otherwise
       (let ((signature
              (wasm-find-integer-signature mnemonic *wasm-integer-opcode-groups*))
             (memory-op
              (wasm-find-memory-mnemonic mnemonic *wasm-memory-opcodes*)))
         (cond
          (signature (wasm-validation-effect (car signature) (cadr signature) stack))
          (memory-op (wasm-validation-access instruction memory-op (cadddr context)
                                             stack))
          (t :invalid)))))))

; This counts the instruction subtrees and boundaries in suspended frames.
; Each frame holds the continuation, the outer stack, the result types and
; a pending else pair of instructions and their initial stack, or nil.
(defun wasm-validation-frame-work (frames)
  (if (endp frames)
      0
    (let* ((frame (car frames))
           (pending-else (cadddr frame)))
      (+ 1
         (acl2-count (car frame))
         (if pending-else (1+ (acl2-count (car pending-else))) 0)
         (wasm-validation-frame-work (cdr frames))))))

; This checks an instruction body using an explicit stack of control frames.
; A block starts with its parameter values and its own reachable stack base.
(defun wasm-validation-body-p (instructions stack labels frames context locals results)
  (declare (xargs :measure (+ (acl2-count instructions)
                              (wasm-validation-frame-work frames))
                  :hints (("Goal"
                           :in-theory (disable wasm-validation-instruction
                                               wasm-validation-effect
                                               wasm-validation-results-p
                                               wasm-block-signature
                                               wasm-validation-pop)))))
  (if (endp instructions)
      (if (endp frames)
          (wasm-validation-results-p results stack)
        (let* ((frame (car frames))
               (outer-results (caddr frame))
               (pending-else (cadddr frame)))
          (and (wasm-validation-results-p outer-results stack)
               (if pending-else
                   (wasm-validation-body-p
                    (car pending-else) (cdr pending-else) labels
                    (cons (list (car frame) (cadr frame) outer-results nil)
                          (cdr frames))
                    context locals results)
                 (wasm-validation-body-p
                  (car frame) (revappend outer-results (cadr frame))
                  (cdr labels) (cdr frames) context locals results)))))
    (let* ((instruction (car instructions))
           (mnemonic (car instruction))
           (rest (cdr instructions)))
      (if (member-eq mnemonic '(:block :loop :if))
          (let* ((ifp (eq mnemonic :if))
                 (signature (wasm-block-signature (cadr instruction) (car context)))
                 (parameters (car signature))
                 (block-results (cadr signature))
                 (after-condition (if ifp (wasm-validation-pop :i32 stack) stack))
                 (outer-stack (wasm-validation-effect parameters nil after-condition))
                 (inner-stack (revappend parameters nil))
                 (branch-types (if (eq mnemonic :loop) parameters block-results)))
            (and signature
                 (consp (cddr instruction))
                 (or (not ifp) (consp (cdddr instruction)))
                 (not (eq outer-stack :invalid))
                 (wasm-validation-body-p
                  (caddr instruction) inner-stack (cons (list branch-types) labels)
                  (cons (list rest outer-stack block-results
                              (if ifp (cons (cadddr instruction) inner-stack) nil))
                        frames)
                  context locals results)))
        (let ((next-stack
               (wasm-validation-instruction instruction stack labels context locals results)))
          (and (not (eq next-stack :invalid))
               (wasm-validation-body-p rest next-stack labels frames context
                                       locals results)))))))

; This collects import descriptors of one kind in reverse index order.
(defun wasm-import-descriptors-reversed (kind imports reversed)
  (if (endp imports)
      reversed
    (let ((import (car imports)))
      (wasm-import-descriptors-reversed
       kind (cdr imports)
       (if (eq kind (caddr import))
           (cons (cadddr import) reversed)
         reversed)))))

; This collects the type indices of defined functions in reverse order,
; preceded in the index space by the imported functions.
(defun wasm-function-type-indices-reversed (functions reversed)
  (if (endp functions)
      reversed
    (wasm-function-type-indices-reversed
     (cdr functions) (cons (wasm-function-type-index (car functions)) reversed))))

; This resolves function type indices, building the ordered index space
; from its indices in reverse order. A missing type yields :invalid.
(defun wasm-resolve-function-indices (indices types signatures)
  (if (endp indices)
      signatures
    (let ((type (nth (car indices) types)))
      (if type
          (wasm-resolve-function-indices (cdr indices) types (cons type signatures))
        :invalid))))

; This gives the global type index space with imports before definitions.
(defun wasm-add-global-types (globals reversed)
  (if (endp globals)
      (revappend reversed nil)
    (let ((global (car globals)))
      (wasm-add-global-types (cdr globals)
                             (cons (list (car global) (cadr global)) reversed)))))

; This checks lower and upper size bounds as in Validation, Types, Limits.
(defun wasm-limits-valid-p (limits bound)
  (let ((minimum (car limits))
        (maximum (cadr limits)))
    (and (natp minimum)
         (<= minimum bound)
         (or (null maximum)
             (and (natp maximum) (<= minimum maximum) (<= maximum bound))))))

; This checks table limits and the modeled table element type.
(defun wasm-validate-table-types-p (tables)
  (if (endp tables)
      t
    (and (eq (caar tables) :funcref)
         (wasm-limits-valid-p (cdar tables) #xffffffff)
         (wasm-validate-table-types-p (cdr tables)))))

; This checks memory32 sizes, whose limits are measured in 64 KiB pages.
(defun wasm-validate-memory-types-p (memories)
  (if (endp memories)
      t
    (and (wasm-limits-valid-p (car memories) #x10000)
         (wasm-validate-memory-types-p (cdr memories)))))

; This checks a constant expression yielding one integer value. Only
; imported immutable globals are available in this Core 2.0 context.
; See Validation, Instructions, Constant Expressions, and Validation, Modules.
(defun wasm-integer-constant-expression-p (expression expected imported-globals)
  (and (consp expression)
       (null (cdr expression))
       (case (caar expression)
         (:i32.const (eq expected :i32))
         (:i64.const (eq expected :i64))
         (:global.get
          (let ((global (nth (cadar expression) imported-globals)))
            (and (consp global)
                 (not (cadr global))
                 (eq expected (car global)))))
         (otherwise nil))))

; This checks that each global has a constant initializer of its own type.
(defun wasm-validate-global-definitions-p (globals imported-globals)
  (if (endp globals)
      t
    (let ((global (car globals)))
      (and (wasm-integer-constant-expression-p
            (caddr global) (car global) imported-globals)
           (wasm-validate-global-definitions-p (cdr globals) imported-globals)))))

; This checks that the named start function has no parameters or results.
(defun wasm-validate-start-p (start functions)
  (or (null start)
      (equal (nth start functions) '(nil nil))))

; This checks an export's index in the index space selected by its kind.
(defun wasm-validate-export-index-p (kind index context)
  (case kind
    (:func (consp (nth index (cadr context))))
    (:table (wasm-index-in-range-p index (caddr context)))
    (:memory (wasm-index-in-range-p index (cadddr context)))
    (:global (consp (nth index (nth 4 context))))
    (otherwise nil)))

; This checks distinct export names and valid indices for every export.
(defun wasm-validate-exports-p (exports seen context)
  (if (endp exports)
      t
    (let* ((export (car exports))
           (name (car export)))
      (and (not (member-equal name seen))
           (wasm-validate-export-index-p (cadr export) (caddr export) context)
           (wasm-validate-exports-p (cdr exports) (cons name seen) context)))))

; This checks that each non-null element initializer names a function.
(defun wasm-validate-element-initializers-p (initializers function-count)
  (if (endp initializers)
      t
    (and (or (null (car initializers))
             (wasm-index-in-range-p (car initializers) function-count))
         (wasm-validate-element-initializers-p (cdr initializers) function-count))))

; This checks element segment modes, offsets, and function references.
(defun wasm-validate-elements-p (elements tables functions imported-globals)
  (if (endp elements)
      t
    (let ((element (car elements)))
      (and
       (case (car element)
         (:active
          (and (wasm-index-in-range-p (cadr element) tables)
               (wasm-integer-constant-expression-p
                (caddr element) :i32 imported-globals)
               (wasm-validate-element-initializers-p (cadddr element) functions)))
         ((:passive :declarative)
          (wasm-validate-element-initializers-p (cadr element) functions))
         (otherwise nil))
       (wasm-validate-elements-p (cdr elements) tables functions imported-globals)))))

; This checks that each active data segment has a memory and an i32 offset.
(defun wasm-validate-data-p (segments memory-count imported-globals)
  (if (endp segments)
      t
    (let ((segment (car segments)))
      (and
       (case (car segment)
         (:active
          (and (wasm-index-in-range-p (cadr segment) memory-count)
               (wasm-integer-constant-expression-p
                (caddr segment) :i32 imported-globals)))
         (:passive t)
         (otherwise nil))
       (wasm-validate-data-p (cdr segments) memory-count imported-globals)))))

; This builds a defined function's local type context from its signature
; and local declaration groups. Its parameters have the first indices.
(defun wasm-validation-local-context (function signature)
  (let ((parameters (car signature)))
    (list parameters (length parameters) (wasm-function-locals function))))

; This checks one function with an empty operand stack and a function
; label that accepts results of the declared types.
(defun wasm-validate-defined-function-p (function context)
  (let* ((signature (nth (wasm-function-type-index function) (car context)))
         (results (cadr signature))
         (locals (wasm-validation-local-context function signature)))
    (and (consp signature)
         (wasm-validation-body-p (wasm-function-body function) nil
                                 (list (list results)) nil context locals results))))

; This checks each defined function in declaration order.
(defun wasm-validate-functions-p (functions context)
  (if (endp functions)
      t
    (and (wasm-validate-defined-function-p (car functions) context)
         (wasm-validate-functions-p (cdr functions) context))))

; This gives the module's validation context, table and memory declarations,
; and the imported global types used to check constant expressions.
(defun wasm-validation-context-for-module (module)
  (let* ((types (wasm-module-types module))
         (imports (wasm-module-imports module))
         (functions (wasm-module-functions module))
         (globals (wasm-module-globals module))
         (function-indices
          (wasm-function-type-indices-reversed
           functions (wasm-import-descriptors-reversed :func imports nil)))
         (function-signatures (wasm-resolve-function-indices function-indices types nil))
         (tables (revappend (wasm-import-descriptors-reversed :table imports nil)
                            (wasm-module-tables module)))
         (memories (revappend (wasm-import-descriptors-reversed :memory imports nil)
                              (wasm-module-memories module)))
         (reversed-global-imports (wasm-import-descriptors-reversed :global imports nil))
         (imported-globals (revappend reversed-global-imports nil))
         (table-count (length tables))
         (memory-count (length memories))
         (context (list types function-signatures table-count memory-count
                        (wasm-add-global-types globals reversed-global-imports)
                        (wasm-module-data-count module))))
    (mv context tables memories imported-globals)))

; This checks the typing of a decoded module. Import linking and the
; bounds of initialized elements and bytes are instantiation checks.
(defun wasm-validate-module (module)
  (mv-let (context tables memories imported-globals)
      (wasm-validation-context-for-module module)
    (let ((function-signatures (cadr context)))
      (if (and (eq (car module) :module)
               (not (eq function-signatures :invalid))
               (wasm-validate-table-types-p tables)
               (wasm-validate-memory-types-p memories)
               (wasm-validate-global-definitions-p (wasm-module-globals module) imported-globals)
               (wasm-validate-exports-p (wasm-module-exports module) nil context)
               (wasm-validate-start-p (wasm-module-start module) function-signatures)
               (wasm-validate-elements-p (wasm-module-elements module) (caddr context)
                                        (length function-signatures) imported-globals)
               (wasm-validate-data-p (wasm-module-data module) (cadddr context) imported-globals)
               (wasm-validate-functions-p (wasm-module-functions module) context))
          :ok
        :invalid))))

; This decodes a binary module and returns its syntax only if validation
; succeeds.
(defun wasm-parse-module (bytes)
  (mv-let (decode-status module) (wasm-decode-module bytes)
    (if (eq decode-status :ok)
        (let ((validate-status (wasm-validate-module module)))
          (if (eq validate-status :ok)
              (mv :ok module)
            (mv validate-status nil)))
      (mv decode-status nil))))

; A correctly typed operand is removed from the stack.
(defthm wasm-validation-pop-of-typed-value
  (equal (wasm-validation-pop type (cons type stack)) stack))

; A stack prefix in operand order is removed exactly.
(defthm wasm-validation-pop-types-of-prefix
  (equal (wasm-validation-pop-types types (append types stack)) stack))

; Reversing onto a list leaves its final suffix intact.
(local
 (defthm wasm-validation-revappend-suffix
   (equal (revappend types (append prefix suffix))
          (append (revappend types prefix) suffix))
   :hints (("Goal" :induct (revappend types prefix)))
   :rule-classes nil))

; Popping types in signature order undoes an earlier push of those types.
(defthm wasm-validation-pop-pushed-types
  (equal (wasm-validation-pop-types (revappend types nil) (revappend types stack))
         stack)
  :hints (("Goal" :use ((:instance wasm-validation-revappend-suffix
                                   (prefix nil) (suffix stack))))))

; An instruction replaces its declared operands by its results.
(defthm wasm-validation-effect-of-pushed-operands
  (equal (wasm-validation-effect operands results (revappend operands stack))
         (if (eq stack :invalid) :invalid (revappend results stack))))

; A frame result requires the declared values and no additional values.
(defthm wasm-validation-results-with-exact-types
  (equal (wasm-validation-results-p results (revappend results stack))
         (or (null stack) (eq stack :polymorphic))))

; An unconditional branch discards the current frame's stack after typing.
(defthm wasm-validation-typed-branch
  (equal (wasm-validation-branch (list operands) nil (revappend operands stack))
         (if (eq stack :invalid) :invalid :polymorphic)))

; A conditional branch consumes its selector and leaves its label operands.
(defthm wasm-validation-typed-branch-if
  (equal (wasm-validation-branch (list operands) t
                                (cons :i32 (revappend operands stack)))
         (if (eq stack :invalid) :invalid (revappend operands stack))))

; Every finite operand sequence can be supplied at the polymorphic base.
(defthm wasm-validation-pop-types-at-polymorphic-base
  (equal (wasm-validation-pop-types types :polymorphic) :polymorphic))

; The i32 load replaces its address by i32 if the alignment and index fit.
(defthm wasm-validation-typing-of-i32-load
  (equal (wasm-validation-instruction (list :i32.load alignment offset index)
                                      (cons :i32 stack) labels context locals results)
         (if (and (<= alignment 2)
                  (wasm-index-in-range-p index (cadddr context))
                  (not (eq stack :invalid)))
             (cons :i32 stack)
           :invalid))
  :rule-classes nil)

; In-bounds memory declaration validity survives removing imported memories.
(local
 (defthm wasm-validate-memory-types-of-tail
   (implies (wasm-validate-memory-types-p (revappend imported memories))
            (wasm-validate-memory-types-p memories))
   :hints (("Goal" :induct (revappend imported memories)))
   :rule-classes nil))

; In-bounds table declaration validity survives removing imported tables.
(local
 (defthm wasm-validate-table-types-of-tail
   (implies (wasm-validate-table-types-p (revappend imported tables))
            (wasm-validate-table-types-p tables))
   :hints (("Goal" :induct (revappend imported tables)))
   :rule-classes nil))

; A validated module has bounded and ordered memory and table limits.
(defthm wasm-validated-module-declaration-types
  (implies (eq (wasm-validate-module module) :ok)
           (and (wasm-validate-memory-types-p (wasm-module-memories module))
                (wasm-validate-table-types-p (wasm-module-tables module))))
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory)
                                     '(wasm-validate-module wasm-validation-context-for-module
                                       mv-nth eq))
           :use ((:instance wasm-validate-memory-types-of-tail
                            (imported (wasm-import-descriptors-reversed
                                       :memory (wasm-module-imports module) nil))
                            (memories (wasm-module-memories module)))
                 (:instance wasm-validate-table-types-of-tail
                            (imported (wasm-import-descriptors-reversed
                                       :table (wasm-module-imports module) nil))
                            (tables (wasm-module-tables module))))))
  :rule-classes nil)

; A declared memory has ordered limits and fits in the memory32 address space.
(defthm wasm-validate-memory-type-at-index
  (implies (and (wasm-validate-memory-types-p memories)
                (wasm-index-in-range-p index (len memories)))
           (wasm-limits-valid-p (nth index memories) #x10000))
  :hints (("Goal" :induct (nth index memories)))
  :rule-classes nil)

; A declared table has function references and ordered limits.
(defthm wasm-validate-table-type-at-index
  (implies (and (wasm-validate-table-types-p tables)
                (wasm-index-in-range-p index (len tables)))
           (and (eq (car (nth index tables)) :funcref)
                (wasm-limits-valid-p (cdr (nth index tables)) #xffffffff)))
  :hints (("Goal" :induct (nth index tables)))
  :rule-classes nil)

; A successful parse returns the decoded module and establishes validation.
(defthm wasm-parse-module-when-successful
  (implies (eq (mv-nth 0 (wasm-parse-module bytes)) :ok)
           (let ((module (mv-nth 1 (wasm-parse-module bytes))))
             (and (eq (mv-nth 0 (wasm-decode-module bytes)) :ok)
                  (equal module (mv-nth 1 (wasm-decode-module bytes)))
                  (eq (wasm-validate-module module) :ok))))
  :hints (("Goal" :in-theory (disable wasm-decode-module wasm-validate-module)))
  :rule-classes nil)

; A failed parse returns nil in place of module syntax.
(defthm wasm-parse-module-when-failed
  (implies (not (eq (mv-nth 0 (wasm-parse-module bytes)) :ok))
           (equal (mv-nth 1 (wasm-parse-module bytes)) nil))
  :hints (("Goal" :in-theory (disable wasm-decode-module wasm-validate-module)))
  :rule-classes nil)

; A decoded and valid module is returned unchanged.
(defthm wasm-parse-valid-decoded-module
  (implies (and (eq (mv-nth 0 (wasm-decode-module bytes)) :ok)
                (eq (wasm-validate-module (mv-nth 1 (wasm-decode-module bytes))) :ok))
           (equal (wasm-parse-module bytes)
                  (mv :ok (mv-nth 1 (wasm-decode-module bytes)))))
  :hints (("Goal" :in-theory (disable wasm-decode-module wasm-validate-module)))
  :rule-classes nil)

; This binary module contains one function that returns its i32 parameter.
(defthm wasm-parse-module-identity-i32
  (equal (wasm-parse-module
          '(0 97 115 109 1 0 0 0
            1 6 1 96 1 127 1 127
            3 2 1 0
            10 6 1 4 0 32 0 11))
         (mv :ok
             (wasm-make-module '(((:i32) (:i32))) nil
                               '((0 nil ((:local.get 0)))) nil nil nil
                               nil nil nil nil nil nil)))
  :rule-classes nil)

; Validation checks every defined function in the context derived from the module.
(defthm wasm-valid-module-has-checked-functions
  (implies (eq (wasm-validate-module module) :ok)
           (wasm-validate-functions-p
            (wasm-module-functions module)
            (mv-nth 0 (wasm-validation-context-for-module module))))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                             '(wasm-validate-module eq))))
  :rule-classes nil)

; Selecting a checked declaration by its definition index gives a checked body.
(defthm wasm-validate-function-at-index
  (implies (and (wasm-validate-functions-p functions context)
                (wasm-index-in-range-p index (len functions)))
           (wasm-validate-defined-function-p (nth index functions) context))
  :hints (("Goal" :induct (nth index functions)
           :in-theory (disable wasm-validate-defined-function-p)))
  :rule-classes nil)

; The body of a definition from a valid module has its declared function type.
(defthm wasm-validated-module-function-at-index
  (implies (and (eq (wasm-validate-module module) :ok)
                (wasm-index-in-range-p index (len (wasm-module-functions module))))
           (wasm-validate-defined-function-p
            (nth index (wasm-module-functions module))
            (mv-nth 0 (wasm-validation-context-for-module module))))
  :hints (("Goal"
           :use ((:instance wasm-valid-module-has-checked-functions)
                 (:instance wasm-validate-function-at-index
                            (functions (wasm-module-functions module))
                            (context (mv-nth 0 (wasm-validation-context-for-module module)))))
           :in-theory (disable wasm-validate-module wasm-validate-functions-p
                               wasm-validate-defined-function-p
                               wasm-validation-context-for-module wasm-module-functions)))
  :rule-classes nil)
