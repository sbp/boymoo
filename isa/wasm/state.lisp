(in-package "BOYMOO-ISA")

(include-book "memory")

; The WebAssembly Core Specification 2.0 sections "Values", "Store",
; "Stacks", and "Configurations" define the runtime components. Integer
; values carry their type and the unsigned representation of their bits.
; Index spaces are sparse vectors. Each frame holds its own locals and
; control labels, and the active label holds a separate operand stack.

; The width of an integer value type, or nil for an unmodelled type.
(defun wasm-value-width (type)
  (case type
    (:i32 32)
    (:i64 64)
    (otherwise nil)))

; An integer value with BITS reduced to the width of TYPE.
(defun wasm-make-value (type bits)
  (let ((width (wasm-value-width type)))
    (and width (cons type (bits-u width bits)))))

; The integer type tag of VALUE.
(defun wasm-value-type (value)
  (car value))

; The unsigned bits of VALUE.
(defun wasm-value-bits (value)
  (cdr value))

; Whether VALUE is an integer of the given type and width.
(defun wasm-value-has-type-p (type value)
  (let ((width (wasm-value-width type))
        (bits (wasm-value-bits value)))
    (and width
         (eq type (wasm-value-type value))
         (natp bits)
         (< bits (ash 1 width)))))

; Whether VALUES have TYPES in signature order.
(defun wasm-values-have-types-p (types values)
  (if (consp types)
      (and (consp values)
           (wasm-value-has-type-p (car types) (car values))
           (wasm-values-have-types-p (cdr types) (cdr values)))
    (equal values nil)))

; The least depth at or above DEPTH whose capacity fits SIZE, bounded
; by the number of increments in LEFT.
(defun wasm-vector-depth-loop (size depth left)
  (declare (xargs :measure (nfix left)))
  (if (or (zp left) (<= size (ash 1 depth)))
      depth
    (wasm-vector-depth-loop size (1+ depth) (1- left))))

; The number of distinguishable indices in a 32-bit index space.
(defconst *wasm-index-limit* #x100000000)

; An empty sparse vector containing up to SIZE addressable slots.
(defun wasm-make-vector (size)
  (let ((size (min (nfix size) *wasm-index-limit*)))
    (list size (wasm-vector-depth-loop size 0 32) nil)))

; The number of slots in VECTOR.
(defun wasm-vector-size (vector)
  (car vector))

; The tree depth of VECTOR.
(defun wasm-vector-depth (vector)
  (cadr vector))

; The sparse tree of entries in VECTOR.
(defun wasm-vector-tree (vector)
  (caddr vector))

; Whether the tree depth covers all slots of VECTOR.
(defun wasm-vector-fits-p (vector)
  (let ((size (wasm-vector-size vector))
        (depth (wasm-vector-depth vector)))
    (and (natp size) (natp depth) (<= size (ash 1 depth)))))

; Whether INDEX designates a slot of VECTOR.
(defun wasm-vector-index-p (index vector)
  (and (natp index) (< index (wasm-vector-size vector))))

; The value in slot INDEX of VECTOR, or nil for an absent slot.
(defun wasm-vector-ref (index vector)
  (and (wasm-vector-index-p index vector)
       (wasm-trie-ref (wasm-vector-depth vector) index
                      (wasm-vector-tree vector))))

; VECTOR with the specified tree of entries and the same size.
(defun wasm-vector-with-tree (tree vector)
  (list (wasm-vector-size vector) (wasm-vector-depth vector) tree))

; VECTOR with VALUE in slot INDEX, if the slot exists.
(defun wasm-vector-put (index value vector)
  (if (wasm-vector-index-p index vector)
      (wasm-vector-with-tree
       (wasm-trie-put (wasm-vector-depth vector) index value
                     (wasm-vector-tree vector))
       vector)
    vector))

; VECTOR with VALUES placed in successive slots starting at INDEX.
(defun wasm-vector-place-values (values index vector)
  (if (consp values)
      (wasm-vector-place-values (cdr values) (1+ index)
                               (wasm-vector-put index (car values) vector))
    vector))

; A vector with the elements of VALUES in index order.
(defun wasm-vector-of-list (values)
  (wasm-vector-place-values values 0 (wasm-make-vector (length values))))

; The accumulated values followed by LEFT slots from INDEX in order.
(defun wasm-vector-list-loop (index left vector reversed)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (revappend reversed nil)
    (wasm-vector-list-loop (1+ index) (1- left) vector
                           (cons (wasm-vector-ref index vector) reversed))))

; The entries of VECTOR in index order.
(defun wasm-vector-list (vector)
  (wasm-vector-list-loop 0 (wasm-vector-size vector) vector nil))

; A defined function with a signature, groups of locals, and a body.
(defun wasm-make-function (parameters results local-groups body)
  (list (list parameters results) local-groups body nil))

; A host function with a signature and a WASI operation name.
(defun wasm-make-host-function (parameters results name)
  (list (list parameters results) nil nil name))

; The parameter and result type lists of FUNCTION.
(defun wasm-runtime-function-signature (function)
  (car function))

; The run-length encoded local declarations of FUNCTION.
(defun wasm-runtime-function-locals (function)
  (cadr function))

; The instruction sequence of FUNCTION.
(defun wasm-runtime-function-body (function)
  (caddr function))

; The WASI name of FUNCTION, or nil for a defined function.
(defun wasm-runtime-function-host-name (function)
  (cadddr function))

; A global with the given mutability and typed initial value.
(defun wasm-make-global (type mutablep bits)
  (cons (if mutablep t nil) (wasm-make-value type bits)))

; The mutability of GLOBAL.
(defun wasm-global-mutable-p (global)
  (car global))

; The typed value of GLOBAL.
(defun wasm-global-value (global)
  (cdr global))

; GLOBAL with VALUE as its contents, retaining its mutability.
(defun wasm-global-with-value (value global)
  (cons (wasm-global-mutable-p global) value))

; TABLE with each entry installed in the order of ENTRIES.
(defun wasm-table-place-entries (entries table)
  (if (consp entries)
      (let ((entry (car entries)))
        (wasm-table-place-entries
         (cdr entries) (wasm-vector-put (car entry) (cdr entry) table)))
    table))

; A function table of SIZE slots. The first association for a slot in
; ENTRIES determines its function index, and absent associations are null.
(defun wasm-make-table (size entries)
  (wasm-table-place-entries (revappend entries nil) (wasm-make-vector size)))

; The size of the table in entries.
(defun wasm-table-size (table)
  (wasm-vector-size table))

; The function index in this slot, or nil for a null or absent slot.
(defun wasm-table-function (index table)
  (wasm-vector-ref index table))

; The scalar encoding of a local, used so a group of identical initial
; locals can be held in one tree node. Values below 2^32 encode i32.
(defun wasm-local-entry (value)
  (let ((bits (wasm-value-bits value)))
    (case (wasm-value-type value)
      (:i32 bits)
      (:i64 (+ #x100000000 bits))
      (otherwise nil))))

; The typed local represented by ENTRY, or nil for an absent index.
(defun wasm-local-from-entry (entry)
  (and (natp entry)
       (if (< entry #x100000000)
           (cons :i32 entry)
         (cons :i64 (- entry #x100000000)))))

; The initial parameter values of a frame, stored in LOCAL-VECTOR.
(defun wasm-locals-place-arguments (values index local-vector)
  (if (consp values)
      (wasm-locals-place-arguments
       (cdr values) (1+ index)
       (wasm-vector-put index (wasm-local-entry (car values)) local-vector))
    local-vector))

; The number of locals declared by GROUPS plus COUNT.
(defun wasm-local-group-size (groups count)
  (if (consp groups)
      (wasm-local-group-size (cdr groups) (+ count (nfix (caar groups))))
    count))

; LOCAL-VECTOR with the local groups initialized to typed zeros.
(defun wasm-locals-place-groups (groups index local-vector)
  (if (and (consp groups) (< index (wasm-vector-size local-vector)))
      (let* ((group (car groups))
             (end (min (+ index (nfix (car group))) (wasm-vector-size local-vector)))
             (initial (wasm-local-entry (cons (cadr group) 0))))
        (wasm-locals-place-groups
         (cdr groups) end
         (wasm-vector-with-tree
          (wasm-trie-fill (wasm-vector-depth local-vector) index end initial
                          (wasm-vector-tree local-vector))
          local-vector)))
    local-vector))

; The locals of a new frame, with parameters followed by zeroed groups.
(defun wasm-make-locals (arguments groups)
  (let* ((parameter-count (length arguments))
         (local-vector (wasm-make-vector
                        (wasm-local-group-size groups parameter-count))))
    (wasm-locals-place-groups
     groups parameter-count
     (wasm-locals-place-arguments arguments 0 local-vector))))

; The typed value in local INDEX.
(defun wasm-local-read (index locals)
  (wasm-local-from-entry (wasm-vector-ref index locals)))

; The locals with VALUE at INDEX, when the index and type agree.
(defun wasm-local-write (index value locals)
  (let ((old (wasm-local-read index locals)))
    (if (wasm-value-has-type-p (wasm-value-type old) value)
        (wasm-vector-put index (wasm-local-entry value) locals)
      locals)))

; A control label. The branch signature of a loop is its input types;
; any other label accepts its result types on a branch to it.
(defun wasm-make-label (kind parameters results body after outer-stack)
  (list kind (if (eq kind :loop) parameters results) results
        body after outer-stack))

; The kind of this label.
(defun wasm-label-kind (label)
  (car label))

; The branch types accepted by this label.
(defun wasm-label-branch-types (label)
  (cadr label))

; The result types produced by normal completion of this label.
(defun wasm-label-result-types (label)
  (caddr label))

; The body executed again when a branch targets a loop.
(defun wasm-label-body (label)
  (cadddr label))

; The instruction sequence after this label.
(defun wasm-label-after (label)
  (nth 4 label))

; The outer operands preserved across this label.
(defun wasm-label-outer-stack (label)
  (nth 5 label))

; An activation of FUNCTION with LOCALS and the given control context.
(defun wasm-make-frame (function locals code stack labels)
  (list function locals code stack labels 1))

; The function index of FRAME.
(defun wasm-frame-function (frame)
  (car frame))

; The indexed locals of FRAME.
(defun wasm-frame-locals (frame)
  (nth 1 frame))

; The pending instructions of FRAME.
(defun wasm-frame-code (frame)
  (nth 2 frame))

; The operands in the current label, with the top value first.
(defun wasm-frame-stack (frame)
  (nth 3 frame))

; The active labels of FRAME, with the innermost first.
(defun wasm-frame-labels (frame)
  (nth 4 frame))

; The number of activations up to and including FRAME, or zero if absent.
(defun wasm-frame-depth (frame)
  (nfix (nth 5 frame)))

; FRAME with its position in the activation stack recorded as DEPTH.
(defun wasm-frame-with-depth (depth frame)
  (update-nth 5 (nfix depth) frame))

; FRAME with a new code, stack, and label context.
(defun wasm-frame-with-control (code stack labels frame)
  (list (wasm-frame-function frame) (wasm-frame-locals frame)
        code stack labels (wasm-frame-depth frame)))

; FRAME with the given operand stack.
(defun wasm-frame-with-stack (stack frame)
  (update-nth 3 stack frame))

; FRAME with the given indexed locals.
(defun wasm-frame-with-locals (locals frame)
  (update-nth 1 locals frame))

; The WebAssembly instance and its invocation status. The store holds
; type, function, table, global, memory, and data indices in order.
(defun wasm-make-state (types functions tables globals memories data env growth)
  (list nil nil nil
        (list (wasm-vector-of-list types) (wasm-vector-of-list functions)
              (wasm-vector-of-list tables) (wasm-vector-of-list globals)
              (wasm-vector-of-list memories) (wasm-vector-of-list data))
        env growth))

; The running frames of MACHINE, with the innermost first.
(defun wasm-state-frames (machine)
  (car machine))

; The terminal status of MACHINE, or nil until an invocation stops.
(defun wasm-state-stop (machine)
  (nth 1 machine))

; The value results of a completed invocation in signature order.
(defun wasm-state-results (machine)
  (caddr machine))

; The index spaces and their entries.
(defun wasm-state-store (machine)
  (nth 3 machine))

; The WASI environment of MACHINE.
(defun wasm-state-env (machine)
  (nth 4 machine))

; The remaining allocation decisions for eligible memory grows.
(defun wasm-state-growth (machine)
  (nth 5 machine))

; The embedding's maximum simultaneous activations, or nil when unbounded.
(defun wasm-state-frame-limit (machine)
  (nth 6 machine))

; The current number of activations. The head frame records its depth.
; When a supplied frame has no recorded depth, the list gives its value.
(defun wasm-state-call-depth (machine)
  (let* ((frames (wasm-state-frames machine))
         (depth (wasm-frame-depth (car frames))))
    (if (and (consp frames) (zp depth))
        (length frames)
      depth)))

; Whether the embedding allows one more guest activation.
(defun wasm-call-frame-available-p (machine)
  (let ((limit (wasm-state-frame-limit machine)))
    (or (not (natp limit)) (< (wasm-state-call-depth machine) limit))))

; The function type at INDEX.
(defun wasm-state-type (index machine)
  (wasm-vector-ref index (car (wasm-state-store machine))))

; The function instance at INDEX.
(defun wasm-state-function (index machine)
  (wasm-vector-ref index (cadr (wasm-state-store machine))))

; The table instance at INDEX.
(defun wasm-state-table (index machine)
  (wasm-vector-ref index (nth 2 (wasm-state-store machine))))

; The global instance at INDEX.
(defun wasm-state-global (index machine)
  (wasm-vector-ref index (nth 3 (wasm-state-store machine))))

; The memory instance at INDEX, or nil if it is absent.
(defun wasm-state-memory (index machine)
  (wasm-vector-ref index (nth 4 (wasm-state-store machine))))

; The bytes of the data instance at INDEX.
(defun wasm-state-data (index machine)
  (wasm-vector-ref index (nth 5 (wasm-state-store machine))))

; Whether INDEX is a declared data index, even when the data is empty.
(defun wasm-state-data-index-p (index machine)
  (wasm-vector-index-p index (nth 5 (wasm-state-store machine))))

; The global instances of MACHINE in index order.
(defun wasm-state-globals (machine)
  (wasm-vector-list (nth 3 (wasm-state-store machine))))

; The memory instances of MACHINE in index order.
(defun wasm-state-memories (machine)
  (wasm-vector-list (nth 4 (wasm-state-store machine))))

; MACHINE after replacing its running frames.
(defun wasm-state-with-frames (frames machine)
  (cons frames (cdr machine)))

; MACHINE after replacing its frames, stop, and invocation results.
(defun wasm-state-with-control (frames stop results machine)
  (list* frames stop results (cdddr machine)))

; MACHINE with its stop status set to STOP.
(defun wasm-state-with-stop (stop machine)
  (update-nth 1 stop machine))

; MACHINE with VALUE at INDEX of the given store index space.
(defun wasm-state-with-store-value (space index value machine)
  (let* ((store (wasm-state-store machine))
         (vector (nth space store)))
    (update-nth 3 (update-nth space (wasm-vector-put index value vector) store)
                machine)))

; MACHINE with the given function table instance at INDEX.
(defun wasm-state-with-table (index table machine)
  (wasm-state-with-store-value 2 index table machine))

; MACHINE with the given global instance at INDEX.
(defun wasm-state-with-global (index global machine)
  (wasm-state-with-store-value 3 index global machine))

; MACHINE with the given memory instance at INDEX.
(defun wasm-state-with-memory (index memory machine)
  (wasm-state-with-store-value 4 index memory machine))

; MACHINE with no bytes left in the data segment at INDEX.
(defun wasm-state-drop-data (index machine)
  (wasm-state-with-store-value 5 index nil machine))

; MACHINE with the given WASI environment.
(defun wasm-state-with-env (env machine)
  (update-nth 4 env machine))

; MACHINE with the remaining growth decisions set to GROWTH.
(defun wasm-state-with-growth (growth machine)
  (update-nth 5 growth machine))

; MACHINE with the specified natural frame limit, or nil for no limit.
(defun wasm-state-with-frame-limit (limit machine)
  (update-nth 6 (and (natp limit) limit) machine))

; Constructing an integer value establishes its width and type tag.
(defthm wasm-make-value-has-runtime-type
  (implies (wasm-value-width type)
           (wasm-value-has-type-p type (wasm-make-value type bits)))
  :hints (("Goal" :in-theory (disable bits-u ash))))

; A vector write leaves its number of slots unchanged.
(defthm wasm-vector-size-of-put
  (equal (wasm-vector-size (wasm-vector-put index value vector))
         (wasm-vector-size vector)))

; Adding an entry leaves the tree capacity unchanged.
(defthm wasm-vector-fits-p-of-put
  (equal (wasm-vector-fits-p (wasm-vector-put index value vector))
         (wasm-vector-fits-p vector)))

; The depth search finds a capacity that fits when its final depth fits.
(local
 (defthm wasm-vector-depth-loop-fits
   (implies (and (natp size) (natp depth) (natp left)
                 (<= size (ash 1 (+ depth left))))
            (and (natp (wasm-vector-depth-loop size depth left))
                 (<= size (ash 1 (wasm-vector-depth-loop size depth left)))))
   :hints (("Goal" :induct (wasm-vector-depth-loop size depth left)
                   :in-theory (disable ash)))))

; A newly created memory32 index space fits in its tree.
(defthm wasm-vector-fits-p-of-make-vector
  (wasm-vector-fits-p (wasm-make-vector size))
  :hints (("Goal" :use ((:instance wasm-vector-depth-loop-fits
                                  (size (min (nfix size) *wasm-index-limit*))
                                  (depth 0) (left 32)))
                  :in-theory (disable wasm-vector-depth-loop ash))))

; A vector read at a written slot gives the written value.
(defthm wasm-vector-ref-of-put-same
  (implies (wasm-vector-index-p index vector)
           (equal (wasm-vector-ref index (wasm-vector-put index value vector))
                  value)))

; A vector write preserves every other slot in the index space.
(defthm wasm-vector-ref-of-put-other
  (implies (and (wasm-vector-fits-p vector) (not (equal read-index write-index)))
           (equal (wasm-vector-ref read-index (wasm-vector-put write-index value vector))
                  (wasm-vector-ref read-index vector)))
  :hints (("Goal" :in-theory (disable wasm-trie-ref wasm-trie-put ash))))

; A well-typed local is unchanged by encoding and decoding it.
(local
 (defthm wasm-local-value-round-trip
   (implies (wasm-value-has-type-p (wasm-value-type value) value)
            (equal (wasm-local-from-entry (wasm-local-entry value)) value))))

; An assignment of the local's own type is visible when that local is read.
(defthm wasm-local-read-of-write-same
  (implies (and (wasm-vector-index-p index locals)
                (wasm-value-has-type-p (wasm-value-type (wasm-local-read index locals))
                                       value))
           (equal (wasm-local-read index (wasm-local-write index value locals)) value))
  :hints (("Goal" :in-theory (disable wasm-vector-put wasm-vector-ref))))

; Assigning a local leaves every other local unchanged.
(defthm wasm-local-read-of-write-other
  (implies (and (wasm-vector-fits-p locals) (not (equal read-index write-index)))
           (equal (wasm-local-read read-index (wasm-local-write write-index value locals))
                  (wasm-local-read read-index locals)))
  :hints (("Goal" :in-theory (disable wasm-vector-put wasm-vector-ref))))

; The selected table after writing to an existing table slot.
(defthm wasm-state-table-of-with-table-same
  (implies (wasm-vector-index-p index (nth 2 (wasm-state-store machine)))
           (equal (wasm-state-table index (wasm-state-with-table index table machine)) table)))

; Replacing a table preserves all the other tables.
(defthm wasm-state-table-of-with-table-other
  (implies (and (wasm-vector-fits-p (nth 2 (wasm-state-store machine)))
                (not (equal read-index write-index)))
           (equal (wasm-state-table
                   read-index (wasm-state-with-table write-index table machine))
                  (wasm-state-table read-index machine)))
  :hints (("Goal" :in-theory (disable wasm-vector-put wasm-vector-ref))))

; The selected global after writing to an existing global slot.
(defthm wasm-state-global-of-with-global-same
  (implies (wasm-vector-index-p index (nth 3 (wasm-state-store machine)))
           (equal (wasm-state-global index
                                     (wasm-state-with-global index global machine))
                  global)))

; The selected memory after writing to an existing memory slot.
(defthm wasm-state-memory-of-with-memory-same
  (implies (wasm-vector-index-p index (nth 4 (wasm-state-store machine)))
           (equal (wasm-state-memory index
                                     (wasm-state-with-memory index memory machine))
                  memory)))

; Replacing a global leaves the other globals unchanged.
(defthm wasm-state-global-of-with-global-other
  (implies (and (wasm-vector-fits-p (nth 3 (wasm-state-store machine)))
                (not (equal read-index write-index)))
           (equal (wasm-state-global
                   read-index (wasm-state-with-global write-index global machine))
                  (wasm-state-global read-index machine)))
  :hints (("Goal" :in-theory (disable wasm-vector-put wasm-vector-ref))))

; Replacing a memory leaves the other memories unchanged.
(defthm wasm-state-memory-of-with-memory-other
  (implies (and (wasm-vector-fits-p (nth 4 (wasm-state-store machine)))
                (not (equal read-index write-index)))
           (equal (wasm-state-memory
                   read-index (wasm-state-with-memory write-index memory machine))
                  (wasm-state-memory read-index machine)))
  :hints (("Goal" :in-theory (disable wasm-vector-put wasm-vector-ref))))

; A global write leaves memories as they were.
(defthm wasm-state-memory-of-with-global
  (equal (wasm-state-memory memory-index
                            (wasm-state-with-global index global machine))
         (wasm-state-memory memory-index machine)))

; Dropping a data segment leaves an empty byte sequence at its index.
(defthm wasm-state-data-of-drop-data-same
  (implies (wasm-state-data-index-p index machine)
           (equal (wasm-state-data index (wasm-state-drop-data index machine)) nil))
  :hints (("Goal" :in-theory (disable wasm-vector-put wasm-vector-ref))))

; Dropping one data segment preserves the bytes of other segments.
(defthm wasm-state-data-of-drop-data-other
  (implies (and (wasm-vector-fits-p (nth 5 (wasm-state-store machine)))
                (not (equal read-index write-index)))
           (equal (wasm-state-data read-index (wasm-state-drop-data write-index machine))
                  (wasm-state-data read-index machine)))
  :hints (("Goal" :in-theory (disable wasm-vector-put wasm-vector-ref))))

; The operand stack after replacing the stack of a frame.
(defthm wasm-frame-stack-of-with-stack
  (equal (wasm-frame-stack (wasm-frame-with-stack stack frame)) stack))

; Replacing the locals of a frame preserves its operand stack.
(defthm wasm-frame-stack-of-with-locals
  (equal (wasm-frame-stack (wasm-frame-with-locals locals frame))
         (wasm-frame-stack frame)))

; The indexed locals after replacing them in a frame.
(defthm wasm-frame-locals-of-with-locals
  (equal (wasm-frame-locals (wasm-frame-with-locals locals frame)) locals))

; The active frames after replacing them in MACHINE.
(defthm wasm-state-frames-of-with-frames
  (equal (wasm-state-frames (wasm-state-with-frames frames machine)) frames))

; Changing the active frames leaves the host environment as it was.
(defthm wasm-state-env-of-with-frames
  (equal (wasm-state-env (wasm-state-with-frames frames machine))
         (wasm-state-env machine)))

; A well-typed value is present and carries the expected integer tag.
(defthm wasm-typed-value-present
  (implies (wasm-value-has-type-p type value)
           (and (consp value) (equal (wasm-value-type value) type)))
  :rule-classes :forward-chaining)

; A typed value list is proper.
(defthm wasm-typed-value-list-is-proper
  (implies (wasm-values-have-types-p types values)
           (true-listp values))
  :rule-classes :forward-chaining)

; An empty vector has the requested addressable slots and no entries.
(defthm wasm-make-vector-slots
  (and (equal (wasm-vector-size (wasm-make-vector size))
              (min (nfix size) *wasm-index-limit*))
       (equal (wasm-vector-ref index (wasm-make-vector size)) nil))
  :hints (("Goal" :in-theory (disable wasm-vector-depth-loop))))

; Placing values preserves the index space and the capacity of its tree.
(defthm wasm-vector-shape-of-place-values
  (let ((filled (wasm-vector-place-values values start vector)))
    (and (equal (wasm-vector-size filled) (wasm-vector-size vector))
         (equal (wasm-vector-fits-p filled) (wasm-vector-fits-p vector))))
  :hints (("Goal" :induct (wasm-vector-place-values values start vector)
                  :in-theory (disable wasm-vector-put wasm-vector-fits-p wasm-vector-size))))

; An initialized slot reads the corresponding value in the source list.
; Slots outside the written range keep their prior values.
(defthmd wasm-vector-ref-of-place-values
  (implies (and (natp index) (natp start) (wasm-vector-fits-p vector)
                (<= (+ start (len values)) (wasm-vector-size vector)))
           (equal (wasm-vector-ref index (wasm-vector-place-values values start vector))
                  (if (and (<= start index) (< index (+ start (len values))))
                      (nth (- index start) values)
                    (wasm-vector-ref index vector))))
  :hints (("Goal" :induct (wasm-vector-place-values values start vector)
                  :in-theory (disable wasm-vector-put wasm-vector-ref
                                      wasm-vector-fits-p wasm-vector-size))))

; A vector formed from a proper list counts the addressable elements.
(defthm wasm-vector-size-of-vector-of-list
  (implies (true-listp values)
           (equal (wasm-vector-size (wasm-vector-of-list values))
                  (min (len values) *wasm-index-limit*)))
  :hints (("Goal" :in-theory (disable wasm-vector-place-values wasm-make-vector
                                      wasm-vector-size))))

; An indexed read of a constructed vector agrees with the source list.
(defthmd wasm-vector-ref-of-vector-of-list
  (implies (and (true-listp values) (natp index) (<= (len values) #x100000000))
           (equal (wasm-vector-ref index (wasm-vector-of-list values))
                  (and (< index (len values)) (nth index values))))
  :hints (("Goal" :use ((:instance wasm-vector-ref-of-place-values
                                  (start 0) (vector (wasm-make-vector (len values)))))
                  :in-theory (disable wasm-make-vector wasm-vector-place-values
                                      wasm-vector-ref wasm-vector-fits-p wasm-vector-size))))

; A bounded fill of a vector's tree changes its entries inside the range.
(defthmd wasm-vector-ref-of-filled-tree
  (implies (and (wasm-vector-fits-p vector) (natp start) (natp end)
                (<= end (wasm-vector-size vector)) (atom value))
           (equal (wasm-vector-ref
                   index
                   (wasm-vector-with-tree
                    (wasm-trie-fill (wasm-vector-depth vector) start end value
                                    (wasm-vector-tree vector))
                    vector))
                  (if (and (wasm-vector-index-p index vector) (<= start index) (< index end))
                      value
                    (wasm-vector-ref index vector))))
  :hints (("Goal" :in-theory (disable wasm-trie-fill wasm-trie-ref ash))))

; Replacing frames preserves both the stop status and all store instances.
(defthm wasm-state-store-and-stop-of-with-frames
  (let ((after (wasm-state-with-frames frames machine)))
    (and (equal (wasm-state-store after) (wasm-state-store machine))
         (equal (wasm-state-stop after) (wasm-state-stop machine)))))

; Replacing the control fields preserves the complete store.
(defthm wasm-state-store-of-with-control
  (equal (wasm-state-store (wasm-state-with-control frames stop results machine))
         (wasm-state-store machine)))

; The terminal state has the reason supplied at the stop boundary.
(defthm wasm-state-stop-of-with-stop
  (equal (wasm-state-stop (wasm-state-with-stop stop machine)) stop))

; Recording a stop leaves the complete store and live frames available.
(defthm wasm-state-store-and-frames-of-with-stop
  (let ((after (wasm-state-with-stop stop machine)))
    (and (equal (wasm-state-store after) (wasm-state-store machine))
         (equal (wasm-state-frames after) (wasm-state-frames machine))))
  :hints (("Goal" :expand ((update-nth 1 stop machine)))))

; Replacing a tree preserves the dimensions of its index space.
(defthm wasm-vector-shape-of-with-tree
  (let ((new (wasm-vector-with-tree tree vector)))
    (and (equal (wasm-vector-size new) (wasm-vector-size vector))
         (equal (wasm-vector-fits-p new) (wasm-vector-fits-p vector)))))

; A fitted vector has natural-valued dimensions.
(defthm wasm-vector-fits-implies-natural-shape
  (implies (wasm-vector-fits-p vector)
           (and (natp (wasm-vector-size vector)) (natp (wasm-vector-depth vector))))
  :rule-classes :forward-chaining)

; Parameter initialization preserves the dimensions of the locals vector.
(defthm wasm-local-vector-shape-of-place-arguments
  (let ((new (wasm-locals-place-arguments values start locals)))
    (and (equal (wasm-vector-size new) (wasm-vector-size locals))
         (equal (wasm-vector-fits-p new) (wasm-vector-fits-p locals))))
  :hints (("Goal" :induct (wasm-locals-place-arguments values start locals)
                  :in-theory (disable wasm-vector-put wasm-vector-size wasm-vector-fits-p))))

; A parameter's vector entry is the encoding of the corresponding argument.
(defthmd wasm-local-entry-of-placed-arguments
  (implies (and (natp index) (natp start) (wasm-vector-fits-p locals)
                (<= (+ start (len values)) (wasm-vector-size locals)))
           (equal (wasm-vector-ref index (wasm-locals-place-arguments values start locals))
                  (if (and (<= start index) (< index (+ start (len values))))
                      (wasm-local-entry (nth (- index start) values))
                    (wasm-vector-ref index locals))))
  :hints (("Goal" :induct (wasm-locals-place-arguments values start locals)
                  :in-theory (disable wasm-vector-put wasm-vector-ref wasm-local-entry
                                      wasm-vector-fits-p wasm-vector-size))))

; A local group fill preserves the dimensions of the locals vector.
(defthm wasm-local-vector-shape-of-place-groups
  (let ((new (wasm-locals-place-groups groups start locals)))
    (and (equal (wasm-vector-size new) (wasm-vector-size locals))
         (equal (wasm-vector-fits-p new) (wasm-vector-fits-p locals))))
  :hints (("Goal" :induct (wasm-locals-place-groups groups start locals)
                  :in-theory (disable wasm-vector-with-tree wasm-trie-fill
                                      wasm-vector-size wasm-vector-fits-p))))

; The zero for a local declaration has an atomic sparse representation.
(local
 (defthm wasm-local-zero-entry-is-atom
   (not (consp (wasm-local-entry (cons type 0))))))

; Initializing local groups preserves every slot below their start index.
(defthmd wasm-local-entry-below-placed-groups
  (implies (and (wasm-vector-fits-p locals) (natp index) (natp start) (< index start))
           (equal (wasm-vector-ref index (wasm-locals-place-groups groups start locals))
                  (wasm-vector-ref index locals)))
  :hints (("Goal" :induct (wasm-locals-place-groups groups start locals)
                  :expand ((wasm-locals-place-groups groups start locals))
                  :do-not-induct t
                  :do-not '(generalize)
                  :in-theory (e/d (wasm-vector-ref-of-filled-tree)
                                  (wasm-vector-ref wasm-vector-with-tree wasm-trie-fill
                                   wasm-local-entry wasm-vector-size wasm-vector-depth
                                   wasm-vector-tree wasm-vector-fits-p)))))

; A slot in the first group holds its declared typed zero. Later groups
; start beyond that slot and therefore preserve its contents.
(defthmd wasm-local-entry-in-first-placed-group
  (implies (and (wasm-vector-fits-p locals) (wasm-vector-index-p index locals)
                (natp start) (<= start index) (consp groups)
                (< index (+ start (nfix (caar groups)))))
           (equal (wasm-vector-ref index (wasm-locals-place-groups groups start locals))
                  (wasm-local-entry (cons (cadar groups) 0))))
  :hints (("Goal" :expand ((wasm-locals-place-groups groups start locals))
                  :in-theory (e/d (wasm-local-entry-below-placed-groups
                                   wasm-vector-ref-of-filled-tree)
                                  (wasm-vector-ref wasm-vector-with-tree wasm-trie-fill
                                   wasm-local-entry wasm-vector-size wasm-vector-depth
                                   wasm-vector-tree wasm-vector-fits-p)))))

; A readable local belongs to its frame's index space.
(defthm wasm-local-read-present-implies-index-p
  (implies (wasm-local-read index locals)
           (wasm-vector-index-p index locals))
  :rule-classes :forward-chaining)

; A local assignment with the wrong type leaves the locals unchanged.
(defthm wasm-local-write-on-type-mismatch
  (implies (not (wasm-value-has-type-p (wasm-value-type (wasm-local-read index locals))
                                       value))
           (equal (wasm-local-write index value locals) locals))
  :hints (("Goal" :in-theory (disable wasm-local-read wasm-value-has-type-p))))

; A write to any local preserves the type of each well-typed local.
(defthmd wasm-local-read-type-after-write
  (implies (and (wasm-vector-fits-p locals)
                (wasm-value-has-type-p type (wasm-local-read index locals)))
           (wasm-value-has-type-p type
                                 (wasm-local-read index (wasm-local-write written value locals))))
  :hints (("Goal" :cases ((equal written index))
                  :in-theory (disable wasm-local-read wasm-local-write wasm-value-has-type-p
                                      wasm-value-type wasm-vector-fits-p))
          ("Subgoal 1" :cases ((wasm-value-has-type-p type value)))))

; A newly constructed top-level frame has depth one.
(defthm wasm-frame-depth-of-make-frame
  (equal (wasm-frame-depth (wasm-make-frame function locals code stack labels)) 1))

; Updating a positive slot preserves the head of a record.
(local
 (defthm wasm-car-of-update-nth-at-positive-index
   (implies (posp index)
            (equal (car (update-nth index value record)) (car record)))
   :hints (("Goal" :expand ((update-nth index value record))))))

; Recording a depth keeps the activation's code, locals, labels, and values.
(defthm wasm-frame-fields-of-with-depth
  (let ((new (wasm-frame-with-depth depth frame)))
    (and (equal (wasm-frame-depth new) (nfix depth))
         (equal (wasm-frame-function new) (wasm-frame-function frame))
         (equal (wasm-frame-locals new) (wasm-frame-locals frame))
         (equal (wasm-frame-code new) (wasm-frame-code frame))
         (equal (wasm-frame-stack new) (wasm-frame-stack frame))
         (equal (wasm-frame-labels new) (wasm-frame-labels frame)))))

; Changing a frame's control or value fields preserves its depth.
(defthm wasm-frame-depth-of-frame-updates
  (and (equal (wasm-frame-depth (wasm-frame-with-control code stack labels frame))
              (wasm-frame-depth frame))
       (equal (wasm-frame-depth (wasm-frame-with-stack stack frame))
              (wasm-frame-depth frame))
       (equal (wasm-frame-depth (wasm-frame-with-locals locals frame))
              (wasm-frame-depth frame))))

; The depth of each frame agrees with the suffix of activations it heads.
(defun wasm-frame-depths-match-p (frames)
  (if (consp frames)
      (and (equal (wasm-frame-depth (car frames))
                  (1+ (wasm-frame-depth (cadr frames))))
           (wasm-frame-depths-match-p (cdr frames)))
    (null frames)))

; A correct depth record reports the number of active frames.
(defthm wasm-frame-depth-matches-length
  (implies (wasm-frame-depths-match-p frames)
           (equal (wasm-frame-depth (car frames)) (len frames)))
  :hints (("Goal" :induct (wasm-frame-depths-match-p frames)
                  :in-theory (disable wasm-frame-depth))))

; The frame-cap test uses the exact activation count on a consistent stack.
(defthmd wasm-call-frame-available-p-from-frame-count
  (let ((frames (wasm-state-frames machine))
        (limit (wasm-state-frame-limit machine)))
    (implies (wasm-frame-depths-match-p frames)
             (equal (wasm-call-frame-available-p machine)
                    (or (not (natp limit)) (< (len frames) limit))))))

; Placing a frame one level above a consistent stack gives a consistent stack.
(defthm wasm-frame-depths-match-p-of-push
  (implies (wasm-frame-depths-match-p frames)
           (wasm-frame-depths-match-p
            (cons (wasm-frame-with-depth (1+ (wasm-frame-depth (car frames))) frame)
                  frames)))
  :hints (("Goal" :in-theory (disable wasm-frame-depth wasm-frame-with-depth))))

; A new instance has the abstract unbounded call-frame policy.
(defthm wasm-state-frame-limit-of-make-state
  (equal (wasm-state-frame-limit (wasm-make-state types functions tables globals
                                                 memories data env growth))
         nil))

; Configuring the embedding records the requested natural bound.
(defthm wasm-state-frame-limit-of-with-frame-limit
  (equal (wasm-state-frame-limit (wasm-state-with-frame-limit limit machine))
         (and (natp limit) limit)))

; An unbounded instance can always allocate an activation.
(defthm wasm-call-frame-available-p-when-unbounded
  (implies (not (natp (wasm-state-frame-limit machine)))
           (wasm-call-frame-available-p machine)))

; Recording control progress does not change the embedding's frame limit.
(defthm wasm-state-frame-limit-of-control-updates
  (and (equal (wasm-state-frame-limit (wasm-state-with-control frames stop results machine))
              (wasm-state-frame-limit machine))
       (equal (wasm-state-frame-limit (wasm-state-with-frames frames machine))
              (wasm-state-frame-limit machine))
       (equal (wasm-state-frame-limit (wasm-state-with-stop stop machine))
              (wasm-state-frame-limit machine))))
