(in-package "BOYMOO-ISA")

(include-book "exec")

(local (include-book "std/lists/nthcdr" :dir :system))

; These laws describe an instruction boundary. The decoded instruction is at
; the head of its activation's pending code. Administrative completion may
; pop labels or frames, but it does not modify the store.

; The instruction transition determines the store after a step.
(defthmd wasm-step-store-from-execution
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame)))
    (implies (and (not (wasm-state-stop machine)) (consp code))
             (equal (wasm-state-store (wasm-step machine))
                    (wasm-state-store
                     (wasm-execute-instruction
                      (car code)
                      (wasm-frame-with-control (cdr code) (wasm-frame-stack frame)
                                               (wasm-frame-labels frame) frame)
                      machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-with-code)
                           (wasm-step wasm-execute-instruction wasm-ready
                            wasm-state-store wasm-state-frames wasm-state-stop
                            wasm-frame-code wasm-frame-with-control)))))

; Completing the pending labels cannot originate an architectural trap.
(local
 (defthm wasm-close-labels-does-not-trap
   (not (equal (car (mv-nth 0 (wasm-close-labels code stack labels))) :trap))
   :hints (("Goal" :induct (wasm-close-labels code stack labels)
                   :in-theory (disable wasm-pop-values)))))

; Returning from completed activations cannot originate an architectural trap.
(local
 (defthm wasm-close-frames-does-not-trap
   (not (equal (car (mv-nth 0 (wasm-close-frames frames))) :trap))
   :hints (("Goal" :induct (wasm-close-frames frames)
                   :in-theory (disable wasm-close-labels wasm-frame-with-stack
                                       wasm-frame-code wasm-frame-stack wasm-frame-labels
                                       acl2::revappend-removal))
           ("Subgoal *1/2" :use ((:instance wasm-close-labels-does-not-trap
                                           (code (wasm-frame-code (car frames)))
                                           (stack (wasm-frame-stack (car frames)))
                                           (labels (wasm-frame-labels (car frames)))))))))

; Replacing the running frame does not update any store instance.
(local
 (defthm wasm-store-of-replace-frame
   (equal (wasm-state-store (wasm-replace-frame frame machine))
          (wasm-state-store machine))))

; Entering a structured instruction changes only the activation.
(local
 (defthm wasm-enter-label-preserves-store
   (equal (wasm-state-store (wasm-enter-label kind type body frame machine))
          (wasm-state-store machine))
   :hints (("Goal" :in-theory (disable wasm-pop-values wasm-runtime-block-signature
                                       wasm-frame-with-control wasm-replace-frame
                                       wasm-state-store wasm-state-with-stop)))))

; A branch changes the continuation in its current activation.
(local
 (defthm wasm-branch-to-preserves-store
   (equal (wasm-state-store (wasm-branch-to labels frame machine))
          (wasm-state-store machine))
   :hints (("Goal" :in-theory (disable wasm-pop-values wasm-frame-with-control
                                       wasm-replace-frame wasm-state-store
                                       wasm-state-with-stop)))))

; A numeric step changes only the operand stack or the stop reason.
(local
 (defthm wasm-integer-execution-preserves-store
   (equal (wasm-state-store (wasm-execute-integer op signature frame machine))
          (wasm-state-store machine))
   :hints (("Goal" :in-theory (disable wasm-integer-unary wasm-integer-binary
                                       wasm-value-has-type-p wasm-state-store
                                       wasm-continue-with-stack wasm-state-with-stop)))))

; Loading does not change any store entry, including when it traps.
(local
 (defthm wasm-load-execution-preserves-store
   (implies (eq (nth 4 row) :load)
            (equal (wasm-state-store (wasm-execute-memory-access instruction row frame machine))
                   (wasm-state-store machine)))
   :hints (("Goal" :in-theory (disable wasm-state-memory wasm-memory-in-bounds-p
                                       wasm-memory-read wasm-value-has-type-p wasm-state-store
                                       wasm-continue-with-stack wasm-state-with-stop
                                       wasm-make-value ash)))))

; These instructions access the store without changing its entries.
(defun wasm-instruction-preserves-store-p (instruction)
  (let ((op (car instruction)))
    (case op
      ((:unreachable :nop :block :loop :if :br :br_if :br_table :return
        :drop :select :select_t :local.get :local.set :local.tee :global.get
        :memory.size :i32.const :i64.const)
       t)
      (otherwise
       (or (consp (wasm-find-integer-signature op *wasm-integer-opcode-groups*))
           (eq (nth 4 (wasm-find-memory-mnemonic op *wasm-memory-opcodes*)) :load))))))

; A registered store-preserving instruction leaves all instances as they were.
(defthmd wasm-execute-preserving-instruction-store
  (implies (wasm-instruction-preserves-store-p instruction)
           (equal (wasm-state-store (wasm-execute-instruction instruction frame machine))
                  (wasm-state-store machine)))
  :hints (("Goal"
           :in-theory (disable wasm-state-store wasm-state-function wasm-state-type
                               wasm-state-global wasm-state-memory wasm-local-read wasm-local-write
                               wasm-enter-label wasm-branch-to wasm-indexed-tail
                               wasm-execute-memory-access wasm-execute-integer
                               wasm-execute-call wasm-execute-call-indirect
                               wasm-execute-bulk-memory wasm-execute-data-drop
                               wasm-continue-with-stack wasm-replace-frame wasm-state-with-stop
                               wasm-make-value wasm-value-has-type-p))))

; For a store-preserving instruction, a step preserves every global and
; the full memory and data index spaces, regardless of label completion.
(defthmd wasm-step-preserving-instruction-store
  (let ((code (wasm-frame-code (car (wasm-state-frames machine)))))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (wasm-instruction-preserves-store-p (car code)))
             (equal (wasm-state-store (wasm-step machine)) (wasm-state-store machine))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-store-from-execution wasm-execute-preserving-instruction-store)
                           (wasm-step wasm-execute-instruction wasm-instruction-preserves-store-p
                            wasm-state-store wasm-frame-code wasm-frame-with-control)))))

; Each ordinary instruction consumes a prefix of operands and pushes its
; results above the retained suffix. Other control instructions have no
; such single-frame effect at their instruction boundary.
(defun wasm-instruction-stack-prefix (instruction)
  (let ((op (car instruction)))
    (case op
      ((:nop :local.tee :data.drop) '(0 . 0))
      ((:i32.const :i64.const :local.get :global.get :memory.size) '(0 . 1))
      ((:drop :local.set :global.set) '(1 . 0))
      (:memory.grow '(1 . 1))
      ((:select :select_t) '(3 . 1))
      ((:memory.copy :memory.fill :memory.init) '(3 . 0))
      (otherwise
       (let ((signature (wasm-find-integer-signature op *wasm-integer-opcode-groups*))
             (row (wasm-find-memory-mnemonic op *wasm-memory-opcodes*)))
         (cond (signature (if (consp (cdar signature)) '(2 . 1) '(1 . 1)))
               ((eq (nth 4 row) :load) '(1 . 1))
               ((eq (nth 4 row) :store) '(2 . 0))
               (t nil)))))))

; Store, environment and growth policy updates preserve the frames and stop.
(local
 (defthm wasm-control-fields-of-ordinary-store-updates
   (let ((updated (wasm-state-with-store-value space index value machine))
         (environment (wasm-state-with-env env machine))
         (grown (wasm-state-with-growth growth machine)))
     (and (equal (wasm-state-frames updated) (wasm-state-frames machine))
          (equal (wasm-state-stop updated) (wasm-state-stop machine))
          (equal (wasm-state-frames environment) (wasm-state-frames machine))
          (equal (wasm-state-stop environment) (wasm-state-stop machine))
          (equal (wasm-state-frames grown) (wasm-state-frames machine))
          (equal (wasm-state-stop grown) (wasm-state-stop machine))))
   :hints (("Goal" :expand ((:free (record) (update-nth 3 record machine))
                            (update-nth 4 env machine)
                            (update-nth 5 growth machine))))))

; Installing a frame puts that frame at the head of the activation stack.
(local
 (defthm wasm-frame-list-after-replace
   (equal (wasm-state-frames (wasm-replace-frame frame machine))
          (cons frame (cdr (wasm-state-frames machine))))))

; Replacing just the locals preserves the frame's instruction and label context.
(local
 (defthm wasm-code-and-labels-after-local-update
   (let ((updated (wasm-frame-with-locals locals frame)))
     (and (equal (wasm-frame-code updated) (wasm-frame-code frame))
          (equal (wasm-frame-labels updated) (wasm-frame-labels frame))))))

; A stack continuation retains the current frame's recorded depth.
(local
 (defthm wasm-depth-after-stack-continuation
   (equal (wasm-frame-depth
           (car (wasm-state-frames (wasm-continue-with-stack stack frame machine))))
          (wasm-frame-depth frame))))

; A successful bulk-memory pop drops exactly three operand values.
(local
 (defthm wasm-pop-three-i32-tail
   (let ((popped (wasm-pop-values '(:i32 :i32 :i32) stack)))
     (implies (mv-nth 0 popped) (equal (mv-nth 2 popped) (cdddr stack))))
   :hints (("Goal" :in-theory (disable wasm-value-has-type-p)))))

; The no-op keeps the post-fetch frame as the running activation.
(local
 (defthm wasm-execute-control-for-nop
   (implies (equal (car instruction) :nop)
            (equal (wasm-execute-control instruction frame machine)
                   (wasm-replace-frame frame machine)))
   :hints (("Goal" :in-theory (disable wasm-replace-frame)))))

; A continuing instruction from the ordinary families keeps its stack suffix,
; label context and caller frames. Only local.set and local.tee write locals.
(defthmd wasm-execute-ordinary-frame-effect
  (let* ((prefix (wasm-instruction-stack-prefix instruction))
         (after (wasm-execute-instruction instruction frame machine))
         (current (car (wasm-state-frames after)))
         (op (car instruction))
         (stack (wasm-frame-stack frame))
         (locals (wasm-frame-locals frame)))
    (implies (and prefix (not (wasm-state-stop after)))
             (and
              (equal (nthcdr (cdr prefix) (wasm-frame-stack current))
                     (nthcdr (car prefix) stack))
              (equal (wasm-frame-locals current)
                     (if (member-eq op '(:local.set :local.tee))
                         (wasm-local-write (cadr instruction) (car stack) locals)
                       locals))
              (equal (wasm-frame-code current) (wasm-frame-code frame))
              (equal (wasm-frame-labels current) (wasm-frame-labels frame))
              (equal (wasm-frame-depth current) (wasm-frame-depth frame))
              (equal (cdr (wasm-state-frames after)) (cdr (wasm-state-frames machine))))))
  :hints (("Goal"
           :in-theory (disable wasm-state-stop wasm-state-frames wasm-state-with-stop
                               wasm-replace-frame wasm-continue-with-stack
                               wasm-frame-locals wasm-frame-stack wasm-frame-code
                               wasm-frame-labels wasm-frame-depth wasm-frame-with-locals
                               wasm-value-has-type-p wasm-make-value wasm-local-read
                               wasm-local-write wasm-integer-binary wasm-integer-unary
                               wasm-signed-load-p wasm-memory-in-bounds-p
                               wasm-state-memory wasm-memory-read wasm-memory-write
                               wasm-memory-grow wasm-memory-may-grow-p wasm-bulk-write
                               wasm-state-with-store-value wasm-state-with-growth
                               wasm-pop-values wasm-execute-control ash))))

; Administrative completion leaves an already stopped machine alone.
(local
 (defthm wasm-ready-of-stopped-machine
   (implies (wasm-state-stop machine)
            (equal (wasm-ready machine) machine))))

; Ordinary execution with pending code needs no administrative completion.
(local
 (defthm wasm-ready-of-ordinary-execution-with-code
   (let ((after (wasm-execute-instruction instruction frame machine)))
     (implies (and (wasm-instruction-stack-prefix instruction) (consp (wasm-frame-code frame)))
              (equal (wasm-ready after) after)))
   :hints (("Goal" :use wasm-execute-ordinary-frame-effect
                   :in-theory (disable wasm-execute-instruction wasm-instruction-stack-prefix
                                       wasm-frame-code wasm-ready wasm-state-frames
                                       wasm-state-stop wasm-local-write wasm-frame-locals
                                       wasm-frame-stack wasm-frame-labels wasm-frame-depth
                                       member-equal)))))

; A control update installs its code, labels and operands in the same frame.
(local
 (defthm wasm-fields-of-frame-with-control
   (let ((new (wasm-frame-with-control code stack labels frame)))
     (and (equal (wasm-frame-locals new) (wasm-frame-locals frame))
          (equal (wasm-frame-labels new) labels)
          (equal (wasm-frame-code new) code)
          (equal (wasm-frame-stack new) stack)))))

; A pending continuation for an ordinary instruction needs no further close.
(local
 (defthm wasm-step-with-ordinary-successor
   (let* ((frame (car (wasm-state-frames machine)))
          (code (wasm-frame-code frame))
          (instruction (car code)))
     (implies (and (not (wasm-state-stop machine)) (consp code) (consp (cdr code))
                   (wasm-instruction-stack-prefix instruction))
              (equal (wasm-step machine)
                     (wasm-execute-instruction
                      instruction
                      (wasm-frame-with-control (cdr code) (wasm-frame-stack frame)
                                               (wasm-frame-labels frame) frame)
                      machine))))
   :hints (("Goal" :in-theory (e/d (wasm-step-with-code)
                                   (wasm-step wasm-ready wasm-execute-instruction
                                    wasm-instruction-stack-prefix wasm-state-stop
                                    wasm-state-frames wasm-frame-code wasm-frame-with-control))))))

; At an ordinary instruction boundary the unconsumed operand stack and all
; caller frames are retained. The active locals record reflects only an
; explicit local assignment. The pending code premise keeps this frame live.
(defthmd wasm-step-ordinary-frame-effect
  (let* ((frames (wasm-state-frames machine))
         (frame (car frames))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (prefix (wasm-instruction-stack-prefix instruction))
         (stack (wasm-frame-stack frame))
         (locals (wasm-frame-locals frame))
         (after (wasm-step machine))
         (current (car (wasm-state-frames after))))
    (implies (and (not (wasm-state-stop machine)) (consp code) (consp (cdr code))
                  prefix (not (wasm-state-stop after)))
             (and
              (equal (nthcdr (cdr prefix) (wasm-frame-stack current))
                     (nthcdr (car prefix) stack))
              (equal (wasm-frame-locals current)
                     (if (member-eq (car instruction) '(:local.set :local.tee))
                         (wasm-local-write (cadr instruction) (car stack) locals)
                       locals))
              (equal (wasm-frame-code current) (cdr code))
              (equal (wasm-frame-labels current) (wasm-frame-labels frame))
              (equal (wasm-frame-depth current) (wasm-frame-depth frame))
              (equal (cdr (wasm-state-frames after)) (cdr frames)))))
  :hints (("Goal"
           :use ((:instance wasm-execute-ordinary-frame-effect
                            (instruction (car (wasm-frame-code (car (wasm-state-frames machine)))))
                            (frame (let* ((current (car (wasm-state-frames machine)))
                                          (code (wasm-frame-code current)))
                                     (wasm-frame-with-control (cdr code) (wasm-frame-stack current)
                                                              (wasm-frame-labels current) current)))))
           :in-theory (disable wasm-step wasm-ready wasm-execute-instruction
                               wasm-instruction-stack-prefix wasm-state-stop wasm-state-frames
                               wasm-frame-code wasm-frame-stack wasm-frame-labels
                               wasm-frame-locals wasm-frame-depth wasm-frame-with-control
                               wasm-local-write nthcdr))))

; A store update changes the selected index space by a single vector write.
(defthmd wasm-state-store-space-of-update
  (equal (nth query (wasm-state-store (wasm-state-with-store-value space index value machine)))
         (if (equal (nfix query) (nfix space))
             (wasm-vector-put index value (nth query (wasm-state-store machine)))
           (nth query (wasm-state-store machine))))
  :hints (("Goal" :in-theory (disable wasm-vector-put))))

; The sizes and tree capacities of the index spaces survive a store update.
(defthmd wasm-state-store-space-shape-of-update
  (let ((after (nth query (wasm-state-store (wasm-state-with-store-value space index value machine))))
        (before (nth query (wasm-state-store machine))))
    (and (equal (wasm-vector-size after) (wasm-vector-size before))
         (equal (wasm-vector-fits-p after) (wasm-vector-fits-p before))))
  :hints (("Goal" :in-theory (e/d (wasm-state-store-space-of-update)
                                  (wasm-state-store wasm-state-with-store-value wasm-vector-put
                                   wasm-vector-size wasm-vector-fits-p)))))

; A typed global assignment writes just the selected global instance.
(defthmd wasm-step-global-set-store
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (index (cadr instruction))
         (global (wasm-state-global index machine))
         (value (car (wasm-frame-stack frame)))
         (type (wasm-value-type (wasm-global-value global))))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (equal (car instruction) :global.set)
                  global (wasm-global-mutable-p global) (wasm-value-has-type-p type value))
             (equal (wasm-state-store (wasm-step machine))
                    (wasm-state-store
                     (wasm-state-with-global index (wasm-global-with-value value global) machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-store-from-execution)
                           (wasm-step wasm-state-store wasm-state-frames
                            wasm-state-global wasm-state-stop wasm-frame-code wasm-frame-stack
                            wasm-frame-with-control wasm-continue-with-stack wasm-state-with-global
                            wasm-value-has-type-p)))))

; Data drop clears only the selected data instance's byte sequence.
(defthmd wasm-step-data-drop-store
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (index (cadr instruction)))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (equal (car instruction) :data.drop)
                  (wasm-state-data-index-p index machine))
             (equal (wasm-state-store (wasm-step machine))
                    (wasm-state-store (wasm-state-drop-data index machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-store-from-execution)
                           (wasm-step wasm-state-stop wasm-state-store wasm-frame-code
                            wasm-state-data-index-p wasm-state-drop-data wasm-replace-frame)))))

; An in-bounds integer store modifies the one selected memory instance.
; Its write starts at the unbounded sum of the address and decoded offset.
(defthmd wasm-step-integer-store-writes-memory
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (row (wasm-find-memory-mnemonic (car instruction) *wasm-memory-opcodes*))
         (index (cadddr instruction))
         (width (ash 1 (cadddr row)))
         (offset (caddr instruction))
         (memory (wasm-state-memory index machine))
         (stack (wasm-frame-stack frame))
         (value (car stack))
         (address (cadr stack))
         (effective (+ offset (wasm-value-bits address))))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  row (equal (nth 4 row) :store) memory (natp offset)
                  (wasm-value-has-type-p :i32 address)
                  (wasm-value-has-type-p (caddr row) value)
                  (wasm-memory-in-bounds-p effective width memory))
             (equal (wasm-state-store (wasm-step machine))
                    (wasm-state-store
                     (wasm-state-with-memory
                      index (wasm-memory-write effective width (wasm-value-bits value) memory)
                      machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-store-from-execution wasm-execute-memory-access-from-registry
                            wasm-execute-integer-store-effect)
                           (wasm-step wasm-execute-instruction wasm-find-memory-mnemonic
                            wasm-execute-memory-access wasm-state-store wasm-state-stop
                            wasm-frame-code wasm-frame-stack wasm-frame-with-control
                            wasm-state-memory wasm-memory-in-bounds-p wasm-memory-write
                            wasm-value-has-type-p wasm-continue-with-stack
                            wasm-state-with-memory ash)))))

; The growth policy is separate from the store.
(local
 (defthm wasm-store-of-growth-policy-update
   (equal (wasm-state-store (wasm-state-with-growth growth machine))
          (wasm-state-store machine))))

; A selected store update depends only on the prior store.
(local
 (defthm wasm-store-after-store-value-update
   (let* ((store (wasm-state-store machine))
          (vector (nth space store)))
     (equal (wasm-state-store (wasm-state-with-store-value space index value machine))
            (update-nth space (wasm-vector-put index value vector) store)))
   :hints (("Goal" :in-theory (disable wasm-vector-put)))))

; A typed memory.grow updates just its selected memory according to the
; current allocation decision. An unsuccessful growth retains its bytes.
(defthmd wasm-step-memory-grow-store
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (index (cadr instruction))
         (memory (wasm-state-memory index machine))
         (operand (car (wasm-frame-stack frame)))
         (growth (wasm-state-growth machine))
         (allowed (equal (if (consp growth) (car growth) growth) t))
         (effect (wasm-memory-grow (wasm-value-bits operand) allowed memory)))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (equal (car instruction) :memory.grow)
                  memory (wasm-value-has-type-p :i32 operand))
             (equal (wasm-state-store (wasm-step machine))
                    (wasm-state-store (wasm-state-with-memory index (mv-nth 1 effect) machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-store-from-execution)
                           (wasm-step wasm-state-store wasm-state-stop wasm-frame-code
                            wasm-frame-stack wasm-frame-with-control wasm-state-memory
                            wasm-memory-grow wasm-memory-may-grow-p wasm-state-with-growth
                            wasm-state-with-store-value wasm-vector-put
                            wasm-value-has-type-p wasm-continue-with-stack)))))

; A completed bulk memory instruction changes just its destination memory.
(defthmd wasm-step-bulk-memory-store
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (op (car instruction))
         (first (cadr instruction))
         (second (caddr instruction))
         (index (if (eq op :memory.init) second first))
         (memory (wasm-state-memory index machine))
         (popped (wasm-pop-values '(:i32 :i32 :i32) (wasm-frame-stack frame)))
         (operands (mv-nth 1 popped))
         (effect (wasm-bulk-write op first second (wasm-value-bits (car operands))
                                  (wasm-value-bits (cadr operands))
                                  (wasm-value-bits (caddr operands)) memory machine)))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (member-eq op '(:memory.init :memory.copy :memory.fill))
                  (mv-nth 0 popped) memory (not (mv-nth 0 effect)))
             (equal (wasm-state-store (wasm-step machine))
                    (wasm-state-store (wasm-state-with-memory index (mv-nth 1 effect) machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-store-from-execution)
                           (wasm-step wasm-state-store wasm-state-stop wasm-frame-code
                            wasm-frame-stack wasm-frame-with-control wasm-state-memory
                            wasm-state-with-memory wasm-pop-values wasm-bulk-write
                            wasm-continue-with-stack)))))

; Environment changes are independent of the store.
(local
 (defthm wasm-store-of-environment-update
   (equal (wasm-state-store (wasm-state-with-env env machine))
          (wasm-state-store machine))))

; A WASI call designates one memory instance. Its result gives the bytes
; in that instance after the call.
(defund wasm-wasi-store-after-call (name arguments machine)
  (let* ((env (wasm-state-env machine))
         (index (wasm-wasi-env-memory-index env))
         (memory (wasm-state-memory index machine)))
    (mv-let (stop results updated next-env)
        (wasm-wasi-call name (wasm-host-argument-bits arguments nil)
                        memory (wasm-memory-byte-limit memory) env)
      (declare (ignore stop results next-env))
      (if memory
          (wasm-state-store (wasm-state-with-memory index updated machine))
        (wasm-state-store machine)))))

; The host call's store effect is independent of the caller's continuation.
(defthmd wasm-execute-host-call-store-effect
  (equal (wasm-state-store (wasm-execute-host-call name arguments results frame machine))
         (wasm-wasi-store-after-call name arguments machine))
  :hints (("Goal" :in-theory (e/d (wasm-wasi-store-after-call)
                                  (wasm-wasi-call wasm-host-result-values wasm-values-have-types-p
                                   wasm-state-store wasm-state-env wasm-state-memory
                                   wasm-state-with-memory wasm-state-with-env
                                   wasm-continue-with-stack wasm-state-with-stop)))))

; Only calls to imports with matching arguments can write the store.
(defund wasm-store-after-call (index stack machine)
  (let* ((function (wasm-state-function index machine))
         (signature (wasm-runtime-function-signature function))
         (name (wasm-runtime-function-host-name function)))
    (if (and function name)
        (mv-let (ok arguments rest)
            (wasm-pop-values (car signature) stack)
          (declare (ignore rest))
          (if ok
              (wasm-wasi-store-after-call name arguments machine)
            (wasm-state-store machine)))
      (wasm-state-store machine))))

; Entering a guest activation has no store writes of its own.
(defthmd wasm-store-after-call-of-defined-target
  (implies (not (wasm-runtime-function-host-name (wasm-state-function index machine)))
           (equal (wasm-store-after-call index stack machine) (wasm-state-store machine)))
  :hints (("Goal" :in-theory (e/d (wasm-store-after-call)
                                  (wasm-state-function wasm-runtime-function-host-name
                                   wasm-pop-values wasm-state-store)))))

; The caller's remaining code, labels and locals do not change its call's
; store effect.
(defthmd wasm-execute-call-store-effect
  (equal (wasm-state-store (wasm-execute-call index frame machine))
         (wasm-store-after-call index (wasm-frame-stack frame) machine))
  :hints (("Goal" :in-theory (e/d (wasm-store-after-call wasm-execute-host-call-store-effect)
                                  (wasm-state-store wasm-state-function wasm-runtime-function-signature
                                   wasm-runtime-function-host-name wasm-frame-stack wasm-pop-values
                                   wasm-execute-host-call wasm-state-with-frames wasm-state-with-stop
                                   wasm-call-frame-available-p wasm-activation wasm-frame-with-depth)))))

; The store after a direct call is given by the selected target and stack.
(defthmd wasm-step-direct-call-store-effect
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code)))
    (implies (and (not (wasm-state-stop machine)) (consp code) (eq (car instruction) :call))
             (equal (wasm-state-store (wasm-step machine))
                    (wasm-store-after-call (cadr instruction) (wasm-frame-stack frame) machine))))
  :hints (("Goal" :in-theory (e/d (wasm-step-store-from-execution wasm-execute-call-store-effect)
                                  (wasm-step wasm-execute-call wasm-state-store wasm-state-stop
                                   wasm-state-frames wasm-frame-code wasm-frame-stack
                                   wasm-frame-with-control)))))

; An indirect call with a matching table entry writes exactly as a
; direct call to that entry with its selector already consumed.
(defthmd wasm-step-indirect-call-store-effect
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (stack (wasm-frame-stack frame))
         (selector (car stack))
         (signature (wasm-state-type (cadr instruction) machine))
         (table (wasm-state-table (caddr instruction) machine))
         (slot (wasm-value-bits selector))
         (index (wasm-table-function slot table))
         (function (wasm-state-function index machine)))
    (implies (and (not (wasm-state-stop machine)) (consp code) (eq (car instruction) :call_indirect)
                  signature table (wasm-value-has-type-p :i32 selector)
                  (< slot (wasm-table-size table)) index function
                  (equal (wasm-runtime-function-signature function) signature))
             (equal (wasm-state-store (wasm-step machine))
                    (wasm-store-after-call index (cdr stack) machine))))
  :hints (("Goal" :in-theory (e/d (wasm-step-store-from-execution wasm-execute-call-store-effect
                                    wasm-indirect-call-with-matching-entry)
                                   (wasm-step wasm-execute-call wasm-execute-call-indirect
                                    wasm-state-store wasm-state-stop wasm-state-frames
                                    wasm-frame-code wasm-frame-stack wasm-frame-with-control
                                    wasm-frame-with-stack wasm-state-type wasm-state-table
                                    wasm-state-function wasm-table-function wasm-table-size
                                    wasm-value-bits wasm-value-has-type-p
                                    wasm-runtime-function-signature)))))

; This recognizes a Core instruction trap, distinct from an embedding stop.
(defun wasm-state-trapped-p (machine)
  (equal (car (wasm-state-stop machine)) :trap))

(local
 (defthm wasm-unstopped-state-is-nontrapping
   (implies (not (wasm-state-stop machine))
            (not (wasm-state-trapped-p machine)))
   :hints (("Goal" :in-theory (disable wasm-state-stop)))))

; These transitions identify the trap indicator independently of frame
; continuation and store contents.
(local
 (defthm wasm-trap-indicator-of-updates
   (and (equal (wasm-state-trapped-p (wasm-state-with-stop stop machine))
               (equal (car stop) :trap))
        (equal (wasm-state-trapped-p (wasm-continue-with-stack stack frame machine))
               (wasm-state-trapped-p machine))
        (equal (wasm-state-trapped-p (wasm-replace-frame frame machine))
               (wasm-state-trapped-p machine))
        (equal (wasm-state-trapped-p (wasm-state-with-store-value space index value machine))
               (wasm-state-trapped-p machine))
        (equal (wasm-state-trapped-p (wasm-state-with-frames frames machine))
               (wasm-state-trapped-p machine))
        (equal (wasm-state-trapped-p (wasm-state-with-env env machine))
               (wasm-state-trapped-p machine))
        (equal (wasm-state-trapped-p (wasm-state-with-growth growth machine))
               (wasm-state-trapped-p machine)))
   :hints (("Goal" :in-theory (disable wasm-vector-put wasm-state-store)))))

; Administrative completion preserves whether the instruction trapped.
(defthmd wasm-ready-trap-indicator
  (equal (wasm-state-trapped-p (wasm-ready machine))
         (wasm-state-trapped-p machine))
  :hints (("Goal" :in-theory (disable wasm-close-frames))))

; Administrative completion preserves the trap indicator of the instruction.
(defthmd wasm-step-trap-from-execution
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (after (wasm-execute-instruction
                 (car code)
                 (wasm-frame-with-control (cdr code) (wasm-frame-stack frame)
                                          (wasm-frame-labels frame) frame)
                 machine)))
    (implies (and (not (wasm-state-stop machine)) (consp code))
             (equal (wasm-state-trapped-p (wasm-step machine))
                    (wasm-state-trapped-p after))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-with-code wasm-ready-trap-indicator)
                           (wasm-step wasm-ready wasm-execute-instruction wasm-state-stop
                            wasm-state-trapped-p wasm-frame-code wasm-frame-with-control
                            wasm-state-frames)))))

; This tests the two partial integer operations of the Core numeric rules.
; A zero divisor is undefined for division and remainder. The signed
; overflow case is undefined only for the quotient.
(defun wasm-binary-arithmetic-trap-p (op left right)
  (and (member-eq op '(:i32.div_s :i32.div_u :i32.rem_s :i32.rem_u
                       :i64.div_s :i64.div_u :i64.rem_s :i64.rem_u))
       (let* ((width (wasm-value-width (wasm-value-type left)))
              (signedp (member-eq op '(:i32.div_s :i32.rem_s :i64.div_s :i64.rem_s)))
              (dividend (wasm-value-bits left))
              (divisor (wasm-value-bits right))
              (divisor (if signedp (bits-s width divisor) divisor)))
         (or (equal divisor 0)
             (and (member-eq op '(:i32.div_s :i64.div_s))
                  (equal (bits-s width dividend) (- (ash 1 (1- width))))
                  (equal divisor -1))))))

; The predicate gives exactly the architectural trap cases of a binary opcode.
(defthmd wasm-integer-binary-trap-condition
  (equal (equal (car (mv-nth 0 (wasm-integer-binary op left right))) :trap)
         (wasm-binary-arithmetic-trap-p op left right))
  :hints (("Goal" :in-theory (disable wasm-integer-binary-other wasm-unsigned-divrem
                                      wasm-value-width bits-s ash))))

; Integer execution is nontrapping outside the binary arithmetic exceptions.
(local
 (defthm wasm-execute-integer-nontrap
   (let* ((stack (wasm-frame-stack frame))
          (left (cadr stack))
          (right (car stack)))
     (implies (and (not (wasm-state-trapped-p machine))
                   (or (not (consp (cdar signature)))
                       (not (wasm-binary-arithmetic-trap-p op left right))))
              (not (wasm-state-trapped-p (wasm-execute-integer op signature frame machine)))))
   :hints (("Goal" :in-theory (e/d (wasm-integer-binary-trap-condition)
                                   (wasm-integer-unary wasm-integer-binary
                                    wasm-binary-arithmetic-trap-p wasm-value-has-type-p
                                    wasm-state-with-stop wasm-continue-with-stack
                                    wasm-state-stop))))))

; A registered integer step cannot trap when its dynamic arithmetic check holds.
(defthmd wasm-step-integer-cannot-trap
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (op (caar code))
         (signature (wasm-find-integer-signature op *wasm-integer-opcode-groups*))
         (stack (wasm-frame-stack frame)))
    (implies (and (not (wasm-state-stop machine)) (consp code) signature
                  (or (not (consp (cdar signature)))
                      (not (wasm-binary-arithmetic-trap-p op (cadr stack) (car stack)))))
             (not (wasm-state-trapped-p (wasm-step machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-trap-from-execution wasm-execute-integer-from-registry)
                           (wasm-step wasm-execute-instruction wasm-execute-integer
                            wasm-find-integer-signature wasm-binary-arithmetic-trap-p
                            wasm-state-stop wasm-state-trapped-p wasm-frame-code wasm-frame-stack
                            wasm-frame-with-control wasm-state-frames)))))

; An integer access inside the selected memory does not trap.
(local
 (defthm wasm-execute-in-bounds-access-nontrap
   (let* ((storep (eq (nth 4 row) :store))
          (stack (wasm-frame-stack frame))
          (operand (if storep (cadr stack) (car stack)))
          (size (ash 1 (cadddr row)))
          (effective (+ (caddr instruction) (wasm-value-bits operand)))
          (memory (wasm-state-memory (cadddr instruction) machine)))
     (implies (and (not (wasm-state-trapped-p machine))
                   (wasm-memory-in-bounds-p effective size memory))
              (not (wasm-state-trapped-p
                    (wasm-execute-memory-access instruction row frame machine)))))
   :hints (("Goal" :in-theory (disable wasm-state-memory wasm-memory-in-bounds-p
                                       wasm-memory-read wasm-memory-write wasm-state-with-store-value
                                       wasm-value-has-type-p wasm-make-value wasm-state-stop
                                       wasm-continue-with-stack wasm-state-with-stop ash)))))

; A decoded scalar access cannot trap when its full byte span is in bounds.
(defthmd wasm-step-integer-access-cannot-trap
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (row (wasm-find-memory-mnemonic (car instruction) *wasm-memory-opcodes*))
         (storep (eq (nth 4 row) :store))
         (stack (wasm-frame-stack frame))
         (operand (if storep (cadr stack) (car stack)))
         (size (ash 1 (cadddr row)))
         (effective (+ (caddr instruction) (wasm-value-bits operand)))
         (memory (wasm-state-memory (cadddr instruction) machine)))
    (implies (and (not (wasm-state-stop machine)) (consp code) row
                  (wasm-memory-in-bounds-p effective size memory))
             (not (wasm-state-trapped-p (wasm-step machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-trap-from-execution wasm-execute-memory-access-from-registry)
                           (wasm-step wasm-execute-instruction wasm-execute-memory-access
                            wasm-find-memory-mnemonic wasm-state-memory wasm-memory-in-bounds-p
                            wasm-state-stop wasm-state-trapped-p wasm-frame-code wasm-frame-stack
                            wasm-frame-with-control wasm-state-frames ash)))))

; Checking the complete memory and data spans discharges every bulk-memory
; trap condition. An empty range still checks its endpoint.
(defthmd wasm-bulk-write-in-bounds-returns
  (implies (and (wasm-memory-in-bounds-p destination count memory)
                (implies (equal op :memory.copy)
                         (wasm-memory-in-bounds-p source count (wasm-state-memory second machine)))
                (implies (equal op :memory.init)
                         (and (wasm-state-data-index-p first machine)
                              (<= (+ source count) (length (wasm-state-data first machine))))))
           (not (mv-nth 0 (wasm-bulk-write op first second destination source count memory machine))))
  :hints (("Goal" :in-theory (disable wasm-memory-copy wasm-memory-fill wasm-initialize-memory
                                      wasm-state-data wasm-state-data-index-p wasm-state-memory))))

; A bulk operation whose range checks succeed cannot trap in this step.
(defthmd wasm-step-bulk-memory-cannot-trap
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (op (car instruction))
         (first (cadr instruction))
         (second (caddr instruction))
         (index (if (eq op :memory.init) second first))
         (memory (wasm-state-memory index machine))
         (operands (mv-nth 1 (wasm-pop-values '(:i32 :i32 :i32) (wasm-frame-stack frame))))
         (destination (wasm-value-bits (car operands)))
         (source (wasm-value-bits (cadr operands)))
         (count (wasm-value-bits (caddr operands))))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (member-eq op '(:memory.init :memory.copy :memory.fill))
                  (not (mv-nth 0 (wasm-bulk-write op first second destination source count memory machine))))
             (not (wasm-state-trapped-p (wasm-step machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-trap-from-execution)
                           (wasm-step wasm-state-stop wasm-state-trapped-p wasm-frame-code wasm-frame-stack
                            wasm-frame-with-control wasm-state-frames wasm-state-memory
                            wasm-state-with-store-value wasm-bulk-write wasm-pop-values
                            wasm-state-with-stop wasm-continue-with-stack)))))

; Replacing a single frame preserves the stop indicator.
(local
 (defthm wasm-stop-of-replace-frame
   (equal (wasm-state-stop (wasm-replace-frame frame machine))
          (wasm-state-stop machine))))

; A structured entry has no dynamic trap of its own.
(local
 (defthm wasm-enter-label-nontrap
   (implies (not (wasm-state-trapped-p machine))
            (not (wasm-state-trapped-p (wasm-enter-label kind type body frame machine))))
   :hints (("Goal" :in-theory (disable wasm-pop-values wasm-runtime-block-signature
                                       wasm-replace-frame wasm-state-stop wasm-state-with-stop)))))

; A checked branch transfers operands and does not raise a Core trap.
(local
 (defthm wasm-branch-to-nontrap
   (implies (not (wasm-state-trapped-p machine))
            (not (wasm-state-trapped-p (wasm-branch-to labels frame machine))))
   :hints (("Goal" :in-theory (disable wasm-pop-values wasm-replace-frame
                                       wasm-state-stop wasm-state-with-stop)))))

; These mnemonics have no operand-dependent trap condition. In particular,
; memory.grow returns a sentinel if the embedding refuses its allocation.
(defconst *wasm-fixed-nontrapping-mnemonics*
  '(:nop :block :loop :if :br :br_if :br_table :return
    :drop :select :select_t :local.get :local.set :local.tee :global.get :global.set
    :memory.size :memory.grow :data.drop :i32.const :i64.const))

; The listed nontrapping instructions either continue or report a model
; invariant failure when they are supplied an invalid runtime context.
(local
 (defthm wasm-fixed-instruction-nontrap
   (implies (and (member-eq (car instruction) *wasm-fixed-nontrapping-mnemonics*)
                 (not (wasm-state-trapped-p machine)))
            (not (wasm-state-trapped-p (wasm-execute-instruction instruction frame machine))))
   :hints (("Goal"
            :in-theory (disable wasm-enter-label wasm-branch-to wasm-pop-values
                                wasm-function-label-suffix wasm-indexed-tail
                                wasm-state-function wasm-state-type wasm-state-memory
                                wasm-state-data-index-p wasm-state-global wasm-local-read
                                wasm-local-write wasm-state-with-store-value wasm-state-with-growth
                                wasm-memory-grow wasm-memory-may-grow-p wasm-make-value
                                wasm-value-has-type-p wasm-replace-frame
                                wasm-continue-with-stack wasm-state-stop wasm-state-with-stop
                                wasm-state-trapped-p
                                wasm-execute-call wasm-execute-call-indirect
                                wasm-execute-number-or-access wasm-execute-bulk-memory)))))

; A step of a listed control, parametric, variable or memory-size family
; cannot originate a Core trap.
(defthmd wasm-step-fixed-instruction-cannot-trap
  (let ((code (wasm-frame-code (car (wasm-state-frames machine)))))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (member-eq (caar code) *wasm-fixed-nontrapping-mnemonics*))
             (not (wasm-state-trapped-p (wasm-step machine)))))
  :hints (("Goal"
           :in-theory (e/d (wasm-step-trap-from-execution)
                           (wasm-step wasm-execute-instruction wasm-state-stop wasm-state-trapped-p
                            wasm-frame-code wasm-frame-with-control wasm-state-frames)))))

; Invalid host vector spans are reported by a contractual stop.
(local
 (defthm wasm-wasi-vector-scan-does-not-trap
   (not (equal (car (mv-nth 0 (wasm-wasi-vectors table count memory limit reversed total))) :trap))
   :hints (("Goal" :induct (wasm-wasi-vectors table count memory limit reversed total)
                   :in-theory (disable wasm-memory-read wasm-wasi-span-p)))))

; The modeled WASI functions report results, exit or contractual stops.
(local
 (defthm wasm-wasi-adapter-does-not-trap
   (not (equal (car (mv-nth 0 (wasm-wasi-call name args memory limit env))) :trap))
   :hints (("Goal" :in-theory (disable wasm-wasi-vectors wasm-wasi-span-p
                                       wasm-wasi-i32-arguments-p wasm-wasi-fd-error
                                       wasm-wasi-transfer-overflow-p wasm-wasi-env-stdin
                                       wasm-wasi-write-vectors wasm-wasi-read-vectors
                                       wasm-memory-byte-limit wasm-memory-write)))))

; Executing the import adapter cannot originate an architectural trap.
(local
 (defthm wasm-execute-host-call-nontrap
   (implies (not (wasm-state-trapped-p machine))
            (not (wasm-state-trapped-p (wasm-execute-host-call name arguments results frame machine))))
   :hints (("Goal" :in-theory (disable wasm-state-trapped-p wasm-wasi-call
                                       wasm-host-result-values wasm-host-argument-bits
                                       wasm-values-have-types-p wasm-state-env wasm-state-memory
                                       wasm-state-with-stop wasm-state-with-store-value
                                       wasm-state-with-env wasm-continue-with-stack)))))

; A call activates its target or executes the modeled import. A defined
; target's instructions execute in later steps.
(local
 (defthm wasm-execute-call-nontrap
   (implies (not (wasm-state-trapped-p machine))
            (not (wasm-state-trapped-p (wasm-execute-call index frame machine))))
   :hints (("Goal" :in-theory (disable wasm-state-trapped-p wasm-state-with-stop
                                       wasm-execute-host-call wasm-state-with-frames
                                       wasm-runtime-function-signature wasm-runtime-function-host-name
                                       wasm-state-function wasm-pop-values wasm-frame-with-stack
                                       wasm-activation wasm-frame-with-depth
                                       wasm-call-frame-available-p wasm-state-call-depth)))))

; The step that makes a direct call cannot originate a Core trap.
(defthmd wasm-step-direct-call-cannot-trap
  (let ((code (wasm-frame-code (car (wasm-state-frames machine)))))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (eq (caar code) :call))
             (not (wasm-state-trapped-p (wasm-step machine)))))
  :hints (("Goal" :in-theory (e/d (wasm-step-trap-from-execution)
                                  (wasm-step wasm-execute-call wasm-state-trapped-p
                                   wasm-state-stop wasm-state-frames wasm-frame-code
                                   wasm-frame-with-control)))))

; An in-range indirect target of the required type cannot make the call
; instruction itself trap. A resource stop is a separate outcome.
(defthmd wasm-step-indirect-call-cannot-trap
  (let* ((frame (car (wasm-state-frames machine)))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (signature (wasm-state-type (cadr instruction) machine))
         (table (wasm-state-table (caddr instruction) machine))
         (selector (car (wasm-frame-stack frame)))
         (slot (wasm-value-bits selector))
         (index (wasm-table-function slot table))
         (function (wasm-state-function index machine)))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (eq (car instruction) :call_indirect)
                  signature table (wasm-value-has-type-p :i32 selector)
                  (< slot (wasm-table-size table)) index function
                  (equal (wasm-runtime-function-signature function) signature))
             (not (wasm-state-trapped-p (wasm-step machine)))))
  :hints (("Goal" :in-theory (e/d (wasm-step-trap-from-execution
                                    wasm-indirect-call-with-matching-entry)
                                   (wasm-step wasm-execute-call wasm-execute-call-indirect
                                    wasm-state-trapped-p wasm-state-stop wasm-state-frames
                                    wasm-frame-code wasm-frame-stack wasm-frame-with-control
                                    wasm-frame-with-stack wasm-state-type wasm-state-table
                                    wasm-state-function wasm-table-function wasm-table-size
                                    wasm-value-bits wasm-value-has-type-p
                                    wasm-runtime-function-signature)))))

(local (include-book "arithmetic-5/top" :dir :system))

; Initializing a data segment preserves the tree outside the destination.
(local
 (defthm wasm-memory-tree-byte-outside-initialization
   (implies (and (natp address) (natp destination) (natp count)
                 (< address *wasm-index-limit*)
                 (<= (+ destination count) *wasm-index-limit*)
                 (or (< address destination) (<= (+ destination count) address)))
            (equal (wasm-memory-tree-byte address (wasm-initialize-tree destination count bytes tree))
                   (wasm-memory-tree-byte address tree)))
   :hints (("Goal" :induct (wasm-initialize-tree destination count bytes tree)
                   :in-theory (disable wasm-memory-tree-byte wasm-memory-tree-put)))))

; The one-byte read at an accessible address is the sparse tree byte.
(local
 (defthm wasm-one-byte-read-loop
   (equal (wasm-memory-read-loop address 1 0 0 tree)
          (wasm-memory-tree-byte address tree))
   :hints (("Goal" :expand ((wasm-memory-read-loop address 1 0 0 tree))
                   :in-theory (disable wasm-memory-tree-byte)))))

(local
 (defthm wasm-memory-one-byte-view
   (implies (wasm-memory-in-bounds-p address 1 memory)
            (equal (wasm-memory-read address 1 memory)
                   (wasm-memory-tree-byte address (wasm-memory-tree memory))))
   :hints (("Goal" :in-theory (disable wasm-memory-tree-byte wasm-memory-read-loop
                                       wasm-memory-in-bounds-p wasm-memory-tree)))))

; Initializing a data segment preserves every accessible byte outside its span.
(defthmd wasm-memory-read-byte-outside-initialization
  (implies (and (<= (wasm-memory-byte-limit memory) *wasm-index-limit*)
                (wasm-memory-in-bounds-p address 1 memory)
                (wasm-memory-in-bounds-p destination count memory)
                (or (< address destination) (<= (+ destination count) address)))
           (equal (wasm-memory-read address 1 (wasm-initialize-memory destination source count bytes memory))
                  (wasm-memory-read address 1 memory)))
  :hints (("Goal" :in-theory (disable wasm-memory-tree-byte wasm-memory-read
                                      wasm-initialize-tree wasm-indexed-tail))))

; The bulk memory result differs only within the checked destination span.
; The excluded bytes are independent of the source memory and its aliasing.
(defthmd wasm-bulk-write-preserves-byte-outside-destination
  (let ((updated (mv-nth 1 (wasm-bulk-write op first second destination source count memory machine))))
    (implies (and (<= (wasm-memory-byte-limit memory) *wasm-index-limit*)
                  (implies (eq op :memory.copy)
                           (<= (wasm-memory-byte-limit (wasm-state-memory second machine)) *wasm-index-limit*))
                  (not (mv-nth 0 (wasm-bulk-write op first second destination source count memory machine)))
                  (wasm-memory-in-bounds-p address 1 memory)
                  (or (< address destination) (<= (+ destination count) address)))
             (equal (wasm-memory-read address 1 updated) (wasm-memory-read address 1 memory))))
  :hints (("Goal" :in-theory (e/d (wasm-memory-read-byte-outside-initialization)
                                  (wasm-state-memory wasm-state-data
                                   wasm-memory-fill wasm-memory-copy wasm-initialize-memory
                                   wasm-memory-read wasm-memory-in-bounds-p wasm-memory-byte-limit)))))

; A memory instance and a global instance depend only on the store.
(defthm wasm-store-equality-preserves-memory-and-global-reads
  (implies (equal (wasm-state-store after) (wasm-state-store before))
           (and (equal (wasm-state-memory memory-index after) (wasm-state-memory memory-index before))
                (equal (wasm-state-global global-index after) (wasm-state-global global-index before))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable wasm-state-store wasm-vector-ref))))

; A designated memory update leaves the same byte in every other memory.
; Within the designated memory, it leaves each byte that agrees with the
; input memory at that address.
(defthm wasm-read-byte-preserved-by-single-memory-update
  (let* ((memories (nth 4 (wasm-state-store before)))
         (original (wasm-state-memory index before))
         (updated (wasm-state-with-memory destination new-memory before)))
    (implies (and (equal (wasm-state-store after) (wasm-state-store updated))
                  (wasm-vector-fits-p memories) (wasm-vector-index-p destination memories)
                  (implies (equal index destination)
                           (equal (wasm-memory-read address 1 new-memory)
                                  (wasm-memory-read address 1 original))))
             (equal (wasm-memory-read address 1 (wasm-state-memory index after))
                    (wasm-memory-read address 1 original))))
  :rule-classes nil
  :hints (("Goal" :cases ((equal index destination))
                  :use ((:instance wasm-store-equality-preserves-memory-and-global-reads
                                   (before (wasm-state-with-memory destination new-memory before))
                                   (memory-index index) (global-index 0)))
                  :in-theory (disable wasm-state-store wasm-state-memory wasm-state-global
                                      wasm-state-with-memory wasm-vector-fits-p wasm-vector-index-p
                                      wasm-memory-read wasm-memory-one-byte-view))))

; Depth one denotes the oldest activation. A depth remains stable while
; newer activations are entered or complete.
(defun wasm-frame-at-depth (depth frames)
  (if (and (posp depth) (<= depth (len frames)))
      (nth (- (len frames) depth) frames)
    nil))

; Adding an activation preserves the depths of the older frames.
(defthm wasm-frame-at-depth-of-cons
  (equal (wasm-frame-at-depth depth (cons frame frames))
         (if (equal depth (1+ (len frames)))
             frame
           (wasm-frame-at-depth depth frames))))

; Completion can discard frames and does not allocate an activation.
(local
 (defthm wasm-close-frames-length
   (<= (len (mv-nth 2 (wasm-close-frames frames))) (len frames))
   :rule-classes :linear
   :hints (("Goal" :induct (wasm-close-frames frames)
                   :in-theory (disable wasm-close-labels wasm-frame-with-stack
                                       wasm-frame-with-control)))))

; Setting the operand stack preserves a frame's indexed locals.
(local
 (defthm wasm-frame-locals-of-with-stack
   (equal (wasm-frame-locals (wasm-frame-with-stack stack frame))
          (wasm-frame-locals frame))))

; Completion keeps the locals of each surviving activation. Frames below
; the remaining active frame retain their operands, labels, and code too.
(defthmd wasm-close-frames-preserves-surviving-locals-and-callers
  (let* ((remaining (mv-nth 2 (wasm-close-frames frames)))
         (before (wasm-frame-at-depth depth frames))
         (after (wasm-frame-at-depth depth remaining)))
    (implies (and (posp depth) (<= depth (len remaining)))
             (and (equal (wasm-frame-locals after) (wasm-frame-locals before))
                  (implies (< depth (len remaining)) (equal after before)))))
  :hints (("Goal" :induct (wasm-close-frames frames)
                  :in-theory (disable wasm-close-labels wasm-frame-locals
                                      wasm-frame-at-depth wasm-frame-with-stack
                                      wasm-frame-with-control acl2::revappend-removal))))

; An administrative control update installs its list of frames.
(local
 (defthm wasm-state-control-fields-of-with-control
   (let ((after (wasm-state-with-control frames stop results machine)))
     (and (equal (wasm-state-frames after) frames)
          (equal (wasm-state-stop after) stop)))))

; Normalization preserves locals and the inactive frames of the survivor.
(defthmd wasm-ready-preserves-surviving-locals-and-callers
  (let* ((frames (wasm-state-frames machine))
         (remaining (wasm-state-frames (wasm-ready machine)))
         (before (wasm-frame-at-depth depth frames))
         (after (wasm-frame-at-depth depth remaining)))
    (implies (and (posp depth) (<= depth (len remaining)))
             (and (equal (wasm-frame-locals after) (wasm-frame-locals before))
                  (implies (< depth (len remaining)) (equal after before)))))
  :hints (("Goal" :in-theory (e/d (wasm-close-frames-preserves-surviving-locals-and-callers)
                                  (wasm-close-frames wasm-frame-at-depth wasm-frame-locals
                                   wasm-state-frames wasm-state-stop wasm-frame-code
                                   wasm-state-with-control)))))

; An instruction can replace the active activation or push one callee above
; it. Only an explicit local assignment may change the previous locals.
(local
 (defun wasm-instruction-frame-shape-p (after before locals assigned)
   (or (equal after before)
       (and (consp after) (equal (cdr after) (cdr before))
            (or (equal (wasm-frame-locals (car after)) locals)
                (equal (wasm-frame-locals (car after)) assigned)))
       (and (consp after) (consp (cdr after)) (equal (cddr after) (cdr before))
            (equal (wasm-frame-locals (cadr after)) locals)))))

; These are the primitive frame-list changes allowed during an instruction.
(local
 (defthm wasm-instruction-frame-shape-of-updates
   (and
    (wasm-instruction-frame-shape-p before before locals assigned)
    (implies (or (equal (wasm-frame-locals frame) locals)
                 (equal (wasm-frame-locals frame) assigned))
             (wasm-instruction-frame-shape-p (cons frame (cdr before)) before locals assigned))
    (implies (equal (wasm-frame-locals frame) locals)
             (wasm-instruction-frame-shape-p (list* callee frame (cdr before))
                                              before locals assigned)))
   :hints (("Goal" :in-theory (disable wasm-frame-locals)))))

; Installing a stack is a replacement of the innermost frame.
(local
 (defthm wasm-frames-of-stack-continuation
   (equal (wasm-state-frames (wasm-continue-with-stack stack frame machine))
          (cons (wasm-frame-with-stack stack frame) (cdr (wasm-state-frames machine))))))

; Calling a host import can advance the caller or stop with its old frames.
(local
 (defthm wasm-host-call-frame-shape
   (implies (equal (wasm-frame-locals frame) locals)
            (wasm-instruction-frame-shape-p
             (wasm-state-frames (wasm-execute-host-call name arguments results frame machine))
             (wasm-state-frames machine) locals assigned))
   :hints (("Goal" :in-theory (disable wasm-instruction-frame-shape-p wasm-wasi-call
                                       wasm-replace-frame wasm-continue-with-stack
                                       wasm-host-argument-bits wasm-host-result-values
                                       wasm-values-have-types-p wasm-frame-with-stack wasm-frame-locals
                                       wasm-state-frames wasm-state-env wasm-state-memory
                                       wasm-state-with-store-value wasm-state-with-env wasm-state-with-stop)))))

; A defined call changes the number of live activations by at most one.
(local
 (defthm wasm-call-frame-shape
   (implies (equal (wasm-frame-locals frame) locals)
            (wasm-instruction-frame-shape-p
             (wasm-state-frames (wasm-execute-call index frame machine))
             (wasm-state-frames machine) locals assigned))
   :hints (("Goal" :in-theory (disable wasm-instruction-frame-shape-p wasm-execute-host-call
                                       wasm-state-frames wasm-state-with-frames wasm-state-with-stop
                                       wasm-state-function wasm-runtime-function-signature
                                       wasm-runtime-function-host-name wasm-pop-values
                                       wasm-frame-with-stack wasm-frame-locals wasm-activation
                                       wasm-frame-with-depth wasm-state-call-depth
                                       wasm-call-frame-available-p)))))

; Control instructions and labels retain the saved caller frames and locals.
(local
 (defthm wasm-control-frame-shape
   (wasm-instruction-frame-shape-p
    (wasm-state-frames (wasm-execute-control instruction frame machine))
    (wasm-state-frames machine) (wasm-frame-locals frame) assigned)
   :hints (("Goal" :in-theory (disable wasm-instruction-frame-shape-p wasm-pop-values
                                       wasm-execute-call wasm-runtime-block-signature
                                       wasm-state-type wasm-state-table wasm-state-function
                                       wasm-runtime-function-signature wasm-table-function wasm-table-size
                                       wasm-frame-with-control wasm-frame-with-stack wasm-frame-locals
                                       wasm-frame-labels wasm-frame-code wasm-frame-stack
                                       wasm-state-frames wasm-state-with-stop wasm-replace-frame
                                       wasm-value-bits wasm-value-has-type-p wasm-indexed-tail
                                       wasm-function-label-suffix)))))

; The raw instruction transition can change existing locals only through
; the one indexed write performed by a local assignment.
(local
 (defthm wasm-execution-frame-shape
   (let* ((locals (wasm-frame-locals frame))
          (assigned (if (member-eq (car instruction) '(:local.set :local.tee))
                        (wasm-local-write (cadr instruction) (car (wasm-frame-stack frame)) locals)
                      locals)))
     (wasm-instruction-frame-shape-p
      (wasm-state-frames (wasm-execute-instruction instruction frame machine))
      (wasm-state-frames machine) locals assigned))
   :hints (("Goal" :in-theory (disable wasm-instruction-frame-shape-p wasm-execute-control
                                       wasm-execute-integer-from-registry wasm-execute-memory-access-from-registry
                                       wasm-find-integer-signature wasm-find-memory-mnemonic
                                       wasm-memory-grow wasm-memory-may-grow-p wasm-memory-in-bounds-p
                                       wasm-memory-read wasm-memory-write wasm-memory-byte-limit
                                       wasm-state-function wasm-state-memory wasm-state-global
                                       wasm-state-data-index-p wasm-state-with-store-value wasm-state-with-growth
                                       wasm-state-with-stop wasm-state-frames wasm-frame-locals
                                       wasm-frame-with-locals wasm-frame-with-stack wasm-frame-stack
                                       wasm-value-has-type-p wasm-make-value wasm-local-read wasm-local-write
                                       wasm-continue-with-stack wasm-replace-frame
                                       wasm-pop-values wasm-bulk-write wasm-integer-unary wasm-integer-binary ash)))))

; The last depth is the active frame, and smaller depths belong to callers.
(local
 (defthmd wasm-frame-at-depth-in-original-stack
   (implies (and (posp depth) (<= depth (len frames)))
            (equal (wasm-frame-at-depth depth frames)
                   (if (equal depth (len frames))
                       (car frames)
                     (wasm-frame-at-depth depth (cdr frames)))))))

; The original active frame is the frame at the original stack length.
(local
 (defthm wasm-frame-at-active-depth
   (implies (< 0 (len frames))
            (equal (wasm-frame-at-depth (len frames) frames) (car frames)))
   :hints (("Goal" :in-theory (disable wasm-frame-at-depth)
                   :use ((:instance wasm-frame-at-depth-in-original-stack (depth (len frames))))))))

; Frame-list changes preserve every suspended caller and allow the one
; possible locals update only at the original active depth.
(local
 (defthm wasm-instruction-frame-shape-footprints
   (let* ((previous (wasm-frame-at-depth depth before))
          (current (wasm-frame-at-depth depth after))
          (old-locals (wasm-frame-locals previous))
          (new-locals (wasm-frame-locals current)))
     (implies (and (posp depth) (<= depth (len before))
                   (equal (wasm-frame-locals (car before)) locals)
                   (wasm-instruction-frame-shape-p after before locals assigned))
              (and (or (equal new-locals old-locals)
                       (and (equal depth (len before)) (equal new-locals assigned)))
                   (implies (< depth (len before)) (equal current previous)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance wasm-frame-at-depth-in-original-stack (frames before))
                         (:instance wasm-frame-at-depth-in-original-stack (frames after))
                         (:instance wasm-frame-at-depth-in-original-stack (frames (cdr after))))
                   :in-theory (disable wasm-frame-at-depth wasm-frame-locals)))))

; The raw transition leaves caller records unchanged and may write only
; the active vector's named local.
(local
 (defthm wasm-execution-frame-footprints
   (let* ((frames (wasm-state-frames machine))
          (after (wasm-state-frames (wasm-execute-instruction instruction frame machine)))
          (previous (wasm-frame-at-depth depth frames))
          (current (wasm-frame-at-depth depth after))
          (old-locals (wasm-frame-locals previous))
          (new-locals (wasm-frame-locals current)))
     (implies (and (posp depth) (<= depth (len frames))
                   (equal (wasm-frame-locals (car frames)) (wasm-frame-locals frame)))
              (and (or (equal new-locals old-locals)
                       (and (equal depth (len frames))
                            (member-eq (car instruction) '(:local.set :local.tee))
                            (equal new-locals (wasm-local-write (cadr instruction)
                                                               (car (wasm-frame-stack frame)) old-locals))))
                   (implies (< depth (len frames)) (equal current previous)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance wasm-instruction-frame-shape-footprints
                             (before (wasm-state-frames machine))
                             (after (wasm-state-frames (wasm-execute-instruction instruction frame machine)))
                             (locals (wasm-frame-locals frame))
                             (assigned (if (member-eq (car instruction) '(:local.set :local.tee))
                                           (wasm-local-write (cadr instruction) (car (wasm-frame-stack frame))
                                                             (wasm-frame-locals frame))
                                         (wasm-frame-locals frame)))))
            :in-theory (disable wasm-frame-at-depth wasm-execute-instruction wasm-frame-locals
                                wasm-frame-stack wasm-state-frames wasm-local-write
                                wasm-local-write-on-type-mismatch wasm-instruction-frame-shape-p
                                member-equal)))))

; Every surviving activation keeps its locals except for the named write
; of the original active frame. A frame suspended both before and after
; the step keeps its complete record, including the entire operand stack.
(defthm wasm-step-surviving-frame-effects
  (let* ((frames (wasm-state-frames machine))
         (frame (car frames))
         (code (wasm-frame-code frame))
         (instruction (car code))
         (after (wasm-state-frames (wasm-step machine)))
         (previous (wasm-frame-at-depth depth frames))
         (current (wasm-frame-at-depth depth after))
         (old-locals (wasm-frame-locals previous))
         (new-locals (wasm-frame-locals current)))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (posp depth) (<= depth (len frames)) (<= depth (len after)))
             (and (or (equal new-locals old-locals)
                      (and (equal depth (len frames))
                           (member-eq (car instruction) '(:local.set :local.tee))
                           (equal new-locals (wasm-local-write (cadr instruction)
                                                              (car (wasm-frame-stack frame)) old-locals))))
                  (implies (and (< depth (len frames)) (< depth (len after)))
                           (equal current previous)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance wasm-execution-frame-footprints
                            (instruction (car (wasm-frame-code (car (wasm-state-frames machine)))))
                            (frame (let* ((active (car (wasm-state-frames machine)))
                                          (code (wasm-frame-code active)))
                                     (wasm-frame-with-control (cdr code) (wasm-frame-stack active)
                                                              (wasm-frame-labels active) active)))))
           :in-theory (e/d (wasm-step-with-code wasm-ready-preserves-surviving-locals-and-callers)
                           (wasm-step wasm-ready wasm-execute-instruction wasm-state-frames
                            wasm-state-stop wasm-frame-at-depth wasm-frame-at-depth-in-original-stack
                            wasm-frame-code wasm-frame-locals wasm-frame-stack wasm-frame-labels
                            wasm-frame-with-control wasm-local-write
                            wasm-local-write-on-type-mismatch member-equal)))))

; A surviving indexed local is unchanged when it is outside the assignment.
(defthmd wasm-step-preserves-untouched-local
  (let* ((frames (wasm-state-frames machine))
         (code (wasm-frame-code (car frames)))
         (instruction (car code))
         (after (wasm-state-frames (wasm-step machine)))
         (old (wasm-frame-locals (wasm-frame-at-depth depth frames)))
         (new (wasm-frame-locals (wasm-frame-at-depth depth after))))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (posp depth) (<= depth (len frames)) (<= depth (len after))
                  (wasm-vector-fits-p old)
                  (or (< depth (len frames))
                      (not (member-eq (car instruction) '(:local.set :local.tee)))
                      (not (equal index (cadr instruction)))))
             (equal (wasm-local-read index new) (wasm-local-read index old))))
  :hints (("Goal" :use wasm-step-surviving-frame-effects
                  :in-theory (disable wasm-step wasm-state-frames wasm-state-stop
                                      wasm-frame-code wasm-frame-stack wasm-frame-locals
                                      wasm-frame-at-depth wasm-frame-at-depth-in-original-stack
                                      wasm-local-read wasm-local-write wasm-local-write-on-type-mismatch
                                      wasm-vector-fits-p member-equal))))

; A trap originates before the current instruction can write the store.
(local
 (defthm wasm-execution-trap-preserves-store
   (let ((after (wasm-execute-instruction instruction frame machine)))
     (implies (and (not (wasm-state-trapped-p machine)) (wasm-state-trapped-p after))
              (equal (wasm-state-store after) (wasm-state-store machine))))
   :hints (("Goal"
            :in-theory (disable wasm-state-trapped-p wasm-state-store wasm-state-stop
                                wasm-enter-label wasm-branch-to wasm-execute-call wasm-pop-values
                                wasm-state-function wasm-state-type wasm-state-table wasm-state-memory
                                wasm-state-global wasm-state-data-index-p wasm-state-with-stop
                                wasm-state-with-store-value wasm-state-with-growth
                                wasm-indexed-tail wasm-function-label-suffix wasm-table-function wasm-table-size
                                wasm-local-read wasm-local-write wasm-value-has-type-p
                                wasm-runtime-function-signature wasm-global-mutable-p
                                wasm-continue-with-stack wasm-replace-frame wasm-make-value
                                wasm-vector-put wasm-vector-index-p wasm-vector-ref
                                wasm-find-integer-signature wasm-find-memory-mnemonic
                                wasm-memory-grow wasm-memory-may-grow-p wasm-memory-in-bounds-p
                                wasm-memory-read wasm-memory-write wasm-bulk-write
                                wasm-integer-unary wasm-integer-binary ash acl2::ash-to-floor)))))

; If an instruction traps, every store instance retains its incoming value.
(defthmd wasm-step-trap-preserves-store
  (let ((code (wasm-frame-code (car (wasm-state-frames machine)))))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (wasm-state-trapped-p (wasm-step machine)))
             (equal (wasm-state-store (wasm-step machine)) (wasm-state-store machine))))
  :hints (("Goal" :in-theory (e/d (wasm-step-store-from-execution wasm-step-trap-from-execution)
                                  (wasm-step wasm-execute-instruction wasm-state-store
                                   wasm-state-trapped-p wasm-state-stop wasm-state-frames
                                   wasm-frame-code wasm-frame-with-control)))))

; Updates to control, policy, or other store spaces preserve each global.
(local
 (defthm wasm-global-reads-of-updates
   (and (equal (wasm-state-global query (wasm-state-with-stop stop machine))
               (wasm-state-global query machine))
        (equal (wasm-state-global query (wasm-state-with-frames frames machine))
               (wasm-state-global query machine))
        (equal (wasm-state-global query (wasm-replace-frame frame machine))
               (wasm-state-global query machine))
        (equal (wasm-state-global query (wasm-continue-with-stack stack frame machine))
               (wasm-state-global query machine))
        (equal (wasm-state-global query (wasm-state-with-env env machine))
               (wasm-state-global query machine))
        (equal (wasm-state-global query (wasm-state-with-growth growth machine))
               (wasm-state-global query machine))
        (implies (not (equal (nfix space) 3))
                 (equal (wasm-state-global query (wasm-state-with-store-value space index value machine))
                        (wasm-state-global query machine))))
   :hints (("Goal" :in-theory (e/d (wasm-state-store-space-of-update)
                                   (wasm-state-store wasm-vector-ref wasm-state-with-store-value
                                    wasm-continue-with-stack wasm-replace-frame wasm-state-with-stop
                                    wasm-state-with-env wasm-state-with-growth wasm-state-with-frames))))))

; A call and its host adapter can affect memory, control, and the streams.
(local
 (defthm wasm-host-call-preserves-global-reads
   (equal (wasm-state-global query (wasm-execute-host-call name arguments results frame machine))
          (wasm-state-global query machine))
   :hints (("Goal" :in-theory (disable wasm-wasi-call wasm-host-argument-bits wasm-host-result-values
                                       wasm-values-have-types-p wasm-state-env wasm-state-memory
                                       wasm-state-global wasm-state-with-store-value wasm-state-with-env
                                       wasm-state-with-stop wasm-continue-with-stack)))))

; Direct and resolved indirect calls preserve the full global space in
; this step. The called guest's later instructions have their own effects.
(local
 (defthm wasm-call-preserves-global-reads
   (and (equal (wasm-state-global query (wasm-execute-call index frame machine))
               (wasm-state-global query machine))
        (equal (wasm-state-global query (wasm-execute-call-indirect type table frame machine))
               (wasm-state-global query machine)))
   :hints (("Goal" :in-theory (disable wasm-state-global wasm-state-function wasm-state-type wasm-state-table
                                       wasm-runtime-function-signature wasm-runtime-function-host-name
                                       wasm-table-function wasm-table-size wasm-value-has-type-p wasm-value-bits
                                       wasm-execute-host-call wasm-pop-values wasm-state-with-frames
                                       wasm-state-with-stop wasm-call-frame-available-p wasm-activation
                                       wasm-frame-with-stack wasm-frame-with-depth wasm-state-call-depth)))))

; The whole global instance is preserved outside the one declared assignment.
(local
 (defthm wasm-label-transitions-preserve-globals
   (and (equal (wasm-state-global query (wasm-enter-label kind type body frame machine))
               (wasm-state-global query machine))
        (equal (wasm-state-global query (wasm-branch-to labels frame machine))
               (wasm-state-global query machine)))
   :hints (("Goal" :in-theory (disable wasm-state-store wasm-vector-ref wasm-enter-label wasm-branch-to)))))

(local
 (defthm wasm-execution-preserves-untouched-global
   (implies (and (wasm-vector-fits-p (nth 3 (wasm-state-store machine)))
                 (or (not (eq (car instruction) :global.set))
                     (not (equal index (cadr instruction)))))
            (equal (wasm-state-global index (wasm-execute-instruction instruction frame machine))
                   (wasm-state-global index machine)))
   :hints (("Goal"
            :in-theory (disable wasm-state-global wasm-state-store wasm-vector-fits-p
                                wasm-enter-label wasm-branch-to wasm-execute-call wasm-execute-call-indirect
                                wasm-frame-with-stack wasm-frame-with-control
                                wasm-pop-values wasm-indexed-tail wasm-function-label-suffix
                                wasm-state-function wasm-state-type wasm-state-memory wasm-state-data-index-p
                                wasm-state-with-stop wasm-state-with-store-value wasm-state-with-growth
                                wasm-state-with-global wasm-continue-with-stack wasm-replace-frame
                                wasm-vector-put wasm-vector-index-p wasm-vector-ref
                                wasm-value-has-type-p wasm-local-read wasm-local-write wasm-make-value
                                wasm-find-integer-signature wasm-find-memory-mnemonic
                                wasm-memory-grow wasm-memory-may-grow-p wasm-memory-in-bounds-p
                                wasm-memory-read wasm-memory-write wasm-bulk-write
                                wasm-integer-unary wasm-integer-binary ash acl2::ash-to-floor)))))

; Administrative completion leaves every global instance unchanged.
(local
 (defthm wasm-ready-global-read
   (equal (wasm-state-global index (wasm-ready machine)) (wasm-state-global index machine))
   :hints (("Goal" :in-theory (disable wasm-state-store wasm-vector-ref wasm-ready)))))

; A global outside the current step's declared write keeps its value and type.
(defthmd wasm-step-preserves-untouched-global
  (let* ((code (wasm-frame-code (car (wasm-state-frames machine))))
         (instruction (car code)))
    (implies (and (not (wasm-state-stop machine)) (consp code)
                  (wasm-vector-fits-p (nth 3 (wasm-state-store machine)))
                  (or (not (eq (car instruction) :global.set))
                      (not (equal index (cadr instruction)))))
             (equal (wasm-state-global index (wasm-step machine)) (wasm-state-global index machine))))
  :hints (("Goal" :in-theory (e/d (wasm-step-with-code)
                                  (wasm-step wasm-execute-instruction wasm-state-global wasm-ready
                                   wasm-state-store wasm-vector-fits-p wasm-state-stop
                                   wasm-state-frames wasm-frame-code wasm-frame-with-control)))))

; Writing a list of octets leaves the byte tree outside the written span.
(local
 (defthm wasm-memory-tree-byte-outside-list-write
   (implies (and (natp address) (natp start) (< address *wasm-index-limit*)
                 (<= (+ start (len bytes)) *wasm-index-limit*)
                 (or (< address start) (<= (+ start (len bytes)) address)))
            (equal (wasm-memory-tree-byte address (wasm-memory-write-bytes-loop start bytes tree))
                   (wasm-memory-tree-byte address tree)))
   :hints (("Goal" :induct (wasm-memory-write-bytes-loop start bytes tree)
                   :in-theory (disable wasm-memory-tree-byte wasm-memory-tree-put)))))

; A byte-list write leaves the allocated memory extent unchanged.
(local
 (defthm wasm-memory-bounds-of-list-write
   (let ((after (wasm-memory-write-bytes start bytes memory)))
     (and (equal (wasm-memory-byte-limit after) (wasm-memory-byte-limit memory))
          (equal (wasm-memory-in-bounds-p address size after)
                 (wasm-memory-in-bounds-p address size memory))))
   :hints (("Goal" :in-theory (disable wasm-memory-write-bytes-loop)))))

; The byte-list interface also preserves bytes outside the actual write.
(defthmd wasm-memory-read-byte-outside-list-write
  (implies (and (<= (wasm-memory-byte-limit memory) *wasm-index-limit*)
                (wasm-memory-in-bounds-p address 1 memory)
                (or (< address start) (<= (+ start (len bytes)) address)))
           (equal (wasm-memory-read address 1 (wasm-memory-write-bytes start bytes memory))
                  (wasm-memory-read address 1 memory)))
  :hints (("Goal" :in-theory (disable wasm-memory-read wasm-memory-tree-byte
                                      wasm-memory-write-bytes-loop))))

; This excludes exactly the delivered input prefixes of the remaining
; descriptors, including a partial final buffer at end of input.
(defund wasm-wasi-byte-outside-read-spans-p (address vectors input count)
  (if (or (atom vectors) (atom input))
      t
    (let ((start (caar vectors)))
      (mv-let (bytes left count)
          (wasm-wasi-read-prefix (cdar vectors) input nil count)
        (and (or (< address start) (<= (+ start (len bytes)) address))
             (wasm-wasi-byte-outside-read-spans-p address (cdr vectors) left count))))))

; A vectored read preserves the memory size while writing its prefixes.
(local
 (defthm wasm-wasi-read-vectors-byte-limit
   (equal (wasm-memory-byte-limit (mv-nth 0 (wasm-wasi-read-vectors vectors input memory count)))
          (wasm-memory-byte-limit memory))
   :hints (("Goal" :induct (wasm-wasi-read-vectors vectors input memory count)
                   :in-theory (disable wasm-memory-byte-limit wasm-memory-write-bytes
                                       wasm-wasi-read-prefix)))))

; A vectored read preserves every byte outside its delivered prefixes.
(defthmd wasm-wasi-read-vectors-preserves-untouched-byte
  (implies (and (<= (wasm-memory-byte-limit memory) *wasm-index-limit*)
                (wasm-memory-in-bounds-p address 1 memory)
                (wasm-wasi-byte-outside-read-spans-p address vectors input count))
           (equal (wasm-memory-read address 1 (mv-nth 0 (wasm-wasi-read-vectors vectors input memory count)))
                  (wasm-memory-read address 1 memory)))
  :hints (("Goal" :induct (wasm-wasi-read-vectors vectors input memory count)
                  :in-theory (e/d (wasm-wasi-byte-outside-read-spans-p
                                   wasm-memory-read-byte-outside-list-write)
                                  (wasm-memory-read wasm-memory-one-byte-view
                                   wasm-memory-byte-limit wasm-memory-in-bounds-p
                                   wasm-memory-write-bytes wasm-wasi-read-prefix)))))

; A host transfer writes the result word and, for reads, the delivered
; prefixes of its input buffers.
(local
 (defthm wasm-wasi-transfer-preserves-untouched-byte
   (implies (and (<= (wasm-memory-byte-limit memory) *wasm-index-limit*)
                 (wasm-memory-in-bounds-p address 1 memory)
                 (or (<= (+ address 1) result) (<= (+ result 4) address))
                 (or writep (wasm-wasi-byte-outside-read-spans-p address vectors (wasm-wasi-env-stdin env) 0)))
            (equal (wasm-memory-read address 1
                                     (mv-nth 2 (wasm-wasi-transfer writep fd vectors capacity result memory env)))
                   (wasm-memory-read address 1 memory)))
   :hints (("Goal"
            :in-theory (e/d (wasm-wasi-read-vectors-preserves-untouched-byte)
                            (wasm-memory-read wasm-memory-one-byte-view wasm-memory-read-byte-of-write
                             wasm-memory-byte-limit wasm-memory-in-bounds-p wasm-memory-write
                             wasm-wasi-fd-error wasm-wasi-transfer-overflow-p wasm-wasi-env-stdin
                             wasm-wasi-read-vectors wasm-wasi-write-vectors))))))

; WASI preserves bytes outside its result word and any delivered read
; prefixes. A non-I/O import does not designate a writable memory span.
(defthmd wasm-wasi-call-preserves-untouched-byte
  (let* ((limit (wasm-memory-byte-limit memory))
         (vectors (mv-nth 1 (wasm-wasi-vectors (cadr args) (caddr args) memory limit nil 0)))
         (result (cadddr args)))
    (implies (and (<= limit *wasm-index-limit*)
                  (wasm-memory-in-bounds-p address 1 memory)
                  (implies (member-eq name '(:fd-read :fd-write))
                           (or (<= (+ address 1) result) (<= (+ result 4) address)))
                  (implies (eq name :fd-read)
                           (wasm-wasi-byte-outside-read-spans-p address vectors (wasm-wasi-env-stdin env) 0)))
             (equal (wasm-memory-read address 1 (mv-nth 2 (wasm-wasi-call name args memory limit env)))
                    (wasm-memory-read address 1 memory))))
  :hints (("Goal" :in-theory (disable wasm-memory-read wasm-memory-one-byte-view
                                      wasm-memory-byte-limit wasm-memory-in-bounds-p
                                      wasm-wasi-transfer wasm-wasi-vectors wasm-wasi-span-p
                                      wasm-wasi-i32-arguments-p wasm-wasi-env-stdin))))

; Updating an operand stack preserves its pending code and label contexts.
(local
 (defthm wasm-code-and-labels-of-with-stack
   (and (equal (wasm-frame-code (wasm-frame-with-stack stack frame)) (wasm-frame-code frame))
        (equal (wasm-frame-labels (wasm-frame-with-stack stack frame)) (wasm-frame-labels frame)))))

; When the caller already has pending code, it can receive the callee's
; results without closing any additional labels or activations.
(local
 (defthm wasm-close-frames-with-live-head
   (implies (consp (wasm-frame-code frame))
            (equal (wasm-close-frames (cons frame callers))
                   (mv nil nil (cons (wasm-frame-with-control (wasm-frame-code frame) (wasm-frame-stack frame)
                                                               (wasm-frame-labels frame) frame)
                                     callers))))
   :hints (("Goal" :expand ((wasm-close-frames (cons frame callers)))
                   :in-theory (disable wasm-pop-values wasm-frame-code wasm-frame-stack wasm-frame-labels
                                       wasm-frame-with-control wasm-close-frames)))))

; Returning to a caller with pending code pushes the results above its
; exact original operand stack. Older activations remain suspended.
(defthmd wasm-ready-resume-live-caller
  (let* ((frames (wasm-state-frames machine))
         (callee (car frames))
         (caller (cadr frames))
         (closed (wasm-close-labels (wasm-frame-code callee) (wasm-frame-stack callee)
                                    (wasm-frame-labels callee)))
         (results (mv-nth 2 closed))
         (ready (wasm-ready machine))
         (active (car (wasm-state-frames ready))))
    (implies (and (not (wasm-state-stop machine)) (consp frames) (consp (cdr frames))
                  (not (consp (wasm-frame-code callee))) (not (mv-nth 0 closed))
                  (not (consp (mv-nth 1 closed))) (consp (wasm-frame-code caller)))
             (and (not (wasm-state-stop ready))
                  (equal (wasm-frame-stack active)
                         (revappend (revappend results nil) (wasm-frame-stack caller)))
                  (equal (wasm-frame-code active) (wasm-frame-code caller))
                  (equal (wasm-frame-labels active) (wasm-frame-labels caller))
                  (equal (wasm-frame-locals active) (wasm-frame-locals caller))
                  (equal (cdr (wasm-state-frames ready)) (cddr frames)))))
  :hints (("Goal" :expand ((wasm-close-frames (wasm-state-frames machine)))
                  :in-theory (disable wasm-close-frames wasm-close-labels wasm-state-stop
                                      wasm-state-frames wasm-state-with-control wasm-frame-stack
                                      wasm-frame-code wasm-frame-labels wasm-frame-locals
                                      wasm-frame-with-stack wasm-frame-with-control acl2::revappend-removal))))
