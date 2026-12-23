(in-package "BOYMOO-ISA")

(include-book "module-validate")
(include-book "exec")

; This is the module name of WASI Snapshot Preview 1 imports.
(defconst *wasm-host-import-module* (wasm-ascii-name "wasi_snapshot_preview1"))

; These are the import names and operation tags of the WASI binding.
(defconst *wasm-host-import-names*
  (list (cons (wasm-ascii-name "fd_read") :fd-read)
        (cons (wasm-ascii-name "fd_write") :fd-write)
        (cons (wasm-ascii-name "proc_exit") :proc-exit)))

; This is the export used by the WASI command entry point.
(defconst *wasm-host-start-export* (wasm-ascii-name "_start"))

; This is the export that supplies the WASI linear memory.
(defconst *wasm-host-memory-export* (wasm-ascii-name "memory"))

; This looks up an export by its exact name bytes.
(defun wasm-host-export (name exports)
  (if (endp exports)
      nil
    (if (equal name (caar exports))
        (car exports)
      (wasm-host-export name (cdr exports)))))

; This identifies a supported WASI function import.
(defun wasm-host-import-name (import)
  (and (eq (caddr import) :func)
       (equal (car import) *wasm-host-import-module*)
       (cdr (assoc-equal (cadr import) *wasm-host-import-names*))))

; These are the WebAssembly signatures of the three preview 1 imports.
(defun wasm-host-import-signature (name)
  (case name
    ((:fd-read :fd-write) '((:i32 :i32 :i32 :i32) (:i32)))
    (:proc-exit '((:i32) nil))
    (otherwise nil)))

; This binds function imports in index order, accumulating their reversal.
(defun wasm-host-bind-imports (imports type-vector memory-index reversed)
  (if (endp imports)
      (mv nil reversed)
    (let* ((import (car imports))
           (name (wasm-host-import-name import))
           (signature (wasm-host-import-signature name)))
      (cond ((not name) (mv '(:unsupported :import) nil))
            ((not (equal signature (wasm-vector-ref (cadddr import) type-vector)))
             (mv '(:link :import-signature) nil))
            ((and (not (eq name :proc-exit)) (not (natp memory-index)))
             (mv '(:link :wasi-memory) nil))
            (t (wasm-host-bind-imports
                (cdr imports) type-vector memory-index
                (cons (wasm-make-host-function (car signature) (cadr signature) name)
                      reversed)))))))

; This follows the imported functions with the module's defined functions.
(defun wasm-host-defined-functions (functions type-vector reversed)
  (if (endp functions)
      (revappend reversed nil)
    (let* ((function (car functions))
           (signature (wasm-vector-ref (wasm-function-type-index function) type-vector)))
      (wasm-host-defined-functions
       (cdr functions) type-vector
       (cons (wasm-make-function (car signature) (cadr signature)
                                (wasm-function-locals function)
                                (wasm-function-body function))
             reversed)))))

; This evaluates an integer constant expression in the supported embedding.
; The Core Specification's constant global.get uses an imported immutable
; global, and this embedding has no global imports.
(defun wasm-host-integer-constant (type expression)
  (let ((instruction (car expression)))
    (if (and (consp expression)
             (not (cdr expression))
             (case type
               (:i32 (eq (car instruction) :i32.const))
               (:i64 (eq (car instruction) :i64.const))
               (otherwise nil)))
        (mv nil (cadr instruction))
      (mv '(:unsupported :constant-expression) 0))))

; This allocates the globals with their constant initial values.
(defun wasm-host-globals (globals reversed)
  (if (endp globals)
      (mv nil (revappend reversed nil))
    (let* ((global (car globals))
           (type (car global)))
      (mv-let (stop bits)
        (wasm-host-integer-constant type (caddr global))
        (if stop
            (mv stop nil)
          (wasm-host-globals
           (cdr globals) (cons (wasm-make-global type (cadr global) bits)
                               reversed)))))))

; This allocates zero-filled linear memories with the declared page limits.
(defun wasm-host-memories (memories reversed)
  (if (endp memories)
      (revappend reversed nil)
    (let ((limits (car memories)))
      (wasm-host-memories (cdr memories)
                          (cons (wasm-make-memory (car limits) (cadr limits))
                                reversed)))))

; This allocates the declared minimum size of each table with null entries.
(defun wasm-host-tables (tables reversed)
  (if (endp tables)
      (revappend reversed nil)
    (wasm-host-tables (cdr tables)
                       (cons (wasm-make-table (cadar tables) nil) reversed))))

; This creates each data instance, retaining the bytes of passive segments.
(defun wasm-host-data (segments reversed)
  (if (endp segments)
      (revappend reversed nil)
    (let ((segment (car segments)))
      (wasm-host-data (cdr segments)
                       (cons (and (eq (car segment) :passive) (cadr segment))
                             reversed)))))

; This initializes active element segments in order, as in the Core
; Specification section Instantiation. Null entries overwrite earlier entries.
(defun wasm-host-place-elements (segments machine)
  (if (endp segments)
      (mv nil machine)
    (let ((segment (car segments)))
      (if (not (eq (car segment) :active))
          (wasm-host-place-elements (cdr segments) machine)
        (let* ((index (cadr segment))
               (table (wasm-state-table index machine))
               (entries (cadddr segment)))
          (mv-let (stop offset)
            (wasm-host-integer-constant :i32 (caddr segment))
            (cond (stop (mv stop nil))
                  ((or (not table) (< (wasm-table-size table) (+ offset (length entries))))
                   (mv '(:trap :element-segment-bounds) nil))
                  (t (wasm-host-place-elements
                      (cdr segments)
                      (wasm-state-with-table index
                        (wasm-vector-place-values entries offset table) machine))))))))))

; This writes active data segments in order, as in the Core Specification
; section Instantiation. Each complete byte range must fit its target memory.
(defun wasm-host-place-data (segments machine)
  (if (endp segments)
      (mv nil machine)
    (let ((segment (car segments)))
      (if (not (eq (car segment) :active))
          (wasm-host-place-data (cdr segments) machine)
        (let* ((index (cadr segment))
               (memory (wasm-state-memory index machine))
               (bytes (cadddr segment)))
          (mv-let (stop offset)
            (wasm-host-integer-constant :i32 (caddr segment))
            (cond (stop (mv stop nil))
                  ((not (wasm-memory-in-bounds-p offset (length bytes) memory))
                   (mv '(:trap :data-segment-bounds) nil))
                  (t (wasm-host-place-data
                      (cdr segments)
                      (wasm-state-with-memory index
                        (wasm-memory-write-bytes offset bytes memory) machine))))))))))

; This builds the store before initialization of the active segments.
(defun wasm-host-allocate (module input growth)
  (let* ((types (wasm-module-types module))
         (type-vector (wasm-vector-of-list types))
         (export (wasm-host-export *wasm-host-memory-export* (wasm-module-exports module)))
         (memory-index (and (eq (cadr export) :memory) (caddr export))))
    (mv-let (stop imported)
      (wasm-host-bind-imports (wasm-module-imports module) type-vector memory-index nil)
      (if stop
          (mv stop nil)
        (mv-let (stop globals)
          (wasm-host-globals (wasm-module-globals module) nil)
          (if stop
              (mv stop nil)
            (mv nil (wasm-make-state
                     types (wasm-host-defined-functions (wasm-module-functions module)
                                                       type-vector imported)
                     (wasm-host-tables (wasm-module-tables module) nil)
                     globals (wasm-host-memories (wasm-module-memories module) nil)
                     (wasm-host-data (wasm-module-data module) nil)
                     (wasm-wasi-env input memory-index) growth))))))))

; This links the imports, allocates the instance and applies active segments.
(defun wasm-host-initialize (module input growth)
  (mv-let (stop machine) (wasm-host-allocate module input growth)
    (if stop
        (mv stop nil)
      (mv-let (stop machine)
        (wasm-host-place-elements (wasm-module-elements module) machine)
        (if stop
            (mv stop nil)
          (wasm-host-place-data (wasm-module-data module) machine))))))

; This instantiates a validated module, then runs its optional Core start.
; Successful instantiation returns a nil stop and the remaining step budget.
(defun wasm-instantiate (module input steps growth)
  (let ((steps (nfix steps)))
    (mv-let (stop machine) (wasm-host-initialize module input growth)
      (if stop
          (mv stop nil steps)
        (let ((index (wasm-module-start module)))
          (if (natp index)
              (mv-let (stop machine left) (wasm-invoke index nil steps machine)
                (mv (if (equal stop '(:returned)) nil stop) machine left))
            (mv nil machine steps)))))))

; This observes the stop and both byte streams in order.
(defun wasm-host-observe (stop machine)
  (let ((env (wasm-state-env machine)))
    (list stop (wasm-wasi-env-stdout env) (wasm-wasi-env-stderr env))))

; This invokes the WASI command entry and returns its observation and unused steps.
(defun wasm-host-start-command (module steps machine)
  (let* ((export (wasm-host-export *wasm-host-start-export* (wasm-module-exports module)))
         (index (caddr export)))
    (cond ((not (eq (cadr export) :func))
           (mv (wasm-host-observe '(:link :start-export) machine) (nfix steps)))
          ((not (equal (wasm-runtime-function-signature
                        (wasm-state-function index machine))
                       '(nil nil)))
           (mv (wasm-host-observe '(:link :start-signature) machine) (nfix steps)))
          (t (mv-let (stop machine left) (wasm-invoke index nil steps machine)
               (mv (wasm-host-observe (if (equal stop '(:returned)) '(:exit 0) stop)
                                      machine)
                   left))))))

; This observes a command and returns the unused portion of its instruction budget.
(defun wasm-behaviour-with-remaining-steps (file input steps growth)
  (mv-let (status module) (wasm-parse-module file)
    (if (not (eq status :ok))
        (mv (list (list status) nil nil) (nfix steps))
      (mv-let (stop machine left) (wasm-instantiate module input steps growth)
        (if stop
            (mv (wasm-host-observe stop machine) left)
          (wasm-host-start-command module left machine))))))

; This observes a command with a specified sequence of memory growth decisions.
(defun wasm-behaviour-with-growth (file input steps growth)
  (mv-let (observation left)
    (wasm-behaviour-with-remaining-steps file input steps growth)
    (declare (ignore left))
    observation))

; This observes a command with every eligible memory growth request permitted.
(defun wasm-behaviour (file input steps)
  (wasm-behaviour-with-growth file input steps t))

; If instantiation has no Core start to run, it uses no instruction fuel.
(defthm wasm-instantiate-preserves-fuel-without-start
  (implies (not (natp (wasm-module-start module)))
           (equal (mv-nth 2 (wasm-instantiate module input steps growth))
                  (nfix steps)))
  :hints (("Goal" :in-theory (disable wasm-host-initialize wasm-invoke))))

; The WebAssembly back end of bootstrap/gamma-to-native.beta begins its
; data with the one-byte WASI vector at address zero in its 63,521-page memory.
(defthm wasm-host-places-writer-iovec
  (let ((memory (wasm-make-memory 63521 nil)))
    (implies (equal (wasm-state-memory 0 machine) memory)
             (equal (wasm-host-place-data
                     '((:active 0 ((:i32.const 0)) (12 0 0 0 1 0 0 0))) machine)
                    (mv nil (wasm-state-with-memory 0
                              (wasm-memory-write 0 8 #x000000010000000c memory)
                              machine)))))
  :hints (("Goal" :in-theory (disable wasm-state-memory wasm-state-with-memory))))

; A module refused by the parser cannot produce output or invoke a function.
(defthm wasm-behaviour-when-module-refused
  (let ((status (mv-nth 0 (wasm-parse-module file))))
    (implies (not (eq status :ok))
             (equal (wasm-behaviour file input steps)
                    (list (list status) nil nil))))
  :hints (("Goal" :in-theory (disable wasm-parse-module wasm-instantiate
                                      wasm-host-start-command wasm-host-observe))))
