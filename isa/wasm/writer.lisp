(in-package "BOYMOO-ISA")

(include-book "host")

; The function types emitted by wasm_image in the WebAssembly back end
; of bootstrap/gamma-to-native.beta. Each type has parameters and results.
(defconst *wasm-writer-types*
  '(((:i32 :i32 :i32 :i32) (:i32))
    ((:i32) nil)
    (nil nil)
    ((:i64 :i32) nil)
    ((:i64) (:i64))
    (nil (:i64))
    ((:i64 :i64) (:i64))
    ((:i64 :i64 :i64) (:i64))
    ((:i64 :i64 :i64 :i64) (:i64))
    ((:i64 :i64 :i64 :i64 :i64) (:i64))
    ((:i64 :i64 :i64 :i64 :i64 :i64) (:i64))
    ((:i64 :i64 :i64 :i64 :i64 :i64 :i64) (:i64))
    ((:i64 :i64 :i64 :i64 :i64 :i64 :i64 :i64) (:i64))))

; The writer's WASI imports in function index order.
(defconst *wasm-writer-imports*
  (list (list *wasm-host-import-module* (wasm-ascii-name "fd_write") :func 0)
        (list *wasm-host-import-module* (wasm-ascii-name "proc_exit") :func 1)
        (list *wasm-host-import-module* (wasm-ascii-name "fd_read") :func 0)))

; The writer exports its only memory and its first defined function.
(defconst *wasm-writer-exports*
  (list (list *wasm-host-memory-export* :memory 0)
        (list *wasm-host-start-export* :func 3)))

; The writer declares 63,521 pages and omits a maximum.
(defconst *wasm-writer-pages* 63521)

; The writer stores the one-byte WASI buffer descriptor at address zero.
(defconst *wasm-writer-iovec* '(12 0 0 0 1 0 0 0))

; The writer places up to 131,072 bytes of literal data at address 131,072.
(defconst *wasm-writer-literal-base* 131072)
(defconst *wasm-writer-literal-limit* 131072)

; The data vector includes the I/O descriptor and any nonempty literal segment.
(defun wasm-writer-data (literals)
  (cons (list :active 0 '((:i32.const 0)) *wasm-writer-iovec*)
        (if (consp literals)
            (list (list :active 0 (list (list :i32.const *wasm-writer-literal-base*))
                        literals))
          nil)))

; This constructs the normalized module layout of the writer, with the given
; function definitions and octets of literal data.
(defun wasm-writer-module (functions literals)
  (wasm-make-module *wasm-writer-types* *wasm-writer-imports* functions nil
                    (list (list *wasm-writer-pages* nil)) nil *wasm-writer-exports*
                    nil nil (wasm-writer-data literals) nil nil))

; In the writer's initial memory the two data ranges contain their octets.
(defun wasm-writer-initial-memory (literals)
  (let ((memory (wasm-memory-write-bytes 0 *wasm-writer-iovec*
                                        (wasm-make-memory *wasm-writer-pages* nil))))
    (if (consp literals)
        (wasm-memory-write-bytes *wasm-writer-literal-base* literals memory)
      memory)))

; The runtime functions begin with the three WASI imports in writer order.
(defun wasm-writer-functions (functions)
  (let ((io '(:i32 :i32 :i32 :i32)))
    (wasm-host-defined-functions
     functions (wasm-vector-of-list *wasm-writer-types*)
     (list (wasm-make-host-function io '(:i32) :fd-read)
           (wasm-make-host-function '(:i32) nil :proc-exit)
           (wasm-make-host-function io '(:i32) :fd-write)))))

; The writer's idle state contains neither table instances nor WebAssembly
; global instances. Each active data segment has an empty data instance.
(defun wasm-writer-initial-state (functions literals input growth)
  (wasm-make-state *wasm-writer-types* (wasm-writer-functions functions) nil nil
                   (list (wasm-writer-initial-memory literals))
                   (if (consp literals) '(nil nil) '(nil))
                   (wasm-wasi-env input 0) growth))

; Instantiation gives the exact store and spends no fuel for the writer layout.
(defthmd wasm-instantiate-of-writer-module
  (implies (and (true-listp literals) (<= (len literals) *wasm-writer-literal-limit*))
           (equal (wasm-instantiate (wasm-writer-module functions literals) input steps growth)
                  (mv nil (wasm-writer-initial-state functions literals input growth)
                      (nfix steps))))
  :hints (("Goal" :cases ((consp literals))
                  :in-theory (disable wasm-host-defined-functions wasm-invoke
                                      wasm-memory-write-bytes-loop))))

; The writer's command export selects function index three.
(defthm wasm-writer-start-export
  (equal (wasm-host-export *wasm-host-start-export*
                           (wasm-module-exports (wasm-writer-module functions literals)))
         (list *wasm-host-start-export* :func 3)))

; The writer's memory export supplies memory index zero to WASI.
(defthm wasm-writer-memory-export
  (equal (wasm-host-export *wasm-host-memory-export*
                           (wasm-module-exports (wasm-writer-module functions literals)))
         (list *wasm-host-memory-export* :memory 0)))

; The initialized store has one memory, no WebAssembly globals, and the
; exported memory supplies the untouched input and empty output streams.
(defthmd wasm-writer-initial-state-views
  (let ((machine (wasm-writer-initial-state functions literals input growth)))
    (and (equal (wasm-state-memories machine) (list (wasm-writer-initial-memory literals)))
         (equal (wasm-state-memory 0 machine) (wasm-writer-initial-memory literals))
         (equal (wasm-state-globals machine) nil)
         (equal (wasm-state-env machine) (wasm-wasi-env input 0))
         (equal (wasm-state-frames machine) nil)
         (equal (wasm-state-stop machine) nil)))
  :hints (("Goal" :in-theory (disable wasm-writer-functions wasm-writer-initial-memory))))

; Segment placement leaves the declared page count and absent maximum intact.
(defthmd wasm-writer-initial-memory-limits
  (let ((memory (wasm-writer-initial-memory literals)))
    (and (equal (wasm-memory-pages memory) *wasm-writer-pages*)
         (equal (wasm-memory-maximum memory) nil)))
  :hints (("Goal" :in-theory (disable wasm-memory-write-bytes-loop))))

; A byte written during segment placement can be read back at its index.
(local
 (defthm wasm-writer-byte-after-placement
   (implies (and (natp start) (natp address) (< address #x100000000)
                 (<= (+ start (len bytes)) #x100000000))
            (equal (wasm-memory-tree-byte
                    address (wasm-memory-write-bytes-loop start bytes tree))
                   (if (and (<= start address) (< address (+ start (len bytes))))
                       (bits-u 8 (nth (- address start) bytes))
                     (wasm-memory-tree-byte address tree))))
   :hints (("Goal" :induct (wasm-memory-write-bytes-loop start bytes tree)
                   :in-theory (disable wasm-memory-tree-byte wasm-memory-tree-put))
           ("Subgoal *1/2" :cases ((equal address start))))))

; A read ending before the literal segment sees the same bytes as before.
(local
 (defthm wasm-writer-read-loop-before-placement
   (implies (and (natp address) (natp count) (natp start)
                 (<= (+ address count) start)
                 (<= (+ start (len bytes)) #x100000000))
            (equal (wasm-memory-read-loop
                    address count shift bits (wasm-memory-write-bytes-loop start bytes tree))
                   (wasm-memory-read-loop address count shift bits tree)))
   :hints (("Goal" :induct (wasm-memory-read-loop address count shift bits tree)
                   :in-theory (disable wasm-memory-tree-byte wasm-memory-write-bytes-loop
                                       ash))
           ("Subgoal *1/2" :expand
            ((wasm-memory-read-loop address count shift bits
                                    (wasm-memory-write-bytes-loop start bytes tree)))))))

; The active literal segment preserves every earlier byte range.
(local
 (defthm wasm-writer-read-before-literals
   (implies (and (natp address) (natp count) (true-listp literals)
                 (<= (+ address count) *wasm-writer-literal-base*)
                 (<= (len literals) *wasm-writer-literal-limit*))
            (equal (wasm-memory-read address count (wasm-writer-initial-memory literals))
                   (wasm-memory-read address count (wasm-writer-initial-memory nil))))
   :hints (("Goal" :in-theory (disable wasm-memory-read-loop wasm-memory-write-bytes-loop)))))

; A scalar write also describes the fixed little-endian I/O descriptor.
(local
 (defthm wasm-writer-base-memory-equation
   (equal (wasm-writer-initial-memory nil)
          (wasm-memory-write 0 8 #x000000010000000c (wasm-make-memory *wasm-writer-pages* nil)))
   :rule-classes nil))

; The writer's Gamma globals start at the second page and occupy up to the
; start of the literal data. Any read contained in that area yields zero.
(defthmd wasm-writer-initial-global-read
  (implies (and (natp address) (natp count) (<= 65536 address)
                (<= (+ address count) *wasm-writer-literal-base*)
                (true-listp literals) (<= (len literals) *wasm-writer-literal-limit*))
           (equal (wasm-memory-read address count (wasm-writer-initial-memory literals)) 0))
  :hints (("Goal" :use (wasm-writer-base-memory-equation
                       (:instance wasm-writer-read-before-literals)
                       (:instance wasm-memory-read-of-disjoint-write
                                  (start 0) (size 8) (bits #x000000010000000c)
                                  (memory (wasm-make-memory *wasm-writer-pages* nil)))
                       (:instance wasm-memory-read-of-make-memory
                                  (pages *wasm-writer-pages*) (maximum nil)))
                  :in-theory (disable wasm-writer-initial-memory wasm-writer-read-before-literals
                                      wasm-memory-read wasm-memory-write
                                      wasm-memory-read-of-disjoint-write
                                      wasm-memory-read-of-make-memory))))

(local (include-book "arithmetic-5/top" :dir :system))

; A one-byte read from bit zero gives the selected tree byte.
(local
 (defthm wasm-writer-read-loop-one
   (equal (wasm-memory-read-loop address 1 0 0 tree)
          (wasm-memory-tree-byte address tree))
   :hints (("Goal" :expand ((wasm-memory-read-loop address 1 0 0 tree))
                   :in-theory (disable wasm-memory-tree-byte)))))

; An initialized literal byte is the corresponding byte from the module.
(defthmd wasm-writer-initial-literal-byte
  (implies (and (true-listp literals) (<= (len literals) *wasm-writer-literal-limit*)
                (natp index) (< index (len literals)))
           (equal (wasm-memory-read (+ *wasm-writer-literal-base* index) 1
                                    (wasm-writer-initial-memory literals))
                  (bits-u 8 (nth index literals))))
  :hints (("Goal" :in-theory (disable wasm-memory-write-bytes-loop wasm-memory-tree-byte))))

; This is the buffer record used by the writer's byte-at-a-time I/O helpers.
(defun wasm-writer-iovec-p (memory)
  (and (wasm-memory-in-bounds-p 0 13 memory)
       (equal (wasm-memory-read 0 4 memory) 12)
       (equal (wasm-memory-read 4 4 memory) 1)))

; The fixed data segment alone supplies the I/O descriptor.
(local
 (defthm wasm-writer-initial-iovec-ground
   (wasm-writer-iovec-p (wasm-writer-initial-memory nil))
   :rule-classes nil))

; The initial memory has the writer's I/O record before its entry runs.
(defthmd wasm-writer-initial-iovec
  (implies (and (true-listp literals) (<= (len literals) *wasm-writer-literal-limit*))
           (wasm-writer-iovec-p (wasm-writer-initial-memory literals)))
  :hints (("Goal" :use (wasm-writer-initial-iovec-ground
                       (:instance wasm-writer-read-before-literals (address 0) (count 4))
                       (:instance wasm-writer-read-before-literals (address 4) (count 4)))
                  :in-theory (disable wasm-memory-read wasm-memory-write-bytes-loop
                                      wasm-writer-read-before-literals))))

(local (include-book "std/lists/revappend" :dir :system))

; The reversed prefix is followed by the newly constructed definitions.
(local
 (defthm wasm-writer-definitions-with-appended-accumulator
   (equal (wasm-host-defined-functions functions types (append left right))
          (append (revappend right nil) (wasm-host-defined-functions functions types left)))
   :hints (("Goal" :induct (wasm-host-defined-functions functions types left)
                   :in-theory (disable wasm-vector-ref wasm-make-function)))))

; A first definition appears at the head when the accumulator is empty.
(local
 (defthm wasm-writer-definitions-of-cons
   (let* ((signature (wasm-vector-ref (wasm-function-type-index definition) types))
          (function (wasm-make-function (car signature) (cadr signature)
                                        (wasm-function-locals definition)
                                        (wasm-function-body definition))))
     (equal (wasm-host-defined-functions (cons definition more) types nil)
            (cons function (wasm-host-defined-functions more types nil))))
   :hints (("Goal"
            :expand ((wasm-host-defined-functions (cons definition more) types nil))
            :use ((:instance wasm-writer-definitions-with-appended-accumulator
                             (functions more) (left nil)
                             (right (list (wasm-make-function
                                           (car (wasm-vector-ref (wasm-function-type-index definition) types))
                                           (cadr (wasm-vector-ref (wasm-function-type-index definition) types))
                                           (wasm-function-locals definition)
                                           (wasm-function-body definition))))))
            :in-theory (disable wasm-vector-ref wasm-make-function
                                wasm-writer-definitions-with-appended-accumulator)))))

; Every defined function contributes one entry after the imported prefix.
(local
 (defthm wasm-writer-definitions-length
   (equal (len (wasm-host-defined-functions functions types reversed))
          (+ (len functions) (len reversed)))
   :hints (("Goal" :induct (wasm-host-defined-functions functions types reversed)
                   :in-theory (disable wasm-vector-ref wasm-make-function)))))

; The vector of instantiated functions is formed from a proper list.
(local
 (defthm wasm-writer-definitions-true-listp
   (true-listp (wasm-host-defined-functions functions types reversed))
   :hints (("Goal" :induct (wasm-host-defined-functions functions types reversed)
                   :in-theory (disable wasm-vector-ref wasm-make-function)))))

; The first three function instances implement the writer's import order.
(local
 (defthm wasm-writer-functions-prefix
   (let ((io '(:i32 :i32 :i32 :i32)))
     (equal (wasm-writer-functions functions)
            (list* (wasm-make-host-function io '(:i32) :fd-write)
                   (wasm-make-host-function '(:i32) nil :proc-exit)
                   (wasm-make-host-function io '(:i32) :fd-read)
                   (wasm-host-defined-functions functions (wasm-vector-of-list *wasm-writer-types*) nil))))
   :hints (("Goal" :use ((:instance wasm-writer-definitions-with-appended-accumulator
                                   (types (wasm-vector-of-list *wasm-writer-types*))
                                   (left nil)
                                   (right '(( ((:i32 :i32 :i32 :i32) (:i32)) nil nil :fd-read)
                                            ( ((:i32) nil) nil nil :proc-exit)
                                            ( ((:i32 :i32 :i32 :i32) (:i32)) nil nil :fd-write)))))
                   :in-theory (disable wasm-host-defined-functions
                                       wasm-writer-definitions-with-appended-accumulator)))))

; The generated command entry is the first definition, with an empty signature.
(defthmd wasm-writer-start-function
  (implies (and (consp functions) (equal (wasm-function-type-index (car functions)) 2)
                (<= (len functions) 1021))
           (equal (wasm-state-function 3 (wasm-writer-initial-state functions literals input growth))
                  (wasm-make-function nil nil (wasm-function-locals (car functions))
                                      (wasm-function-body (car functions)))))
  :hints (("Goal" :use ((:instance wasm-vector-ref-of-vector-of-list
                                  (index 3) (values (wasm-writer-functions functions))))
                  :expand ((wasm-host-defined-functions functions
                                                         (wasm-vector-of-list *wasm-writer-types*) nil))
                  :in-theory (disable wasm-vector-of-list wasm-vector-ref
                                      wasm-writer-initial-memory))))

; The writer resolves function indices zero, one, and two to its WASI imports.
(defthmd wasm-writer-import-functions
  (let ((machine (wasm-writer-initial-state functions literals input growth))
        (io '(:i32 :i32 :i32 :i32)))
    (implies (<= (len functions) 1021)
             (and (equal (wasm-state-function 0 machine)
                         (wasm-make-host-function io '(:i32) :fd-write))
                  (equal (wasm-state-function 1 machine)
                         (wasm-make-host-function '(:i32) nil :proc-exit))
                  (equal (wasm-state-function 2 machine)
                         (wasm-make-host-function io '(:i32) :fd-read)))))
  :hints (("Goal" :use ((:instance wasm-vector-ref-of-vector-of-list
                                  (index 0) (values (wasm-writer-functions functions)))
                        (:instance wasm-vector-ref-of-vector-of-list
                                   (index 1) (values (wasm-writer-functions functions)))
                        (:instance wasm-vector-ref-of-vector-of-list
                                   (index 2) (values (wasm-writer-functions functions))))
                  :in-theory (disable wasm-vector-of-list wasm-vector-ref
                                      wasm-writer-initial-memory))))

; The initialized command calls function three and maps a normal return to exit zero.
(defthmd wasm-writer-start-command
  (implies (and (consp functions) (<= (len functions) 1021)
                (equal (wasm-function-type-index (car functions)) 2))
           (equal (wasm-host-start-command (wasm-writer-module functions literals) steps
                                           (wasm-writer-initial-state functions literals input growth))
                  (mv-let (stop machine left)
                    (wasm-invoke 3 nil steps
                                 (wasm-writer-initial-state functions literals input growth))
                    (mv (wasm-host-observe (if (equal stop '(:returned)) '(:exit 0) stop) machine)
                        left))))
  :hints (("Goal" :in-theory (e/d (wasm-writer-start-function)
                                 (wasm-writer-module wasm-writer-initial-state wasm-state-function
                                  wasm-module-exports wasm-host-export
                                  wasm-invoke wasm-host-observe)))))

; A file with the writer layout invokes its first definition with the full budget.
(defthmd wasm-behaviour-of-writer-layout
  (mv-let (status module)
    (wasm-parse-module file)
    (implies (and (eq status :ok) (equal module (wasm-writer-module functions literals))
                  (true-listp literals) (<= (len literals) *wasm-writer-literal-limit*)
                  (consp functions) (<= (len functions) 1021)
                  (equal (wasm-function-type-index (car functions)) 2))
             (equal (wasm-behaviour-with-remaining-steps file input steps growth)
                    (mv-let (stop machine left)
                      (wasm-invoke 3 nil (nfix steps)
                                   (wasm-writer-initial-state functions literals input growth))
                      (mv (wasm-host-observe (if (equal stop '(:returned)) '(:exit 0) stop) machine)
                          left)))))
  :hints (("Goal" :in-theory (e/d (wasm-instantiate-of-writer-module wasm-writer-start-command)
                                 (wasm-parse-module wasm-instantiate wasm-writer-module
                                  wasm-writer-initial-state wasm-host-start-command
                                  wasm-invoke wasm-host-observe)))))

; The writer's call arguments select the buffer at address twelve and the
; four-byte result word at address eight.
(defthmd wasm-writer-wasi-io-layout
  (implies (and (wasm-writer-iovec-p memory) (natp fd) (< fd #x100000000))
           (wasm-wasi-io-layout-p (list fd 0 1 8) memory '((12 . 1)) 1))
  :hints (("Goal" :expand ((wasm-wasi-vectors 0 1 memory (wasm-memory-byte-limit memory) nil 0))
                  :in-theory (disable wasm-memory-read wasm-memory-byte-limit))))

; Reading one accessible byte into a list yields its little-endian value.
(local
 (defthm wasm-writer-read-bytes-one
   (equal (wasm-memory-read-bytes address 1 memory)
          (if (wasm-memory-in-bounds-p address 1 memory)
              (list (wasm-memory-read address 1 memory))
            nil))
   :hints (("Goal" :expand ((wasm-memory-read-bytes-loop address 1 (wasm-memory-tree memory) nil))
                   :in-theory (disable wasm-memory-tree-byte wasm-memory-in-bounds-p
                                       wasm-memory-tree)))))

; The writer's read call stores the next byte and records whether it read one.
(defthmd wasm-writer-fd-read
  (let ((input (wasm-wasi-env-stdin env)))
    (implies (and (wasm-writer-iovec-p memory) (not (wasm-wasi-env-io-denied-p 0 env)))
             (equal (wasm-wasi-call :fd-read '(0 0 1 8) memory (wasm-memory-byte-limit memory) env)
                    (if (consp input)
                        (mv nil '(0) (wasm-memory-write
                                      8 4 1 (wasm-memory-write-bytes 12 (list (car input)) memory))
                            (cons (cdr input) (cdr env)))
                      (mv nil '(0) (wasm-memory-write 8 4 0 memory) env)))))
  :hints (("Goal" :cases ((consp (wasm-wasi-env-stdin env)))
                  :use ((:instance wasm-wasi-call-fd-read-effect
                                   (args '(0 0 1 8)) (vectors '((12 . 1))) (capacity 1))
                        (:instance wasm-writer-wasi-io-layout (fd 0)))
                  :in-theory (disable wasm-wasi-call wasm-wasi-io-layout-p wasm-writer-iovec-p
                                      wasm-memory-byte-limit wasm-memory-write
                                      wasm-memory-write-bytes))))

; The writer's write call appends the byte to its selected stream and records one.
(defthmd wasm-writer-fd-write
  (implies (and (wasm-writer-iovec-p memory) (member-equal fd '(1 2))
                (not (wasm-wasi-env-io-denied-p fd env)))
           (equal (wasm-wasi-call :fd-write (list fd 0 1 8) memory (wasm-memory-byte-limit memory) env)
                  (mv nil '(0) (wasm-memory-write 8 4 1 memory)
                      (update-nth fd (cons (wasm-memory-read 12 1 memory) (nth fd env)) env))))
  :hints (("Goal" :use ((:instance wasm-wasi-call-fd-write-effect
                                   (args (list fd 0 1 8)) (vectors '((12 . 1))) (capacity 1))
                        (:instance wasm-writer-wasi-io-layout))
                  :in-theory (disable wasm-wasi-call wasm-wasi-io-layout-p wasm-memory-read
                                      wasm-memory-byte-limit wasm-memory-write
                                      wasm-memory-read-bytes))))

; Writing a singleton list has the effect of the scalar byte store.
(local
 (defthm wasm-writer-store-one-input-byte
   (equal (wasm-memory-write-bytes address (list byte) memory)
          (wasm-memory-write address 1 byte memory))
   :hints (("Goal" :expand ((wasm-memory-write-loop address 1 byte (wasm-memory-tree memory)))
                   :in-theory (disable wasm-memory-tree-put wasm-memory-tree
                                       wasm-memory-in-bounds-p)))))

; Stores after the vector table leave its descriptor and its bounds unchanged.
(local
 (defthm wasm-writer-iovec-of-later-store
   (implies (and (wasm-writer-iovec-p memory) (natp start) (<= 8 start)
                 (<= (wasm-memory-byte-limit memory) #x100000000))
            (wasm-writer-iovec-p (wasm-memory-write start size bits memory)))
   :hints (("Goal" :in-theory (disable wasm-memory-write wasm-memory-read
                                       wasm-memory-in-bounds-p wasm-memory-byte-limit)))))

; A writer I/O call preserves the one-byte descriptor for subsequent calls.
(defthmd wasm-writer-preserves-iovec
  (implies (and (wasm-writer-iovec-p memory)
                (<= (wasm-memory-byte-limit memory) #x100000000)
                (or (and (eq name :fd-read) (eql fd 0))
                    (and (eq name :fd-write) (member-equal fd '(1 2))))
                (not (wasm-wasi-env-io-denied-p fd env)))
           (wasm-writer-iovec-p
            (mv-nth 2 (wasm-wasi-call name (list fd 0 1 8) memory
                                      (wasm-memory-byte-limit memory) env))))
  :hints (("Goal" :in-theory (e/d (wasm-writer-fd-read wasm-writer-fd-write)
                                 (wasm-wasi-call wasm-writer-iovec-p wasm-memory-write
                                  wasm-memory-write-bytes wasm-memory-read
                                  wasm-memory-byte-limit)))))
