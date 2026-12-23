(in-package "BOYMOO-ISA")

(include-book "memory")

; WASI Snapshot Preview 1 defines fd_read and fd_write on vectors of
; byte buffers and proc_exit on an unsigned 32-bit exit code. The model
; uses a finite input stream and two collecting output streams. There are
; no preopened files. Descriptor zero is open for reading, and descriptors
; one and two are open for writing. The environment can remove their I/O rights.

; An environment starts with the supplied input and empty output streams.
(defun wasm-wasi-env (input memory-index)
  (list input nil nil memory-index))

; This gives the input bytes that have yet to be read.
(defun wasm-wasi-env-stdin (env)
  (car env))

; This gives the standard output bytes in stream order.
(defun wasm-wasi-env-stdout (env)
  (revappend (cadr env) nil))

; This gives the standard error bytes in stream order.
(defun wasm-wasi-env-stderr (env)
  (revappend (caddr env) nil))

; This gives the index of the exported memory, or nil when it is absent.
(defun wasm-wasi-env-memory-index (env)
  (cadddr env))

; The environment tail records descriptors whose I/O rights have been removed.
(defun wasm-wasi-env-io-denied-p (fd env)
  (consp (member-equal fd (cddddr env))))

; This removes a descriptor's I/O rights from a stream environment.
(defun wasm-wasi-env-deny-io (fd env)
  (if (wasm-wasi-env-io-denied-p fd env)
      env
    (list* (car env) (cadr env) (caddr env) (cadddr env)
           (cons fd (cddddr env)))))

; This recognizes COUNT arguments with the bit patterns of i32 values.
(defun wasm-wasi-i32-arguments-p (count args)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      (null args)
    (and (consp args)
         (natp (car args))
         (< (car args) #x100000000)
         (wasm-wasi-i32-arguments-p (1- count) (cdr args)))))

; An ABI pointer starts within memory and its byte span fits in memory.
(defun wasm-wasi-span-p (address size byte-limit)
  (and (< address byte-limit)
       (<= (+ address size) byte-limit)))

; This reads all iovec or ciovec pairs before the call modifies memory.
; Their buf and buf_len fields are 32-bit words at offsets zero and four.
(defun wasm-wasi-vectors (table count memory byte-limit reversed total)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      (mv nil (revappend reversed nil) total)
    (let* ((address (wasm-memory-read table 4 memory))
           (size (wasm-memory-read (+ table 4) 4 memory))
           (total (+ total size)))
      (if (wasm-wasi-span-p address size byte-limit)
          (wasm-wasi-vectors (+ table 8) (1- count) memory
                             byte-limit (cons (cons address size) reversed)
                             total)
        (mv '(:unsupported :wasi-buffer-bounds) nil 0)))))

; This reads at most SIZE input bytes and returns their suffix and count.
(defun wasm-wasi-read-prefix (size input reversed count)
  (declare (xargs :measure (nfix size)))
  (if (or (zp size) (atom input))
      (mv (revappend reversed nil) input count)
    (wasm-wasi-read-prefix (1- size) (cdr input) (cons (car input) reversed)
                           (1+ count))))

; This fills the input vectors in order until their space or input runs out.
(defun wasm-wasi-read-vectors (vectors input memory count)
  (if (or (atom vectors) (atom input))
      (mv memory input count)
    (let ((vector (car vectors)))
      (mv-let (bytes left count)
        (wasm-wasi-read-prefix (cdr vector) input nil count)
        (wasm-wasi-read-vectors (cdr vectors) left
                                (wasm-memory-write-bytes (car vector) bytes memory)
                                count)))))

; This places the buffers in the reversed stream in their vector order.
(defun wasm-wasi-write-vectors (vectors memory reversed)
  (if (endp vectors)
      reversed
    (let* ((vector (car vectors))
           (bytes (wasm-memory-read-bytes (car vector) (cdr vector) memory)))
      (wasm-wasi-write-vectors (cdr vectors) memory (revappend bytes reversed)))))

; WASI Snapshot Preview 1 assigns badf the value eight.
(defconst *wasm-wasi-badf* 8)

; WASI Snapshot Preview 1 assigns overflow the value 61.
(defconst *wasm-wasi-overflow* 61)

; WASI Snapshot Preview 1 assigns notcapable the value 76.
(defconst *wasm-wasi-notcapable* 76)

; This gives the errno for a missing descriptor, missing right or wrong open mode.
(defun wasm-wasi-fd-error (writep fd env)
  (cond ((not (member-equal fd '(0 1 2))) *wasm-wasi-badf*)
        ((wasm-wasi-env-io-denied-p fd env) *wasm-wasi-notcapable*)
        ((if writep (eql fd 0) (not (eql fd 0))) *wasm-wasi-badf*)
        (t nil)))

; The collecting streams accept the capacity, and a read also stops at end of
; input. The returned size must fit the unsigned word of WASI Snapshot Preview 1.
(defun wasm-wasi-transfer-overflow-p (writep capacity input)
  (and (<= #x100000000 capacity)
       (or writep
           (and (consp input) (<= #x100000000 (length input))))))

; This applies fd_read or fd_write after the complete vector list is checked.
(defun wasm-wasi-transfer (writep fd vectors capacity result memory env)
  (let ((fd-error (wasm-wasi-fd-error writep fd env))
        (input (wasm-wasi-env-stdin env)))
    (cond (fd-error (mv nil (list fd-error) memory env))
          ((wasm-wasi-transfer-overflow-p writep capacity input)
           (mv nil (list *wasm-wasi-overflow*) memory env))
          (writep
           (let* ((stream (if (eql fd 1) 1 2))
                  (env (if (zp capacity)
                           env
                         (update-nth stream
                                     (wasm-wasi-write-vectors vectors memory (nth stream env))
                                     env))))
             (mv nil '(0) (wasm-memory-write result 4 capacity memory) env)))
          (t
           (mv-let (memory left count)
             (wasm-wasi-read-vectors vectors input memory 0)
             (mv nil '(0) (wasm-memory-write result 4 count memory)
                 (if (zp count) env (cons left (cdr env)))))))))

; This checks the memory, result word and vector table before transferring bytes.
(defun wasm-wasi-io (writep args memory byte-limit env)
  (let ((fd (car args))
        (table (cadr args))
        (count (caddr args))
        (result (cadddr args)))
    (cond ((not (and (consp memory)
                     (equal byte-limit (wasm-memory-byte-limit memory))))
           (mv '(:link :wasi-memory) nil memory env))
          ((not (and (wasm-wasi-span-p result 4 byte-limit)
                     (wasm-wasi-span-p table (* 8 count) byte-limit)))
           (mv '(:unsupported :wasi-buffer-bounds) nil memory env))
          (t (mv-let (stop vectors capacity)
               (wasm-wasi-vectors table count memory byte-limit nil 0)
               (if stop
                   (mv stop nil memory env)
                 (wasm-wasi-transfer writep fd vectors capacity result memory env)))))))

; The selected preview 1 host function returns a stop, results, memory and environment.
; The signatures and result words follow fd_read, fd_write and proc_exit in
; WASI Snapshot Preview 1. The exit code survives as its full unsigned value.
(defun wasm-wasi-call (name args memory byte-limit env)
  (case name
    ((:fd-read :fd-write)
     (if (wasm-wasi-i32-arguments-p 4 args)
         (wasm-wasi-io (eq name :fd-write) args memory byte-limit env)
       (mv '(:link :wasi-arguments) nil memory env)))
    (:proc-exit
     (if (wasm-wasi-i32-arguments-p 1 args)
         (mv (list :exit (car args)) nil memory env)
       (mv '(:link :wasi-arguments) nil memory env)))
    (otherwise (mv '(:unsupported :wasi-function) nil memory env))))

; A well-typed proc_exit stops without modifying the memory or streams.
(defthm wasm-wasi-call-proc-exit
  (implies (and (natp code) (< code #x100000000))
           (equal (wasm-wasi-call :proc-exit (list code) memory byte-limit env)
                  (mv (list :exit code) nil memory env))))

; A read through the host preserves any bytes already written to either stream.
(defthm wasm-wasi-call-fd-read-preserves-output
  (let ((next-env (mv-nth 3 (wasm-wasi-call :fd-read args memory byte-limit env))))
    (and (equal (wasm-wasi-env-stdout next-env) (wasm-wasi-env-stdout env))
         (equal (wasm-wasi-env-stderr next-env) (wasm-wasi-env-stderr env))))
  :hints (("Goal" :in-theory (disable wasm-wasi-vectors wasm-wasi-read-vectors
                                      wasm-memory-write wasm-memory-byte-limit))))

; A write through the host preserves the bytes still available as input.
(defthm wasm-wasi-call-fd-write-preserves-input
  (equal (wasm-wasi-env-stdin
          (mv-nth 3 (wasm-wasi-call :fd-write args memory byte-limit env)))
         (wasm-wasi-env-stdin env))
  :hints (("Goal" :in-theory (disable wasm-wasi-vectors wasm-wasi-write-vectors
                                      wasm-memory-write wasm-memory-byte-limit))))

; The memory selected at instantiation is retained through every host call.
(defthm wasm-wasi-call-preserves-memory-index
  (equal (wasm-wasi-env-memory-index
          (mv-nth 3 (wasm-wasi-call name args memory byte-limit env)))
         (wasm-wasi-env-memory-index env))
  :hints (("Goal" :in-theory (disable wasm-wasi-vectors wasm-wasi-read-vectors
                                      wasm-wasi-write-vectors wasm-memory-write
                                      wasm-memory-byte-limit))))

; A read at end of input returns success and stores zero in the result word.
(defthm wasm-wasi-call-fd-read-at-eof
  (let* ((args (list 0 table count result))
         (byte-limit (wasm-memory-byte-limit memory)))
    (implies (and (atom (wasm-wasi-env-stdin env))
                  (not (wasm-wasi-env-io-denied-p 0 env))
                  (consp memory)
                  (wasm-wasi-i32-arguments-p 4 args)
                  (wasm-wasi-span-p result 4 byte-limit)
                  (wasm-wasi-span-p table (* 8 count) byte-limit)
                  (not (mv-nth 0 (wasm-wasi-vectors table count memory byte-limit nil 0))))
             (equal (wasm-wasi-call :fd-read args memory byte-limit env)
                    (mv nil '(0) (wasm-memory-write result 4 0 memory) env))))
  :hints (("Goal" :in-theory (disable wasm-wasi-i32-arguments-p wasm-wasi-span-p
                                      wasm-wasi-vectors wasm-memory-write
                                      wasm-memory-byte-limit))))

; A vector table of length one yields the buffer and byte count it contains.
(local
 (defthm wasm-wasi-vectors-one
   (let ((address (wasm-memory-read table 4 memory))
         (size (wasm-memory-read (+ table 4) 4 memory)))
     (implies (and (wasm-wasi-span-p address size byte-limit)
                   (natp size)
                   (< size #x100000000))
              (equal (wasm-wasi-vectors table 1 memory byte-limit nil 0)
                     (mv nil (list (cons address size)) size))))
   :hints (("Goal" :expand ((wasm-wasi-vectors table 1 memory byte-limit nil 0))
            :in-theory (disable wasm-wasi-span-p wasm-memory-read)))))

; A one-byte read takes the next input byte and stores one in the result word.
(defthm wasm-wasi-call-fd-read-one-byte
  (let* ((args (list 0 table 1 result))
         (input (wasm-wasi-env-stdin env))
         (byte-limit (wasm-memory-byte-limit memory))
         (address (wasm-memory-read table 4 memory)))
    (implies (and (consp input)
                  (not (wasm-wasi-env-io-denied-p 0 env))
                  (consp memory)
                  (wasm-wasi-i32-arguments-p 4 args)
                  (wasm-wasi-span-p result 4 byte-limit)
                  (wasm-wasi-span-p table 8 byte-limit)
                  (wasm-wasi-span-p address 1 byte-limit)
                  (equal (wasm-memory-read (+ table 4) 4 memory) 1))
             (equal (wasm-wasi-call :fd-read args memory byte-limit env)
                    (mv nil '(0)
                        (wasm-memory-write
                         result 4 1 (wasm-memory-write-bytes address (list (car input)) memory))
                        (cons (cdr input) (cdr env))))))
  :hints (("Goal" :in-theory (disable wasm-wasi-i32-arguments-p wasm-wasi-span-p
                                      wasm-memory-read wasm-memory-write-bytes
                                      wasm-memory-write wasm-memory-byte-limit))))

; A single-buffer write copies the buffer to the selected stream and stores its size.
(defthm wasm-wasi-call-fd-write-one
  (let* ((args (list fd table 1 result))
         (byte-limit (wasm-memory-byte-limit memory))
         (address (wasm-memory-read table 4 memory))
         (size (wasm-memory-read (+ table 4) 4 memory)))
    (implies (and (or (equal fd 1) (equal fd 2))
                  (not (wasm-wasi-env-io-denied-p fd env))
                  (consp memory)
                  (wasm-wasi-i32-arguments-p 4 args)
                  (wasm-wasi-span-p result 4 byte-limit)
                  (wasm-wasi-span-p table 8 byte-limit)
                  (wasm-wasi-span-p address size byte-limit)
                  (natp size)
                  (< size #x100000000))
             (let ((stream (if (equal fd 1) 1 2)))
               (equal (wasm-wasi-call :fd-write args memory byte-limit env)
                      (mv nil '(0) (wasm-memory-write result 4 size memory)
                          (if (zp size)
                              env
                            (update-nth stream
                                        (revappend (wasm-memory-read-bytes address size memory)
                                                   (nth stream env))
                                        env)))))))
  :hints (("Goal" :in-theory (disable wasm-wasi-i32-arguments-p wasm-wasi-span-p
                                      wasm-memory-read wasm-memory-read-bytes
                                      wasm-memory-write wasm-memory-byte-limit))))

; A host call that returns produces one i32 errno from a read or a write.
(defthm wasm-wasi-call-return-shape
  (mv-let (stop results next-memory next-env)
    (wasm-wasi-call name args memory byte-limit env)
    (declare (ignore next-memory next-env))
    (implies (not stop)
             (and (or (eq name :fd-read) (eq name :fd-write))
                  (wasm-wasi-i32-arguments-p 1 results)
                  (or (equal results '(0)) (equal results '(8))
                      (equal results '(61)) (equal results '(76))))))
  :hints (("Goal" :in-theory (disable wasm-wasi-vectors wasm-wasi-read-vectors
                                      wasm-wasi-write-vectors wasm-memory-write
                                      wasm-wasi-transfer-overflow-p wasm-memory-byte-limit))))

; Installing bytes from the input stream preserves the shape of its memory.
(local
 (defthm wasm-wasi-memory-limits-of-write-bytes
   (let ((next-memory (wasm-memory-write-bytes address bytes memory)))
     (and (equal (wasm-memory-byte-limit next-memory) (wasm-memory-byte-limit memory))
          (equal (wasm-memory-maximum next-memory) (wasm-memory-maximum memory))))
   :hints (("Goal" :in-theory (disable wasm-memory-write-bytes-loop
                                       wasm-memory-in-bounds-p)))))

; Filling a sequence of input buffers changes their contents only.
(local
 (defthm wasm-wasi-read-vectors-preserve-memory-limits
   (let ((next-memory (mv-nth 0 (wasm-wasi-read-vectors vectors input memory count))))
     (and (equal (wasm-memory-byte-limit next-memory) (wasm-memory-byte-limit memory))
          (equal (wasm-memory-maximum next-memory) (wasm-memory-maximum memory))))
   :hints (("Goal" :induct (wasm-wasi-read-vectors vectors input memory count)
            :in-theory (disable wasm-memory-write-bytes wasm-wasi-read-prefix
                                wasm-memory-byte-limit wasm-memory-maximum)))))

; The WASI imports preserve the current and maximum sizes of linear memory.
(defthm wasm-wasi-call-preserves-memory-limits
  (let ((next-memory (mv-nth 2 (wasm-wasi-call name args memory byte-limit env))))
    (and (equal (wasm-memory-byte-limit next-memory) (wasm-memory-byte-limit memory))
         (equal (wasm-memory-maximum next-memory) (wasm-memory-maximum memory))))
  :hints (("Goal" :in-theory (disable wasm-wasi-vectors wasm-wasi-read-vectors
                                      wasm-wasi-write-vectors wasm-memory-write
                                      wasm-memory-byte-limit wasm-memory-maximum))))

; These arguments name in-bounds result and vector storage. VECTORS and
; CAPACITY are the descriptors and aggregate size before any transfer.
(defun wasm-wasi-io-layout-p (args memory vectors capacity)
  (let ((byte-limit (wasm-memory-byte-limit memory))
        (table (cadr args))
        (count (caddr args)))
    (and (consp memory)
         (wasm-wasi-i32-arguments-p 4 args)
         (wasm-wasi-span-p (cadddr args) 4 byte-limit)
         (wasm-wasi-span-p table (* 8 count) byte-limit)
         (mv-let (stop decoded total)
           (wasm-wasi-vectors table count memory byte-limit nil 0)
           (and (not stop) (equal decoded vectors) (equal total capacity))))))

; A successful read fills the saved descriptors in order and stores
; its actual byte count after the buffer writes.
(defthmd wasm-wasi-call-fd-read-effect
  (let ((input (wasm-wasi-env-stdin env))
        (byte-limit (wasm-memory-byte-limit memory)))
    (implies (and (wasm-wasi-io-layout-p args memory vectors capacity)
                  (not (wasm-wasi-fd-error nil (car args) env))
                  (not (wasm-wasi-transfer-overflow-p nil capacity input)))
             (mv-let (next-memory left count)
               (wasm-wasi-read-vectors vectors input memory 0)
               (equal (wasm-wasi-call :fd-read args memory byte-limit env)
                      (mv nil '(0) (wasm-memory-write (cadddr args) 4 count next-memory)
                          (if (zp count) env (cons left (cdr env))))))))
  :hints (("Goal" :in-theory (disable wasm-wasi-i32-arguments-p wasm-wasi-span-p
                                      wasm-wasi-vectors wasm-wasi-fd-error
                                      wasm-wasi-transfer-overflow-p wasm-wasi-read-vectors
                                      wasm-memory-byte-limit wasm-memory-write))))

; A successful write collects its buffers from the incoming memory and
; then writes the aggregate byte count to the result word.
(defthmd wasm-wasi-call-fd-write-effect
  (let ((stream (if (eql (car args) 1) 1 2))
        (byte-limit (wasm-memory-byte-limit memory)))
    (implies (and (wasm-wasi-io-layout-p args memory vectors capacity)
                  (not (wasm-wasi-fd-error t (car args) env))
                  (not (wasm-wasi-transfer-overflow-p t capacity (wasm-wasi-env-stdin env))))
             (equal (wasm-wasi-call :fd-write args memory byte-limit env)
                    (mv nil '(0) (wasm-memory-write (cadddr args) 4 capacity memory)
                        (if (zp capacity)
                            env
                          (update-nth stream
                                      (wasm-wasi-write-vectors vectors memory (nth stream env))
                                      env))))))
  :hints (("Goal" :in-theory (disable wasm-wasi-i32-arguments-p wasm-wasi-span-p
                                      wasm-wasi-vectors wasm-wasi-fd-error
                                      wasm-wasi-transfer-overflow-p wasm-wasi-write-vectors
                                      wasm-memory-byte-limit wasm-memory-write))))

; An admitted I/O layout with a descriptor error returns that errno.
(defthmd wasm-wasi-call-io-descriptor-error
  (let* ((writep (eq name :fd-write))
         (errno (wasm-wasi-fd-error writep (car args) env)))
    (implies (and (or (eq name :fd-read) (eq name :fd-write))
                  (wasm-wasi-io-layout-p args memory vectors capacity)
                  errno)
             (equal (wasm-wasi-call name args memory (wasm-memory-byte-limit memory) env)
                    (mv nil (list errno) memory env))))
  :hints (("Goal" :in-theory (disable wasm-wasi-i32-arguments-p wasm-wasi-span-p
                                      wasm-wasi-vectors wasm-wasi-fd-error
                                      wasm-memory-byte-limit))))

; A transfer whose chosen count exceeds the result type returns overflow.
(defthmd wasm-wasi-call-io-overflow
  (let ((writep (eq name :fd-write)))
    (implies (and (or (eq name :fd-read) (eq name :fd-write))
                  (wasm-wasi-io-layout-p args memory vectors capacity)
                  (not (wasm-wasi-fd-error writep (car args) env))
                  (wasm-wasi-transfer-overflow-p writep capacity (wasm-wasi-env-stdin env)))
             (equal (wasm-wasi-call name args memory (wasm-memory-byte-limit memory) env)
                    (mv nil (list *wasm-wasi-overflow*) memory env))))
  :hints (("Goal" :in-theory (disable wasm-wasi-i32-arguments-p wasm-wasi-span-p
                                      wasm-wasi-vectors wasm-wasi-fd-error
                                      wasm-wasi-transfer-overflow-p wasm-memory-byte-limit))))

; A terminal or erroneous call carries the incoming memory and environment.
(defthm wasm-wasi-call-preserves-effects-on-error
  (mv-let (stop results next-memory next-env)
    (wasm-wasi-call name args memory byte-limit env)
    (implies (or stop (not (equal results '(0))))
             (and (equal next-memory memory) (equal next-env env))))
  :hints (("Goal" :in-theory (disable wasm-wasi-vectors wasm-wasi-read-vectors
                                      wasm-wasi-write-vectors wasm-memory-write
                                      wasm-wasi-transfer-overflow-p wasm-memory-byte-limit))))

; A host call carries forward the configured removal of each I/O right.
(defthm wasm-wasi-call-preserves-io-rights
  (equal (wasm-wasi-env-io-denied-p
          fd (mv-nth 3 (wasm-wasi-call name args memory byte-limit env)))
         (wasm-wasi-env-io-denied-p fd env))
  :hints (("Goal" :in-theory (disable wasm-wasi-vectors wasm-wasi-read-vectors
                                      wasm-wasi-write-vectors wasm-memory-write
                                      wasm-wasi-transfer-overflow-p wasm-memory-byte-limit))))

; A vector walk stops only when a buffer span fails the embedding check.
(local
 (defthm wasm-wasi-vectors-stop-reason
   (let ((stop (mv-nth 0 (wasm-wasi-vectors table count memory byte-limit reversed total))))
     (implies stop (equal stop '(:unsupported :wasi-buffer-bounds))))
   :hints (("Goal" :induct (wasm-wasi-vectors table count memory byte-limit reversed total)
                   :in-theory (disable wasm-memory-read wasm-wasi-span-p)))))

; The embedding stops on an invalid result, table or buffer span before I/O.
(defthmd wasm-wasi-call-io-out-of-bounds
  (let* ((byte-limit (wasm-memory-byte-limit memory))
         (table (cadr args))
         (count (caddr args)))
    (implies (and (or (eq name :fd-read) (eq name :fd-write))
                  (consp memory) (wasm-wasi-i32-arguments-p 4 args)
                  (or (not (wasm-wasi-span-p (cadddr args) 4 byte-limit))
                      (not (wasm-wasi-span-p table (* 8 count) byte-limit))
                      (mv-nth 0 (wasm-wasi-vectors table count memory byte-limit nil 0))))
             (equal (wasm-wasi-call name args memory byte-limit env)
                    (mv '(:unsupported :wasi-buffer-bounds) nil memory env))))
  :hints (("Goal" :in-theory (disable wasm-wasi-i32-arguments-p wasm-wasi-span-p
                                      wasm-wasi-vectors wasm-wasi-transfer
                                      wasm-memory-byte-limit))))
