(in-package "BOYMOO-ISA")

(include-book "state")
(include-book "../memory/memory")

(set-verify-guards-eagerness 0)

; The Darwin constants below follow the arm64 VM parameters and the system
; call, errno and memory-mapping headers of XNU.

; Darwin's arm64 user mappings are aligned to 16 KiB.
(defconst *a64-darwin-page-size* #x4000)

; This is the first user address above the executable's low guard region.
(defconst *a64-darwin-user-minimum* #x100000000)

; This is the exclusive address limit from the arm64 VM parameters.
(defconst *a64-darwin-user-limit* #x7ffffe000000)

; A Darwin process has unread input, two reversed output streams, an
; exit status, the first candidate address for a new mapping and a
; physical memory size in bytes (or NIL to refuse the query).
(defun a64-darwin-environment (input mmap-base)
  (list input nil nil nil mmap-base #x200000000))

; The unread bytes of standard input.
(defun a64-darwin-stdin (environment)
  (nth 0 environment))

; The bytes written to standard output in stream order.
(defun a64-darwin-stdout (environment)
  (revappend (nth 1 environment) nil))

; The bytes written to standard error in stream order.
(defun a64-darwin-stderr (environment)
  (revappend (nth 2 environment) nil))

; The low byte of the exit argument, or NIL before exit.
(defun a64-darwin-exit-status (environment)
  (nth 3 environment))

; Round the number of bytes up to a whole number of Darwin pages.
(defun a64-darwin-round-pages (bytes)
  (ash (ash (+ bytes (1- *a64-darwin-page-size*)) -14) 14))

; An aligned range available for user mappings, including unmapped pages.
(defun a64-darwin-mapping-range-p (address size)
  (and (<= *a64-darwin-user-minimum* address)
       (equal (bits-u 14 address) 0)
       (<= (+ address size) *a64-darwin-user-limit*)))

; Split up to COUNT input bytes from the stream and report the unused count.
(defun a64-darwin-split-input (count input reversed)
  (declare (xargs :measure (nfix count)))
  (if (or (zp count) (atom input))
      (mv count (revappend reversed nil) input)
    (a64-darwin-split-input (1- count) (cdr input)
                           (cons (car input) reversed))))

; Return an error for an unmapped buffer and refuse a partially accessible
; transfer, whose effects depend on how Darwin copies to or from the buffer.
(defun a64-darwin-inaccessible-io (address size memory environment)
  (if (mem-overlap-p address size memory)
      (mv :unsupported-syscall-arguments 0 memory environment)
    (mv nil -14 memory environment)))

; Read from the finite byte stream on descriptor zero.
(defun a64-darwin-read (fd address count memory environment)
  (cond ((not (equal fd 0))
         (mv nil -9 memory environment))
        ((< #x7fffffff count)
         (mv :unsupported-syscall-arguments 0 memory environment))
        (t
         (mv-let (unused bytes input)
           (a64-darwin-split-input count (a64-darwin-stdin environment) nil)
           (let ((size (- count unused)))
             (if (or (zp size) (mem-allowed-p address size 2 memory))
                 (mv nil size (mem-write-bytes address bytes memory)
                     (update-nth 0 input environment))
               (a64-darwin-inaccessible-io address size memory environment)))))))

; Write to one of the two buffered output streams.
(defun a64-darwin-write (fd address count memory environment)
  (cond ((and (not (equal fd 1)) (not (equal fd 2)))
         (mv nil -9 memory environment))
        ((< #x7fffffff count)
         (mv :unsupported-syscall-arguments 0 memory environment))
        ((or (zp count) (mem-allowed-p address count 1 memory))
         (let ((bytes (mem-read-bytes address count memory)))
           (mv nil count memory
               (update-nth fd (revappend bytes (nth fd environment))
                           environment))))
        (t (a64-darwin-inaccessible-io address count memory environment))))

; Map private, anonymous read-write pages with zero contents. The automatic
; placement policy takes the next address above the previously chosen range.
(defun a64-darwin-mmap (args memory environment)
  (let* ((address (nth 0 args))
         (length (nth 1 args))
         (protection (bits-u 32 (nth 2 args)))
         (flags (bits-u 32 (nth 3 args)))
         (fd (bits-s 32 (nth 4 args)))
         (offset (nth 5 args))
         (fixed (equal flags #x1012)))
    (cond
     ((or (not (equal protection 3))
          (not (or fixed (and (equal flags #x1002) (equal address 0))))
          (not (equal fd -1))
          (not (equal offset 0)))
      (mv :unsupported-syscall-arguments 0 memory environment))
     ((and (not fixed) (equal length 0))
      (mv nil 0 memory environment))
     ((equal length 0)
      (mv :unsupported-syscall-arguments 0 memory environment))
     (t
      (let* ((start (if fixed address (nth 4 environment)))
             (size (a64-darwin-round-pages length)))
        (cond
         ((not (a64-darwin-mapping-range-p start size))
          (if (and fixed (not (equal (bits-u 14 start) 0)))
              (mv nil -22 memory environment)
            (mv :unsupported-syscall-arguments 0 memory environment)))
         ((and fixed (not (mem-allowed-p start size 3 memory)))
          (mv :unsupported-syscall-arguments 0 memory environment))
         ((and (not fixed) (mem-overlap-p start size memory))
          (mv :unsupported-syscall-arguments 0 memory environment))
         (t
          (mv nil start (mem-map start size 3 memory)
              (if fixed environment
                (update-nth 4 (+ start size) environment))))))))))

; Unmap the page interval covering a nonempty range at an aligned address.
(defun a64-darwin-munmap (address length memory environment)
  (let ((size (a64-darwin-round-pages length)))
    (cond ((or (zp length) (not (equal (bits-u 14 address) 0)))
           (mv nil -22 memory environment))
          ((not (a64-darwin-mapping-range-p address size))
           (mv :unsupported-syscall-arguments 0 memory environment))
          (t (mv nil 0 (mem-unmap address size memory) environment)))))

; Only the read of sysctl({CTL_HW, HW_MEMSIZE}, 2, out, &size, NULL, 0)
; into an eight-byte buffer. The returned size is also eight.
(defun a64-darwin-memsize (args memory environment)
  (let ((name (nth 0 args)) (out (nth 2 args)) (size (nth 3 args))
        (ram (nth 5 environment)))
    (cond ((not (and (equal (nth 1 args) 2)
                     (equal (nth 4 args) 0) (equal (nth 5 args) 0)
                     (mem-allowed-p name 8 1 memory)
                     (equal (mem-read name 4 memory) 6)
                     (equal (mem-read (+ name 4) 4 memory) 24)
                     (mem-allowed-p size 8 3 memory)
                     (equal (mem-read size 8 memory) 8)
                     (mem-allowed-p out 8 2 memory)))
           (mv :unsupported-syscall-arguments 0 memory environment))
          ((not (integerp ram)) (mv nil -1 memory environment))
          (t (mv nil 0 (mem-write size 8 8 (mem-write out 8 ram memory))
                 environment)))))

; Dispatch the XNU system call numbers used by the supported executables.
; A returning call gives a nonnegative result or a negated errno.
(defun a64-darwin-call (number args memory environment)
  (case number
    (1 (mv :exit 0 memory
           (update-nth 3 (bits-u 8 (car args)) environment)))
    (3 (a64-darwin-read (bits-s 32 (car args)) (cadr args) (caddr args)
                        memory environment))
    (4 (a64-darwin-write (bits-s 32 (car args)) (cadr args) (caddr args)
                         memory environment))
    (73 (a64-darwin-munmap (car args) (cadr args) memory environment))
    (197 (a64-darwin-mmap args memory environment))
    (202 (a64-darwin-memsize args memory environment))
    (otherwise (mv :unsupported-syscall 0 memory environment))))

; A Darwin Unix call returns a value or positive errno in X0, zero in X1,
; and its error indicator in carry. The other NZCV bits are preserved.
(defun a64-darwin-return (result machine)
  (let ((errorp (< result 0)))
    (a64-set-c (if errorp 1 0)
               (a64-write-reg
                1 64 nil 0
                (a64-write-reg 0 64 nil (if errorp (- result) result)
                               machine)))))

; A Darwin exit retains only the low byte of the exit argument.
(defthm a64-darwin-exit-status-after-call
  (equal (a64-darwin-exit-status
          (mv-nth 3 (a64-darwin-call 1 args memory environment)))
         (bits-u 8 (car args))))

; A read into writable memory installs the bytes it takes from stdin.
(defthmd a64-darwin-read-effect
  (mv-let (unused bytes input)
    (a64-darwin-split-input count (a64-darwin-stdin environment) nil)
    (let ((size (- count unused)))
      (implies (and (natp count) (<= count #x7fffffff)
                    (mem-allowed-p address size 2 memory))
               (equal (a64-darwin-call 3 (list 0 address count)
                                      memory environment)
                      (mv nil size (mem-write-bytes address bytes memory)
                          (update-nth 0 input environment))))))
  :hints (("Goal" :in-theory (disable a64-darwin-split-input
                                     mem-write-bytes mem-allowed-p))))

; A write from readable memory appends the selected bytes to its stream.
(defthmd a64-darwin-write-effect
  (implies (and (or (equal fd 1) (equal fd 2))
                (natp count) (<= count #x7fffffff)
                (mem-allowed-p address count 1 memory))
           (equal (a64-darwin-call 4 (list fd address count)
                                  memory environment)
                  (mv nil count memory
                      (update-nth fd
                                  (revappend (mem-read-bytes address count memory)
                                             (nth fd environment))
                                  environment))))
  :hints (("Goal" :in-theory (disable mem-read-bytes mem-allowed-p))))

; A fixed mapping replaces the full rounded interval of read-write pages.
(defthmd a64-darwin-fixed-mmap-effect
  (let ((size (a64-darwin-round-pages length)))
    (implies (and (posp length)
                  (a64-darwin-mapping-range-p address size)
                  (mem-allowed-p address size 3 memory))
             (equal (a64-darwin-call 197 (list address length 3 #x1012 -1 0)
                                    memory environment)
                    (mv nil address (mem-map address size 3 memory)
                        environment))))
  :hints (("Goal" :in-theory (disable a64-darwin-mapping-range-p
                                     a64-darwin-round-pages mem-map mem-allowed-p))))

; An automatic mapping uses the designated address if the interval is free.
(defthmd a64-darwin-automatic-mmap-effect
  (let ((address (nth 4 environment))
        (size (a64-darwin-round-pages length)))
    (implies (and (posp length)
                  (a64-darwin-mapping-range-p address size)
                  (not (mem-overlap-p address size memory)))
             (equal (a64-darwin-call 197 (list 0 length 3 #x1002 -1 0)
                                    memory environment)
                    (mv nil address (mem-map address size 3 memory)
                        (update-nth 4 (+ address size) environment)))))
  :hints (("Goal" :in-theory (disable a64-darwin-mapping-range-p
                                     a64-darwin-round-pages mem-map
                                     mem-overlap-p))))

; A valid unmap removes the whole rounded interval.
(defthmd a64-darwin-munmap-effect
  (let ((size (a64-darwin-round-pages length)))
    (implies (and (posp length)
                  (a64-darwin-mapping-range-p address size))
             (equal (a64-darwin-call 73 (list address length)
                                    memory environment)
                    (mv nil 0 (mem-unmap address size memory) environment))))
  :hints (("Goal" :in-theory (disable a64-darwin-round-pages mem-unmap
                                     bits-u))))

; A query of hw.memsize with valid buffers writes the size in bytes
; and the length of the result, or reports a refusal without a write.
(defthmd a64-darwin-memsize-effect
  (let ((ram (nth 5 environment)))
    (implies (and (mem-allowed-p name 8 1 memory)
                  (equal (mem-read name 4 memory) 6)
                  (equal (mem-read (+ name 4) 4 memory) 24)
                  (mem-allowed-p size 8 3 memory)
                  (equal (mem-read size 8 memory) 8)
                  (mem-allowed-p out 8 2 memory))
             (equal (a64-darwin-call 202 (list name 2 out size 0 0)
                                     memory environment)
                    (if (integerp ram)
                        (mv nil 0 (mem-write size 8 8 (mem-write out 8 ram memory))
                            environment)
                      (mv nil -1 memory environment)))))
  :hints (("Goal" :in-theory (disable mem-allowed-p mem-read mem-write))))

; A carry update preserves general register and stack pointer reads.
(local
 (defthm a64-darwin-register-read-of-set-c
   (equal (a64-read-reg reg width use-sp (a64-set-c carry machine))
          (a64-read-reg reg width use-sp machine))
   :hints (("Goal" :in-theory (disable a64-sp a64-registers a64-nzcv
                                      a64-set-nzcv bits-u a64-c)))))

; A Darwin return writes X0 and clears X1, with the error indicated in C.
(defthmd a64-darwin-return-registers
  (let ((next (a64-darwin-return result machine)))
    (and (equal (a64-read-reg 0 64 nil next)
                (bits-u 64 (if (< result 0) (- result) result)))
         (equal (a64-read-reg 1 64 nil next) 0)
         (equal (a64-c next) (if (< result 0) 1 0))))
  :hints (("Goal" :in-theory (disable a64-write-reg a64-read-reg
                                     a64-set-c a64-set-nzcv a64-c
                                     a64-nzcv bits-u))))

; A Darwin return preserves N, Z and V.
(defthmd a64-darwin-return-preserves-other-flags
  (implies (member-equal bit '(0 2 3))
           (equal (bits-bit bit (a64-nzcv (a64-darwin-return result machine)))
                  (bits-bit bit (a64-nzcv machine))))
  :hints (("Goal" :in-theory (disable bits-bit a64-nzcv a64-write-reg
                                     a64-set-c a64-set-nzcv))))
