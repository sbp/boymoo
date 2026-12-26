(in-package "BOYMOO-ISA")

(include-book "../memory/memory")

(set-verify-guards-eagerness 0)

; The call definitions follow the Linux manual pages read(2), write(2),
; _exit(2), exit_group(2), sysinfo(2), mmap(2), munmap(2) and madvise(2).
; Each call returns a stop, a signed result, the memory and the process
; environment.

; This is the lowest address available for unprivileged mappings.
(defconst *linux-mmap-min-address* #x10000)

; This is the largest positive 32-bit signed integer.
(defconst *linux-int-max* #x7fffffff)

; This is the exclusive limit of a 64-bit address.
(defconst *linux-address-limit* (ash 1 64))

; Give the low WIDTH bits of a register value as a natural number.
(defun linux-low-bits (width value)
  (let ((value (ifix value)))
    (- value (ash (ash value (- width)) width))))

; Give the number of page-offset bits for a supported page size.
(defun linux-page-bits (page-size)
  (case page-size
    (4096 12)
    (16384 14)
    (65536 16)
    (otherwise nil)))

; Give the start of the page containing ADDRESS.
(defun linux-page-start (address page-bits)
  (ash (ash address (- page-bits)) page-bits))

; Give the smallest page boundary at or above ADDRESS.
(defun linux-page-end (address page-size page-bits)
  (linux-page-start (+ address (- page-size 1)) page-bits))

; A little-endian struct sysinfo for the 64-bit Linux ABIs. The memory
; counts are at bytes 32 and 64 and their unit in bytes is at 104.
; This constructor chooses zero for the other fields.
(defun linux-sysinfo-value (ram swap unit)
  (+ (ash (linux-low-bits 64 ram) 256)
     (ash (linux-low-bits 64 swap) 512)
     (ash (linux-low-bits 32 unit) 832)))

; Make an environment with a page size and an automatic mapping policy.
; INPUT is a proper list of octets. The mapping base and limit are page
; boundaries. Field 7 tracks private anonymous mappings. Field 8 chooses
; the sysinfo image (by default 8 GiB and no swap), or NIL for refusal.
(defun linux-env-configure (input page-size mmap-base user-limit)
  (list input nil nil nil page-size mmap-base user-limit (mem-empty)
        (linux-sysinfo-value #x200000000 0 1)))

; Select the integer whose low 112 bytes give the answer, or NIL to refuse.
(defun linux-env-with-sysinfo (info env)
  (update-nth 8 info env))

; Make an environment with 4096-byte pages and a 38-bit user address space.
(defun linux-env-init (input)
  (linux-env-configure input 4096 #x100000000 #x4000000000))

; Give the input bytes still available to read.
(defun linux-env-stdin (env)
  (nth 0 env))

; Give the output bytes in the order in which they were written.
(defun linux-env-stdout (env)
  (revappend (nth 1 env) nil))

; Give the error bytes in the order in which they were written.
(defun linux-env-stderr (env)
  (revappend (nth 2 env) nil))

; Give the exit byte, or NIL for a process which has not exited.
(defun linux-env-exit-status (env)
  (nth 3 env))

; Give the configured page size.
(defun linux-env-page-size (env)
  (nth 4 env))

; Give the next address from which the automatic mapping search starts.
(defun linux-env-mmap-cursor (env)
  (nth 5 env))

; Give the exclusive upper bound of user virtual addresses.
(defun linux-env-user-limit (env)
  (nth 6 env))

; Give the coverage of the tracked private anonymous mappings.
(defun linux-env-anonymous (env)
  (nth 7 env))

; Record an initialized private anonymous range in the environment.
(defun linux-env-add-anonymous (addr len env)
  (update-nth 7 (mem-map addr len 0 (linux-env-anonymous env)) env))

; Remove any tracked anonymous mappings in an unmapped span.
(defun linux-env-remove-anonymous (addr len env)
  (update-nth 7 (mem-unmap addr len (linux-env-anonymous env)) env))

; Check the page size, automatic mapping cursor and user address limit.
(defun linux-address-domain-p (env)
  (let* ((page-bits (linux-page-bits (linux-env-page-size env)))
         (limit (linux-env-user-limit env))
         (cursor (linux-env-mmap-cursor env)))
    (and page-bits (natp limit) (natp cursor)
         (<= *linux-mmap-min-address* limit)
         (<= limit *linux-address-limit*)
         (<= *linux-mmap-min-address* cursor)
         (<= cursor limit)
         (equal limit (linux-page-start limit page-bits))
         (equal cursor (linux-page-start cursor page-bits)))))

; Check the user address interval without reducing its exclusive end.
(defun linux-user-range-p (addr len env)
  (and (natp addr) (natp len) (natp (linux-env-user-limit env))
       (<= (+ addr len) (linux-env-user-limit env))))

; Apply Linux MAX_RW_COUNT, which is INT_MAX rounded down to a page.
(defun linux-transfer-limit (count env)
  (let ((page-bits (linux-page-bits (linux-env-page-size env))))
    (if page-bits
        (min count (linux-page-start *linux-int-max* page-bits))
      0)))

; Split off at most COUNT available input bytes, in order.
(defun linux-take-input (count input reversed consumed)
  (declare (xargs :measure (nfix count)))
  (if (or (zp count) (atom input))
      (mv (revappend reversed nil) input consumed)
    (linux-take-input (- count 1) (cdr input)
                      (cons (car input) reversed) (+ consumed 1))))

; Read from descriptor zero into a writable buffer. A partially accessible
; transfer is outside the stream model, since its result depends on the
; underlying file or pipe.
(defun linux-read (fd addr count mem env)
  (cond
   ((not (equal (linux-low-bits 32 fd) 0)) (mv nil -9 mem env))
   ((not (linux-user-range-p addr count env)) (mv nil -14 mem env))
   (t
    (mv-let (bytes remaining length)
      (linux-take-input (linux-transfer-limit count env)
                        (linux-env-stdin env) nil 0)
      (cond ((zp length) (mv nil 0 mem env))
            ((mem-allowed-p addr length 2 mem)
             (mv nil length (mem-write-bytes addr bytes mem)
                 (update-nth 0 remaining env)))
            ((not (mem-allowed-p addr 1 2 mem)) (mv nil -14 mem env))
            (t (mv :unsupported-syscall-arguments nil mem env)))))))

; Write from a readable buffer to descriptor one or two.
(defun linux-write (fd addr count mem env)
  (let* ((fd (linux-low-bits 32 fd))
         (length (linux-transfer-limit count env)))
    (cond
     ((not (member-equal fd '(1 2))) (mv nil -9 mem env))
     ((not (linux-user-range-p addr count env)) (mv nil -14 mem env))
     ((zp length) (mv nil 0 mem env))
     ((mem-allowed-p addr length 1 mem)
      (mv nil length mem
          (update-nth fd (revappend (mem-read-bytes addr length mem)
                                   (nth fd env))
                      env)))
     ((not (mem-allowed-p addr 1 1 mem)) (mv nil -14 mem env))
     (t (mv :unsupported-syscall-arguments nil mem env)))))

; Record the low eight bits of the process exit code.
(defun linux-exit (status mem env)
  (mv :exit nil mem (update-nth 3 (linux-low-bits 8 status) env)))

; Give the last occupied page in a candidate range containing a mapping.
; PAGES is the candidate size in pages. Each iteration retains half of it.
(defun linux-last-occupied-page (addr pages page-bits left mem)
  (declare (xargs :measure (nfix left)))
  (if (or (zp left) (<= pages 1))
      addr
    (let* ((lower-pages (ash pages -1))
           (upper-addr (+ addr (ash lower-pages page-bits)))
           (upper-pages (- pages lower-pages)))
      (if (mem-overlap-p upper-addr (ash upper-pages page-bits) mem)
          (linux-last-occupied-page upper-addr upper-pages page-bits
                                    (- left 1) mem)
        (linux-last-occupied-page addr lower-pages page-bits (- left 1) mem)))))

; Skip at least the known occupied page, and more when adjacent pages are
; fully mapped. WIDTH counts bytes and doubles when the check succeeds.
(defun linux-skip-occupied-pages (addr width limit end left mem)
  (declare (xargs :measure (nfix left)))
  (let ((next (+ addr width)))
    (if (and (not (zp left)) (<= next limit) (mem-allowed-p addr width 0 mem))
        (linux-skip-occupied-pages addr (* 2 width) limit next (- left 1) mem)
      end)))

; Search upwards for a free page-aligned range. An occupied page rules
; out every candidate start from the current start through that page.
(defun linux-find-free-range (addr len page-bits limit attempts mem)
  (declare (xargs :measure (nfix attempts)))
  (cond
   ((or (zp attempts) (< limit (+ addr len))) nil)
   ((not (mem-overlap-p addr len mem)) addr)
   (t
    (let* ((page-size (ash 1 page-bits))
           (busy (linux-last-occupied-page addr (ash len (- page-bits))
                                            page-bits 64 mem))
           (next (linux-skip-occupied-pages busy page-size limit
                                            (+ busy page-size) 64 mem)))
      (linux-find-free-range next len page-bits limit (- attempts 1) mem)))))

; Prefer a usable hint, then search from the configured cursor. If the
; search reaches the limit, search again from the lowest permitted page.
(defun linux-choose-mapping (addr len page-bits mem env)
  (let* ((limit (linux-env-user-limit env))
         (cursor (linux-env-mmap-cursor env))
         (hint (linux-page-start addr page-bits))
         (attempts (ash limit (- page-bits))))
    (cond
     ((and (<= *linux-mmap-min-address* hint)
           (linux-user-range-p hint len env)
           (not (mem-overlap-p hint len mem)))
      hint)
     (t (or (linux-find-free-range cursor len page-bits limit attempts mem)
            (and (< *linux-mmap-min-address* cursor)
                 (linux-find-free-range *linux-mmap-min-address* len
                                        page-bits limit attempts mem)))))))

; Install zero-filled private anonymous pages at a chosen address.
(defun linux-install-mapping (addr len prot fixed mem env)
  (let ((cursor (linux-env-mmap-cursor env))
        (env (linux-env-add-anonymous addr len env)))
    (mv nil addr (mem-map addr len prot mem)
        (if fixed
            env
          (update-nth 5 (max (+ addr len) cursor) env)))))

; Map anonymous private pages, with optional MAP_FIXED and MAP_NORESERVE.
; The anonymous file descriptor is ignored. A byte offset must still be
; page aligned. MAP_FIXED replaces the addressed pages.
(defun linux-mmap (addr len prot flags offset mem env)
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits))
         (fixed (member-equal flags '(#x32 #x4032))))
    (cond
     ((not (linux-address-domain-p env))
      (mv :unsupported-syscall-arguments nil mem env))
     ((or (zp len) (not (equal offset (linux-page-start offset page-bits))))
      (mv nil -22 mem env))
     ((or (not (member-equal flags '(#x22 #x32 #x4022 #x4032)))
          (not (member-equal prot '(0 1 3 5 7))))
      (mv :unsupported-syscall-arguments nil mem env))
     ((< (linux-env-user-limit env) size)
      (mv nil -12 mem env))
     (fixed
      (cond ((not (equal addr (linux-page-start addr page-bits)))
             (mv nil -22 mem env))
            ((not (linux-user-range-p addr size env)) (mv nil -12 mem env))
            ((< addr *linux-mmap-min-address*) (mv nil -1 mem env))
            (t (linux-install-mapping addr size prot t mem env))))
     (t
      (let ((chosen (linux-choose-mapping addr size page-bits mem env)))
        (if chosen
            (linux-install-mapping chosen size prot nil mem env)
          (mv nil -12 mem env)))))))

; Remove the addressed pages. Unmapped pages in the range are permitted.
(defun linux-munmap (addr len mem env)
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits)))
    (cond
     ((not (linux-address-domain-p env))
      (mv :unsupported-syscall-arguments nil mem env))
     ((or (zp len) (not (equal addr (linux-page-start addr page-bits)))
          (not (linux-user-range-p addr size env)))
      (mv nil -22 mem env))
     (t (mv nil 0 (mem-unmap addr size mem)
            (linux-env-remove-anonymous addr size env))))))

; Discard the contents of a tracked private anonymous range while keeping
; its mappings. A range intersecting another mapping kind is refused.
(defun linux-madvise (addr len advice mem env)
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits)))
    (cond
     ((or (not (linux-address-domain-p env)) (not (equal advice 4)))
      (mv :unsupported-syscall-arguments nil mem env))
     ((or (not (equal addr (linux-page-start addr page-bits)))
          (<= *linux-address-limit* (+ addr size)))
      (mv nil -22 mem env))
     ((zp size) (mv nil 0 mem env))
     ((not (mem-overlap-p addr size mem)) (mv nil -12 mem env))
     ((and (linux-user-range-p addr size env)
           (mem-allowed-p addr size 0 (linux-env-anonymous env))
           (mem-allowed-p addr size 0 mem))
      (mv nil 0 (mem-zero addr size mem) env))
     (t (mv :unsupported-syscall-arguments nil mem env)))))

; Check that the required arguments are present as register integers.
(defun linux-arguments-p (args count)
  (declare (xargs :measure (nfix count)))
  (or (zp count)
      (and (consp args) (integerp (car args))
           (linux-arguments-p (cdr args) (- count 1)))))

; Copy out all 112 bytes of the selected image, including padding.
; As for read, a partially accessible transfer is outside the model.
(defun linux-sysinfo (addr mem env)
  (let ((info (nth 8 env)))
    (cond ((not (integerp info)) (mv nil -1 mem env))
          ((not (linux-user-range-p addr 112 env)) (mv nil -14 mem env))
          ((mem-allowed-p addr 112 2 mem)
           (mv nil 0 (mem-write addr 112 info mem) env))
          ((not (mem-allowed-p addr 1 2 mem)) (mv nil -14 mem env))
          (t (mv :unsupported-syscall-arguments nil mem env)))))

; Give the signed return value or the explicit stop for a Linux call name.
; The machine supplies its arguments in register order.
(defun linux-call (name args mem env)
  (cond
   ((linux-env-exit-status env) (mv :exit nil mem env))
   (t
    (case name
      ((:exit :exit-group)
       (if (linux-arguments-p args 1)
           (linux-exit (car args) mem env)
         (mv :unsupported-syscall-arguments nil mem env)))
      (:read
       (if (linux-arguments-p args 3)
           (linux-read (nth 0 args) (linux-low-bits 64 (nth 1 args))
                       (linux-low-bits 64 (nth 2 args)) mem env)
         (mv :unsupported-syscall-arguments nil mem env)))
      (:write
       (if (linux-arguments-p args 3)
           (linux-write (nth 0 args) (linux-low-bits 64 (nth 1 args))
                        (linux-low-bits 64 (nth 2 args)) mem env)
         (mv :unsupported-syscall-arguments nil mem env)))
      (:sysinfo
       (if (linux-arguments-p args 1)
           (linux-sysinfo (linux-low-bits 64 (car args)) mem env)
         (mv :unsupported-syscall-arguments nil mem env)))
      (:mmap
       (if (linux-arguments-p args 6)
           (linux-mmap (linux-low-bits 64 (nth 0 args))
                       (linux-low-bits 64 (nth 1 args))
                       (linux-low-bits 64 (nth 2 args))
                       (linux-low-bits 64 (nth 3 args))
                       (linux-low-bits 64 (nth 5 args)) mem env)
         (mv :unsupported-syscall-arguments nil mem env)))
      (:munmap
       (if (linux-arguments-p args 2)
           (linux-munmap (linux-low-bits 64 (nth 0 args))
                         (linux-low-bits 64 (nth 1 args)) mem env)
         (mv :unsupported-syscall-arguments nil mem env)))
      (:madvise
       (if (linux-arguments-p args 3)
           (linux-madvise (linux-low-bits 64 (nth 0 args))
                          (linux-low-bits 64 (nth 1 args))
                          (linux-low-bits 32 (nth 2 args)) mem env)
         (mv :unsupported-syscall-arguments nil mem env)))
      (otherwise (mv :unsupported-syscall nil mem env))))))

; The process exit leaves memory intact.
(defthm linux-exit-memory
  (equal (mv-nth 2 (linux-exit status mem env)) mem))

; The process exit reports the low eight bits of the status.
(defthm linux-exit-status
  (equal (linux-env-exit-status (mv-nth 3 (linux-exit status mem env)))
         (linux-low-bits 8 status)))

; A returned write never changes the user address space.
(defthm linux-write-memory
  (equal (mv-nth 2 (linux-write fd addr count mem env)) mem)
  :hints (("Goal" :in-theory (disable linux-low-bits linux-transfer-limit
                                      linux-user-range-p mem-allowed-p
                                      mem-read-bytes revappend))))

; Discarding the contents of a supported range preserves the environment.
(defthm linux-madvise-environment
  (equal (mv-nth 3 (linux-madvise addr len advice mem env)) env)
  :hints (("Goal" :in-theory (disable linux-page-end linux-address-domain-p
                                      linux-page-start linux-user-range-p
                                      mem-overlap-p mem-allowed-p mem-zero))))

; The two exit names record the same status in a running process.
(defthm linux-exit-calls
  (implies (and (integerp status) (not (linux-env-exit-status env)))
           (and (equal (linux-call :exit (cons status rest) mem env)
                       (linux-exit status mem env))
                (equal (linux-call :exit-group (cons status rest) mem env)
                       (linux-exit status mem env))))
  :hints (("Goal" :in-theory (disable linux-env-exit-status linux-exit))))

; A successful read removes the available input prefix and writes it.
(defthm linux-read-into-writable-memory
  (mv-let (bytes remaining length)
    (linux-take-input (linux-transfer-limit count env)
                      (linux-env-stdin env) nil 0)
    (implies (and (equal (linux-low-bits 32 fd) 0)
                  (linux-user-range-p addr count env)
                  (posp length)
                  (mem-allowed-p addr length 2 mem))
             (equal (linux-read fd addr count mem env)
                    (mv nil length (mem-write-bytes addr bytes mem)
                        (update-nth 0 remaining env)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable linux-low-bits linux-user-range-p
                                      linux-transfer-limit linux-env-stdin
                                      linux-take-input mem-allowed-p
                                      mem-write-bytes update-nth))))

; A read at end of input returns zero and leaves both states unchanged.
(defthm linux-read-at-end-of-input
  (implies (and (equal (linux-low-bits 32 fd) 0)
                (linux-user-range-p addr count env)
                (not (linux-env-stdin env)))
           (equal (linux-read fd addr count mem env) (mv nil 0 mem env)))
  :hints (("Goal" :in-theory (disable linux-low-bits linux-user-range-p
                                      linux-transfer-limit linux-env-stdin
                                      mem-allowed-p mem-write-bytes))))

; A successful write appends readable bytes to the selected descriptor.
(defthm linux-write-from-readable-memory
  (let ((descriptor (linux-low-bits 32 fd))
        (size (linux-transfer-limit count env)))
    (implies (and (member-equal descriptor '(1 2))
                  (linux-user-range-p addr count env)
                  (posp size)
                  (mem-allowed-p addr size 1 mem))
             (equal (linux-write fd addr count mem env)
                    (mv nil size mem
                        (update-nth descriptor
                                    (revappend (mem-read-bytes addr size mem)
                                               (nth descriptor env))
                                    env)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable linux-low-bits linux-user-range-p
                                      linux-transfer-limit mem-allowed-p
                                      mem-read-bytes revappend update-nth))))

; A supported fixed mapping replaces the entire rounded page interval.
(defthm linux-mmap-fixed-effect
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits)))
    (implies (and (linux-address-domain-p env)
                  (posp len)
                  (member-equal flags '(#x32 #x4032))
                  (member-equal prot '(0 1 3 5 7))
                  (equal offset (linux-page-start offset page-bits))
                  (equal addr (linux-page-start addr page-bits))
                  (<= *linux-mmap-min-address* addr)
                  (<= size (linux-env-user-limit env))
                  (linux-user-range-p addr size env))
             (equal (linux-mmap addr len prot flags offset mem env)
                    (mv nil addr (mem-map addr size prot mem)
                        (linux-env-add-anonymous addr size env)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable linux-address-domain-p
                                      linux-env-page-size linux-page-bits
                                      linux-page-start linux-page-end
                                      linux-user-range-p linux-env-user-limit
                                      linux-choose-mapping mem-map
                                      linux-env-add-anonymous))))

; A supported automatic mapping installs zero-filled anonymous pages.
(defthm linux-mmap-picked-address-effect
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits))
         (chosen (linux-choose-mapping addr size page-bits mem env)))
    (implies (and (linux-address-domain-p env)
                  (posp len)
                  (equal offset (linux-page-start offset page-bits))
                  (member-equal flags '(#x22 #x4022))
                  (member-equal prot '(0 1 3 5 7))
                  (<= size (linux-env-user-limit env))
                  chosen)
             (equal (linux-mmap addr len prot flags offset mem env)
                    (mv nil chosen (mem-map chosen size prot mem)
                        (update-nth 5 (max (+ chosen size)
                                           (linux-env-mmap-cursor env))
                                    (linux-env-add-anonymous chosen size env))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable linux-address-domain-p
                                      linux-env-page-size linux-page-bits
                                      linux-page-start linux-page-end
                                      linux-env-user-limit linux-env-mmap-cursor
                                      linux-choose-mapping mem-map update-nth
                                      linux-env-add-anonymous))))

; Unmapping clears matching intervals in memory and mapping metadata.
(defthm linux-munmap-effect
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits)))
    (implies (and (linux-address-domain-p env)
                  (posp len)
                  (equal addr (linux-page-start addr page-bits))
                  (linux-user-range-p addr size env))
             (equal (linux-munmap addr len mem env)
                    (mv nil 0 (mem-unmap addr size mem)
                        (linux-env-remove-anonymous addr size env)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable linux-address-domain-p
                                      linux-env-page-size linux-page-bits
                                      linux-page-start linux-page-end
                                      linux-user-range-p mem-unmap
                                      linux-env-remove-anonymous))))

; Dropping a fully mapped anonymous interval clears just its bytes.
(defthm linux-madvise-dontneed-effect
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits)))
    (implies (and (linux-address-domain-p env)
                  (equal addr (linux-page-start addr page-bits))
                  (posp size) (< (+ addr size) *linux-address-limit*)
                  (mem-overlap-p addr size mem)
                  (linux-user-range-p addr size env)
                  (mem-allowed-p addr size 0 (linux-env-anonymous env))
                  (mem-allowed-p addr size 0 mem))
             (equal (linux-madvise addr len 4 mem env)
                    (mv nil 0 (mem-zero addr size mem) env))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable linux-address-domain-p
                                      linux-env-page-size linux-page-bits
                                      linux-page-start linux-page-end
                                      linux-env-anonymous linux-user-range-p
                                      mem-overlap-p mem-allowed-p mem-zero))))

(local (include-book "ihs/logops-lemmas" :dir :system))
(local (include-book "std/lists/rev" :dir :system))

; Reducing an argument already in the register's unsigned range fixes it.
(local
 (defthm linux-low-bits-of-unsigned-argument
   (implies (unsigned-byte-p width value)
            (equal (linux-low-bits width value) value))
   :hints (("Goal"
            :use ((:instance acl2::ash-goes-to-0
                             (i value) (size width) (count (- width))))
            :in-theory (disable ash acl2::ash-goes-to-0)))))

; The maximum transfer count for a natural request is a natural number.
(local
 (defthm linux-transfer-limit-natural
   (implies (natp count)
            (natp (linux-transfer-limit count env)))))

; The input loop is a bounded split of the available input.
(local
 (defthm linux-take-input-of-natural
   (implies (and (natp count) (natp consumed))
            (let ((size (min count (len input))))
              (equal (linux-take-input count input reversed consumed)
                     (mv (revappend reversed (take size input))
                         (nthcdr size input)
                         (+ consumed size)))))
   :hints (("Goal" :induct (linux-take-input count input reversed consumed)
                   :in-theory (disable acl2::revappend-removal)))))

; Reading stdin consumes its available prefix and installs it in memory.
(defthmd linux-call-read-effect
  (let* ((input (linux-env-stdin env))
         (size (min (linux-transfer-limit count env) (len input))))
    (implies (and (not (linux-env-exit-status env))
                  (unsigned-byte-p 64 addr)
                  (unsigned-byte-p 64 count)
                  (linux-user-range-p addr count env)
                  (posp size)
                  (mem-allowed-p addr size 2 mem))
             (equal (linux-call :read (list* 0 addr count rest) mem env)
                    (mv nil size
                        (mem-write-bytes addr (take size input) mem)
                        (update-nth 0 (nthcdr size input) env)))))
  :hints (("Goal" :in-theory
           (disable linux-low-bits linux-env-exit-status linux-env-stdin
                    linux-user-range-p linux-transfer-limit linux-take-input
                    mem-allowed-p mem-write-bytes update-nth
                    acl2::revappend-removal))))

; Reading at end of input reports a zero count for a valid user range.
(defthmd linux-call-read-at-eof
  (implies (and (not (linux-env-exit-status env))
                (not (linux-env-stdin env))
                (unsigned-byte-p 64 addr)
                (unsigned-byte-p 64 count)
                (linux-user-range-p addr count env))
           (equal (linux-call :read (list* 0 addr count rest) mem env)
                  (mv nil 0 mem env)))
  :hints (("Goal" :in-theory
           (disable linux-read linux-low-bits linux-user-range-p
                    linux-env-exit-status linux-env-stdin))))

; A query with a writable result buffer copies the chosen structure or
; returns a negative error without changing memory.
(defthmd linux-call-sysinfo-effect
  (let ((info (nth 8 env)))
    (implies (and (not (linux-env-exit-status env))
                  (unsigned-byte-p 64 addr)
                  (linux-user-range-p addr 112 env)
                  (mem-allowed-p addr 112 2 mem))
             (equal (linux-call :sysinfo (cons addr rest) mem env)
                    (if (integerp info)
                        (mv nil 0 (mem-write addr 112 info mem) env)
                      (mv nil -1 mem env)))))
  :hints (("Goal" :in-theory (disable linux-low-bits linux-env-exit-status
                                     linux-user-range-p mem-allowed-p mem-write))))

; A readable transfer appends its bytes to the selected output stream.
(defthmd linux-call-write-effect
  (let* ((size (linux-transfer-limit count env))
         (bytes (mem-read-bytes addr size mem)))
    (implies
     (and (not (linux-env-exit-status env))
          (member-equal fd '(1 2))
          (unsigned-byte-p 64 addr)
          (unsigned-byte-p 64 count)
          (linux-user-range-p addr count env)
          (posp size)
          (mem-allowed-p addr size 1 mem))
     (mv-let (stop result next-memory next-env)
       (linux-call :write (list* fd addr count rest) mem env)
       (and (not stop)
            (equal result size)
            (equal next-memory mem)
            (equal (linux-env-stdin next-env) (linux-env-stdin env))
            (equal (linux-env-stdout next-env)
                   (if (equal fd 1) (append (linux-env-stdout env) bytes)
                     (linux-env-stdout env)))
            (equal (linux-env-stderr next-env)
                   (if (equal fd 2) (append (linux-env-stderr env) bytes)
                     (linux-env-stderr env)))
            (equal (linux-env-exit-status next-env)
                   (linux-env-exit-status env))
            (equal (linux-env-anonymous next-env) (linux-env-anonymous env))
            (equal (linux-env-mmap-cursor next-env)
                   (linux-env-mmap-cursor env))))))
  :hints (("Goal" :in-theory
           (disable linux-low-bits linux-transfer-limit linux-user-range-p
                    mem-allowed-p mem-read-bytes-reversed))))

; A candidate returned by the upward search fits entirely in free memory.
(local
 (defthm linux-find-free-range-fits
   (let ((address (linux-find-free-range addr len page-bits limit attempts mem)))
     (implies address
              (and (<= (+ address len) limit)
                   (not (mem-overlap-p address len mem)))))
   :hints (("Goal" :induct (linux-find-free-range addr len page-bits limit attempts mem)
                   :in-theory (disable mem-overlap-p linux-last-occupied-page
                                       linux-skip-occupied-pages)))))

; The allocator's automatic choice is below the limit and avoids any mapping.
(defthmd linux-choose-mapping-fits
  (let ((address (linux-choose-mapping addr len page-bits mem env)))
    (implies address
             (and (<= (+ address len) (linux-env-user-limit env))
                  (not (mem-overlap-p address len mem)))))
  :hints (("Goal"
           :use ((:instance linux-find-free-range-fits
                            (addr (linux-env-mmap-cursor env))
                            (limit (linux-env-user-limit env))
                            (attempts (ash (linux-env-user-limit env) (- page-bits))))
                 (:instance linux-find-free-range-fits
                            (addr *linux-mmap-min-address*)
                            (limit (linux-env-user-limit env))
                            (attempts (ash (linux-env-user-limit env) (- page-bits)))))
           :in-theory (disable linux-find-free-range-fits linux-find-free-range
                               mem-overlap-p ash linux-page-start
                               linux-env-user-limit linux-env-mmap-cursor))))

; A fixed mmap replaces the rounded interval and records it as anonymous.
(defthmd linux-call-mmap-fixed-effect
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits)))
    (implies (and (not (linux-env-exit-status env))
                  (linux-address-domain-p env)
                  (unsigned-byte-p 64 addr)
                  (unsigned-byte-p 64 len)
                  (unsigned-byte-p 64 offset)
                  (integerp fd)
                  (posp len)
                  (member-equal flags '(#x32 #x4032))
                  (member-equal prot '(0 1 3 5 7))
                  (equal offset (linux-page-start offset page-bits))
                  (equal addr (linux-page-start addr page-bits))
                  (<= *linux-mmap-min-address* addr)
                  (<= size (linux-env-user-limit env))
                  (linux-user-range-p addr size env))
             (equal (linux-call :mmap (list* addr len prot flags fd offset rest) mem env)
                    (mv nil addr (mem-map addr size prot mem)
                        (linux-env-add-anonymous addr size env)))))
  :hints (("Goal"
           :use linux-mmap-fixed-effect
           :in-theory (disable linux-mmap linux-low-bits linux-env-exit-status
                               linux-address-domain-p linux-env-page-size
                               linux-page-bits linux-page-start linux-page-end
                               linux-user-range-p linux-env-user-limit mem-map
                               linux-env-add-anonymous))))

; An automatic mmap adds the chosen mapping and advances the search cursor.
(defthmd linux-call-mmap-automatic-effect
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits))
         (chosen (linux-choose-mapping addr size page-bits mem env)))
    (implies
     (and (not (linux-env-exit-status env))
          (linux-address-domain-p env)
          (unsigned-byte-p 64 addr)
          (unsigned-byte-p 64 len)
          (unsigned-byte-p 64 offset)
          (integerp fd)
          (posp len)
          (member-equal flags '(#x22 #x4022))
          (member-equal prot '(0 1 3 5 7))
          (equal offset (linux-page-start offset page-bits))
          (<= size (linux-env-user-limit env))
          chosen)
     (equal (linux-call :mmap (list* addr len prot flags fd offset rest) mem env)
            (mv nil chosen (mem-map chosen size prot mem)
                (update-nth 5 (max (+ chosen size) (linux-env-mmap-cursor env))
                            (linux-env-add-anonymous chosen size env))))))
  :hints (("Goal"
           :use linux-mmap-picked-address-effect
           :in-theory (disable linux-mmap linux-low-bits linux-env-exit-status
                               linux-address-domain-p linux-env-page-size
                               linux-page-bits linux-page-start linux-page-end
                               linux-env-user-limit linux-env-mmap-cursor
                               linux-choose-mapping mem-map update-nth
                               linux-env-add-anonymous))))

; The rounded munmap interval is removed from both memory and the tracker.
(defthmd linux-call-munmap-effect
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits)))
    (implies (and (not (linux-env-exit-status env))
                  (linux-address-domain-p env)
                  (unsigned-byte-p 64 addr)
                  (unsigned-byte-p 64 len)
                  (posp len)
                  (equal addr (linux-page-start addr page-bits))
                  (linux-user-range-p addr size env))
             (equal (linux-call :munmap (list* addr len rest) mem env)
                    (mv nil 0 (mem-unmap addr size mem)
                        (linux-env-remove-anonymous addr size env)))))
  :hints (("Goal"
           :use linux-munmap-effect
           :in-theory (disable linux-munmap linux-low-bits linux-env-exit-status
                               linux-address-domain-p linux-env-page-size
                               linux-page-bits linux-page-start linux-page-end
                               linux-user-range-p mem-unmap
                               linux-env-remove-anonymous))))

; MADV_DONTNEED on covered private anonymous pages discards their bytes.
(defthmd linux-call-madvise-effect
  (let* ((page-size (linux-env-page-size env))
         (page-bits (linux-page-bits page-size))
         (size (linux-page-end len page-size page-bits)))
    (implies (and (not (linux-env-exit-status env))
                  (linux-address-domain-p env)
                  (unsigned-byte-p 64 addr)
                  (unsigned-byte-p 64 len)
                  (equal addr (linux-page-start addr page-bits))
                  (posp size)
                  (< (+ addr size) *linux-address-limit*)
                  (mem-overlap-p addr size mem)
                  (linux-user-range-p addr size env)
                  (mem-allowed-p addr size 0 (linux-env-anonymous env))
                  (mem-allowed-p addr size 0 mem))
             (equal (linux-call :madvise (list* addr len 4 rest) mem env)
                    (mv nil 0 (mem-zero addr size mem) env))))
  :hints (("Goal"
           :use linux-madvise-dontneed-effect
           :in-theory (disable linux-madvise linux-low-bits linux-env-exit-status
                               linux-address-domain-p linux-env-page-size
                               linux-page-bits linux-page-start linux-page-end
                               linux-user-range-p linux-env-anonymous
                               mem-overlap-p mem-allowed-p mem-zero))))

; Both exit calls record the eight-bit wait status and keep the streams.
(defthmd linux-call-exit-effect
  (implies
   (and (not (linux-env-exit-status env))
        (member-equal name '(:exit :exit-group))
        (integerp status))
   (mv-let (stop result next-memory next-env)
     (linux-call name (cons status rest) mem env)
     (and (eq stop :exit)
          (not result)
          (equal next-memory mem)
          (equal (linux-env-exit-status next-env) (linux-low-bits 8 status))
          (equal (linux-env-stdin next-env) (linux-env-stdin env))
          (equal (linux-env-stdout next-env) (linux-env-stdout env))
          (equal (linux-env-stderr next-env) (linux-env-stderr env))
          (equal (linux-env-anonymous next-env) (linux-env-anonymous env))
          (equal (linux-env-mmap-cursor next-env) (linux-env-mmap-cursor env)))))
  :hints (("Goal" :in-theory (disable linux-low-bits linux-call))))

; A write to a descriptor outside the two output streams returns EBADF.
(defthmd linux-call-write-of-closed-descriptor
  (implies (and (not (linux-env-exit-status env))
                (unsigned-byte-p 32 fd)
                (not (member-equal fd '(1 2)))
                (integerp addr)
                (integerp count))
           (equal (linux-call :write (list* fd addr count rest) mem env)
                  (mv nil -9 mem env)))
  :hints (("Goal" :in-theory (disable linux-low-bits linux-env-exit-status
                                      linux-transfer-limit linux-user-range-p
                                      mem-allowed-p mem-read-bytes))))
