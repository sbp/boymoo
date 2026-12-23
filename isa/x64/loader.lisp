(in-package "BOYMOO-ISA")

(include-book "../elf/elf")
(include-book "../linux/linux")
(include-book "state")

(set-verify-guards-eagerness 0)

; The process uses 4096-byte Linux pages and addresses below this limit.
(defconst *x64-user-limit* #x7ffffffff000)

; The default writable stack ends at this page boundary.
(defconst *x64-stack-top* #x7fffffffe000)

; The default stack occupies eight MiB.
(defconst *x64-stack-size* #x800000)

; Automatic anonymous allocation begins at this address in the default layout.
(defconst *x64-mmap-base* #x100000000)

; The default argument and executable name are the string "program".
(defconst *x64-entry-name* '(112 114 111 103 114 97 109 0))

; The architecture identifier in AT_PLATFORM is the string "x86_64".
(defconst *x64-entry-platform* '(120 56 54 95 54 52 0))

; These sixteen bytes are the default auxiliary data for AT_RANDOM.
(defconst *x64-entry-random* '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))

; Write each stack word at successive eight-byte addresses.
(defun x64-store-stack-words (address words mem)
  (if (consp words)
      (x64-store-stack-words (+ 8 address) (cdr words)
                             (mem-write address 8 (car words) mem))
    mem))

; The initial stack words are argc, argv, envp and the auxiliary vector.
; See the System V AMD64 ABI, Sections 3.4.1 and 3.4.3, and Linux's
; create_elf_tables. This profile uses one argument and an empty environment.
(defun x64-startup-words (image argv0 execfn platform random)
  (list 1 argv0 0 0
        ; AT_PHDR, AT_PHENT and AT_PHNUM describe the program-header table.
        3 (nfix (elf-phdr-address image))
        4 (elf-phent image)
        5 (elf-phnum image)
        ; The ELF and process properties include page size and entry address.
        6 4096
        7 0
        8 0
        9 (elf-entry image)
        ; The profile uses the same real and effective user and group IDs.
        11 1000
        12 1000
        13 1000
        14 1000
        ; The auxiliary vector ends with AT_NULL and a zero value.
        15 platform
        16 0
        17 100
        23 0
        25 random
        26 0
        31 execfn
        0 0))

; The argument and information bytes end at TOP. The stack pointer below
; them is aligned to sixteen bytes, as the AMD64 process-entry ABI requires.
(defun x64-default-stack-layout (image top)
  (let* ((argv0 (- top (len *x64-entry-name*)))
         (execfn (- argv0 (len *x64-entry-name*)))
         (platform (- execfn (len *x64-entry-platform*)))
         (random (- platform (len *x64-entry-random*)))
         (words (x64-startup-words image argv0 execfn platform random))
         (sp (ash (ash (- random (* 8 (len words))) -4) 4)))
    (mv sp words random)))

; The stack pages are readable and writable, and executable if requested.
(defun x64-stack-permission (image)
  (if (elf-stack-executable-p image) 7 3))

; The default stack memory has a zero-filled window and the entry information.
(defun x64-install-default-stack (image sp words random mem)
  (let* ((base (- *x64-stack-top* *x64-stack-size*))
         (mem (mem-map base *x64-stack-size* (x64-stack-permission image) mem))
         (data (append *x64-entry-random* *x64-entry-platform*
                       *x64-entry-name* *x64-entry-name*)))
    (x64-store-stack-words sp words (mem-write-bytes random data mem))))

; After the static load, RIP points to the ELF entry and RSP to argc.
; The environment records the stack as a private anonymous mapping.
(defun x64-initial-state (image sp mem input mmap-base stack-base stack-size)
  (x64-set-reg 4 sp
               (x64-make-state
                (elf-entry image) mem
                (linux-env-add-anonymous
                 stack-base stack-size
                 (linux-env-configure input 4096 mmap-base *x64-user-limit*)))))

; The load ranges must fit the user space and be disjoint from the stack.
(defun x64-load-ranges-p (image stack-base stack-size mem)
  (and (<= (elf-load-end image) *x64-user-limit*)
       (not (mem-overlap-p stack-base stack-size mem))))

; The independent stack entry accepts the initial stack bytes at SP.
; BASE and TOP delimit the page-aligned stack window. The bytes above
; the supplied image and below SP are zero-filled. The mapping cursor
; must lie on a page boundary in the supported Linux placement range.
(defun x64-load-with-stack (file input base top sp stack-bytes mmap-base)
  (mv-let (reason image mem)
    (elf-load file 62)
    (cond
     (reason (mv reason nil))
     ((not (and (natp base) (natp top) (natp sp)
                (< base top) (<= top *x64-user-limit*)
                (equal base (ash (ash base -12) 12))
                (equal top (ash (ash top -12) 12))
                (equal sp (ash (ash sp -4) 4))
                (<= base sp) (< sp top)
                (<= (+ sp (len stack-bytes)) top)))
      (mv :bad-startup-stack nil))
     ((not (linux-address-domain-p
            (linux-env-configure input 4096 mmap-base *x64-user-limit*)))
      (mv :bad-startup-mmap-base nil))
     ((not (x64-load-ranges-p image base (- top base) mem))
      (mv :unsupported-elf-layout nil))
     (t
      (let* ((size (- top base))
             (mem (mem-map base size (x64-stack-permission image) mem))
             (mem (mem-write-bytes sp stack-bytes mem)))
        (mv nil (x64-initial-state image sp mem input mmap-base base size)))))))

; Load an x86-64 static ELF64 executable using the default profile.
(defun x64-load (file input)
  (mv-let (reason image mem)
    (elf-load file 62)
    (cond
     (reason (mv reason nil))
     ((not (x64-load-ranges-p image (- *x64-stack-top* *x64-stack-size*)
                              *x64-stack-size* mem))
      (mv :unsupported-elf-layout nil))
     (t
      (mv-let (sp words random)
        (x64-default-stack-layout image *x64-stack-top*)
        (mv nil (x64-initial-state
                 image sp (x64-install-default-stack image sp words random mem)
                 input *x64-mmap-base* (- *x64-stack-top* *x64-stack-size*)
                 *x64-stack-size*)))))))

; The process starts at the requested entry on the supplied stack.
(defthm x64-initial-state-registers
  (let ((s (x64-initial-state image sp mem input mmap-base base size)))
    (and (equal (x64-rip s) (x64-word (elf-entry image)))
         (equal (x64-reg 4 s) (x64-word sp))
         (equal (x64-reg 2 s) 0)
         (equal (x64-rflags s) #x202)
         (equal (x64-mem s) mem)
         (equal (x64-stop s) nil)))
  :hints (("Goal" :in-theory (disable elf-entry linux-env-add-anonymous
                                     linux-env-configure))))

; The input is available at process entry and the output streams are empty.
(defthm x64-initial-state-streams
  (let ((env (x64-env (x64-initial-state image sp mem input mmap-base base size))))
    (and (equal (linux-env-stdin env) input)
         (equal (linux-env-stdout env) nil)
         (equal (linux-env-stderr env) nil)
         (equal (linux-env-exit-status env) nil)))
  :hints (("Goal" :in-theory (disable elf-entry mem-map))))

; The startup frame occupies a fixed number of bytes below the default top.
(defthm x64-default-stack-pointer
  (equal (mv-nth 0 (x64-default-stack-layout image *x64-stack-top*))
         (- *x64-stack-top* 384)))

; ELF refusal is returned before a process stack is installed.
(defthm x64-load-on-elf-refusal
  (implies (mv-nth 0 (elf-load file 62))
           (equal (x64-load file input)
                  (mv (mv-nth 0 (elf-load file 62)) nil)))
  :hints (("Goal" :in-theory (disable elf-load x64-load-ranges-p
                                     x64-default-stack-layout
                                     x64-initial-state
                                     x64-install-default-stack))))

; The loaded image enters at its ELF entry with the default stack pointer.
(defthm x64-load-entry-registers
  (implies (not (mv-nth 0 (x64-load file input)))
           (let ((s (mv-nth 1 (x64-load file input))))
             (and (equal (x64-rip s)
                         (x64-word (elf-entry (mv-nth 1 (elf-load file 62)))))
                  (equal (x64-reg 4 s) (- *x64-stack-top* 384))
                  (equal (x64-reg 2 s) 0)
                  (equal (x64-rflags s) #x202))))
  :hints (("Goal" :in-theory (disable elf-load elf-entry x64-load-ranges-p
                                     x64-default-stack-layout
                                     x64-initial-state
                                     x64-install-default-stack
                                     x64-rip x64-reg x64-rflags))))

; The file image is extended by exactly the memory installed for startup.
(defthm x64-load-memory
  (implies (not (mv-nth 0 (x64-load file input)))
           (mv-let (elf-reason image mem)
             (elf-load file 62)
             (declare (ignore elf-reason))
             (mv-let (sp words random)
               (x64-default-stack-layout image *x64-stack-top*)
               (equal (x64-mem (mv-nth 1 (x64-load file input)))
                      (x64-install-default-stack image sp words random mem)))))
  :hints (("Goal" :in-theory (disable elf-load x64-load-ranges-p
                                     x64-default-stack-layout
                                     x64-initial-state
                                     x64-install-default-stack x64-mem))))

; The x86-64 writers use one page-aligned load segment with file offset zero.
; The process memory at entry is that segment's file bytes and zero-filled
; tail, with the default stack installed in a disjoint window.
(defthm x64-load-single-segment-writer-layout
  (let* ((size (length file))
         (end (elf-page-ceiling (+ base memsz) 4096 12))
         (parsed (elf-single-segment-layout 62 entry base size memsz flags align))
         (image (list (elf-header parsed) (elf-program-headers parsed)
                      (+ base 64) end nil))
         (mem (mem-write-bytes base (elf-span-bytes file size size nil)
                               (mem-map base (- end base) flags (mem-empty))))
         (stack-base (- *x64-stack-top* *x64-stack-size*)))
    (implies
     (and (stringp file)
          (equal (elf-parse-string file) (list nil parsed))
          (natp base)
          (equal (elf-page-floor base 12) base)
          (elf-aligned-p 0 base align)
          (<= 120 size)
          (natp memsz)
          (<= size memsz)
          (<= base entry)
          (< entry (+ base memsz))
          (or (and (equal flags 5) (equal memsz size))
              (equal flags 7))
          (<= size (elf-page-ceiling size 4096 12))
          (<= end *x64-user-limit*)
          (not (mem-overlap-p stack-base *x64-stack-size* mem)))
     (mv-let (sp words random)
       (x64-default-stack-layout image *x64-stack-top*)
       (equal (x64-load file input)
              (mv nil (x64-initial-state
                       image sp (x64-install-default-stack image sp words random mem)
                       input *x64-mmap-base* stack-base *x64-stack-size*))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance elf-load-single-segment-writer-layout (machine 62)))
           :in-theory (disable elf-load elf-load-on-parse-error
                               elf-load-on-machine-mismatch
                               elf-parse-string elf-span-bytes
                               elf-aligned-p elf-page-floor elf-page-ceiling
                               (:definition length)
                               mem-map mem-write-bytes mem-empty
                               mem-overlap-p x64-default-stack-layout
                               x64-install-default-stack x64-initial-state))))

; The on-disk header fields determine the state in which the writer's file
; starts. FILE may be a byte string or a list of octets.
(defthmd x64-load-of-single-segment-header
  (let* ((text (elf-file-string file))
         (size (length text))
         (end (elf-page-ceiling (+ base memsz) 4096 12))
         (parsed (elf-single-segment-layout 62 entry base size memsz flags align))
         (image (list (elf-header parsed) (elf-program-headers parsed)
                      (+ base 64) end nil))
         (mem (mem-write-bytes base (elf-span-bytes text size size nil)
                               (mem-map base (- end base) flags (mem-empty))))
         (stack-base (- *x64-stack-top* *x64-stack-size*)))
    (implies
     (and (elf-single-segment-header-p file 62 entry base memsz flags align)
          (natp base)
          (equal (elf-page-floor base 12) base)
          (elf-aligned-p 0 base align)
          (natp memsz)
          (<= size memsz)
          (<= base entry)
          (< entry (+ base memsz))
          (or (and (equal flags 5) (equal memsz size))
              (equal flags 7))
          (<= end *x64-user-limit*)
          (not (mem-overlap-p stack-base *x64-stack-size* mem)))
     (mv-let (sp words random)
       (x64-default-stack-layout image *x64-stack-top*)
       (equal (x64-load file input)
              (mv nil (x64-initial-state
                       image sp (x64-install-default-stack image sp words random mem)
                       input *x64-mmap-base* stack-base *x64-stack-size*))))))
  :hints (("Goal"
           :use ((:instance elf-load-of-single-segment-header (machine 62)))
           :in-theory (disable elf-load elf-load-on-parse-error
                               elf-load-on-machine-mismatch elf-file-string
                               elf-parse-string elf-span-bytes
                               elf-aligned-p elf-page-floor elf-page-ceiling
                               (:definition length)
                               mem-map mem-write-bytes mem-empty
                               mem-overlap-p x64-default-stack-layout
                               x64-install-default-stack x64-initial-state))))
