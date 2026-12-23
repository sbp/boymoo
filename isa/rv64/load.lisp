(in-package "BOYMOO-ISA")

(include-book "state")
(include-book "../elf/elf")
(include-book "../linux/linux")

(set-verify-guards-eagerness 0)

; The RISC-V ELF psABI, "Integer Calling Convention", specifies a
; 16-byte stack alignment. The System V process-initialization convention
; specifies the argument, environment and auxiliary vectors. Linux
; creates these vectors in create_elf_tables and supplies the auxiliary
; values described by getauxval(3).

; An RV64 process below the Sv39 user and supervisor address boundary.
(defconst *rv64-user-limit* #x4000000000)

; The mapped extent of the initial stack, including its argument pages.
(defconst *rv64-initial-stack-size* #x21000)

; Form the initial process choices for a static Linux executable.
; ARGV and ENVP are lists of strings. EXECFN is the executed file's
; name. RANDOM is a list of sixteen bytes for AT_RANDOM and AUXV holds
; extra auxiliary entries as pairs (type . value).
(defun rv64-startup (stack-top argv envp execfn random auxv)
  (list stack-top argv envp execfn random auxv))

; Choose a reproducible stack, invocation and auxiliary values.
(defun rv64-default-startup ()
  (rv64-startup #x3fffff0000 '("program") nil "program"
                '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15)
                '((16 . #x1101) (17 . 100)
                  (11 . 65534) (12 . 65534)
                  (13 . 65534) (14 . 65534) (23 . 0))))

; Check that the first END characters of STRING contain no zero byte.
(defun rv64-c-string-characters-p (string end)
  (declare (xargs :measure (nfix end)))
  (or (zp end)
      (and (not (equal (char-code (char string (- end 1))) 0))
           (rv64-c-string-characters-p string (- end 1)))))

; Count the space still free after a vector of strings and its pointers.
; NIL indicates an invalid string vector or insufficient stack space.
(defun rv64-stack-string-space (strings space)
  (cond
   ((not (consp strings)) (and (equal strings nil) space))
   (t
    (let* ((string (car strings))
           (size (length string))
           (remaining (- space (+ size 9))))
      (and (stringp string)
           (<= 0 remaining)
           (rv64-c-string-characters-p string size)
           (rv64-stack-string-space (cdr strings) remaining))))))

; Check for an exact number of octets.
(defun rv64-octets-p (bytes count)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      (equal bytes nil)
    (and (consp bytes) (natp (car bytes)) (< (car bytes) 256)
         (rv64-octets-p (cdr bytes) (- count 1)))))

; Check extra auxiliary entries for range and unique type numbers.
; The stack builder supplies the types in the fixed list.
(defun rv64-startup-aux-valid-p (entries used)
  (cond
   ((not (consp entries)) (equal entries nil))
   (t
    (let* ((entry (car entries)) (type (car entry)) (value (cdr entry)))
      (and (posp type) (< type (ash 1 64))
           (natp value) (< value (ash 1 64))
           (not (member-equal type used))
           (rv64-startup-aux-valid-p (cdr entries) (cons type used)))))))

; Check that the startup data and its stack mapping fit the selected ABI.
(defun rv64-startup-valid-p (startup)
  (let* ((top (nth 0 startup))
         (argv (nth 1 startup))
         (envp (nth 2 startup))
         (execfn (nth 3 startup))
         (random (nth 4 startup))
         (auxv (nth 5 startup))
         (fixed-space (+ 8 24 16 15 (* 16 (+ 10 (length auxv)))))
         (space (- *rv64-initial-stack-size*
                   (+ fixed-space 1 (length execfn)))))
    (and (natp top) (<= (+ *rv64-initial-stack-size* #x10000) top)
         (<= top *rv64-user-limit*) (equal (bits-u 12 top) 0)
         (stringp execfn) (<= 0 space)
         (rv64-c-string-characters-p execfn (length execfn))
         (rv64-octets-p random 16)
         (<= (length auxv) 32)
         (rv64-startup-aux-valid-p auxv '(3 4 5 6 7 8 9 25 31))
         (consp argv)
         (let ((remaining (rv64-stack-string-space argv space)))
           (and remaining (rv64-stack-string-space envp remaining)))
         t)))

; Put a NUL-terminated string immediately below the stack cursor.
(defun rv64-push-string (string cursor mem)
  (let* ((size (length string))
         (address (- cursor (+ size 1))))
    (mv address (mem-write-bytes address
                                 (elf-span-bytes string size size '(0)) mem))))

; Push a vector's strings in reverse order and return its ordered pointers.
(defun rv64-push-strings (reversed cursor pointers mem)
  (if (atom reversed)
      (mv cursor pointers mem)
    (mv-let (address mem)
      (rv64-push-string (car reversed) cursor mem)
      (rv64-push-strings (cdr reversed) address (cons address pointers) mem))))

; Give the auxiliary entries derived from the loaded executable.
(defun rv64-image-auxiliary (image random execfn)
  (list (cons 6 4096)
        (cons 3 (or (elf-phdr-address image) 0))
        (cons 4 (elf-phent image))
        (cons 5 (elf-phnum image))
        (cons 7 0)
        (cons 8 0)
        (cons 9 (elf-entry image))
        (cons 25 random)
        (cons 31 execfn)))

; Write auxiliary entries as consecutive pairs of words ending in AT_NULL.
(defun rv64-auxiliary-words (entries)
  (if (atom entries)
      '(0 0)
    (list* (caar entries) (cdar entries)
           (rv64-auxiliary-words (cdr entries)))))

; Write consecutive little-endian 64-bit words.
(defun rv64-write-words (address words mem)
  (if (atom words)
      mem
    (rv64-write-words (+ address 8) (cdr words)
                      (mem-write address 8 (car words) mem))))

; Put invocation strings, the random payload and all three vectors
; in an existing stack mapping. Return the aligned pointer to argc.
(defun rv64-initialize-stack (image startup mem)
  (mv-let (execfn mem)
    (rv64-push-string (nth 3 startup) (- (nth 0 startup) 8) mem)
    (mv-let (env-base envp mem)
      (rv64-push-strings (revappend (nth 2 startup) nil) execfn nil mem)
      (mv-let (argv-base argv mem)
        (rv64-push-strings (revappend (nth 1 startup) nil) env-base nil mem)
        (let* ((random (- argv-base 16))
               (mem (mem-write-bytes random (nth 4 startup) mem))
               (auxv (append (nth 5 startup)
                             (rv64-image-auxiliary image random execfn)))
               (words (list* (length argv)
                             (append argv '(0) envp '(0)
                                     (rv64-auxiliary-words auxv))))
               (sp (ash (ash (- random (* 8 (length words))) -4) 4)))
          (mv sp (rv64-write-words sp words mem)))))))

; Install the initial Linux stack and place its pointer in register x2.
(defun rv64-install-stack (image mem input startup)
  (let* ((top (nth 0 startup))
         (base (- top *rv64-initial-stack-size*)))
    (cond
     ((not (rv64-startup-valid-p startup)) (mv :elf-stack-arguments nil))
     ((mem-overlap-p base *rv64-initial-stack-size* mem) (mv :elf-stack-overlap nil))
     (t
      (let* ((perm (if (elf-stack-executable-p image) 7 3))
             (mem (mem-map base *rv64-initial-stack-size* perm mem))
             (env (linux-env-add-anonymous base *rv64-initial-stack-size*
                                           (linux-env-init input))))
        (mv-let (sp mem)
          (rv64-initialize-stack image startup mem)
          (mv nil (rv64-set-reg 2 sp (rv64-state (elf-entry image) mem env)))))))))

; Load an ELF64 RISC-V executable for the selected RV64 Linux startup.
(defun rv64-load-with-startup (file input startup)
  (mv-let (stop image mem)
    (elf-load file 243)
    (cond (stop (mv stop nil))
          ((not (equal (elf-flags image) 0)) (mv :elf-riscv-flags nil))
          ((< *rv64-user-limit* (elf-load-end image)) (mv :elf-user-addresses nil))
          (t (rv64-install-stack image mem input startup)))))

; Load a static RV64 Linux process with the default initial invocation.
(defun rv64-load (file input)
  (rv64-load-with-startup file input (rv64-default-startup)))

; The installed startup stack leaves the entry address in the program counter.
(defthm rv64-install-stack-entry
  (implies (not (mv-nth 0 (rv64-install-stack image mem input startup)))
           (equal (rv64-pc (mv-nth 1 (rv64-install-stack image mem input startup)))
                  (bits-u 64 (elf-entry image))))
  :hints (("Goal"
           :in-theory (disable rv64-startup-valid-p rv64-initialize-stack
                               linux-env-init linux-env-add-anonymous
                               elf-stack-executable-p elf-entry bits-u
                               mem-overlap-p mem-map))))

; Recording the stack mapping leaves the input bytes available.
(local
 (defthm rv64-recording-stack-preserves-input
   (equal (linux-env-stdin
           (linux-env-add-anonymous addr len (linux-env-init input)))
          input)
   :hints (("Goal" :in-theory (disable mem-map)))))

; A loaded process starts with its full input stream still available.
(defthm rv64-install-stack-input
  (implies (not (mv-nth 0 (rv64-install-stack image mem input startup)))
           (equal (linux-env-stdin
                   (rv64-env (mv-nth 1 (rv64-install-stack image mem input startup))))
                  input))
  :hints (("Goal"
           :in-theory (disable rv64-startup-valid-p rv64-initialize-stack
                               linux-env-configure linux-env-init
                               linux-env-stdin linux-env-add-anonymous
                               elf-stack-executable-p elf-entry bits-u
                               mem-overlap-p mem-map))))

(local (include-book "arithmetic-5/top" :dir :system))

; Shifting an integer left by four clears the alignment bits.
(local
 (defthm rv64-stack-alignment-bits
   (equal (bits-u 4 (ash x 4)) 0)
   :hints (("Goal" :in-theory (enable bits-u-is-mod)))))

; The stack builder places the argument count at a 16-byte boundary.
(local
 (defthm rv64-initialize-stack-aligned
   (equal (bits-u 4 (mv-nth 0 (rv64-initialize-stack image startup mem))) 0)
   :hints (("Goal"
            :in-theory (disable rv64-push-string rv64-push-strings
                                rv64-image-auxiliary rv64-auxiliary-words
                                rv64-write-words mem-write-bytes
                                acl2::ash-to-floor (:definition ash))))))

; Register x2 has the alignment required by the RISC-V calling convention.
(defthm rv64-install-stack-alignment
  (implies (not (mv-nth 0 (rv64-install-stack image mem input startup)))
           (equal
            (bits-u 4 (rv64-reg 2
                               (mv-nth 1 (rv64-install-stack image mem input startup))))
            0))
  :hints (("Goal"
           :in-theory (disable rv64-startup-valid-p rv64-initialize-stack
                               linux-env-init linux-env-add-anonymous
                               elf-stack-executable-p elf-entry bits-u
                               mem-overlap-p mem-map))))

; A writer's one-segment image enters at ENTRY with the constructed stack.
; The file is copied at BASE and the rest of its mapped extent is zero.
(defthmd rv64-load-of-single-segment-header
  (let* ((text (elf-file-string file))
         (size (length text))
         (end (elf-page-ceiling (+ base memsz) 4096 12))
         (parsed (elf-single-segment-layout 243 entry base size memsz flags align))
         (image (list (elf-header parsed) (elf-program-headers parsed) (+ base 64) end nil))
         (memory (mem-write-bytes base (elf-span-bytes text size size nil)
                                  (mem-map base (- end base) flags (mem-empty))))
         (stack-base (- (nth 0 startup) *rv64-initial-stack-size*)))
    (implies
     (and (elf-single-segment-header-p file 243 entry base memsz flags align)
          (natp base)
          (equal (elf-page-floor base 12) base)
          (elf-aligned-p 0 base align)
          (natp memsz)
          (<= size memsz)
          (<= base entry)
          (< entry (+ base memsz))
          (or (and (equal flags 5) (equal memsz size))
              (equal flags 7))
          (<= end *rv64-user-limit*)
          (rv64-startup-valid-p startup)
          (not (mem-overlap-p stack-base *rv64-initial-stack-size* memory)))
     (mv-let (sp memory)
       (rv64-initialize-stack image startup
                              (mem-map stack-base *rv64-initial-stack-size* 3 memory))
       (equal (rv64-load-with-startup file input startup)
              (mv nil (rv64-set-reg
                       2 sp (rv64-state entry memory
                                        (linux-env-add-anonymous
                                         stack-base *rv64-initial-stack-size*
                                         (linux-env-init input)))))))))
  :hints (("Goal"
           :use ((:instance elf-load-of-single-segment-header (machine 243)))
           :in-theory (disable elf-load elf-load-on-parse-error
                               elf-load-on-machine-mismatch elf-file-string
                               elf-span-bytes elf-aligned-p elf-page-floor
                               elf-page-ceiling (:definition length)
                               mem-map mem-write-bytes mem-empty mem-overlap-p
                               rv64-startup-valid-p rv64-initialize-stack
                               linux-env-init linux-env-add-anonymous))))
