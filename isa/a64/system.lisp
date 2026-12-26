(in-package "BOYMOO-ISA")

(include-book "darwin")
(include-book "../elf/elf")
(include-book "../linux/linux")

(set-verify-guards-eagerness 0)

; Collect the six integer arguments in the order used by the Linux arm64
; and Darwin arm64 syscall ABIs.
(defun a64-syscall-arguments (machine)
  (list (a64-read-reg 0 64 nil machine)
        (a64-read-reg 1 64 nil machine)
        (a64-read-reg 2 64 nil machine)
        (a64-read-reg 3 64 nil machine)
        (a64-read-reg 4 64 nil machine)
        (a64-read-reg 5 64 nil machine)))

; Translate the Linux arm64 syscall numbers from the generic Linux ABI.
(defun a64-linux-syscall-name (number)
  (case number
    (63 :read)
    (64 :write)
    (93 :exit)
    (94 :exit-group)
    (179 :sysinfo)
    (215 :munmap)
    (222 :mmap)
    (233 :madvise)
    (otherwise nil)))

; Linux uses W8 for the syscall number and X0 for its return value.
(defun a64-linux-svc (machine)
  (mv-let (reason result memory environment)
    (linux-call (a64-linux-syscall-name (a64-read-reg 8 32 nil machine))
                (a64-syscall-arguments machine)
                (a64-memory machine)
                (a64-environment machine))
    (let* ((machine (a64-set-memory memory machine))
           (machine (a64-set-environment environment machine)))
      (if reason
          (mv reason machine)
        (mv nil (a64-write-reg 0 64 nil result machine))))))

; Darwin uses X16 for the syscall number and the Darwin return convention.
(defun a64-darwin-svc (machine)
  (mv-let (reason result memory environment)
    (a64-darwin-call (a64-read-reg 16 32 nil machine)
                     (a64-syscall-arguments machine)
                     (a64-memory machine)
                     (a64-environment machine))
    (let* ((machine (a64-set-memory memory machine))
           (machine (a64-set-environment environment machine)))
      (if reason
          (mv reason machine)
        (mv nil (a64-darwin-return result machine))))))

; Linux dispatches by W8 for every SVC encoding. The Darwin profile
; uses the immediate emitted by the compiler's syscall routines.
(defun a64-svc (platform immediate machine)
  (cond ((eq platform :linux)
         (a64-linux-svc machine))
        ((and (eq platform :macos) (equal immediate #x80))
         (a64-darwin-svc machine))
        (t (mv :unsupported-svc machine))))

; The initial stack of each process occupies eight MiB.
(defconst *a64-stack-size* #x800000)

; The Linux stack and automatic mapping policy use a 38-bit address range.
(defconst *a64-linux-user-limit* #x4000000000)

; The stack leaves an unmapped range at the top of the Linux address space.
(defconst *a64-linux-stack-top* #x3fffff0000)

; Write consecutive 64-bit words in little-endian order to the stack.
(defun a64-stack-write-words (address words memory)
  (if (atom words)
      memory
    (a64-stack-write-words (+ address 8) (cdr words)
                           (mem-write address 8 (car words) memory))))

; Install a string on a zero-filled stack, leaving its terminating byte zero.
(defun a64-stack-write-string (address string memory)
  (mem-write-bytes address (elf-span-bytes string (length string)
                                          (length string) nil)
                   memory))

; Build the ELF process-entry stack from the AArch64 System V ABI and
; Linux create_elf_tables. The process has one argument and no environment
; strings. Credentials, the platform and auxiliary data are fixed choices
; of the execution environment.
(defun a64-linux-initial-state (image memory input page-size)
  (let* ((top *a64-linux-stack-top*)
         (bottom (- top *a64-stack-size*))
         (program (- top 16))
         (platform (- top 32))
         (random (- top 48))
         (entry (elf-entry image))
         (words
          (list 1 program 0 0
                3 (elf-phdr-address image)
                4 (elf-phent image)
                5 (elf-phnum image)
                6 page-size
                7 0
                8 0
                9 entry
                11 1000 12 1000 13 1000 14 1000
                15 platform
                16 3
                17 100
                23 0
                25 random
                26 0
                31 program
                0 0))
         (sp (ash (ash (- random (* 8 (length words))) -4) 4))
         (permissions (if (elf-stack-executable-p image) 7 3))
         (memory (mem-map bottom *a64-stack-size* permissions memory))
         (memory (a64-stack-write-string program "program" memory))
         (memory (a64-stack-write-string platform "aarch64" memory))
         (memory (mem-write random 16 #x38f76db60fe74d21950cd3a871acf132 memory))
         (memory (a64-stack-write-words sp words memory))
         (environment (linux-env-configure input page-size #x100000000
                                           *a64-linux-user-limit*)))
    (a64-state nil sp entry 0 memory
               (linux-env-add-anonymous bottom *a64-stack-size* environment))))

; Load a static AArch64 ELF image, followed by the Linux entry stack.
(defun a64-linux-load-with-page-size (file input page-size)
  (if (not (member-equal page-size '(4096 16384 65536)))
      (mv :unsupported-linux-page-size nil)
    (mv-let (reason image memory)
      (elf-load-with-page-size file 183 page-size)
      (let ((entry (elf-entry image)))
        (cond (reason (mv reason nil))
              ((or (not (equal (bits-u 2 entry) 0))
                   (not (mem-allowed-p entry 4 4 memory)))
               (mv :invalid-elf-entry nil))
              ((or (not (elf-phdr-address image))
                   (< *a64-linux-user-limit* (elf-load-end image))
                   (mem-overlap-p (- *a64-linux-stack-top* *a64-stack-size*)
                                  *a64-stack-size* memory))
               (mv :unsupported-elf-layout nil))
              (t (mv nil (a64-linux-initial-state image memory input
                                                page-size))))))))

; Load a static AArch64 Linux process using 4 KiB pages.
(defun a64-linux-load (file input)
  (a64-linux-load-with-page-size file input 4096))

; Compose the shared ELF load with the state at an executable entry.
(defthmd a64-linux-load-after-elf-load
  (implies (and (equal (elf-load file 183) (mv nil image memory))
                (equal (bits-u 2 (elf-entry image)) 0)
                (mem-allowed-p (elf-entry image) 4 4 memory)
                (elf-phdr-address image)
                (<= (elf-load-end image) *a64-linux-user-limit*)
                (not (mem-overlap-p (- *a64-linux-stack-top* *a64-stack-size*)
                                    *a64-stack-size* memory)))
           (equal (a64-linux-load file input)
                  (mv nil (a64-linux-initial-state image memory input 4096))))
  :hints (("Goal" :in-theory (disable elf-load-with-page-size elf-entry
                                     elf-phdr-address elf-load-end bits-u
                                     mem-allowed-p mem-overlap-p
                                     a64-linux-initial-state))))

; A Linux ELF process starts with its entry PC, aligned stack pointer,
; and zeroed general registers and condition flags.
(defthmd a64-linux-entry-registers
  (let ((machine (a64-linux-initial-state image memory input page-size)))
    (and (equal (a64-pc machine) (bits-u 64 (elf-entry image)))
         (equal (a64-sp machine) (- *a64-linux-stack-top* #x180))
         (equal (a64-registers machine) (make-list 31 :initial-element 0))
         (equal (a64-nzcv machine) 0)))
  :hints (("Goal" :in-theory (disable mem-map mem-write
                                     a64-stack-write-words a64-stack-write-string
                                     linux-env-add-anonymous linux-env-configure
                                     elf-entry elf-phdr-address elf-phent elf-phnum))))

; A Linux SVC preserves the condition flags and the user SP.
(defthmd a64-linux-svc-preserves-flags-and-sp
  (let ((next (mv-nth 1 (a64-linux-svc machine))))
    (and (equal (a64-nzcv next) (a64-nzcv machine))
         (equal (a64-sp next) (a64-sp machine))))
  :hints (("Goal" :in-theory (disable linux-call bits-u
                                     a64-linux-syscall-name
                                     a64-syscall-arguments
                                     a64-sp a64-nzcv a64-write-reg
                                     a64-set-memory a64-set-environment))))

; An unsupported SVC immediate leaves the state at the instruction.
(defthm a64-svc-unsupported-immediate
  (implies (and (not (eq platform :linux))
                (or (not (eq platform :macos)) (not (equal immediate #x80))))
           (equal (a64-svc platform immediate machine)
                  (mv :unsupported-svc machine))))
