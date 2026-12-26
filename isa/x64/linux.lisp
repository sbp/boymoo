(in-package "BOYMOO-ISA")

(include-book "../bits/bits")
(include-book "../linux/linux")
(include-book "state")

(set-verify-guards-eagerness 0)

; These numbers are the native entries of the Linux kernel's x86-64 syscall table.
(defun x64-linux-call-name (number)
  (case number
    (0 :read)
    (1 :write)
    (9 :mmap)
    (11 :munmap)
    (28 :madvise)
    (60 :exit)
    (99 :sysinfo)
    (231 :exit-group)
    (otherwise nil)))

; The x86-64 Linux entry takes a signed int syscall number from EAX.
(defun x64-linux-call-number (s)
  (bits-s 32 (x64-reg 0 s)))

; Argument registers follow the AMD64 ABI, Appendix A, "Linux Conventions".
; The kernel entries for read and write take unsigned int file descriptors,
; and the entries for exit and madvise take int statuses and advice.
(defun x64-linux-call-args (name s)
  (let ((rdi (x64-reg 7 s))
        (rsi (x64-reg 6 s))
        (rdx (x64-reg 2 s)))
    (case name
      ((:read :write) (list (bits-u 32 rdi) rsi rdx))
      (:sysinfo (list rdi))
      (:mmap (list rdi rsi rdx (x64-reg 10 s)
                   (x64-reg 8 s) (x64-reg 9 s)))
      (:munmap (list rdi rsi))
      (:madvise (list rdi rsi (bits-s 32 rdx)))
      ((:exit :exit-group) (list (bits-s 32 rdi)))
      (otherwise nil))))

; SYSCALL saves the continuation address and RFLAGS with RF cleared.
; See the Intel 64 and IA-32 Architectures Software Developer's Manual,
; Volume 2, "SYSCALL", and the Linux kernel entry_SYSCALL_64.
(defun x64-syscall-entry (next-rip s)
  (let ((saved-flags (bits-and 64 (x64-rflags s) (lognot #x10000))))
    (x64-set-rip next-rip
                 (x64-set-reg 11 saved-flags
                              (x64-set-reg 1 next-rip s)))))

; A returning call installs the result in RAX and resumes with the saved
; user flags. A terminal call records its stop and its streams.
(defun x64-syscall-finish (stop result mem env entered)
  (let ((s (x64-set-env env (x64-set-mem mem entered))))
    (if stop
        (x64-set-stop stop s)
      (x64-set-rflags (x64-reg 11 entered)
                     (x64-set-reg 0 result s)))))

; The operating system is a single process transition between entry and return.
(defun x64-syscall (next-rip s)
  (let* ((name (x64-linux-call-name (x64-linux-call-number s)))
         (entered (x64-syscall-entry next-rip s)))
    (if name
        (mv-let (stop result mem env)
          (linux-call name (x64-linux-call-args name s) (x64-mem s) (x64-env s))
          (x64-syscall-finish stop result mem env entered))
      (x64-set-stop :unsupported-syscall entered))))

; The architectural entry saves the continuation and flags in their registers.
(defthm x64-syscall-entry-registers
  (and (equal (x64-rip (x64-syscall-entry next-rip s))
              (x64-word next-rip))
       (equal (x64-reg 1 (x64-syscall-entry next-rip s))
              (x64-word next-rip))
       (equal (x64-reg 11 (x64-syscall-entry next-rip s))
              (x64-word (bits-and 64 (x64-rflags s) (lognot #x10000)))))
  :hints (("Goal" :in-theory (disable x64-word x64-rip x64-reg
                                     x64-set-rip x64-set-reg))))

; A returning call changes the result register, and a stop retains it.
(defthm x64-syscall-finish-register
  (equal (x64-reg n (x64-syscall-finish stop result mem env entered))
         (if (and (not stop) (equal n 0))
             (x64-word result)
           (x64-reg n entered)))
  :hints (("Goal" :in-theory (disable x64-word x64-reg x64-set-reg
                                     x64-set-mem x64-set-env x64-set-stop
                                     x64-set-rflags))))

; The call result installs the supplied memory and process environment.
(defthm x64-syscall-finish-fields
  (let ((finished (x64-syscall-finish stop result mem env entered)))
    (and (equal (x64-rip finished) (x64-rip entered))
         (equal (x64-mem finished) mem)
         (equal (x64-env finished) env)
         (equal (x64-rflags finished)
                (if stop (x64-rflags entered)
                  (x64-fix-rflags (x64-reg 11 entered))))
         (equal (x64-choices finished) (x64-choices entered))
         (equal (x64-stop finished) (or stop (x64-stop entered)))))
  :hints (("Goal" :in-theory (disable x64-rip x64-mem x64-env x64-stop
                                     x64-set-reg x64-set-mem x64-set-env
                                     x64-set-stop x64-set-rflags
                                     x64-rflags x64-fix-rflags x64-choices))))

; RCX and R11 record the architectural call entry for every call.
(defthm x64-syscall-continuation
  (let ((next (x64-syscall next-rip s)))
    (and (equal (x64-rip next) (x64-word next-rip))
         (equal (x64-reg 1 next) (x64-word next-rip))
         (equal (x64-reg 11 next)
                (x64-word (bits-and 64 (x64-rflags s) (lognot #x10000))))))
  :hints (("Goal" :in-theory (disable x64-syscall-entry x64-syscall-finish
                                     x64-linux-call-name x64-linux-call-number
                                     x64-linux-call-args linux-call x64-set-stop
                                     x64-rip x64-reg x64-word))))

; Only RAX, RCX and R11 can change among the general registers.
(defthm x64-syscall-preserves-other-registers
  (implies (not (member-equal n '(0 1 11)))
           (equal (x64-reg n (x64-syscall next-rip s))
                  (x64-reg n s)))
  :hints (("Goal" :in-theory (disable x64-syscall-finish linux-call
                                     x64-linux-call-name x64-linux-call-number
                                     x64-linux-call-args x64-set-stop
                                     x64-reg x64-set-reg x64-set-rip))))

; No undefined instruction result is selected by the Linux transition.
(defthm x64-syscall-preserves-choices
  (equal (x64-choices (x64-syscall next-rip s)) (x64-choices s))
  :hints (("Goal" :in-theory (disable x64-syscall-finish linux-call
                                     x64-linux-call-name x64-linux-call-number
                                     x64-linux-call-args x64-set-stop
                                     x64-choices x64-set-reg x64-set-rip))))

; The native read call consumes input through its descriptor, buffer and count.
(defthm x64-syscall-read
  (implies (equal (x64-linux-call-number s) 0)
           (equal (x64-syscall next-rip s)
                  (mv-let (stop result mem env)
                    (linux-call :read
                                (list (bits-u 32 (x64-reg 7 s))
                                      (x64-reg 6 s) (x64-reg 2 s))
                                (x64-mem s) (x64-env s))
                    (x64-syscall-finish stop result mem env
                                        (x64-syscall-entry next-rip s)))))
  :hints (("Goal" :in-theory (disable linux-call x64-syscall-finish
                                     x64-syscall-entry x64-linux-call-number))))

; The native write call writes the readable bytes to the selected stream.
(defthm x64-syscall-write
  (implies (equal (x64-linux-call-number s) 1)
           (equal (x64-syscall next-rip s)
                  (mv-let (stop result mem env)
                    (linux-call :write
                                (list (bits-u 32 (x64-reg 7 s))
                                      (x64-reg 6 s) (x64-reg 2 s))
                                (x64-mem s) (x64-env s))
                    (x64-syscall-finish stop result mem env
                                        (x64-syscall-entry next-rip s)))))
  :hints (("Goal" :in-theory (disable linux-call x64-syscall-finish
                                     x64-syscall-entry x64-linux-call-number))))

; The fourth mmap argument comes from R10, before RCX is overwritten.
(defthm x64-syscall-mmap
  (implies (equal (x64-linux-call-number s) 9)
           (equal (x64-syscall next-rip s)
                  (mv-let (stop result mem env)
                    (linux-call :mmap
                                (list (x64-reg 7 s) (x64-reg 6 s) (x64-reg 2 s)
                                      (x64-reg 10 s) (x64-reg 8 s) (x64-reg 9 s))
                                (x64-mem s) (x64-env s))
                    (x64-syscall-finish stop result mem env
                                        (x64-syscall-entry next-rip s)))))
  :hints (("Goal" :in-theory (disable linux-call x64-syscall-finish
                                     x64-syscall-entry x64-linux-call-number))))

; The native munmap call removes pages using the address and length.
(defthm x64-syscall-munmap
  (implies (equal (x64-linux-call-number s) 11)
           (equal (x64-syscall next-rip s)
                  (mv-let (stop result mem env)
                    (linux-call :munmap (list (x64-reg 7 s) (x64-reg 6 s))
                                (x64-mem s) (x64-env s))
                    (x64-syscall-finish stop result mem env
                                        (x64-syscall-entry next-rip s)))))
  :hints (("Goal" :in-theory (disable linux-call x64-syscall-finish
                                     x64-syscall-entry x64-linux-call-number))))

; The native sysinfo call takes the result buffer in RDI.
(defthm x64-syscall-sysinfo
  (implies (equal (x64-linux-call-number s) 99)
           (equal (x64-syscall next-rip s)
                  (mv-let (stop result mem env)
                    (linux-call :sysinfo (list (x64-reg 7 s))
                                (x64-mem s) (x64-env s))
                    (x64-syscall-finish stop result mem env
                                        (x64-syscall-entry next-rip s)))))
  :hints (("Goal" :in-theory (disable linux-call x64-syscall-finish
                                     x64-syscall-entry x64-linux-call-number))))

; The native madvise call uses the signed low 32 bits of RDX for advice.
(defthm x64-syscall-madvise
  (implies (equal (x64-linux-call-number s) 28)
           (equal (x64-syscall next-rip s)
                  (mv-let (stop result mem env)
                    (linux-call :madvise
                                (list (x64-reg 7 s) (x64-reg 6 s)
                                      (bits-s 32 (x64-reg 2 s)))
                                (x64-mem s) (x64-env s))
                    (x64-syscall-finish stop result mem env
                                        (x64-syscall-entry next-rip s)))))
  :hints (("Goal" :in-theory (disable linux-call x64-syscall-finish
                                     x64-syscall-entry x64-linux-call-number))))

; Exit stops the sole thread, with the status argument taken from EDI.
(defthm x64-syscall-exit
  (implies (equal (x64-linux-call-number s) 60)
           (equal (x64-syscall next-rip s)
                  (mv-let (stop result mem env)
                    (linux-call :exit (list (bits-s 32 (x64-reg 7 s)))
                                (x64-mem s) (x64-env s))
                    (x64-syscall-finish stop result mem env
                                        (x64-syscall-entry next-rip s)))))
  :hints (("Goal" :in-theory (disable linux-call x64-syscall-finish
                                     x64-syscall-entry x64-linux-call-number))))

; Exit_group stops the modeled process with the status in EDI.
(defthm x64-syscall-exit-group
  (implies (equal (x64-linux-call-number s) 231)
           (equal (x64-syscall next-rip s)
                  (mv-let (stop result mem env)
                    (linux-call :exit-group (list (bits-s 32 (x64-reg 7 s)))
                                (x64-mem s) (x64-env s))
                    (x64-syscall-finish stop result mem env
                                        (x64-syscall-entry next-rip s)))))
  :hints (("Goal" :in-theory (disable linux-call x64-syscall-finish
                                     x64-syscall-entry x64-linux-call-number))))
