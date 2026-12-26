(in-package "BOYMOO-ISA")

(include-book "state")
(include-book "../linux/linux")

(set-verify-guards-eagerness 0)

; The RISC-V entry in syscall(2) specifies ECALL, the call number in a7,
; six arguments in a0 through a5 and the result in a0. The call numbers
; are those in the Linux generic numerical system-call interface.

; Translate a Linux RV64 system-call number to a shared call name.
(defun rv64-syscall-name (number)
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

; Give the six Linux system-call arguments in register order.
(defun rv64-syscall-arguments (st)
  (list (rv64-reg 10 st) (rv64-reg 11 st) (rv64-reg 12 st)
        (rv64-reg 13 st) (rv64-reg 14 st) (rv64-reg 15 st)))

; Apply a Linux call to the process. Its signed return value becomes a
; 64-bit register value. The instruction step updates PC on return.
(defun rv64-ecall (st)
  (mv-let (stop result mem env)
    (linux-call (rv64-syscall-name (rv64-reg 17 st))
                (rv64-syscall-arguments st) (rv64-mem st) (rv64-env st))
    (let ((st (rv64-set-env env (rv64-set-mem mem st))))
      (if stop
          (mv stop st)
        (mv nil (rv64-set-reg 10 result st))))))

; The binding leaves PC to the instruction step.
(defthm rv64-ecall-preserves-pc
  (equal (rv64-pc (mv-nth 1 (rv64-ecall st)))
         (rv64-pc st))
  :hints (("Goal" :in-theory (disable linux-call rv64-syscall-name
                                      rv64-syscall-arguments))))

; Registers other than a0 keep their values across a system call.
(defthm rv64-ecall-preserves-other-registers
  (implies (not (equal reg 10))
           (equal (rv64-reg reg (mv-nth 1 (rv64-ecall st)))
                  (rv64-reg reg st)))
  :hints (("Goal" :in-theory (disable linux-call rv64-syscall-name
                                      rv64-syscall-arguments bits-u))))

; A returned syscall makes its value available in the 64-bit register a0.
(defthm rv64-ecall-return-register
  (mv-let (stop result mem env)
    (linux-call (rv64-syscall-name (rv64-reg 17 st))
                (rv64-syscall-arguments st) (rv64-mem st) (rv64-env st))
    (declare (ignore mem env))
    (implies (not stop)
             (equal (rv64-reg 10 (mv-nth 1 (rv64-ecall st)))
                    (bits-u 64 result))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable linux-call rv64-syscall-name
                                      rv64-syscall-arguments bits-u))))
