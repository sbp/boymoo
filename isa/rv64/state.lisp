(in-package "BOYMOO-ISA")

(include-book "../bits/bits")

; Section "Programmers' Model for Base Integer ISA" of the RISC-V
; Instruction Set Manual, Volume I: Unprivileged Architecture,
; specifies 32 general registers and a program counter for RV64I.

; A state with program counter PC, registers X1 through X31, the
; memory MEM, and the process environment ENV.
(defun rv64-fields (pc regs mem env)
  (list* pc regs mem env))

; The unsigned program counter of the state.
(defun rv64-pc (st)
  (first st))

; The 31 writable general registers in register number order.
(defun rv64-regs (st)
  (second st))

; The memory of the state.
(defun rv64-mem (st)
  (third st))

; The process environment of the state.
(defun rv64-env (st)
  (cdddr st))

; The state at PC with zero registers, memory MEM and environment ENV.
(defun rv64-state (pc mem env)
  (rv64-fields (bits-u 64 pc)
               '(0 0 0 0 0 0 0 0
                 0 0 0 0 0 0 0 0
                 0 0 0 0 0 0 0 0
                 0 0 0 0 0 0 0)
               mem env))

; Whether REG names a writable general register.
(defun rv64-writable-register-p (reg)
  (and (posp reg) (< reg 32)))

; The unsigned value of register REG, with X0 hardwired to zero.
(defun rv64-reg (reg st)
  (if (rv64-writable-register-p reg)
      (nth (1- reg) (rv64-regs st))
    0))

; The state with VALUE reduced to 64 bits in register REG if writable.
(defun rv64-set-reg (reg value st)
  (if (rv64-writable-register-p reg)
      (rv64-fields (rv64-pc st)
                   (update-nth (1- reg) (bits-u 64 value) (rv64-regs st))
                   (rv64-mem st) (rv64-env st))
    st))

; The state with PC reduced to 64 bits in its program counter.
(defun rv64-set-pc (pc st)
  (rv64-fields (bits-u 64 pc) (rv64-regs st) (rv64-mem st) (rv64-env st)))

; The state with its memory set to MEM.
(defun rv64-set-mem (mem st)
  (rv64-fields (rv64-pc st) (rv64-regs st) mem (rv64-env st)))

; The state with its process environment set to ENV.
(defun rv64-set-env (env st)
  (rv64-fields (rv64-pc st) (rv64-regs st) (rv64-mem st) env))

; The starting state holds the given program counter, memory and
; process environment.
(defthm rv64-state-fields
  (and (equal (rv64-pc (rv64-state pc mem env)) (bits-u 64 pc))
       (equal (rv64-mem (rv64-state pc mem env)) mem)
       (equal (rv64-env (rv64-state pc mem env)) env)))

; The read and write register numbers coincide exactly when the read
; observes the new value in a writable register.
(defthm rv64-reg-of-set-reg
  (equal (rv64-reg read-reg (rv64-set-reg write-reg value st))
         (if (and (rv64-writable-register-p read-reg)
                  (equal read-reg write-reg))
             (bits-u 64 value)
           (rv64-reg read-reg st))))

; Setting the program counter yields its low 64 bits.
(defthm rv64-pc-of-set-pc
  (equal (rv64-pc (rv64-set-pc pc st)) (bits-u 64 pc)))

; Setting memory makes that memory available to later accesses.
(defthm rv64-mem-of-set-mem
  (equal (rv64-mem (rv64-set-mem mem st)) mem))

; Setting the process environment makes it available to later calls.
(defthm rv64-env-of-set-env
  (equal (rv64-env (rv64-set-env env st)) env))

; Changes to the program counter, memory and environment preserve
; the registers.
(defthm rv64-reg-of-other-fields
  (and (equal (rv64-reg reg (rv64-set-pc pc st)) (rv64-reg reg st))
       (equal (rv64-reg reg (rv64-set-mem mem st)) (rv64-reg reg st))
       (equal (rv64-reg reg (rv64-set-env env st)) (rv64-reg reg st))))

; Register, memory and environment updates preserve the program counter.
(defthm rv64-pc-of-other-fields
  (and (equal (rv64-pc (rv64-set-reg reg value st)) (rv64-pc st))
       (equal (rv64-pc (rv64-set-mem mem st)) (rv64-pc st))
       (equal (rv64-pc (rv64-set-env env st)) (rv64-pc st))))

; Register, program counter and environment updates preserve the memory.
(defthm rv64-mem-of-other-fields
  (and (equal (rv64-mem (rv64-set-reg reg value st)) (rv64-mem st))
       (equal (rv64-mem (rv64-set-pc pc st)) (rv64-mem st))
       (equal (rv64-mem (rv64-set-env env st)) (rv64-mem st))))

; Register, program counter and memory updates preserve the environment.
(defthm rv64-env-of-other-fields
  (and (equal (rv64-env (rv64-set-reg reg value st)) (rv64-env st))
       (equal (rv64-env (rv64-set-pc pc st)) (rv64-env st))
       (equal (rv64-env (rv64-set-mem mem st)) (rv64-env st))))

; A write to X0 leaves the state unchanged.
(defthm rv64-set-reg-zero
  (equal (rv64-set-reg 0 value st) st))

; X0 reads as zero in every state.
(defthm rv64-reg-zero
  (equal (rv64-reg 0 st) 0))

(in-theory (disable rv64-fields rv64-pc rv64-regs rv64-mem rv64-env
                    rv64-state rv64-reg rv64-set-reg rv64-set-pc
                    rv64-set-mem rv64-set-env))
