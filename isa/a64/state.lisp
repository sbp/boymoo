(in-package "BOYMOO-ISA")

(include-book "../bits/bits")

; The registers and flags follow the Program Registers and PSTATE sections of
; the Arm Architecture Reference Manual for A-profile architecture, DDI 0487.

; The first COUNT values are reduced to 64 bits, with zero for a missing entry.
(defun a64-initial-registers (count values)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      nil
    (cons (bits-u 64 (car values))
          (a64-initial-registers (1- count) (cdr values)))))

; A state holds X0 through X30, the stack pointer, the program counter, the
; packed condition flags, process memory and the system-call environment.
(defun a64-state (registers sp pc nzcv memory environment)
  (list (a64-initial-registers 31 registers)
        (bits-u 64 sp) (bits-u 64 pc) (bits-u 4 nzcv) memory environment))

; The general registers in order from X0 to X30.
(defun a64-registers (machine)
  (nth 0 machine))

; The current stack pointer.
(defun a64-sp (machine)
  (nth 1 machine))

; The address of the current instruction.
(defun a64-pc (machine)
  (nth 2 machine))

; The negative, zero, carry and overflow flags occupy bits 3 to 0.
(defun a64-nzcv (machine)
  (nth 3 machine))

; The memory of the user process.
(defun a64-memory (machine)
  (nth 4 machine))

; The environment of the user process.
(defun a64-environment (machine)
  (nth 5 machine))

; The state with its stack pointer replaced by the low 64 bits of VALUE.
(defun a64-set-sp (value machine)
  (update-nth 1 (bits-u 64 value) machine))

; The state with its program counter replaced by the low 64 bits of VALUE.
(defun a64-set-pc (value machine)
  (update-nth 2 (bits-u 64 value) machine))

; The state with its four condition flags replaced by the low bits of VALUE.
(defun a64-set-nzcv (value machine)
  (update-nth 3 (bits-u 4 value) machine))

; The state with its process memory replaced by VALUE.
(defun a64-set-memory (value machine)
  (update-nth 4 value machine))

; The state with its system-call environment replaced by VALUE.
(defun a64-set-environment (value machine)
  (update-nth 5 value machine))

; The carry flag as an integer, either zero or one.
(defun a64-c (machine)
  (bits-bit 1 (a64-nzcv machine)))

; The state with bit 1 of its condition flags replaced by bit 0 of VALUE.
(defun a64-set-c (value machine)
  (let ((nzcv (a64-nzcv machine)))
    (a64-set-nzcv (if (equal (bits-u 1 value) (a64-c machine))
                      nzcv
                    (logxor (ifix nzcv) 2))
                  machine)))

; Whether REG names one of the 31 stored general-purpose registers.
(defun a64-general-reg-p (reg)
  (and (natp reg) (< reg 31)))

; The storage named by an encoded operand is a general register number or
; :SP. A zero-register operand has no storage and gives NIL.
(defund a64-register-location (reg use-sp)
  (cond ((a64-general-reg-p reg) reg)
        ((and (equal reg 31) use-sp) :sp)
        (t nil)))

; The low 32 or 64 bits of the operand selected by REG and USE-SP. Encoding
; 31 selects the stack pointer when USE-SP is true and the zero register
; otherwise. The width defaults to 64 and an invalid register reads as zero.
(defun a64-read-reg (reg width use-sp machine)
  (bits-u (if (equal width 32) 32 64)
          (cond ((a64-general-reg-p reg) (nth reg (a64-registers machine)))
                ((and (equal reg 31) use-sp) (a64-sp machine))
                (t 0))))

; The state after storing the low 32 or 64 bits in the selected operand.
; A write of width 32 zero-extends to the full stored register. A write to
; the zero register or an invalid register leaves the state unchanged.
(defun a64-write-reg (reg width use-sp value machine)
  (let ((value (bits-u (if (equal width 32) 32 64) value)))
    (cond ((a64-general-reg-p reg)
           (update-nth 0 (update-nth reg value (a64-registers machine))
                       machine))
          ((and (equal reg 31) use-sp) (a64-set-sp value machine))
          (t machine))))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; Replacing SP preserves the register list, PC, flags, memory and environment.
(defthm a64-fields-of-set-sp
  (let ((next (a64-set-sp value machine)))
    (and (equal (a64-registers next) (a64-registers machine))
         (equal (a64-sp next) (bits-u 64 value))
         (equal (a64-pc next) (a64-pc machine))
         (equal (a64-nzcv next) (a64-nzcv machine))
         (equal (a64-memory next) (a64-memory machine))
         (equal (a64-environment next) (a64-environment machine)))))

; Replacing PC preserves the register list, SP, flags, memory and environment.
(defthm a64-fields-of-set-pc
  (let ((next (a64-set-pc value machine)))
    (and (equal (a64-registers next) (a64-registers machine))
         (equal (a64-sp next) (a64-sp machine))
         (equal (a64-pc next) (bits-u 64 value))
         (equal (a64-nzcv next) (a64-nzcv machine))
         (equal (a64-memory next) (a64-memory machine))
         (equal (a64-environment next) (a64-environment machine)))))

; Replacing NZCV preserves the register list, SP, PC, memory and environment.
(defthm a64-fields-of-set-nzcv
  (let ((next (a64-set-nzcv value machine)))
    (and (equal (a64-registers next) (a64-registers machine))
         (equal (a64-sp next) (a64-sp machine))
         (equal (a64-pc next) (a64-pc machine))
         (equal (a64-nzcv next) (bits-u 4 value))
         (equal (a64-memory next) (a64-memory machine))
         (equal (a64-environment next) (a64-environment machine)))))

; Replacing process memory preserves the other state fields.
(defthm a64-fields-of-set-memory
  (let ((next (a64-set-memory value machine)))
    (and (equal (a64-registers next) (a64-registers machine))
         (equal (a64-sp next) (a64-sp machine))
         (equal (a64-pc next) (a64-pc machine))
         (equal (a64-nzcv next) (a64-nzcv machine))
         (equal (a64-memory next) value)
         (equal (a64-environment next) (a64-environment machine)))))

; Replacing the environment preserves the other state fields.
(defthm a64-fields-of-set-environment
  (let ((next (a64-set-environment value machine)))
    (and (equal (a64-registers next) (a64-registers machine))
         (equal (a64-sp next) (a64-sp machine))
         (equal (a64-pc next) (a64-pc machine))
         (equal (a64-nzcv next) (a64-nzcv machine))
         (equal (a64-memory next) (a64-memory machine))
         (equal (a64-environment next) value))))

; A register write changes the register list or SP according to its operand.
; It preserves PC, NZCV, memory and the environment.
(defthm a64-fields-of-write-reg
  (let ((next (a64-write-reg reg width use-sp value machine)))
    (and (equal (a64-registers next)
                (if (a64-general-reg-p reg)
                    (update-nth reg (bits-u (if (equal width 32) 32 64) value)
                                (a64-registers machine))
                  (a64-registers machine)))
         (equal (a64-sp next)
                (if (and (equal reg 31) use-sp)
                    (bits-u (if (equal width 32) 32 64) value)
                  (a64-sp machine)))
         (equal (a64-pc next) (a64-pc machine))
         (equal (a64-nzcv next) (a64-nzcv machine))
         (equal (a64-memory next) (a64-memory machine))
         (equal (a64-environment next) (a64-environment machine))))
  :hints (("Goal" :in-theory (e/d (bits-u-is-loghead) (nth update-nth)))))

; The value after a write to the same general register or the same SP.
; The narrower view determines which bits are visible in the result.
(defthm a64-read-reg-of-write-reg
  (equal (a64-read-reg read-reg read-width read-sp
                      (a64-write-reg write-reg write-width write-sp value machine))
         (if (and (equal read-reg write-reg)
                  (or (a64-general-reg-p read-reg)
                      (and (equal read-reg 31) read-sp write-sp)))
             (bits-u (if (or (equal read-width 32) (equal write-width 32)) 32 64) value)
           (a64-read-reg read-reg read-width read-sp machine)))
  :hints (("Goal" :in-theory (enable bits-u-is-loghead))))

; Every register read is a natural number of the selected width.
(defthm a64-read-reg-is-natural
  (natp (a64-read-reg reg width use-sp machine))
  :rule-classes :type-prescription)

; Encoding 31 names SP exactly for an operand that selects SP.
(defthm a64-register-location-of-31
  (equal (a64-register-location 31 use-sp)
         (if use-sp :sp nil))
  :hints (("Goal" :in-theory (enable a64-register-location))))

; Every enabled SP selector names the same location as the selector T.
(defthm a64-register-location-of-enabled-sp
  (implies (and use-sp (not (eq use-sp t)))
           (equal (a64-register-location reg use-sp)
                  (a64-register-location reg t)))
  :hints (("Goal" :in-theory (enable a64-register-location))))

; A register write preserves a different register location and the value
; of every operand that has no storage.
(defthm a64-read-reg-after-other-location
  (let ((location (a64-register-location read-reg read-sp)))
    (implies (or (not location)
                 (not (equal location (a64-register-location write-reg write-sp))))
             (equal (a64-read-reg read-reg read-width read-sp
                                 (a64-write-reg write-reg write-width write-sp value machine))
                    (a64-read-reg read-reg read-width read-sp machine))))
  :hints (("Goal" :in-theory (e/d (a64-register-location)
                                 (a64-read-reg a64-write-reg)))))

; Writing a field outside the registers and SP preserves all register reads.
(defthm a64-read-reg-after-nonregister-write
  (let ((read (a64-read-reg reg width use-sp machine)))
    (and (equal (a64-read-reg reg width use-sp (a64-set-pc value machine)) read)
         (equal (a64-read-reg reg width use-sp (a64-set-nzcv value machine)) read)
         (equal (a64-read-reg reg width use-sp (a64-set-memory value machine)) read)
         (equal (a64-read-reg reg width use-sp (a64-set-environment value machine)) read)))
  :hints (("Goal" :in-theory (disable a64-sp a64-registers a64-set-pc a64-set-nzcv
                                     a64-set-memory a64-set-environment))))

; Reading the carry flag after a carry write gives the new carry bit.
(defthm a64-c-of-set-c
  (equal (a64-c (a64-set-c value machine))
         (bits-u 1 value))
  :hints (("Goal" :in-theory (enable bits-bit-is-logbitp bits-u-is-loghead))))

; A carry update preserves the negative, zero and overflow flags.
(defthm a64-other-flags-of-set-c
  (implies (member-equal bit '(0 2 3))
           (equal (bits-bit bit (a64-nzcv (a64-set-c value machine)))
                  (bits-bit bit (a64-nzcv machine))))
  :hints (("Goal" :in-theory (enable bits-bit-is-logbitp bits-u-is-loghead))))
