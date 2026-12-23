(in-package "BOYMOO-ISA")

(include-book "state")
(include-book "../memory/memory")

; A state at the instruction after the current 32-bit instruction.
(defun rv64-advance (st)
  (rv64-set-pc (+ (rv64-pc st) 4) st))

; A completed instruction with VALUE written to RD and the PC advanced.
(defun rv64-finish-reg (rd value st)
  (mv nil (rv64-advance (rv64-set-reg rd value st))))

; Whether ADDR is a multiple of 2^SHIFT.
(defun rv64-aligned-p (addr shift)
  (equal (bits-u shift addr) 0))

; The address from register RS1 and a signed byte displacement.
; The RISC-V Instruction Set Manual, Volume I: Unprivileged Architecture,
; specifies the wrapping address space in "Memory".
(defun rv64-effective-address (rs1 imm st)
  (bits-u 64 (+ (rv64-reg rs1 st) imm)))

; The result of jumping to TARGET with the address after the jump
; instruction written to RD. "Control Transfer Instructions" specifies
; alignment traps at the jump when IALIGN is 32.
(defun rv64-jump (rd target st)
  (if (rv64-aligned-p target 2)
      (mv nil
          (rv64-set-pc target (rv64-set-reg rd (+ (rv64-pc st) 4) st)))
    (mv :instruction-address-misaligned st)))

; Whether the branch with operands X and Y is taken. The signedness of
; each comparison follows "Conditional Branches".
(defun rv64-branch-taken-p (op x y)
  (case op
    (:beq (equal x y))
    (:bne (not (equal x y)))
    (:blt (< (bits-s 64 x) (bits-s 64 y)))
    (:bge (<= (bits-s 64 y) (bits-s 64 x)))
    (:bltu (< x y))
    (:bgeu (<= y x))
    (otherwise nil)))

; The result of a conditional branch. The alignment check applies only
; to a taken branch, as specified by "Conditional Branches".
(defun rv64-exec-branch (op rs1 rs2 imm st)
  (if (rv64-branch-taken-p op (rv64-reg rs1 st) (rv64-reg rs2 st))
      (let ((target (+ (rv64-pc st) imm)))
        (if (rv64-aligned-p target 2)
            (mv nil (rv64-set-pc target st))
          (mv :instruction-address-misaligned st)))
    (mv nil (rv64-advance st))))

; The base-two logarithm of the number of bytes transferred by OP.
(defun rv64-transfer-shift (op)
  (case op
    ((:ld :sd) 3)
    ((:lw :lwu :sw) 2)
    ((:lh :lhu :sh) 1)
    (otherwise 0)))

; The result of a naturally aligned load. "Load and Store Instructions"
; requires checking the access even when RD is X0 and delegates
; misaligned data accesses to the execution environment.
(defun rv64-exec-load (rd addr shift signedp st)
  (let ((n (ash 1 shift))
        (mem (rv64-mem st)))
    (cond ((not (rv64-aligned-p addr shift))
           (mv :load-address-misaligned st))
          ((not (mem-allowed-p addr n 1 mem))
           (mv :load-access-fault st))
          (t
           (let ((value (mem-read addr n mem)))
             (rv64-finish-reg rd (if signedp (bits-s (* 8 n) value) value)
                              st))))))

; The result of a naturally aligned store of the low bytes of VALUE.
; Its width and alignment follow "Load and Store Instructions".
(defun rv64-exec-store (addr shift value st)
  (let ((n (ash 1 shift))
        (mem (rv64-mem st)))
    (cond ((not (rv64-aligned-p addr shift))
           (mv :store-address-misaligned st))
          ((not (mem-allowed-p addr n 2 mem))
           (mv :store-access-fault st))
          (t (mv nil (rv64-advance (rv64-set-mem
                                    (mem-write addr n value mem) st)))))))

; The result of an integer computational instruction with a register
; operand and an immediate. "Integer Computational Instructions" in
; RV32I and RV64I specifies full-width and sign-extended word results.
(defun rv64-immediate-result (op x imm)
  (case op
    (:addi (+ x imm))
    (:slti (if (< (bits-s 64 x) imm) 1 0))
    (:sltiu (if (< x (bits-u 64 imm)) 1 0))
    (:xori (bits-xor 64 x imm))
    (:ori (bits-or 64 x imm))
    (:andi (bits-and 64 x imm))
    (:slli (bits-shl 64 x imm))
    (:srli (bits-lshr 64 x imm))
    (:srai (bits-ashr 64 x imm))
    (:addiw (bits-s 32 (+ x imm)))
    (:slliw (bits-s 32 (bits-shl 32 x imm)))
    (:srliw (bits-s 32 (bits-lshr 32 x imm)))
    (:sraiw (bits-s 32 (bits-ashr 32 x imm)))
    (otherwise 0)))

; The result of a register-register computation. The widths and
; signedness follow "Integer Computational Instructions" and
; "Multiplication Operations" in "Zmmul Extension".
(defun rv64-register-result (op x y)
  (case op
    (:add (+ x y))
    (:sub (- x y))
    (:sll (bits-shl 64 x (bits-u 6 y)))
    (:slt (if (< (bits-s 64 x) (bits-s 64 y)) 1 0))
    (:sltu (if (< x y) 1 0))
    (:xor (bits-xor 64 x y))
    (:srl (bits-lshr 64 x (bits-u 6 y)))
    (:sra (bits-ashr 64 x (bits-u 6 y)))
    (:or (bits-or 64 x y))
    (:and (bits-and 64 x y))
    (:addw (bits-s 32 (+ x y)))
    (:subw (bits-s 32 (- x y)))
    (:sllw (bits-s 32 (bits-shl 32 x (bits-u 5 y))))
    (:srlw (bits-s 32 (bits-lshr 32 x (bits-u 5 y))))
    (:sraw (bits-s 32 (bits-ashr 32 x (bits-u 5 y))))
    (:mul (* x y))
    (:mulh (ash (* (bits-s 64 x) (bits-s 64 y)) -64))
    (:mulhsu (ash (* (bits-s 64 x) y) -64))
    (:mulhu (ash (* x y) -64))
    (:mulw (bits-s 32 (* x y)))
    (otherwise 0)))

; The stop and state after a decoded instruction other than ECALL.
; "Unconditional Jumps" specifies clearing the low bit of a JALR
; target. Under "Memory Ordering Instructions" a fence orders accesses
; with respect to other observers, so it only advances the program
; counter here. EBREAK stops as specified in "Environment Call and
; Breakpoints".
(defun rv64-execute (instruction st)
  (let ((op (first instruction))
        (a (second instruction))
        (b (third instruction))
        (c (fourth instruction)))
    (case op
      (:lui (rv64-finish-reg a b st))
      (:auipc (rv64-finish-reg a (+ (rv64-pc st) b) st))
      (:jal (rv64-jump a (+ (rv64-pc st) b) st))
      (:jalr (let ((target (rv64-effective-address b c st)))
               (rv64-jump a (ash (ash target -1) 1) st)))
      ((:beq :bne :blt :bge :bltu :bgeu)
       (rv64-exec-branch op a b c st))
      ((:lb :lh :lw :ld :lbu :lhu :lwu)
       (rv64-exec-load a (rv64-effective-address b c st)
                       (rv64-transfer-shift op)
                       (if (member-eq op '(:lb :lh :lw)) t nil)
                       st))
      ((:sb :sh :sw :sd)
       (rv64-exec-store (rv64-effective-address a c st)
                        (rv64-transfer-shift op) (rv64-reg b st) st))
      ((:addi :slti :sltiu :xori :ori :andi :slli :srli :srai
        :addiw :slliw :srliw :sraiw)
       (rv64-finish-reg a (rv64-immediate-result op (rv64-reg b st) c) st))
      ((:add :sub :sll :slt :sltu :xor :srl :sra :or :and
        :addw :subw :sllw :srlw :sraw :mul :mulh :mulhsu :mulhu :mulw)
       (rv64-finish-reg
        a (rv64-register-result op (rv64-reg b st) (rv64-reg c st)) st))
      (:fence (mv nil (rv64-advance st)))
      (:ebreak (mv :breakpoint st))
      (:undefined (mv :undefined-instruction st))
      (otherwise (mv :unsupported-instruction st)))))
