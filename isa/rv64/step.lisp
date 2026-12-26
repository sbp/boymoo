(in-package "BOYMOO-ISA")

(include-book "decode")
(include-book "execute")
(include-book "syscall")

; The little-endian instruction word at the program counter. The step
; checks execute permission before fetching the word.
(defun rv64-instruction-word (st)
  (mem-read (rv64-pc st) 4 (rv64-mem st)))

; The stop and state after one user-mode instruction. RV64I uses
; four-byte instruction alignment as specified in "Base Instruction
; Formats" of the RISC-V Instruction Set Manual, Volume I: Unprivileged
; Architecture. ECALL transfers to the Linux interface.
(defun rv64-step (st)
  (cond ((not (rv64-aligned-p (rv64-pc st) 2))
         (mv :instruction-address-misaligned st))
        ((not (mem-allowed-p (rv64-pc st) 4 4 (rv64-mem st)))
         (mv :instruction-access-fault st))
        (t
         (let ((instruction (rv64-decode-word (rv64-instruction-word st))))
           (if (eq (first instruction) :ecall)
               (mv-let (stop after)
                 (rv64-ecall st)
                 (if stop
                     (mv stop after)
                   (mv nil (rv64-advance after))))
             (rv64-execute instruction st))))))

; The stop and state after at most STEPS instructions. A successful
; final instruction exhausts the budget. An instruction that stops
; execution reports its reason even on the final allotted step.
(defun rv64-run (steps st)
  (declare (xargs :measure (nfix steps)))
  (if (zp steps)
      (mv :steps st)
    (mv-let (stop after)
      (rv64-step st)
      (if stop
          (mv stop after)
        (rv64-run (1- steps) after)))))

; A misaligned program counter stops the instruction fetch.
(defthm rv64-step-at-misaligned-pc
  (implies (not (rv64-aligned-p (rv64-pc st) 2))
           (equal (rv64-step st) (list :instruction-address-misaligned st)))
  :hints (("Goal" :in-theory (enable rv64-step)))
  :rule-classes nil)

; A fetch at an aligned address without execute permission stops.
(defthm rv64-step-without-execute-permission
  (implies (and (rv64-aligned-p (rv64-pc st) 2)
                (not (mem-allowed-p (rv64-pc st) 4 4 (rv64-mem st))))
           (equal (rv64-step st) (list :instruction-access-fault st)))
  :hints (("Goal" :in-theory (enable rv64-step)))
  :rule-classes nil)

(local
 (defthm rv64-linux-call-does-not-exhaust-budget
   (not (equal (mv-nth 0 (linux-call name args mem env)) :steps))
   :hints (("Goal" :in-theory
            (disable linux-arguments-p linux-env-exit-status
                     linux-address-domain-p linux-user-range-p
                     linux-choose-mapping linux-env-anonymous
                     linux-page-start linux-page-end linux-page-bits
                     mem-allowed-p mem-overlap-p mem-read-bytes
                     mem-write-bytes mem-unmap mem-map mem-zero)))))

(local
 (defthm rv64-ecall-does-not-exhaust-budget
   (not (equal (mv-nth 0 (rv64-ecall st)) :steps))
   :hints (("Goal" :in-theory (disable linux-call rv64-syscall-name
                                       rv64-syscall-arguments)))))

(local
 (defthm rv64-execute-does-not-exhaust-budget
   (not (equal (mv-nth 0 (rv64-execute instruction st)) :steps))
   :hints (("Goal" :in-theory
            (disable rv64-aligned-p rv64-immediate-result rv64-register-result
                     rv64-effective-address rv64-branch-taken-p
                     rv64-transfer-shift rv64-advance ash
                     mem-allowed-p mem-read mem-write)))))

(local
 (defthm rv64-step-does-not-exhaust-budget
   (not (equal (mv-nth 0 (rv64-step st)) :steps))
   :hints (("Goal" :in-theory (disable rv64-aligned-p mem-allowed-p
                                       rv64-instruction-word rv64-decode-word
                                       rv64-execute rv64-ecall)))))

; A successful prefix can be followed by another run on its resulting
; state. A stopped prefix determines the result of the combined run.
(defthm rv64-run-append
  (equal (rv64-run (+ (nfix prefix) (nfix suffix)) st)
         (mv-let (stop after)
           (rv64-run prefix st)
           (if (eq stop :steps)
               (rv64-run suffix after)
             (mv stop after))))
  :hints (("Goal" :induct (rv64-run prefix st)
                  :in-theory (disable rv64-step)))
  :rule-classes nil)

; The fetch at the program counter succeeds and decodes as INSTRUCTION.
(defmacro rv64-fetches (instruction st)
  `(and (rv64-aligned-p (rv64-pc ,st) 2)
        (mem-allowed-p (rv64-pc ,st) 4 4 (rv64-mem ,st))
        (equal (rv64-decode-word (rv64-instruction-word ,st)) ,instruction)))

(local
 (in-theory (disable rv64-aligned-p mem-allowed-p rv64-instruction-word
                     rv64-decode-word rv64-effective-address rv64-jump
                     rv64-exec-branch rv64-exec-load rv64-exec-store
                     rv64-immediate-result rv64-register-result
                     rv64-advance rv64-ecall ash)))

; The execution state for a known LUI instruction.
(defthm rv64-step-lui
  (implies (rv64-fetches (list :lui rd imm) st)
           (equal (rv64-step st)
                  (list nil (rv64-advance (rv64-set-reg rd imm st)))))
  :rule-classes nil)

; The execution state for a known AUIPC instruction.
(defthm rv64-step-auipc
  (implies (rv64-fetches (list :auipc rd imm) st)
           (equal (rv64-step st)
                  (list nil (rv64-advance
                             (rv64-set-reg rd (+ (rv64-pc st) imm) st)))))
  :rule-classes nil)

; A known JAL instruction jumps relative to the program counter.
(defthm rv64-step-jal
  (implies (rv64-fetches (list :jal rd imm) st)
           (equal (rv64-step st) (rv64-jump rd (+ (rv64-pc st) imm) st)))
  :rule-classes nil)

; A known JALR instruction clears the least significant target bit.
(defthm rv64-step-jalr
  (implies (rv64-fetches (list :jalr rd rs1 imm) st)
           (equal (rv64-step st)
                  (rv64-jump rd (ash (ash (rv64-effective-address rs1 imm st)
                                          -1)
                                     1)
                             st)))
  :rule-classes nil)

; A known conditional branch checks the target only when taken.
(defthm rv64-step-conditional-branch
  (implies (and (member-eq op '(:beq :bne :blt :bge :bltu :bgeu))
                (rv64-fetches (list op rs1 rs2 imm) st))
           (equal (rv64-step st) (rv64-exec-branch op rs1 rs2 imm st)))
  :rule-classes nil)

; A known load reads its signed or unsigned value at the effective address.
(defthm rv64-step-load
  (implies (and (member-eq op '(:lb :lh :lw :ld :lbu :lhu :lwu))
                (rv64-fetches (list op rd rs1 imm) st))
           (equal (rv64-step st)
                  (rv64-exec-load rd (rv64-effective-address rs1 imm st)
                                  (rv64-transfer-shift op)
                                  (if (member-eq op '(:lb :lh :lw)) t nil)
                                  st)))
  :rule-classes nil)

; A known store writes the low bytes of the source register.
(defthm rv64-step-store
  (implies (and (member-eq op '(:sb :sh :sw :sd))
                (rv64-fetches (list op rs1 rs2 imm) st))
           (equal (rv64-step st)
                  (rv64-exec-store (rv64-effective-address rs1 imm st)
                                   (rv64-transfer-shift op)
                                   (rv64-reg rs2 st) st)))
  :rule-classes nil)

; A known immediate computation writes its result and advances the PC.
(defthm rv64-step-immediate
  (implies (and (member-eq op '(:addi :slti :sltiu :xori :ori :andi
                               :slli :srli :srai :addiw :slliw :srliw :sraiw))
                (rv64-fetches (list op rd rs1 imm) st))
           (equal (rv64-step st)
                  (list nil
                        (rv64-advance
                         (rv64-set-reg rd
                                       (rv64-immediate-result
                                        op (rv64-reg rs1 st) imm)
                                       st)))))
  :rule-classes nil)

; A known register computation, including multiplication, writes its
; result and advances the program counter.
(defthm rv64-step-register
  (implies (and (member-eq op '(:add :sub :sll :slt :sltu :xor :srl :sra
                               :or :and :addw :subw :sllw :srlw :sraw
                               :mul :mulh :mulhsu :mulhu :mulw))
                (rv64-fetches (list op rd rs1 rs2) st))
           (equal (rv64-step st)
                  (list nil
                        (rv64-advance
                         (rv64-set-reg rd
                                       (rv64-register-result
                                        op (rv64-reg rs1 st) (rv64-reg rs2 st))
                                       st)))))
  :rule-classes nil)

; A known fence advances the program counter in this one-thread process.
(defthm rv64-step-fence
  (implies (rv64-fetches (list :fence mode pred succ) st)
           (equal (rv64-step st) (list nil (rv64-advance st))))
  :rule-classes nil)

; A known breakpoint stops with the program counter at the breakpoint.
(defthm rv64-step-ebreak
  (implies (rv64-fetches '(:ebreak) st)
           (equal (rv64-step st) (list :breakpoint st)))
  :rule-classes nil)

; A known ECALL advances the program counter when the Linux call returns.
(defthm rv64-step-ecall
  (implies (rv64-fetches '(:ecall) st)
           (equal (rv64-step st)
                  (mv-let (stop after)
                    (rv64-ecall st)
                    (if stop
                        (mv stop after)
                      (mv nil (rv64-advance after))))))
  :rule-classes nil)

(in-theory (disable rv64-step rv64-run))

; Completion and effects of ordinary instructions.

; A writable destination register of a decoded instruction. A system call
; returns its result through X10.
(defund rv64-instruction-register-target-p (reg instruction)
  (case (first instruction)
    (:ecall (equal reg 10))
    ((:lui :auipc :jal :jalr :lb :lh :lw :ld :lbu :lhu :lwu
      :addi :slti :sltiu :xori :ori :andi :slli :srli :srai
      :addiw :slliw :srliw :sraiw
      :add :sub :sll :slt :sltu :xor :srl :sra :or :and
      :addw :subw :sllw :srlw :sraw :mul :mulh :mulhsu :mulhu :mulw)
     (and (equal reg (second instruction))
          (rv64-writable-register-p reg)))
    (otherwise nil)))

; The starting address and byte count of a decoded store, or NIL.
(defund rv64-instruction-store-range (instruction st)
  (let ((op (first instruction)))
    (if (member-eq op '(:sb :sh :sw :sd))
        (list (rv64-effective-address (second instruction) (fourth instruction) st)
              (ash 1 (rv64-transfer-shift op)))
      nil)))

; Whether a memory observation is outside a range given as (address count).
(defund rv64-memory-range-disjoint-p (addr count range)
  (or (zp count)
      (not range)
      (equal (nfix (second range)) 0)
      (<= (+ (nfix addr) (nfix count)) (nfix (first range)))
      (<= (+ (nfix (first range)) (nfix (second range))) (nfix addr))))

; The conditions for a decoded instruction to complete with a NIL stop.
; Jump targets and taken branch targets require instruction alignment.
; Data transfers require alignment and permission at the effective address.
(defun rv64-instruction-ready-p (instruction st)
  (let ((op (first instruction))
        (a (second instruction))
        (b (third instruction))
        (c (fourth instruction)))
    (case op
      (:jal (rv64-aligned-p (+ (rv64-pc st) b) 2))
      (:jalr (let ((target (rv64-effective-address b c st)))
               (rv64-aligned-p (ash (ash target -1) 1) 2)))
      ((:beq :bne :blt :bge :bltu :bgeu)
       (or (not (rv64-branch-taken-p op (rv64-reg a st) (rv64-reg b st)))
           (rv64-aligned-p (+ (rv64-pc st) c) 2)))
      ((:lb :lh :lw :ld :lbu :lhu :lwu)
       (let ((addr (rv64-effective-address b c st))
             (shift (rv64-transfer-shift op)))
         (and (rv64-aligned-p addr shift)
              (mem-allowed-p addr (ash 1 shift) 1 (rv64-mem st)))))
      ((:sb :sh :sw :sd)
       (let ((addr (rv64-effective-address a c st))
             (shift (rv64-transfer-shift op)))
         (and (rv64-aligned-p addr shift)
              (mem-allowed-p addr (ash 1 shift) 2 (rv64-mem st)))))
      (:ecall
       (mv-let (stop after)
         (rv64-ecall st)
         (declare (ignore after))
         (not stop)))
      ((:lui :auipc :fence
        :addi :slti :sltiu :xori :ori :andi :slli :srli :srai
        :addiw :slliw :srliw :sraiw
        :add :sub :sll :slt :sltu :xor :srl :sra :or :and
        :addw :subw :sllw :srlw :sraw :mul :mulh :mulhsu :mulhu :mulw)
       t)
      (otherwise nil))))

; A step completes exactly when the fetch succeeds and the decoded
; instruction satisfies its execution conditions.
(defthmd rv64-step-completion
  (equal (not (mv-nth 0 (rv64-step st)))
         (and (rv64-aligned-p (rv64-pc st) 2)
              (mem-allowed-p (rv64-pc st) 4 4 (rv64-mem st))
              (rv64-instruction-ready-p
               (rv64-decode-word (rv64-instruction-word st)) st)))
  :hints
  (("Goal"
    :in-theory (e/d (rv64-step rv64-execute rv64-jump rv64-exec-branch
                               rv64-exec-load rv64-exec-store)
                    (rv64-aligned-p mem-allowed-p rv64-instruction-word
                     rv64-decode-word rv64-effective-address rv64-branch-taken-p
                     rv64-immediate-result rv64-register-result rv64-advance
                     rv64-ecall mem-read mem-write ash)))))

; From a known fetch, just the conditions for that instruction remain.
(defthm rv64-step-when-ready
  (implies (and (rv64-fetches instruction st)
                (rv64-instruction-ready-p instruction st))
           (not (mv-nth 0 (rv64-step st))))
  :hints
  (("Goal" :use rv64-step-completion
           :in-theory (disable rv64-instruction-ready-p rv64-aligned-p
                               rv64-instruction-word rv64-decode-word mem-allowed-p)))
  :rule-classes nil)

(in-theory (disable rv64-instruction-ready-p))

; A stopped ordinary instruction leaves its old state, including its PC.
(defthm rv64-step-preserves-state-on-ordinary-stop
  (implies (and (mv-nth 0 (rv64-step st))
                (not (eq (first (rv64-decode-word (rv64-instruction-word st)))
                         :ecall)))
           (equal (mv-nth 1 (rv64-step st)) st))
  :hints
  (("Goal"
    :in-theory (e/d (rv64-step rv64-execute rv64-jump rv64-exec-branch
                               rv64-exec-load rv64-exec-store)
                    (rv64-aligned-p mem-allowed-p rv64-instruction-word
                     rv64-decode-word rv64-effective-address rv64-branch-taken-p
                     rv64-immediate-result rv64-register-result rv64-advance
                     rv64-ecall mem-read mem-write ash)))))

; A step preserves every general register outside its decoded destination.
(defthm rv64-step-preserves-register
  (implies
   (not (rv64-instruction-register-target-p
         reg (rv64-decode-word (rv64-instruction-word st))))
   (equal (rv64-reg reg (mv-nth 1 (rv64-step st))) (rv64-reg reg st)))
  :hints
  (("Goal"
    :in-theory (e/d (rv64-step rv64-execute rv64-instruction-register-target-p
                               rv64-jump rv64-exec-branch rv64-exec-load
                               rv64-exec-store rv64-advance)
                    (rv64-aligned-p mem-allowed-p rv64-instruction-word
                     rv64-decode-word rv64-effective-address rv64-branch-taken-p
                     rv64-immediate-result rv64-register-result rv64-ecall
                     rv64-writable-register-p mem-read mem-write bits-u ash)))))

; The memory of an ordinary step is either the one store, or the old memory.
(defthmd rv64-memory-of-ordinary-step
  (let* ((instruction (rv64-decode-word (rv64-instruction-word st)))
         (range (rv64-instruction-store-range instruction st))
         (old (rv64-mem st)))
    (implies (not (eq (first instruction) :ecall))
             (equal (rv64-mem (mv-nth 1 (rv64-step st)))
                    (if (and range
                             (rv64-aligned-p (rv64-pc st) 2)
                             (mem-allowed-p (rv64-pc st) 4 4 old)
                             (rv64-instruction-ready-p instruction st))
                        (mem-write (first range) (second range)
                                   (rv64-reg (third instruction) st) old)
                      old))))
  :hints
  (("Goal"
    :in-theory (e/d (rv64-step rv64-execute rv64-instruction-store-range
                               rv64-instruction-ready-p rv64-jump rv64-exec-branch
                               rv64-exec-load rv64-exec-store rv64-advance)
                    (rv64-aligned-p mem-allowed-p rv64-instruction-word
                     rv64-decode-word rv64-effective-address rv64-branch-taken-p
                     rv64-immediate-result rv64-register-result rv64-ecall
                     mem-read mem-write ash)))))

; Ordinary instructions preserve permissions, including when they store.
(defthm rv64-step-preserves-permissions-ordinary
  (implies (not (eq (first (rv64-decode-word (rv64-instruction-word st))) :ecall))
           (equal (mem-allowed-p addr count perm (rv64-mem (mv-nth 1 (rv64-step st))))
                  (mem-allowed-p addr count perm (rv64-mem st))))
  :hints
  (("Goal" :use rv64-memory-of-ordinary-step
           :in-theory (disable rv64-aligned-p mem-allowed-p mem-write
                               rv64-instruction-word rv64-decode-word))))

(local
 (defthm rv64-mem-write-empty
   (implies (equal (nfix count) 0)
            (equal (mem-write addr count value mem) mem))))

; A disjoint read observes the same value before and after an ordinary step.
(defthm rv64-step-preserves-memory-reads-ordinary
  (let ((instruction (rv64-decode-word (rv64-instruction-word st)))
        (before (rv64-mem st))
        (after (rv64-mem (mv-nth 1 (rv64-step st)))))
    (implies (and (not (eq (first instruction) :ecall))
                  (rv64-memory-range-disjoint-p
                   addr count (rv64-instruction-store-range instruction st)))
             (and (equal (mem-read addr count after) (mem-read addr count before))
                  (equal (mem-read-bytes addr count after)
                         (mem-read-bytes addr count before)))))
  :hints
  (("Goal" :use rv64-memory-of-ordinary-step
           :in-theory (e/d (rv64-memory-range-disjoint-p)
                           (rv64-aligned-p mem-allowed-p mem-write mem-read
                            mem-read-bytes rv64-instruction-word rv64-decode-word
                            (:definition nfix))))))

; A byte outside the store range of an ordinary instruction stays fixed.
(defthm rv64-step-preserves-byte-ordinary
  (let ((instruction (rv64-decode-word (rv64-instruction-word st))))
    (implies (and (not (eq (first instruction) :ecall))
                  (rv64-memory-range-disjoint-p
                   addr 1 (rv64-instruction-store-range instruction st)))
             (equal (mem-read-byte addr (rv64-mem (mv-nth 1 (rv64-step st))))
                    (mem-read-byte addr (rv64-mem st)))))
  :hints
  (("Goal" :use rv64-memory-of-ordinary-step
           :in-theory (e/d (rv64-memory-range-disjoint-p)
                           (rv64-aligned-p mem-allowed-p mem-write mem-read-byte
                            rv64-instruction-word rv64-decode-word (:definition nfix))))))

; Linux effects and preservation across stops.

; The stop, result, memory and environment returned by the current Linux call.
(defund rv64-step-linux-call (st)
  (linux-call (rv64-syscall-name (rv64-reg 17 st))
              (rv64-syscall-arguments st) (rv64-mem st) (rv64-env st)))

(local
 (defthm rv64-ecall-observations
   (and (equal (mv-nth 0 (rv64-ecall st))
               (mv-nth 0 (rv64-step-linux-call st)))
        (equal (rv64-mem (mv-nth 1 (rv64-ecall st)))
               (mv-nth 2 (rv64-step-linux-call st))))
   :hints (("Goal" :in-theory (e/d (rv64-ecall rv64-step-linux-call)
                                   (linux-call rv64-syscall-name
                                               rv64-syscall-arguments))))
   :rule-classes nil))

; A fetched ECALL reports the Linux stop, including normal process exit.
(defthm rv64-step-ecall-stop
  (implies (rv64-fetches '(:ecall) st)
           (equal (mv-nth 0 (rv64-step st)) (mv-nth 0 (rv64-step-linux-call st))))
  :hints (("Goal" :use (rv64-step-ecall rv64-ecall-observations)
                  :in-theory (disable rv64-aligned-p mem-allowed-p
                                      rv64-instruction-word rv64-decode-word
                                      rv64-ecall))))

; An exit system call reports normal process termination.
(defthm rv64-step-exits-on-exit-syscall
  (implies (and (rv64-fetches '(:ecall) st)
                (member-equal (rv64-reg 17 st) '(93 94))
                (integerp (rv64-reg 10 st)))
           (equal (mv-nth 0 (rv64-step st)) :exit))
  :hints
  (("Goal" :use rv64-step-ecall-stop
           :in-theory (e/d (rv64-step-linux-call rv64-syscall-name
                                                rv64-syscall-arguments)
                           (rv64-step-ecall-stop rv64-aligned-p mem-allowed-p
                            rv64-instruction-word rv64-decode-word
                            linux-low-bits linux-env-exit-status)))))

; A fetched ECALL installs the memory returned by the Linux call.
(defthm rv64-step-ecall-memory
  (implies (rv64-fetches '(:ecall) st)
           (equal (rv64-mem (mv-nth 1 (rv64-step st)))
                  (mv-nth 2 (rv64-step-linux-call st))))
  :hints (("Goal" :use (rv64-step-ecall rv64-ecall-observations)
                  :in-theory (e/d (rv64-advance)
                                  (rv64-aligned-p mem-allowed-p rv64-instruction-word
                                   rv64-decode-word rv64-ecall)))))

; The interval affected by a Linux call, from its signed return value
; and the arguments used by the call. A successful read returns the
; count written, and a successful mmap returns the start it installed.
(defund rv64-linux-memory-range (name args result env)
  (case name
    (:read (and (posp result)
                (list (linux-low-bits 64 (second args)) result)))
    (:sysinfo (and (equal result 0)
                   (list (linux-low-bits 64 (first args)) 112)))
    ((:mmap :munmap :madvise)
     (let* ((page-size (linux-env-page-size env))
            (page-bits (linux-page-bits page-size))
            (size (linux-page-end (linux-low-bits 64 (second args))
                                  page-size page-bits)))
       (if (eq name :mmap)
           (and (natp result) (list result size))
         (and (equal result 0)
              (list (linux-low-bits 64 (first args)) size)))))
    (otherwise nil)))

; The address and byte count affected by ECALL, or NIL.
(defund rv64-ecall-memory-range (st)
  (mv-let (stop result mem env)
    (rv64-step-linux-call st)
    (declare (ignore stop mem env))
    (rv64-linux-memory-range
     (rv64-syscall-name (rv64-reg 17 st))
     (rv64-syscall-arguments st) result (rv64-env st))))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthm rv64-len-of-revappend
   (equal (len (revappend bytes tail)) (+ (len bytes) (len tail)))
   :hints (("Goal" :induct (revappend bytes tail)))))

(local
 (defthm rv64-linux-take-input-length
   (equal (len (mv-nth 0 (linux-take-input count input reversed consumed)))
          (+ (len reversed)
             (- (mv-nth 2 (linux-take-input count input reversed consumed))
                (fix consumed))))
   :hints (("Goal" :induct (linux-take-input count input reversed consumed)))))

(local
 (defthm rv64-linux-last-occupied-page-address
   (implies (and (natp addr) (natp pages))
            (natp (linux-last-occupied-page addr pages page-bits left mem)))
   :hints (("Goal" :induct (linux-last-occupied-page addr pages page-bits left mem)
                   :in-theory (disable mem-overlap-p ash)))
   :rule-classes :type-prescription))

(local
 (defthm rv64-linux-skip-occupied-pages-address
   (implies (and (natp addr) (natp end) (natp width))
            (natp (linux-skip-occupied-pages addr width limit end left mem)))
   :hints (("Goal" :induct (linux-skip-occupied-pages addr width limit end left mem)
                   :in-theory (disable mem-allowed-p)))
   :rule-classes :type-prescription))

(local
 (defthm rv64-linux-find-free-range-address
   (implies (and (natp addr) (natp len))
            (let ((chosen (linux-find-free-range addr len page-bits limit attempts mem)))
              (or (not chosen) (natp chosen))))
   :hints (("Goal" :induct (linux-find-free-range addr len page-bits limit attempts mem)
                   :in-theory (disable linux-skip-occupied-pages
                                       linux-last-occupied-page mem-overlap-p ash)))))

(local
 (defthm rv64-linux-choose-mapping-address
   (implies (and (natp len) (linux-address-domain-p env)
                 (linux-choose-mapping addr len page-bits mem env))
            (natp (linux-choose-mapping addr len page-bits mem env)))
   :hints
   (("Goal"
     :use ((:instance rv64-linux-find-free-range-address
                      (addr (linux-env-mmap-cursor env))
                      (limit (linux-env-user-limit env))
                      (attempts (ash (linux-env-user-limit env) (- page-bits))))
           (:instance rv64-linux-find-free-range-address
                      (addr *linux-mmap-min-address*)
                      (limit (linux-env-user-limit env))
                      (attempts (ash (linux-env-user-limit env) (- page-bits)))))
     :in-theory (disable linux-page-start linux-page-bits ash
                         linux-find-free-range mem-overlap-p
                         rv64-linux-find-free-range-address)))))

(local
 (defthm rv64-linux-page-span-natural
   (implies (and (natp size) (posp page-size))
            (natp (linux-page-end size page-size page-bits)))
   :hints (("Goal" :in-theory (disable ash)))
   :rule-classes :type-prescription))

(local
 (defthm rv64-linux-low-bits-is-bits-u
   (implies (natp width)
            (equal (linux-low-bits width value) (bits-u width value)))
   :hints (("Goal" :in-theory (e/d (bits-u) (ash))))))

(local
 (defthm rv64-linux-valid-page-size
   (implies (linux-address-domain-p env)
            (posp (linux-env-page-size env)))
   :hints (("Goal" :in-theory (disable linux-env-page-size linux-env-user-limit
                                       linux-env-mmap-cursor linux-page-start)))))

(local
 (defthm rv64-linux-call-preserves-byte-outside-range
   (let* ((result (linux-call name args mem env))
          (range (rv64-linux-memory-range name args (mv-nth 1 result) env)))
     (implies (and (mem-ordered-p mem)
                   (rv64-memory-range-disjoint-p addr 1 range))
              (equal (mem-read-byte addr (mv-nth 2 result))
                     (mem-read-byte addr mem))))
   :hints
   (("Goal"
     :in-theory (e/d (rv64-linux-memory-range rv64-memory-range-disjoint-p)
                     (linux-address-domain-p linux-user-range-p linux-arguments-p
                      linux-env-page-size linux-env-user-limit linux-env-mmap-cursor
                      linux-env-anonymous linux-env-add-anonymous linux-env-remove-anonymous
                      linux-env-exit-status linux-env-stdin linux-transfer-limit
                      linux-take-input linux-choose-mapping linux-page-bits
                      linux-page-start linux-page-end linux-low-bits ash
                      mem-ordered-p mem-read-byte mem-allowed-p mem-overlap-p
                      mem-write mem-write-bytes mem-map mem-unmap mem-zero
                      acl2::nfix-equal-to-zero acl2::inequality-with-nfix-hyp-2
                      (:definition nfix)))))))

; Whether a step permits a byte observation to ignore its memory write.
; A store supplies its effective address and transfer width. ECALL
; uses the interval determined by the Linux call.
(defund rv64-instruction-memory-range (instruction st)
  (if (eq (first instruction) :ecall)
      (rv64-ecall-memory-range st)
    (rv64-instruction-store-range instruction st)))

(local
 (defthm rv64-ecall-preserves-byte-outside-range
   (implies (and (mem-ordered-p (rv64-mem st))
                 (rv64-memory-range-disjoint-p addr 1 (rv64-ecall-memory-range st)))
            (equal (mem-read-byte addr (rv64-mem (mv-nth 1 (rv64-ecall st))))
                   (mem-read-byte addr (rv64-mem st))))
   :hints
   (("Goal"
     :in-theory (e/d (rv64-ecall-memory-range rv64-step-linux-call)
                     (linux-call rv64-ecall rv64-syscall-name rv64-syscall-arguments
                      mem-ordered-p mem-read-byte))
     :use (rv64-ecall-observations
           (:instance rv64-linux-call-preserves-byte-outside-range
                      (name (rv64-syscall-name (rv64-reg 17 st)))
                      (args (rv64-syscall-arguments st))
                      (mem (rv64-mem st)) (env (rv64-env st))))))))

; A byte outside the decoded instruction's memory range keeps its value.
(defthm rv64-step-preserves-byte
  (let* ((instruction (rv64-decode-word (rv64-instruction-word st)))
         (range (rv64-instruction-memory-range instruction st)))
    (implies (and (mem-ordered-p (rv64-mem st))
                  (rv64-memory-range-disjoint-p addr 1 range))
             (equal (mem-read-byte addr (rv64-mem (mv-nth 1 (rv64-step st))))
                    (mem-read-byte addr (rv64-mem st)))))
  :hints
  (("Goal"
    :cases ((eq (first (rv64-decode-word (rv64-instruction-word st))) :ecall))
    :in-theory (e/d (rv64-instruction-memory-range)
                    (rv64-aligned-p rv64-ecall rv64-instruction-word
                     rv64-decode-word mem-allowed-p mem-read-byte mem-ordered-p)))
   ("Subgoal 1"
    :in-theory (e/d (rv64-step rv64-advance rv64-instruction-memory-range)
                    (rv64-aligned-p rv64-ecall rv64-instruction-word
                     rv64-decode-word mem-allowed-p mem-read-byte mem-ordered-p)))))

(local
 (defthm rv64-linux-call-memory-on-stop
   (implies (mv-nth 0 (linux-call name args mem env))
            (equal (mv-nth 2 (linux-call name args mem env)) mem))
   :hints
   (("Goal"
     :in-theory (disable linux-address-domain-p linux-user-range-p linux-arguments-p
                         linux-env-page-size linux-env-user-limit linux-env-mmap-cursor
                         linux-env-anonymous linux-env-add-anonymous linux-env-remove-anonymous
                         linux-env-exit-status linux-env-stdin linux-transfer-limit
                         linux-take-input linux-choose-mapping linux-page-bits
                         linux-page-start linux-page-end linux-low-bits ash
                         mem-allowed-p mem-overlap-p mem-write mem-write-bytes mem-read-bytes
                         mem-map mem-unmap mem-zero)))))

(local
 (defthm rv64-ecall-fields-on-stop
   (implies (mv-nth 0 (rv64-ecall st))
            (and (equal (rv64-reg reg (mv-nth 1 (rv64-ecall st))) (rv64-reg reg st))
                 (equal (rv64-mem (mv-nth 1 (rv64-ecall st))) (rv64-mem st))))
   :hints
   (("Goal"
     :in-theory (e/d (rv64-ecall)
                     (linux-call rv64-syscall-name rv64-syscall-arguments))))))

; A stop preserves the PC, general registers and memory. A Linux exit
; can update the process environment.
(defthm rv64-step-architectural-fields-on-stop
  (implies (mv-nth 0 (rv64-step st))
           (let ((after (mv-nth 1 (rv64-step st))))
             (and (equal (rv64-pc after) (rv64-pc st))
                  (equal (rv64-reg reg after) (rv64-reg reg st))
                  (equal (rv64-mem after) (rv64-mem st)))))
  :hints
  (("Goal"
    :cases ((eq (first (rv64-decode-word (rv64-instruction-word st))) :ecall))
    :in-theory (disable rv64-aligned-p rv64-ecall rv64-instruction-word
                        rv64-decode-word mem-allowed-p))
   ("Subgoal 1"
    :in-theory (e/d (rv64-step)
                    (rv64-aligned-p rv64-ecall rv64-instruction-word
                     rv64-decode-word mem-allowed-p)))))
