(in-package "BOYMOO-ISA")

(include-book "state")
(include-book "decode")
(include-book "../memory/memory")

; Instruction operation and shared pseudocode names below refer to the Arm
; Architecture Reference Manual for A-profile architecture, DDI 0487.

; The next sequential instruction is four bytes after the current address.
(defund a64-advance-pc (machine)
  (a64-set-pc (+ (a64-pc machine) 4) machine))

; ConditionHolds evaluates the four-bit condition in the current NZCV.
(defun a64-condition-holds-p (condition nzcv)
  (let* ((n (bits-bit 3 nzcv))
         (z (bits-bit 2 nzcv))
         (c (bits-bit 1 nzcv))
         (v (bits-bit 0 nzcv))
         (holds (case (ash condition -1)
                  (0 (equal z 1))
                  (1 (equal c 1))
                  (2 (equal n 1))
                  (3 (equal v 1))
                  (4 (and (equal c 1) (equal z 0)))
                  (5 (equal n v))
                  (6 (and (equal n v) (equal z 0)))
                  (otherwise t))))
    (if (and (equal (bits-bit 0 condition) 1) (not (equal condition 15)))
        (not holds)
      holds)))

; ShiftReg shifts an unsigned WIDTH-bit value. AMOUNT is below WIDTH.
(defun a64-shift-value (kind width value amount)
  (case kind
    (:lsl (bits-shl width value amount))
    (:lsr (bits-lshr width value amount))
    (:asr (bits-ashr width value amount))
    (:ror (+ (ash value (- amount))
             (bits-u width (ash value (- width amount)))))))

; The negative, zero, carry and overflow flags of a result, in that order.
(defun a64-result-nzcv (width result carry overflow)
  (+ (ash (bits-bit (1- width) result) 3)
     (if (equal result 0) 4 0)
     (if carry 2 0)
     (if overflow 1 0)))

; AddWithCarry returns the sum reduced to WIDTH bits and its condition flags.
(defun a64-add-with-carry (width left right carry)
  (let* ((unsigned-sum (+ left right carry))
         (signed-sum (+ (bits-s width left) (bits-s width right) carry))
         (result (bits-u width unsigned-sum)))
    (mv result
        (a64-result-nzcv width result
                         (not (equal unsigned-sum result))
                         (not (equal signed-sum (bits-s width result)))))))

; MOVN, MOVZ and MOVK insert a 16-bit immediate at the selected position.
(defund a64-exec-move-wide (op args machine)
  (let* ((width (first args))
         (rd (second args))
         (position (fourth args))
         (placed (ash (third args) position))
         (result (case op
                   (:movn (lognot placed))
                   (:movz placed)
                   (:movk (+ placed
                             (bits-and width (a64-read-reg rd width nil machine)
                                       (lognot (ash #xffff position))))))))
    (a64-write-reg rd width nil result machine)))

; ADD, SUB, ADC and SBC add with optional carry and flag updates. The
; immediate forms use register 31 as SP for the source and, when flags
; are preserved, for the destination. The shifted-register forms use XZR
; or WZR for register 31.
(defund a64-exec-arithmetic (op args machine)
  (let* ((immediate (member-eq op '(:add-imm :sub-imm :adds-imm :subs-imm)))
         (carry-in (member-eq op '(:adc :adcs :sbc :sbcs)))
         (subtract (member-eq op '(:sub-imm :subs-imm :sub-reg :subs-reg :sbc :sbcs)))
         (set-flags (member-eq op '(:adds-imm :subs-imm :adds-reg :subs-reg :adcs :sbcs)))
         (width (first args))
         (rd (second args))
         (left (a64-read-reg (third args) width immediate machine))
         (right (if immediate
                    (fourth args)
                  (let ((source (a64-read-reg (fourth args) width nil machine)))
                    (if carry-in
                        source
                      (a64-shift-value (fifth args) width source (sixth args))))))
         (right (if subtract (bits-not width right) right))
         (carry (if carry-in (a64-c machine) (if subtract 1 0))))
    (if set-flags
        (mv-let (result nzcv) (a64-add-with-carry width left right carry)
          (a64-set-nzcv nzcv (a64-write-reg rd width nil result machine)))
      (a64-write-reg rd width immediate (+ left right carry) machine))))

; AND, ORR and EOR combine a register with an immediate mask or a shifted
; register. BIC, ORN and EON complement the shifted operand. ANDS and
; BICS set N and Z from the result and clear C and V.
(defund a64-exec-logical (op args machine)
  (let* ((immediate (member-eq op '(:and-imm :orr-imm :eor-imm :ands-imm)))
         (set-flags (member-eq op '(:ands-imm :ands-reg :bics)))
         (width (first args))
         (rd (second args))
         (left (a64-read-reg (third args) width nil machine))
         (right (if immediate
                    (fourth args)
                  (a64-shift-value (fifth args) width
                                   (a64-read-reg (fourth args) width nil machine)
                                   (sixth args))))
         (right (if (member-eq op '(:bic :bics :orn :eon))
                    (bits-not width right)
                  right))
         (result (case op
                   ((:orr-imm :orr-reg :orn) (bits-or width left right))
                   ((:eor-imm :eor-reg :eon) (bits-xor width left right))
                   (otherwise (bits-and width left right))))
         (machine (a64-write-reg rd width (and immediate (not set-flags)) result machine)))
    (if set-flags
        (a64-set-nzcv (a64-result-nzcv width result nil nil) machine)
      machine)))

; LSL, LSR and ASR immediate are the shift forms of UBFM and SBFM.
; LSLV, LSRV, ASRV and RORV reduce the register shift count modulo WIDTH.
(defund a64-exec-shift (op args machine)
  (let* ((width (first args))
         (source (a64-read-reg (third args) width nil machine))
         (variable (eq op :shift-var))
         (kind (if variable (fifth args) (fourth args)))
         (amount (if variable
                     (bits-u (if (equal width 32) 5 6)
                             (a64-read-reg (fourth args) width nil machine))
                   (fifth args))))
    (a64-write-reg (second args) width nil
                   (a64-shift-value kind width source amount) machine)))

; BFM, SBFM and UBFM use DecodeBitMasks with a single element of register
; width. The active mask is one contiguous field. When IMMS precedes
; IMMR, the field begins at source bit zero and is placed above bit zero
; of the destination. Otherwise the field is extracted into bit zero.
(defund a64-exec-bitfield (op args machine)
  (let* ((width (first args))
         (rd (second args))
         (source (a64-read-reg (third args) width nil machine))
         (immr (fourth args))
         (imms (fifth args))
         (wrap (< imms immr))
         (start (if wrap 0 immr))
         (size (1+ (- imms start)))
         (position (if wrap (- width immr) 0))
         (field (bits-field start size source))
         (result
          (case op
            (:sbfm (ash (bits-s size field) position))
            (:bfm (let* ((mask (ash (1- (ash 1 size)) position))
                         (old (a64-read-reg rd width nil machine)))
                    (+ (bits-and width old (lognot mask)) (ash field position))))
            (otherwise (ash field position)))))
    (a64-write-reg rd width nil result machine)))

; The bit length of a nonzero word is found by testing successively smaller
; high parts. LENGTH counts bits already skipped and the final low bit.
(defun a64-bit-length-loop (distances value length)
  (if (consp distances)
      (let* ((distance (car distances))
             (high (ash value (- distance))))
        (if (equal high 0)
            (a64-bit-length-loop (cdr distances) value length)
          (a64-bit-length-loop (cdr distances) high (+ length distance))))
    length))

; The length in bits of an unsigned value smaller than 2 to the power 64.
(defun a64-bit-length (value)
  (if (equal value 0)
      0
    (a64-bit-length-loop '(32 16 8 4 2 1) value 1)))

; CLZ counts zero bits from the most significant end of the source.
(defund a64-exec-clz (args machine)
  (let* ((width (first args))
         (source (a64-read-reg (third args) width nil machine)))
    (a64-write-reg (second args) width nil (- width (a64-bit-length source)) machine)))

; MADD and MSUB add a product to an accumulator or subtract it from one.
(defund a64-exec-multiply (op args machine)
  (let* ((width (first args))
         (left (a64-read-reg (third args) width nil machine))
         (right (a64-read-reg (fourth args) width nil machine))
         (accumulator (a64-read-reg (fifth args) width nil machine))
         (product (* left right)))
    (a64-write-reg (second args) width nil
                   (if (eq op :madd) (+ accumulator product) (- accumulator product))
                   machine)))

; SMULH retains the high half of a signed 128-bit product.
(defund a64-exec-smulh (args machine)
  (let ((left (bits-s 64 (a64-read-reg (second args) 64 nil machine)))
        (right (bits-s 64 (a64-read-reg (third args) 64 nil machine))))
    (a64-write-reg (first args) 64 nil (ash (* left right) -64) machine)))

; UMULH retains the high half of an unsigned 128-bit product.
(defund a64-exec-umulh (args machine)
  (let ((left (a64-read-reg (second args) 64 nil machine))
        (right (a64-read-reg (third args) 64 nil machine)))
    (a64-write-reg (first args) 64 nil (ash (* left right) -64) machine)))

; Binary division appends COUNT quotient bits, testing the highest remaining
; power-of-two multiple of the divisor at each step.
(defun a64-divide-loop (count divisor remainder quotient)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      quotient
    (let ((scaled (ash divisor (1- count)))
          (prefix (ash quotient 1)))
      (if (< remainder scaled)
          (a64-divide-loop (1- count) divisor remainder prefix)
        (a64-divide-loop (1- count) divisor (- remainder scaled) (1+ prefix))))))

; UDIV takes the integer quotient of two unsigned words and gives zero
; when the divisor is zero.
(defun a64-unsigned-quotient (dividend divisor)
  (if (or (equal divisor 0) (< dividend divisor))
      0
    (let ((distance (- (a64-bit-length dividend) (a64-bit-length divisor))))
      (a64-divide-loop (1+ distance) divisor dividend 0))))

; SDIV rounds the signed quotient toward zero. The magnitude division also
; gives zero for a zero divisor.
(defun a64-signed-quotient (dividend divisor)
  (let ((magnitude (a64-unsigned-quotient (abs dividend) (abs divisor))))
    (if (equal (< dividend 0) (< divisor 0)) magnitude (- magnitude))))

; SDIV and UDIV store only the low WIDTH bits of their quotient.
(defund a64-exec-divide (op args machine)
  (let* ((width (first args))
         (left (a64-read-reg (third args) width nil machine))
         (right (a64-read-reg (fourth args) width nil machine)))
    (a64-write-reg (second args) width nil
                   (if (eq op :sdiv)
                       (a64-signed-quotient (bits-s width left) (bits-s width right))
                     (a64-unsigned-quotient left right))
                   machine)))

; CSEL, CSINC, CSINV and CSNEG select the first operand when the condition
; holds. Otherwise they select or transform the second operand.
(defund a64-exec-select (op args machine)
  (let* ((width (first args))
         (result (if (a64-condition-holds-p (fifth args) (a64-nzcv machine))
                     (a64-read-reg (third args) width nil machine)
                   (let ((value (a64-read-reg (fourth args) width nil machine)))
                     (case op
                       (:csinc (1+ value))
                       (:csinv (lognot value))
                       (:csneg (- value))
                       (otherwise value))))))
    (a64-write-reg (second args) width nil result machine)))

; CCMP and CCMN choose the flags of a subtraction or addition when the
; condition holds and the encoded four-bit value otherwise.
(defund a64-exec-conditional-compare (op args machine)
  (if (a64-condition-holds-p (fourth args) (a64-nzcv machine))
      (let* ((width (first args))
             (left (a64-read-reg (second args) width nil machine))
             (right (if (member-eq op '(:ccmp-imm :ccmn-imm))
                        (third args)
                      (a64-read-reg (third args) width nil machine)))
             (subtract (member-eq op '(:ccmp-reg :ccmp-imm))))
        (mv-let (result nzcv)
          (a64-add-with-carry width left (if subtract (bits-not width right) right)
                              (if subtract 1 0))
          (declare (ignore result))
          (a64-set-nzcv nzcv machine)))
    (a64-set-nzcv (fifth args) machine)))

; ExtendReg takes the indicated low word or doubleword before scaling it.
(defund a64-extend-offset (extend amount reg machine)
  (let* ((width (if (member-eq extend '(:uxtw :sxtw)) 32 64))
         (value (a64-read-reg reg width nil machine)))
    (ash (if (member-eq extend '(:sxtw :sxtx)) (bits-s width value) value)
         amount)))

; The process map represents untagged lower-range virtual addresses.
(defun a64-user-span-p (address bytes)
  (<= (+ address bytes) (ash 1 56)))

; A post-indexed transfer uses the old base. The other modes use the
; adjusted address.
(defun a64-transfer-address (mode base adjusted)
  (if (eq mode :post) base adjusted))

; Check the stack base, address span and process permissions in that order.
(defund a64-transfer-stop (load rn base address bytes memory)
  (cond ((and (equal rn 31) (not (equal (bits-u 4 base) 0)))
         (list :not-modelled :sp-alignment base))
        ((not (a64-user-span-p address bytes))
         (list :not-modelled :data-address address bytes))
        ((not (mem-allowed-p address bytes (if load 1 2) memory))
         (list :fault (if load :read :write) address bytes))
        (t nil)))

; LDR and LDP read little-endian integers. Byte and halfword loads write a
; zero-extended value to Wt. A second destination is present for LDP.
(defun a64-load-registers (bytes address rt rt2 machine)
  (let* ((memory (a64-memory machine))
         (width (if (equal bytes 8) 64 32))
         (machine (a64-write-reg rt width nil (mem-read address bytes memory) machine)))
    (if rt2
        (a64-write-reg rt2 width nil (mem-read (+ address bytes) bytes memory) machine)
      machine)))

; STR and STP store the low BYTES of each source in little-endian order.
(defun a64-store-registers (bytes address rt rt2 machine)
  (let* ((width (if (equal bytes 8) 64 32))
         (memory (mem-write address bytes (a64-read-reg rt width nil machine)
                            (a64-memory machine)))
         (memory (if rt2
                     (mem-write (+ address bytes) bytes
                                (a64-read-reg rt2 width nil machine) memory)
                   memory)))
    (a64-set-memory memory machine)))

; LDR, STR, LDP and STP use the old address for post-indexing and the
; adjusted address for other modes. Pre-index and post-index write back
; the adjusted address after a completed transfer. The supported profile
; uses Normal memory with unaligned data accesses enabled and aligned SP
; bases. A fault returns the state of the last completed instruction.
(defund a64-exec-transfer (load bytes rt rt2 rn mode offset machine)
  (let* ((base (a64-read-reg rn 64 t machine))
         (updated (bits-u 64 (+ base offset)))
         (address (a64-transfer-address mode base updated))
         (total (if rt2 (+ bytes bytes) bytes))
         (reason (a64-transfer-stop load rn base address total (a64-memory machine))))
    (if reason
        (mv reason machine)
      (let* ((machine (if load
                          (a64-load-registers bytes address rt rt2 machine)
                        (a64-store-registers bytes address rt rt2 machine)))
             (machine (if (member-eq mode '(:pre :post))
                          (a64-write-reg rn 64 t updated machine)
                        machine)))
        (mv nil (a64-advance-pc machine))))))

; ADR adds its displacement to PC. ADRP adds its displacement to the
; beginning of the 4096-byte page containing PC.
(defund a64-exec-address (op args machine)
  (let* ((pc (a64-pc machine))
         (base (if (eq op :adrp) (ash (ash pc -12) 12) pc)))
    (a64-write-reg (first args) 64 nil (+ base (second args)) machine)))

; B, BL, B.cond, CBZ, CBNZ, TBZ and TBNZ use PC-relative targets. BR, BLR
; and RET take a register target. BL and BLR put the sequential address in
; X30. The target is captured before X30 is written.
(defund a64-exec-branch (op args machine)
  (let* ((pc (a64-pc machine))
         (next (+ pc 4))
         (target
          (case op
            ((:b :bl) (+ pc (first args)))
            ((:br :blr :ret) (a64-read-reg (first args) 64 nil machine))
            (:b-cond (if (a64-condition-holds-p (first args) (a64-nzcv machine))
                         (+ pc (second args))
                       next))
            ((:cbz :cbnz)
             (let ((value (a64-read-reg (second args) (first args) nil machine)))
               (if (equal (equal value 0) (eq op :cbz)) (+ pc (third args)) next)))
            ((:tbz :tbnz)
             (let* ((bit (second args))
                    (width (if (< bit 32) 32 64))
                    (value (a64-read-reg (first args) width nil machine)))
               (if (equal (equal (bits-bit bit value) 0) (eq op :tbz))
                   (+ pc (third args))
                 next)))))
         (machine (if (member-eq op '(:bl :blr))
                      (a64-write-reg 30 64 nil next machine)
                    machine)))
    (a64-set-pc target machine)))

; Execution takes the result of decoding an instruction. It returns a
; reason and a state. A nil reason records a completed instruction. The
; supervisor-call request retains the PC of the SVC instruction.
(defund a64-execute (instruction machine)
  (let ((op (car instruction))
        (args (cdr instruction)))
    (case op
      ((:undefined :not-modelled :fault :svc) (mv instruction machine))
      (:nop (mv nil (a64-advance-pc machine)))
      ((:movn :movz :movk)
       (mv nil (a64-advance-pc (a64-exec-move-wide op args machine))))
      ((:add-imm :sub-imm :adds-imm :subs-imm
        :add-reg :sub-reg :adds-reg :subs-reg :adc :adcs :sbc :sbcs)
       (mv nil (a64-advance-pc (a64-exec-arithmetic op args machine))))
      ((:and-imm :orr-imm :eor-imm :ands-imm
        :and-reg :orr-reg :eor-reg :ands-reg :bic :bics :orn :eon)
       (mv nil (a64-advance-pc (a64-exec-logical op args machine))))
      ((:shift-imm :shift-var)
       (mv nil (a64-advance-pc (a64-exec-shift op args machine))))
      ((:bfm :sbfm :ubfm)
       (mv nil (a64-advance-pc (a64-exec-bitfield op args machine))))
      (:clz (mv nil (a64-advance-pc (a64-exec-clz args machine))))
      ((:madd :msub)
       (mv nil (a64-advance-pc (a64-exec-multiply op args machine))))
      (:smulh (mv nil (a64-advance-pc (a64-exec-smulh args machine))))
      (:umulh (mv nil (a64-advance-pc (a64-exec-umulh args machine))))
      ((:sdiv :udiv)
       (mv nil (a64-advance-pc (a64-exec-divide op args machine))))
      ((:csel :csinc :csinv :csneg)
       (mv nil (a64-advance-pc (a64-exec-select op args machine))))
      ((:ccmp-reg :ccmp-imm :ccmn-reg :ccmn-imm)
       (mv nil (a64-advance-pc (a64-exec-conditional-compare op args machine))))
      ((:adr :adrp)
       (mv nil (a64-advance-pc (a64-exec-address op args machine))))
      ((:b :bl :b-cond :cbz :cbnz :tbz :tbnz :br :blr :ret)
       (mv nil (a64-exec-branch op args machine)))
      ((:load :store)
       (a64-exec-transfer (eq op :load) (first args) (second args) nil
                          (third args) (fourth args) (fifth args) machine))
      ((:load-reg :store-reg)
       (a64-exec-transfer (eq op :load-reg) (first args) (second args) nil
                          (third args) :offset
                          (a64-extend-offset (fifth args) (sixth args) (fourth args) machine)
                          machine))
      ((:ldp :stp)
       (a64-exec-transfer (eq op :ldp) (first args) (second args) (third args)
                          (fourth args) (fifth args) (sixth args) machine))
      (otherwise (mv (list :not-modelled instruction) machine)))))

; Instruction fetch requires an aligned address and execute permission on
; its four little-endian bytes. Its result is a decoded instruction or a
; stop reason. PC alignment follows the Instruction Alignment section of
; the Arm Architecture Reference Manual for A-profile architecture.
(defund a64-fetch (machine)
  (let ((pc (a64-pc machine))
        (memory (a64-memory machine)))
    (cond ((not (equal (bits-u 2 pc) 0)) (list :fault :pc-alignment pc))
          ((not (a64-user-span-p pc 4)) (list :not-modelled :instruction-address pc))
          ((mem-allowed-p pc 4 4 memory) (a64-decode (mem-read pc 4 memory)))
          (t (list :fault :execute pc 4)))))

; One user-mode CPU step fetches, decodes and executes an instruction.
(defund a64-cpu-step (machine)
  (a64-execute (a64-fetch machine) machine))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/integer-length" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

; The bit width covered by a sequence of successive halving distances.
(local
 (defun a64-bit-length-capacity (distances)
   (if (consp distances)
       (if (and (posp (car distances))
                (equal (a64-bit-length-capacity (cdr distances)) (car distances)))
           (* 2 (car distances))
         0)
     1)))

; An unsigned value has a nonzero high part exactly when it exceeds the
; bit width of the part being discarded.
(local
 (defthm a64-logtail-is-zero-when-short
   (implies (and (natp distance) (natp value))
            (equal (equal (logtail distance value) 0)
                   (<= (integer-length value) distance)))
   :hints (("Goal" :use ((:instance acl2::equal-integer-length-0
                                   (acl2::i (logtail distance value))))
                   :in-theory (disable acl2::equal-integer-length-0 logtail integer-length)))))

; The search adds the number of remaining bits above the already counted bit.
(local
 (defthm a64-bit-length-loop-is-integer-length
   (implies (and (posp value) (integerp length)
                 (<= (integer-length value) (a64-bit-length-capacity distances)))
            (equal (a64-bit-length-loop distances value length)
                   (+ length (integer-length value) -1)))
   :hints (("Goal" :induct (a64-bit-length-loop distances value length)
                   :in-theory (disable ash integer-length)))))

; The bounded shift search used by CLZ computes ACL2's integer bit length.
(defthmd a64-bit-length-is-integer-length
  (implies (unsigned-byte-p 64 value)
           (equal (a64-bit-length value) (integer-length value)))
  :hints (("Goal" :use ((:instance acl2::integer-length-unsigned-byte (i value) (size 64))
                         (:instance a64-bit-length-loop-is-integer-length
                                    (distances '(32 16 8 4 2 1)) (length 1)))
                  :in-theory (disable a64-bit-length-loop integer-length))))

; The fetched instruction is the decoding of the four bytes at PC when
; the address and permissions admit instruction fetch.
(defthm a64-fetch-when-executable
  (implies (and (equal (bits-u 2 (a64-pc machine)) 0)
                (a64-user-span-p (a64-pc machine) 4)
                (mem-allowed-p (a64-pc machine) 4 4 (a64-memory machine)))
           (equal (a64-fetch machine)
                  (a64-decode (mem-read (a64-pc machine) 4 (a64-memory machine)))))
  :hints (("Goal" :in-theory (e/d (a64-fetch) (mem-allowed-p mem-read)))))

; The fault takes precedence over reading memory at a misaligned PC.
(defthm a64-fetch-when-misaligned
  (implies (not (equal (bits-u 2 (a64-pc machine)) 0))
           (equal (a64-fetch machine) (list :fault :pc-alignment (a64-pc machine))))
  :hints (("Goal" :in-theory (enable a64-fetch))))

; Stops identified by fetch, including SVC requests, retain the machine.
(defthm a64-cpu-step-of-stop
  (implies (member-eq (car (a64-fetch machine)) '(:undefined :not-modelled :fault :svc))
           (equal (a64-cpu-step machine) (mv (a64-fetch machine) machine)))
  :hints (("Goal" :in-theory (enable a64-cpu-step a64-execute))))

; The step budget is a run result and cannot be returned by a CPU step.
(defthm a64-cpu-step-reason-is-not-limit
  (not (equal (mv-nth 0 (a64-cpu-step machine)) :limit))
  :hints (("Goal"
           :in-theory (e/d (a64-cpu-step a64-execute a64-exec-transfer a64-transfer-stop)
                          (a64-read-reg a64-memory a64-user-span-p mem-allowed-p
                           a64-load-registers a64-store-registers a64-write-reg)))))

; A CPU step is determined by its reason and resulting state.
(defthm a64-cpu-step-results
  (equal (list (mv-nth 0 (a64-cpu-step machine))
               (mv-nth 1 (a64-cpu-step machine)))
         (a64-cpu-step machine))
  :hints (("Goal"
           :in-theory (e/d (a64-cpu-step a64-execute a64-exec-transfer)
                          (a64-read-reg a64-memory a64-load-registers
                           a64-store-registers a64-write-reg)))))

; The CPU step at a known decoding executes that instruction.
(defthmd a64-cpu-step-of-decoded
  (implies (equal (a64-fetch machine) instruction)
           (equal (a64-cpu-step machine) (a64-execute instruction machine)))
  :hints (("Goal" :in-theory (enable a64-cpu-step))))

; A known instruction pair determines the tag and operands read by execution.
(local
 (defthm a64-parts-of-known-cons
   (implies (equal item (cons tag operands))
            (and (equal (car item) tag)
                 (equal (cdr item) operands)))
   :rule-classes nil))

; Each family theorem reduces a step with a known decoding to its effect.
(defmacro a64-def-cpu-step-family (name opcodes effect)
  `(defthmd ,name
     (implies (and (member-eq op ',opcodes)
                   (equal (a64-fetch machine) (cons op args)))
              (equal (a64-cpu-step machine) ,effect))
     :hints (("Goal"
              :use ((:instance a64-cpu-step-of-decoded (instruction (cons op args)))
                    (:instance a64-parts-of-known-cons
                               (item (a64-fetch machine)) (tag op) (operands args)))
              :in-theory (union-theories (theory 'minimal-theory)
                                         '(a64-execute member-equal car-cons cdr-cons))))))

(a64-def-cpu-step-family a64-cpu-step-of-nop (:nop)
  (mv nil (a64-advance-pc machine)))

(a64-def-cpu-step-family a64-cpu-step-of-move-wide (:movn :movz :movk)
  (mv nil (a64-advance-pc (a64-exec-move-wide op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-arithmetic
  (:add-imm :sub-imm :adds-imm :subs-imm
   :add-reg :sub-reg :adds-reg :subs-reg :adc :adcs :sbc :sbcs)
  (mv nil (a64-advance-pc (a64-exec-arithmetic op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-logical
  (:and-imm :orr-imm :eor-imm :ands-imm
   :and-reg :orr-reg :eor-reg :ands-reg :bic :orn :eon)
  (mv nil (a64-advance-pc (a64-exec-logical op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-shift (:shift-imm :shift-var)
  (mv nil (a64-advance-pc (a64-exec-shift op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-bitfield (:bfm :sbfm :ubfm)
  (mv nil (a64-advance-pc (a64-exec-bitfield op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-clz (:clz)
  (mv nil (a64-advance-pc (a64-exec-clz args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-multiply (:madd :msub)
  (mv nil (a64-advance-pc (a64-exec-multiply op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-smulh (:smulh)
  (mv nil (a64-advance-pc (a64-exec-smulh args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-umulh (:umulh)
  (mv nil (a64-advance-pc (a64-exec-umulh args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-divide (:sdiv :udiv)
  (mv nil (a64-advance-pc (a64-exec-divide op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-select (:csel :csinc :csinv :csneg)
  (mv nil (a64-advance-pc (a64-exec-select op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-conditional-compare
  (:ccmp-reg :ccmp-imm :ccmn-reg :ccmn-imm)
  (mv nil (a64-advance-pc (a64-exec-conditional-compare op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-address (:adr :adrp)
  (mv nil (a64-advance-pc (a64-exec-address op args machine))))

(a64-def-cpu-step-family a64-cpu-step-of-branch
  (:b :bl :b-cond :cbz :cbnz :tbz :tbnz :br :blr :ret)
  (mv nil (a64-exec-branch op args machine)))

(a64-def-cpu-step-family a64-cpu-step-of-single-transfer (:load :store)
  (a64-exec-transfer (eq op :load) (first args) (second args) nil
                     (third args) (fourth args) (fifth args) machine))

(a64-def-cpu-step-family a64-cpu-step-of-register-offset-transfer (:load-reg :store-reg)
  (a64-exec-transfer (eq op :load-reg) (first args) (second args) nil
                     (third args) :offset
                     (a64-extend-offset (fifth args) (sixth args) (fourth args) machine)
                     machine))

(a64-def-cpu-step-family a64-cpu-step-of-pair-transfer (:ldp :stp)
  (a64-exec-transfer (eq op :ldp) (first args) (second args) (third args)
                     (fourth args) (fifth args) (sixth args) machine))

(local (include-book "arithmetic-5/top" :dir :system))

; A left shift multiplies an integer by a power of two.
(local
 (defthmd a64-left-shift-is-product
   (implies (and (integerp value) (natp distance))
            (equal (ash value distance) (* value (expt 2 distance))))
   :hints (("Goal" :in-theory (enable ash)))))

; Removing a multiple of the divisor removes the corresponding quotient.
(local
 (defthm a64-floor-of-difference-multiple
   (implies (and (integerp remainder) (posp divisor) (integerp factor))
            (equal (floor (- remainder (* divisor factor)) divisor)
                   (- (floor remainder divisor) factor)))
   :hints (("Goal" :in-theory (disable floor)))))

; Advancing the quotient by one bit doubles its place value.
(local
 (defthmd a64-power-of-two-step
   (implies (posp count)
            (equal (expt 2 count) (* 2 (expt 2 (1- count)))))
   :hints (("Goal" :expand ((expt 2 count))))))

; If the remaining quotient fits in COUNT bits, binary division appends
; those bits to the quotient prefix.
(local
 (defthm a64-divide-loop-is-floor
   (implies (and (natp count) (posp divisor) (natp remainder) (integerp quotient)
                 (< remainder (* divisor (expt 2 count))))
            (equal (a64-divide-loop count divisor remainder quotient)
                   (+ (* quotient (expt 2 count)) (floor remainder divisor))))
   :hints (("Goal" :induct (a64-divide-loop count divisor remainder quotient)
                   :in-theory (e/d (a64-left-shift-is-product) (ash expt floor)))
           (and stable-under-simplificationp '(:use a64-power-of-two-step)))))

; Multiplication by a nonnegative scale preserves a weak inequality.
(local
 (defthmd a64-scale-preserves-order
   (implies (and (rationalp small) (rationalp large) (rationalp scale)
                 (<= small large) (<= 0 scale))
            (<= (* small scale) (* large scale)))
   :hints (("Goal" :nonlinearp t))))

; A natural lies below the power of two with exponent equal to its width.
(local
 (defthm a64-value-below-bit-length-bound
   (implies (natp value)
            (< value (expt 2 (integer-length value))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance acl2::unsigned-byte-p-integer-length
                                   (acl2::i value) (acl2::size (integer-length value))))))))

; A positive integer is at least the value of its highest set bit.
(local
 (defthm a64-value-at-least-high-bit
   (implies (posp value)
            (<= (expt 2 (1- (integer-length value))) value))
   :hints (("Goal" :use ((:instance acl2::integer-length-unsigned-byte
                                   (acl2::i value) (acl2::size (1- (integer-length value)))))
                   :in-theory (enable unsigned-byte-p)))))

; The difference in bit lengths bounds the number of quotient bits.
(local
 (defthm a64-divisor-scaling-bound
   (implies (and (posp dividend) (posp divisor))
            (< dividend (* divisor
                           (expt 2 (+ 1 (integer-length dividend) (- (integer-length divisor)))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance a64-scale-preserves-order
                             (small (expt 2 (1- (integer-length divisor))))
                             (large divisor)
                             (scale (expt 2 (+ 1 (integer-length dividend)
                                                (- (integer-length divisor))))))
                  (:instance acl2::|(expt x (+ m n)) non-zero x|
                             (acl2::x 2)
                             (acl2::m (1- (integer-length divisor)))
                             (acl2::n (+ 1 (integer-length dividend)
                                        (- (integer-length divisor)))))
                  (:instance a64-value-below-bit-length-bound (value dividend)))
            :in-theory (disable integer-length expt acl2::simplify-products-gather-exponents-<)))))

; The machine's unsigned quotient agrees with the mathematical floor on
; unsigned words, with the architectural zero result for a zero divisor.
(defthmd a64-unsigned-quotient-is-floor
  (implies (and (unsigned-byte-p 64 dividend) (unsigned-byte-p 64 divisor))
           (equal (a64-unsigned-quotient dividend divisor)
                  (if (equal divisor 0) 0 (floor dividend divisor))))
  :hints (("Goal" :use a64-divisor-scaling-bound
                  :in-theory (e/d (a64-bit-length-is-integer-length)
                                 (a64-bit-length a64-divide-loop integer-length expt floor)))))

; The machine's signed quotient truncates toward zero before the write
; reduces it to the destination register width.
(defthmd a64-signed-quotient-is-truncate
  (implies (and (signed-byte-p 64 dividend) (signed-byte-p 64 divisor))
           (equal (a64-signed-quotient dividend divisor)
                  (if (equal divisor 0) 0 (truncate dividend divisor))))
  :hints (("Goal" :in-theory (e/d (a64-unsigned-quotient-is-floor signed-byte-p
                                  unsigned-byte-p floor truncate)
                                 (a64-unsigned-quotient nonnegative-integer-quotient
                                  acl2::rewrite-truncate-to-floor)))))

; Add the destination to a list of register locations if it names storage.
(defun a64-add-written-register (reg use-sp locations)
  (let ((location (a64-register-location reg use-sp)))
    (if location (cons location locations) locations)))

; A load may write its destinations. A pre-indexed or post-indexed transfer
; may also write its base. A nil RT2 denotes a single transfer.
(defund a64-transfer-register-writes (load rt rt2 rn mode)
  (let ((locations (if load
                       (a64-add-written-register
                        rt nil (a64-add-written-register rt2 nil nil))
                     nil)))
    (if (member-eq mode '(:pre :post))
        (a64-add-written-register rn t locations)
      locations)))

; List the general register numbers and :SP that the instruction may write.
; This list describes CPU execution. SVC supplies a separate process event.
(defund a64-written-registers (instruction)
  (let ((op (car instruction))
        (args (cdr instruction)))
    (case op
      ((:movn :movz :movk :adds-imm :subs-imm :ands-imm
        :add-reg :sub-reg :adds-reg :subs-reg :adc :adcs :sbc :sbcs
        :and-reg :orr-reg :eor-reg :ands-reg :bic :orn :eon :bics
        :shift-imm :shift-var :bfm :sbfm :ubfm :clz :madd :msub :sdiv :udiv
        :csel :csinc :csinv :csneg)
       (a64-add-written-register (second args) nil nil))
      ((:add-imm :sub-imm :and-imm :orr-imm :eor-imm)
       (a64-add-written-register (second args) t nil))
      ((:adr :adrp :smulh :umulh) (a64-add-written-register (first args) nil nil))
      ((:bl :blr) (list 30))
      ((:load :store)
       (a64-transfer-register-writes (eq op :load) (second args) nil
                                     (third args) (fourth args)))
      ((:load-reg :store-reg)
       (a64-transfer-register-writes (eq op :load-reg) (second args) nil
                                     (third args) :offset))
      ((:ldp :stp)
       (a64-transfer-register-writes (eq op :ldp) (second args) (third args)
                                     (fourth args) (fifth args)))
      (otherwise nil))))

; Whether an instruction may change the packed condition flags.
(defund a64-writes-nzcv-p (instruction)
  (member-eq (car instruction)
             '(:adds-imm :subs-imm :adds-reg :subs-reg :adcs :sbcs
               :ands-imm :ands-reg :bics :ccmp-reg :ccmp-imm :ccmn-reg :ccmn-imm)))

; Advancing PC preserves the other parts of the CPU and process state.
(defthm a64-advance-pc-preserves-state-fields
  (let ((next (a64-advance-pc machine)))
    (and (equal (a64-read-reg reg width use-sp next)
                (a64-read-reg reg width use-sp machine))
         (equal (a64-sp next) (a64-sp machine))
         (equal (a64-nzcv next) (a64-nzcv machine))
         (equal (a64-memory next) (a64-memory machine))
         (equal (a64-environment next) (a64-environment machine))))
  :hints (("Goal" :in-theory (e/d (a64-advance-pc)
                                 (a64-read-reg a64-sp a64-nzcv a64-memory
                                  a64-environment a64-set-pc)))))

; Adding a destination excludes only that register location.
(local
 (defthm a64-not-member-of-added-written-register
   (equal (not (member-equal location (a64-add-written-register reg use-sp locations)))
          (and (not (member-equal location locations))
               (or (not location)
                   (not (equal location (a64-register-location reg use-sp))))))))

; Loading one or two destinations preserves reads outside those locations.
(local
 (defthm a64-read-reg-after-load-registers
   (let ((location (a64-register-location reg use-sp)))
     (implies (not (member-equal location
                                 (a64-add-written-register
                                  rt nil (a64-add-written-register rt2 nil nil))))
              (equal (a64-read-reg reg width use-sp
                                  (a64-load-registers bytes address rt rt2 machine))
                     (a64-read-reg reg width use-sp machine))))
   :hints (("Goal" :in-theory (disable a64-read-reg a64-write-reg a64-memory mem-read)))))

; A store changes memory and preserves every register read.
(local
 (defthm a64-read-reg-after-store-registers
   (equal (a64-read-reg reg width use-sp (a64-store-registers bytes address rt rt2 machine))
          (a64-read-reg reg width use-sp machine))
   :hints (("Goal" :in-theory (disable a64-read-reg a64-set-memory a64-memory mem-write)))))

; A transfer preserves register locations outside its destinations and writeback.
(local
 (defthm a64-read-reg-after-transfer
   (let ((location (a64-register-location reg use-sp)))
     (implies (not (member-equal location (a64-transfer-register-writes load rt rt2 rn mode)))
              (equal (a64-read-reg reg width use-sp
                                  (mv-nth 1 (a64-exec-transfer load bytes rt rt2 rn mode offset machine)))
                     (a64-read-reg reg width use-sp machine))))
   :hints (("Goal" :in-theory (e/d (a64-exec-transfer a64-transfer-register-writes)
                                  (a64-read-reg a64-write-reg a64-memory mem-allowed-p
                                   a64-load-registers a64-store-registers))))))

; An instruction preserves the value read through every unwritten location.
(defthm a64-read-reg-after-execute-when-unwritten
  (let ((location (a64-register-location reg use-sp)))
    (implies (not (member-equal location (a64-written-registers instruction)))
             (equal (a64-read-reg reg width use-sp
                                 (mv-nth 1 (a64-execute instruction machine)))
                    (a64-read-reg reg width use-sp machine))))
  :hints (("Goal" :in-theory
           (e/d (a64-execute a64-written-registers a64-exec-move-wide
                 a64-exec-arithmetic a64-exec-logical a64-exec-shift a64-exec-bitfield
                 a64-exec-clz a64-exec-multiply a64-exec-smulh a64-exec-umulh
                 a64-exec-divide a64-exec-select a64-exec-conditional-compare
                 a64-exec-address a64-exec-branch)
                (a64-read-reg a64-write-reg a64-read-reg-of-write-reg
                 a64-set-pc a64-set-nzcv
                 a64-condition-holds-p a64-add-with-carry a64-result-nzcv
                 a64-shift-value a64-bit-length a64-unsigned-quotient a64-signed-quotient)))))

; A data transfer spans a byte address and a count. A pair has two
; intervals of BYTES bytes, adjacent in increasing address order.
(defund a64-transfer-range (bytes pair rn mode offset machine)
  (let* ((base (a64-read-reg rn 64 t machine))
         (updated (bits-u 64 (+ base offset)))
         (address (a64-transfer-address mode base updated)))
    (cons address (if pair (+ bytes bytes) bytes))))

; A transfer may complete when its base, address span and permissions pass
; the data access checks. PAIR is true when a second register is present.
(defund a64-transfer-ready-p (load bytes pair rn mode offset machine)
  (let* ((base (a64-read-reg rn 64 t machine))
         (range (a64-transfer-range bytes pair rn mode offset machine)))
    (not (a64-transfer-stop load rn base (car range) (cdr range)
                            (a64-memory machine)))))

; The exact alignment, address and permission premises of a data transfer.
(defthmd a64-transfer-ready-p-conditions
  (equal (a64-transfer-ready-p load bytes pair rn mode offset machine)
         (let* ((base (a64-read-reg rn 64 t machine))
                (range (a64-transfer-range bytes pair rn mode offset machine)))
           (and (or (not (equal rn 31)) (equal (bits-u 4 base) 0))
                (a64-user-span-p (car range) (cdr range))
                (mem-allowed-p (car range) (cdr range) (if load 1 2)
                               (a64-memory machine)))))
  :hints (("Goal" :in-theory (e/d (a64-transfer-ready-p a64-transfer-stop)
                                 (a64-read-reg a64-memory mem-allowed-p)))))

; The data-transfer preconditions characterize its successful completion.
(defthm a64-transfer-completion
  (iff (mv-nth 0 (a64-exec-transfer load bytes rt rt2 rn mode offset machine))
       (not (a64-transfer-ready-p load bytes rt2 rn mode offset machine)))
  :hints (("Goal" :in-theory (e/d (a64-exec-transfer a64-transfer-ready-p
                                  a64-transfer-range)
                                 (a64-read-reg a64-memory a64-load-registers
                                  a64-store-registers a64-write-reg)))))

; Given a successful fetch, these conditions suffice for the CPU to
; complete the decoded instruction. An SVC remains a process event.
(defund a64-instruction-ready-p (instruction machine)
  (let ((op (car instruction))
        (args (cdr instruction)))
    (case op
      ((:load :store)
       (a64-transfer-ready-p (eq op :load) (first args) nil (third args)
                             (fourth args) (fifth args) machine))
      ((:load-reg :store-reg)
       (a64-transfer-ready-p (eq op :load-reg) (first args) nil (third args) :offset
                             (a64-extend-offset (fifth args) (sixth args) (fourth args) machine)
                             machine))
      ((:ldp :stp)
       (a64-transfer-ready-p (eq op :ldp) (first args) (third args) (fourth args)
                             (fifth args) (sixth args) machine))
      ((:nop :movn :movz :movk :add-imm :sub-imm :adds-imm :subs-imm
        :add-reg :sub-reg :adds-reg :subs-reg :adc :adcs :sbc :sbcs
        :and-imm :orr-imm :eor-imm :ands-imm
        :and-reg :orr-reg :eor-reg :ands-reg :bic :orn :eon :bics
        :shift-imm :shift-var :bfm :sbfm :ubfm :clz :madd :msub :smulh :umulh
        :sdiv :udiv :csel :csinc :csinv :csneg :ccmp-reg :ccmp-imm :ccmn-reg :ccmn-imm
        :adr :adrp :b :bl :b-cond :cbz :cbnz :tbz :tbnz :br :blr :ret) t)
      (otherwise nil))))

; A ready instruction completes without a fault or another CPU stop.
(defthm a64-execute-completion
  (iff (mv-nth 0 (a64-execute instruction machine))
       (not (a64-instruction-ready-p instruction machine)))
  :hints (("Goal" :in-theory (enable a64-execute a64-instruction-ready-p))))

; At a ready instruction, the CPU step completes. A branch target is
; checked when the following instruction is fetched.
(defthm a64-cpu-step-completion
  (iff (mv-nth 0 (a64-cpu-step machine))
       (not (a64-instruction-ready-p (a64-fetch machine) machine)))
  :hints (("Goal" :in-theory (enable a64-cpu-step))))

; The store may write this address and count of bytes. NIL denotes an
; instruction without a store. A faulting store leaves memory unchanged.
(defund a64-store-range (instruction machine)
  (let ((args (cdr instruction)))
    (case (car instruction)
      (:store
       (a64-transfer-range (first args) nil (third args) (fourth args) (fifth args) machine))
      (:store-reg
       (a64-transfer-range (first args) nil (third args) :offset
                           (a64-extend-offset (fifth args) (sixth args) (fourth args) machine)
                           machine))
      (:stp
       (a64-transfer-range (first args) (third args) (fourth args) (fifth args) (sixth args)
                           machine))
      (otherwise nil))))

; A nonempty range contains the byte addresses from its start to its end.
(defund a64-range-contains-byte-p (address range)
  (and (consp range)
       (<= (car range) (nfix address))
       (< (nfix address) (+ (car range) (nfix (cdr range))))))

; Loading writes the transfer registers and preserves memory and flags.
(local
 (defthm a64-fields-after-load-registers
   (let ((next (a64-load-registers bytes address rt rt2 machine)))
     (and (equal (a64-nzcv next) (a64-nzcv machine))
          (equal (a64-memory next) (a64-memory machine))
          (equal (a64-environment next) (a64-environment machine))))
   :hints (("Goal" :in-theory (disable a64-nzcv a64-memory a64-environment
                                      a64-write-reg mem-read)))))

; A store preserves flags, process state and memory permissions.
(local
 (defthm a64-fields-after-store-registers
   (let ((next (a64-store-registers bytes address rt rt2 machine)))
     (and (equal (a64-nzcv next) (a64-nzcv machine))
          (equal (a64-environment next) (a64-environment machine))
          (equal (mem-allowed-p read-addr count permission (a64-memory next))
                 (mem-allowed-p read-addr count permission (a64-memory machine)))))
   :hints (("Goal" :in-theory (disable a64-read-reg a64-write-reg a64-set-memory
                                      a64-nzcv a64-memory a64-environment
                                      mem-allowed-p mem-write)))))

; A transfer preserves flags and process state. Only stores change memory,
; and they preserve mappings and permissions.
(local
 (defthm a64-fields-after-transfer
   (let ((next (mv-nth 1 (a64-exec-transfer load bytes rt rt2 rn mode offset machine))))
     (and (equal (a64-nzcv next) (a64-nzcv machine))
          (equal (a64-environment next) (a64-environment machine))
          (implies load (equal (a64-memory next) (a64-memory machine)))
          (equal (mem-allowed-p read-addr count permission (a64-memory next))
                 (mem-allowed-p read-addr count permission (a64-memory machine)))))
   :hints (("Goal" :in-theory (e/d (a64-exec-transfer)
                                  (a64-read-reg a64-write-reg a64-nzcv a64-memory
                                   a64-environment a64-load-registers a64-store-registers
                                   mem-allowed-p))))))

; Prove field preservation for one computational instruction helper.
(local
 (defmacro a64-prove-computational-fields (name function operands flag-write)
   `(defthm ,name
      (let ((next (,function ,@operands machine)))
        (and (equal (a64-environment next) (a64-environment machine))
             (equal (a64-memory next) (a64-memory machine))
             (implies (not ,flag-write)
                      (equal (a64-nzcv next) (a64-nzcv machine)))))
      :hints (("Goal" :in-theory
               (union-theories (theory 'minimal-theory)
                               '(,function a64-fields-of-write-reg a64-fields-of-set-nzcv
                                 a64-fields-of-set-pc mv-nth)))))))

(local (a64-prove-computational-fields a64-fields-after-move-wide
                                        a64-exec-move-wide (op args) nil))
(local (a64-prove-computational-fields a64-fields-after-arithmetic
                                        a64-exec-arithmetic (op args)
                                        (member-eq op '(:adds-imm :subs-imm
                                                       :adds-reg :subs-reg :adcs :sbcs))))
(local (a64-prove-computational-fields a64-fields-after-logical
                                        a64-exec-logical (op args)
                                        (member-eq op '(:ands-imm :ands-reg :bics))))
(local (a64-prove-computational-fields a64-fields-after-shift
                                        a64-exec-shift (op args) nil))
(local (a64-prove-computational-fields a64-fields-after-bitfield
                                        a64-exec-bitfield (op args) nil))
(local (a64-prove-computational-fields a64-fields-after-clz
                                        a64-exec-clz (args) nil))
(local (a64-prove-computational-fields a64-fields-after-multiply
                                        a64-exec-multiply (op args) nil))
(local (a64-prove-computational-fields a64-fields-after-smulh
                                        a64-exec-smulh (args) nil))
(local (a64-prove-computational-fields a64-fields-after-umulh
                                        a64-exec-umulh (args) nil))
(local (a64-prove-computational-fields a64-fields-after-divide
                                        a64-exec-divide (op args) nil))
(local (a64-prove-computational-fields a64-fields-after-select
                                        a64-exec-select (op args) nil))
(local (a64-prove-computational-fields a64-fields-after-conditional-compare
                                        a64-exec-conditional-compare (op args) t))
(local (a64-prove-computational-fields a64-fields-after-address
                                        a64-exec-address (op args) nil))
(local (a64-prove-computational-fields a64-fields-after-branch
                                        a64-exec-branch (op args) nil))

; An instruction may change NZCV or a store range. Its memory permissions
; and process environment are preserved.
(defthm a64-fields-after-execute
  (let ((next (mv-nth 1 (a64-execute instruction machine))))
    (and (equal (a64-environment next) (a64-environment machine))
         (implies (not (a64-writes-nzcv-p instruction))
                  (equal (a64-nzcv next) (a64-nzcv machine)))
         (implies (not (a64-store-range instruction machine))
                  (equal (a64-memory next) (a64-memory machine)))
         (equal (mem-allowed-p address bytes permission (a64-memory next))
                (mem-allowed-p address bytes permission (a64-memory machine)))))
  :hints (("Goal" :in-theory
           (e/d (a64-execute a64-writes-nzcv-p a64-store-range)
                (a64-memory a64-nzcv a64-environment mem-allowed-p a64-extend-offset)))))

; A nonpositive byte count leaves memory unchanged.
(local
 (defthm a64-mem-write-when-empty
   (implies (zp bytes)
            (equal (mem-write address bytes value memory) memory))))

; A single store or a pair preserves every byte outside its range.
(local
 (defthm a64-byte-after-store-registers-when-unwritten
   (implies (and (natp address)
                 (not (a64-range-contains-byte-p
                       read-addr (cons address (if rt2 (+ bytes bytes) bytes)))))
            (equal (mem-read-byte read-addr
                                  (a64-memory (a64-store-registers bytes address rt rt2 machine)))
                   (mem-read-byte read-addr (a64-memory machine))))
   :hints (("Goal"
            :cases ((zp bytes))
            :in-theory (e/d (a64-range-contains-byte-p)
                           (a64-read-reg a64-write-reg a64-set-memory a64-memory
                            mem-read-byte mem-write))))))

; A transfer can change a byte only if it stores and covers that address.
(local
 (defthm a64-byte-after-transfer-when-unwritten
   (implies (or load
                (not (a64-range-contains-byte-p
                      address (a64-transfer-range bytes rt2 rn mode offset machine))))
            (equal (mem-read-byte address
                                  (a64-memory (mv-nth 1 (a64-exec-transfer load bytes rt rt2 rn
                                                                          mode offset machine))))
                   (mem-read-byte address (a64-memory machine))))
   :hints (("Goal" :in-theory (e/d (a64-exec-transfer a64-transfer-range)
                                  (a64-read-reg a64-write-reg a64-memory
                                   a64-load-registers a64-store-registers mem-read-byte))))))

; The store frame property follows from the checked transfer for each form.
(local
 (defthm a64-byte-after-execute-store-when-unwritten
   (implies (and (member-eq (car instruction) '(:store :store-reg :stp))
                 (not (a64-range-contains-byte-p address (a64-store-range instruction machine))))
            (equal (mem-read-byte address (a64-memory (mv-nth 1 (a64-execute instruction machine))))
                   (mem-read-byte address (a64-memory machine))))
   :hints (("Goal" :in-theory (e/d (a64-execute a64-store-range)
                                  (a64-memory mem-read-byte a64-extend-offset))))))

; CPU execution preserves every byte outside the instruction's store range.
(defthm a64-byte-after-execute-when-unwritten
  (implies (not (a64-range-contains-byte-p address (a64-store-range instruction machine)))
           (equal (mem-read-byte address (a64-memory (mv-nth 1 (a64-execute instruction machine))))
                  (mem-read-byte address (a64-memory machine))))
  :hints (("Goal" :in-theory (e/d (a64-store-range)
                                 (a64-memory mem-read-byte a64-extend-offset)))))

; The CPU requests a supervisor call exactly at a decoded SVC instruction.
(defthm a64-cpu-step-is-supervisor-call
  (equal (eq (car (mv-nth 0 (a64-cpu-step machine))) :svc)
         (eq (car (a64-fetch machine)) :svc))
  :hints (("Goal" :in-theory (e/d (a64-cpu-step a64-execute a64-exec-transfer a64-transfer-stop)
                                 (a64-read-reg a64-memory mem-allowed-p)))))

; A CPU stop retains the state before the instruction.
(defthm a64-cpu-step-state-when-stopped
  (implies (mv-nth 0 (a64-cpu-step machine))
           (equal (mv-nth 1 (a64-cpu-step machine)) machine))
  :hints (("Goal" :in-theory (e/d (a64-cpu-step a64-execute a64-exec-transfer)
                                 (a64-cpu-step-completion a64-execute-completion
                                  a64-transfer-completion a64-load-registers
                                  a64-store-registers a64-write-reg a64-read-reg)))))

; A CPU step preserves unwritten register locations, packed flags and
; bytes. The process environment and memory permissions are unchanged.
(defthm a64-fields-after-cpu-step
  (let ((instruction (a64-fetch machine))
        (next (mv-nth 1 (a64-cpu-step machine))))
    (and (implies (not (member-equal (a64-register-location reg use-sp)
                                     (a64-written-registers instruction)))
                  (equal (a64-read-reg reg width use-sp next)
                         (a64-read-reg reg width use-sp machine)))
         (implies (not (a64-writes-nzcv-p instruction))
                  (equal (a64-nzcv next) (a64-nzcv machine)))
         (implies (not (a64-range-contains-byte-p address (a64-store-range instruction machine)))
                  (equal (mem-read-byte address (a64-memory next))
                         (mem-read-byte address (a64-memory machine))))
         (equal (mem-allowed-p address bytes permission (a64-memory next))
                (mem-allowed-p address bytes permission (a64-memory machine)))
         (equal (a64-environment next) (a64-environment machine))))
  :hints (("Goal" :in-theory (e/d (a64-cpu-step)
                                 (a64-read-reg a64-nzcv a64-memory a64-environment
                                  mem-read-byte mem-allowed-p)))))

; An empty interval is disjoint from every interval. Two nonempty
; intervals are disjoint when one ends at or before the other begins.
(defund a64-range-disjoint-p (address count range)
  (or (not (consp range))
      (zp count)
      (equal (nfix (cdr range)) 0)
      (<= (+ (nfix address) (nfix count)) (car range))
      (<= (+ (car range) (nfix (cdr range))) (nfix address))))

; A disjoint read's first byte and remaining range are both disjoint.
(local
 (defthmd a64-disjoint-read-first-and-tail
   (implies (and (natp address) (posp count)
                 (a64-range-disjoint-p address count range))
            (and (not (a64-range-contains-byte-p address range))
                 (a64-range-disjoint-p (1+ address) (1- count) range)))
   :hints (("Goal" :in-theory (enable a64-range-disjoint-p a64-range-contains-byte-p)
                   :expand ((nfix (cdr range)))))))

; Accumulating a disjoint read accesses only preserved bytes.
(local
 (defthm a64-read-value-after-execute-when-disjoint
   (implies (and (natp address)
                 (a64-range-disjoint-p address count (a64-store-range instruction machine)))
            (equal (mem-read-value address count
                                   (a64-memory (mv-nth 1 (a64-execute instruction machine)))
                                   shift accumulator)
                   (mem-read-value address count (a64-memory machine) shift accumulator)))
   :hints (("Goal"
            :induct (mem-read-value address count (a64-memory machine) shift accumulator)
            :in-theory (disable a64-memory mem-read-byte ash))
           (and stable-under-simplificationp
                '(:use ((:instance a64-disjoint-read-first-and-tail
                                   (range (a64-store-range instruction machine)))))))))

; A little-endian read disjoint from a possible store is unchanged.
(defthm a64-read-after-execute-when-disjoint
  (implies (a64-range-disjoint-p address count (a64-store-range instruction machine))
           (equal (mem-read address count (a64-memory (mv-nth 1 (a64-execute instruction machine))))
                  (mem-read address count (a64-memory machine))))
  :hints (("Goal" :in-theory (e/d (a64-range-disjoint-p)
                                 (a64-memory mem-read-value)))))

; A CPU step preserves little-endian reads outside its store range.
(defthm a64-read-after-cpu-step-when-disjoint
  (implies (a64-range-disjoint-p address count (a64-store-range (a64-fetch machine) machine))
           (equal (mem-read address count (a64-memory (mv-nth 1 (a64-cpu-step machine))))
                  (mem-read address count (a64-memory machine))))
  :hints (("Goal" :in-theory (e/d (a64-cpu-step) (a64-memory mem-read)))))
