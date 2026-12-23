(in-package "BOYMOO-ISA")

(include-book "state")
(include-book "../memory/memory")

; The instruction entries in Volume 2 of the Intel 64 and IA-32
; Architectures Software Developer's Manual specify the effects below.
; Instruction operands use the widths and forms of the decoder.

; In four-level paging, a canonical linear address sign-extends bit 47.
; See Volume 1, Section 3.3.7, "Canonical Addressing."
(defun x64-canonical-p (addr)
  (and (natp addr)
       (or (< addr #x800000000000)
           (and (<= #xffff800000000000 addr)
                (< addr #x10000000000000000)))))

; This function gives the terminal reason for a data access, or nil
; for a permitted access. Ordinary byte, word, doubleword and quadword
; accesses require natural alignment when alignment checking is enabled.
; See Volume 3A, "Exception and Interrupt Reference," for the priority
; of a general protection or page fault over an alignment check.
(defun x64-data-fault (addr size access s)
  (let ((last (+ addr (1- size)))
        (perm (case access
                (:read 1)
                (:write 2)
                (otherwise 3))))
    (cond ((or (not (x64-canonical-p addr))
               (not (x64-canonical-p last)))
           :noncanonical-address)
          ((not (mem-allowed-p addr size perm (x64-mem s)))
           (if (eq access :read) :read-fault :write-fault))
          ((and (equal (x64-flag 18 s) 1)
                (not (equal (bits-and 3 addr (1- size)) 0)))
           :alignment-check)
          (t nil))))

; This function adds the base, scaled index and signed displacement,
; wrapping at 64 bits. The RIP base uses the following instruction's
; address. See Volume 1, "Address Calculations in 64-Bit Mode."
(defun x64-effective-address (operand next-rip s)
  (let* ((base (cadr operand))
         (index (caddr operand))
         (scale (cadddr operand))
         (displacement (car (cddddr operand)))
         (base-value (if (eq base :rip) next-rip (x64-reg base s))))
    (x64-word (+ base-value (* scale (x64-reg index s))
                 displacement))))

; This function selects a low register part or a legacy high byte.
(defun x64-read-register (width operand s)
  (if (consp operand)
      (bits-field 8 8 (x64-reg (cadr operand) s))
    (bits-u width (x64-reg operand s))))

; This function writes a register operand. Writes of 32 bits zero-extend
; to 64 bits, and a byte or word write preserves the other bits. See
; Volume 1, Section 3.4.1.1, "General-Purpose Registers in 64-Bit Mode."
(defun x64-write-register (width operand value s)
  (if (or (equal width 64) (equal width 32))
      (x64-set-reg operand (bits-u width value) s)
    (let* ((reg (if (consp operand) (cadr operand) operand))
           (offset (if (consp operand) 8 0))
           (old (x64-reg reg s))
           (part (bits-field offset width old)))
      (x64-set-reg reg
                   (logxor old (ash part offset)
                           (ash (bits-u width value) offset))
                   s))))

; This function checks the memory permissions and address of an operand.
(defun x64-operand-fault (width operand next-rip access s)
  (and (consp operand)
       (eq (car operand) :m)
       (x64-data-fault (x64-effective-address operand next-rip s)
                       (ash width -3) access s)))

; This function reads an operand after its access checks.
(defun x64-operand-value (width operand next-rip s)
  (case (and (consp operand) (car operand))
    (:i (bits-u width (cadr operand)))
    (:m (mem-read (x64-effective-address operand next-rip s)
                  (ash width -3) (x64-mem s)))
    (otherwise (x64-read-register width operand s))))

; This function writes an operand after its access checks.
(defun x64-set-operand (width operand value next-rip s)
  (if (and (consp operand) (eq (car operand) :m))
      (x64-set-mem (mem-write (x64-effective-address operand next-rip s)
                             (ash width -3) value (x64-mem s))
                   s)
    (x64-write-register width operand value s)))

; The arithmetic status flags are CF, PF, AF, ZF, SF and OF.
(defconst *x64-status-mask* #x8d5)

; This function replaces the selected flags with the corresponding bits
; of VALUE, preserving all flags outside MASK.
(defun x64-merge-flags (mask value s)
  (let* ((old (x64-rflags s))
         (removed (bits-and 22 mask old))
         (new (bits-and 22 mask value)))
    (x64-set-rflags (logxor old removed new) s)))

; This function adds the chosen values of undefined flags to the defined
; values before writing the flags.
(defun x64-merge-chosen-flags (mask value undefined choice s)
  (x64-merge-flags mask
                   (logxor value (bits-and 22 undefined (ash choice -64)))
                   s))

; This function updates status flags, taking a choice only for an
; instruction that has undefined flags.
(defun x64-write-flags (mask value undefined s)
  (if (equal undefined 0)
      (x64-merge-flags mask value s)
    (mv-let (choice s) (x64-take-choice s)
      (x64-merge-chosen-flags mask value undefined choice s))))

; This function gives the value of the parity flag in bit 2.
(defun x64-parity-flag (value)
  (let* ((byte (bits-u 8 value))
         (fold4 (logxor byte (ash byte -4)))
         (fold2 (logxor fold4 (ash fold4 -2)))
         (fold1 (logxor fold2 (ash fold2 -1))))
    (if (equal (bits-bit 0 fold1) 0) #x4 0)))

; This function gives the sign, zero and parity flags for a result.
(defun x64-result-flags (width result)
  (+ (if (equal (bits-bit (1- width) result) 1) #x80 0)
     (if (equal result 0) #x40 0)
     (x64-parity-flag result)))

; This predicate recognizes a signed result representable at WIDTH.
(defun x64-signed-result-p (width result)
  (let ((limit (ash 1 (1- width))))
    (and (<= (- limit) result) (< result limit))))

; This function gives the result and flags of addition, including a
; carry-in of one for ADC when CF is set. See "ADD" and "ADC."
(defun x64-add-result (width left right carry)
  (let* ((sum (+ left right carry))
         (result (bits-u width sum))
         (signed (+ (bits-s width left) (bits-s width right) carry))
         (nibbles (+ (bits-u 4 left) (bits-u 4 right) carry)))
    (mv result
        (+ (x64-result-flags width result)
           (if (< result sum) #x1 0)
           (if (< 15 nibbles) #x10 0)
           (if (x64-signed-result-p width signed) 0 #x800)))))

; This function gives the result and flags of subtraction, including a
; borrow-in of one for SBB when CF is set. See "SUB" and "SBB."
(defun x64-sub-result (width left right borrow)
  (let* ((difference (- left (+ right borrow)))
         (result (bits-u width difference))
         (signed (- (bits-s width left) (+ (bits-s width right) borrow)))
         (nibbles (- (bits-u 4 left) (+ (bits-u 4 right) borrow))))
    (mv result
        (+ (x64-result-flags width result)
           (if (< difference 0) #x1 0)
           (if (< nibbles 0) #x10 0)
           (if (x64-signed-result-p width signed) 0 #x800)))))

; This function applies an integer binary operation. See "ADD," "ADC,"
; "SUB," "SBB," "CMP," "AND," "OR," "XOR" and "TEST."
(defun x64-binary-result (op width left right carry)
  (case op
    (:add (x64-add-result width left right 0))
    (:adc (x64-add-result width left right carry))
    ((:sub :cmp) (x64-sub-result width left right 0))
    (:sbb (x64-sub-result width left right carry))
    (otherwise
     (let ((result (case op
                     (:or (bits-or width left right))
                     (:xor (bits-xor width left right))
                     (otherwise (bits-and width left right)))))
       (mv result (x64-result-flags width result))))))

; This function executes the binary arithmetic and logic family. CMP
; and TEST observe the operands and update only flags. AND, OR, XOR and
; TEST clear carry and overflow and leave the auxiliary carry undefined.
(defun x64-execute-binary (op width dst src next-rip s)
  (let* ((store (not (or (eq op :cmp) (eq op :test))))
         (fault (or (x64-operand-fault width dst next-rip
                                      (if store :read-write :read) s)
                    (x64-operand-fault width src next-rip :read s))))
    (if fault
        (x64-set-stop fault s)
      (let ((left (x64-operand-value width dst next-rip s))
            (right (x64-operand-value width src next-rip s))
            (undefined (if (member-eq op '(:and :or :xor :test)) #x10 0)))
        (mv-let (result flags)
          (x64-binary-result op width left right (x64-flag 0 s))
          (x64-write-flags
           *x64-status-mask* flags undefined
           (if store (x64-set-operand width dst result next-rip s)
             s)))))))

; This function executes the unary arithmetic and complement family.
; INC and DEC preserve CF. See "NEG," "NOT," "INC" and "DEC."
(defun x64-execute-unary (op width dst next-rip s)
  (let ((fault (x64-operand-fault width dst next-rip :read-write s)))
    (if fault
        (x64-set-stop fault s)
      (let ((value (x64-operand-value width dst next-rip s)))
        (mv-let (result flags)
          (case op
            (:neg (x64-sub-result width 0 value 0))
            (:inc (x64-add-result width value 1 0))
            (:dec (x64-sub-result width value 1 0))
            (otherwise (mv (bits-not width value) 0)))
          (let ((s (x64-set-operand width dst result next-rip s)))
            (case op
              (:not s)
              (:neg (x64-merge-flags *x64-status-mask* flags s))
              (otherwise (x64-merge-flags #x8d4 flags s)))))))))

; This function computes the carry out of a shift with nonzero count.
; The caller determines when the carry is defined. See "SAL/SAR/SHL/SHR."
(defun x64-shift-carry (op width value count)
  (bits-bit (if (eq op :shl) (- width count)
              (min (1- count) (1- width)))
            value))

; This function computes the overflow flag for a one-bit shift.
(defun x64-shift-overflow (op width value result carry)
  (case op
    (:shl (logxor carry (bits-bit (1- width) result)))
    (:shr (bits-bit (1- width) value))
    (otherwise 0)))

; This function gives the masked immediate or CL shift count.
(defun x64-shift-count (width count-operand s)
  (bits-u (if (equal width 64) 6 5)
          (if (eq count-operand :cl) (x64-reg 1 s)
            (cadr count-operand))))

; This function executes the masked-count shifts. A zero count leaves
; the flags untouched. The 32-bit register form still clears the high
; half of its destination. See "SAL/SAR/SHL/SHR" and Volume 1,
; "General-Purpose Registers in 64-Bit Mode."
(defun x64-execute-shift (op width dst count-operand next-rip s)
  (let ((fault (x64-operand-fault width dst next-rip :read-write s)))
    (if fault
        (x64-set-stop fault s)
      (let* ((count (x64-shift-count width count-operand s))
             (value (x64-operand-value width dst next-rip s)))
        (if (equal count 0)
            (if (and (equal width 32) (x64-reg-number-p dst))
                (x64-write-register width dst value s)
              s)
          (let* ((result (case op
                           (:shl (bits-shl width value count))
                           (:shr (bits-lshr width value count))
                           (otherwise (bits-ashr width value count))))
                 (carry-undefined (and (not (eq op :sar)) (<= width count)))
                 (carry (if carry-undefined 0
                          (x64-shift-carry op width value count)))
                 (overflow (if (equal count 1)
                               (x64-shift-overflow op width value result carry)
                             0))
                 (undefined (+ #x10 (if carry-undefined #x1 0)
                               (if (equal count 1) 0 #x800))))
            (x64-write-flags *x64-status-mask*
                             (+ (x64-result-flags width result)
                                carry (* #x800 overflow))
                             undefined
                             (x64-set-operand width dst result next-rip s))))))))

; This function reads the double-width dividend. An eight-bit divisor
; uses AX, and wider divisors use the corresponding parts of RDX:RAX.
(defun x64-dividend (width s)
  (if (equal width 8)
      (x64-read-register 16 0 s)
    (+ (ash (x64-read-register width 2 s) width)
       (x64-read-register width 0 s))))

; This function writes the two halves of an implicit double-width result.
; The byte form writes AH:AL, namely AX. See "MUL," "IMUL," "DIV" and "IDIV."
(defun x64-write-pair (width high low s)
  (if (equal width 8)
      (x64-write-register 16 0 (+ (ash (bits-u 8 high) 8) (bits-u 8 low)) s)
    (x64-write-register width 2 high
                        (x64-write-register width 0 low s))))

; This function sets CF and OF together for a multiply that sets those
; flags. The sign, zero, auxiliary carry and parity flags are undefined.
(defun x64-multiply-flags (overflow s)
  (x64-write-flags *x64-status-mask* (if overflow #x801 0) #xd4 s))

; This function executes MUL and the one-operand IMUL. See "MUL" and "IMUL."
(defun x64-execute-multiply-pair (op width src next-rip s)
  (let ((fault (x64-operand-fault width src next-rip :read s)))
    (if fault
        (x64-set-stop fault s)
      (let* ((left (x64-read-register width 0 s))
             (right (x64-operand-value width src next-rip s))
             (signedp (eq op :imul1))
             (product (if signedp (* (bits-s width left) (bits-s width right))
                        (* left right)))
             (high (ash product (- width)))
             (overflow (if signedp (not (x64-signed-result-p width product))
                         (not (equal high 0)))))
        (x64-multiply-flags overflow (x64-write-pair width high product s))))))

; This function executes the two- and three-operand IMUL. The product is
; truncated to the destination width. See "IMUL."
(defun x64-execute-imul (width dst left right next-rip s)
  (let ((fault (or (x64-operand-fault width left next-rip :read s)
                   (x64-operand-fault width right next-rip :read s))))
    (if fault
        (x64-set-stop fault s)
      (let ((product (* (bits-s width (x64-operand-value width left next-rip s))
                        (bits-s width (x64-operand-value width right next-rip s)))))
        (x64-multiply-flags (not (x64-signed-result-p width product))
                            (x64-write-register width dst product s))))))

; This loop extends a partial unsigned quotient and remainder by one
; dividend bit per iteration. REMAINDER starts below DIVISOR.
(defun x64-divide-bits (left dividend divisor quotient remainder)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      (mv quotient remainder)
    (let* ((left (1- left))
           (trial (+ (ash remainder 1) (bits-bit left dividend)))
           (one (<= divisor trial)))
      (x64-divide-bits left dividend divisor
                       (+ (ash quotient 1) (if one 1 0))
                       (if one (- trial divisor) trial)))))

; This function gives the dividend and divisor interpreted at their
; respective widths. The caller supplies a readable source operand.
(defun x64-divide-inputs (op width src next-rip s)
  (let ((dividend (x64-dividend width s))
        (divisor (x64-operand-value width src next-rip s)))
    (if (eq op :idiv)
        (mv (bits-s (* 2 width) dividend) (bits-s width divisor))
      (mv dividend divisor))))

; A nonzero quotient is negative when the operands have opposite signs.
(defun x64-quotient-negative-p (dividend divisor)
  (not (equal (< dividend 0) (< divisor 0))))

; The quotient magnitude must be below LIMIT. For a positive divisor
; magnitude D, this is equivalent to a dividend magnitude below D
; times LIMIT. With a zero divisor the inequality is false.
(defun x64-division-fits-p (op width dividend divisor)
  (let ((limit (if (eq op :idiv)
                   (+ (ash 1 (1- width))
                      (if (x64-quotient-negative-p dividend divisor) 1 0))
                 (ash 1 width))))
    (< (abs dividend) (* (abs divisor) limit))))

; This function executes DIV and IDIV. It faults for a zero divisor or
; an out-of-range quotient and truncates signed quotients toward zero.
; See "DIV" and "IDIV."
(defun x64-execute-divide (op width src next-rip s)
  (let ((fault (x64-operand-fault width src next-rip :read s)))
    (if fault
        (x64-set-stop fault s)
      (mv-let (dividend divisor) (x64-divide-inputs op width src next-rip s)
        (if (not (x64-division-fits-p op width dividend divisor))
            (x64-set-stop :divide-error s)
          (let ((magnitude (abs dividend)))
            (mv-let (quotient remainder)
              (x64-divide-bits width magnitude (abs divisor) 0
                               (ash magnitude (- width)))
              (let ((quotient (if (x64-quotient-negative-p dividend divisor)
                                  (- quotient)
                                quotient))
                    (remainder (if (< dividend 0) (- remainder) remainder)))
                (x64-write-flags *x64-status-mask* 0 *x64-status-mask*
                                 (x64-write-pair width remainder quotient s))))))))))

; This loop searches successive bits of a nonzero source. The index
; moves upward for BSF and downward for BSR. See "BSF" and "BSR."
(defun x64-scan-bit (value index increment left)
  (declare (xargs :measure (nfix left)))
  (if (or (zp left) (equal (bits-bit index value) 1))
      index
    (x64-scan-bit value (+ index increment) increment (1- left))))

; This function finds the first or last set bit. A zero source sets ZF
; and obtains its undefined destination from the choice stream.
(defun x64-execute-scan (op width dst src next-rip s)
  (let ((fault (x64-operand-fault width src next-rip :read s)))
    (if fault
        (x64-set-stop fault s)
      (let* ((value (x64-operand-value width src next-rip s))
             (zero (equal value 0)))
        (mv-let (choice s) (x64-take-choice s)
          (let* ((index (cond (zero choice)
                              ((eq op :bsf) (x64-scan-bit value 0 1 width))
                              (t (x64-scan-bit value (1- width) -1 width))))
                 (s (if (and zero (equal width 32))
                        (x64-set-reg dst index s)
                      (x64-write-register width dst index s))))
            (x64-merge-chosen-flags *x64-status-mask* (if zero #x40 0)
                                    #x895 choice s)))))))

; This function copies the selected bit into CF. The immediate offset
; is reduced to the operand width, including when the base is memory.
; ZF is preserved. See "BT."
(defun x64-execute-bt (width dst imm next-rip s)
  (let ((fault (x64-operand-fault width dst next-rip :read s)))
    (if fault
        (x64-set-stop fault s)
      (let* ((value (x64-operand-value width dst next-rip s))
             (offset (bits-and 6 (1- width) (cadr imm))))
        (x64-write-flags #x895 (bits-bit offset value) #x894 s)))))

; This predicate tests a condition code against RFLAGS. See "Jcc,"
; "CMOVcc" and "SETcc."
(defun x64-condition-p (condition s)
  (let ((carry (equal (x64-flag 0 s) 1))
        (parity (equal (x64-flag 2 s) 1))
        (zero (equal (x64-flag 6 s) 1))
        (sign (equal (x64-flag 7 s) 1))
        (overflow (equal (x64-flag 11 s) 1)))
    (case condition
      (:o overflow)
      (:no (not overflow))
      (:b carry)
      (:ae (not carry))
      (:e zero)
      (:ne (not zero))
      (:be (or carry zero))
      (:a (and (not carry) (not zero)))
      (:s sign)
      (:ns (not sign))
      (:p parity)
      (:np (not parity))
      (:l (not (equal sign overflow)))
      (:ge (equal sign overflow))
      (:le (or zero (not (equal sign overflow))))
      (:g (and (not zero) (equal sign overflow)))
      (otherwise nil))))

; This function copies a value, zero-extending a narrower source for
; MOVZX. See "MOV" and "MOVZX."
(defun x64-execute-copy (width source-width dst src next-rip s)
  (let ((fault (or (x64-operand-fault source-width src next-rip :read s)
                   (x64-operand-fault width dst next-rip :write s))))
    (if fault
        (x64-set-stop fault s)
      (x64-set-operand width dst
                       (x64-operand-value source-width src next-rip s)
                       next-rip s))))

; This function writes the condition as a byte. See "SETcc."
(defun x64-execute-setcc (condition dst next-rip s)
  (let ((fault (x64-operand-fault 8 dst next-rip :write s)))
    (if fault
        (x64-set-stop fault s)
      (x64-set-operand 8 dst (if (x64-condition-p condition s) 1 0)
                       next-rip s))))

; This function reads the CMOVcc source before applying the condition.
; The source memory access can fault regardless of the condition. The
; 32-bit form clears the high half of the destination in both cases.
; See "CMOVcc."
(defun x64-execute-cmov (width condition dst src next-rip s)
  (let ((fault (x64-operand-fault width src next-rip :read s)))
    (if fault
        (x64-set-stop fault s)
      (let ((value (x64-operand-value width src next-rip s)))
        (cond ((x64-condition-p condition s)
               (x64-write-register width dst value s))
              ((equal width 32)
               (x64-write-register width dst (x64-read-register width dst s) s))
              (t s))))))

; This function exchanges two register operands. Each read uses the
; original state, including for distinct bytes of one register. See "XCHG."
(defun x64-execute-xchg (width left right s)
  (let ((left-value (x64-read-register width left s))
        (right-value (x64-read-register width right s)))
    (x64-write-register width right left-value
                        (x64-write-register width left right-value s))))

; This function pushes a quadword onto the stack. Its value is read
; before the stack pointer changes. See "PUSH" and "CALL."
(defun x64-push-value (value s)
  (let* ((addr (x64-word (- (x64-reg 4 s) 8)))
         (fault (x64-data-fault addr 8 :write s)))
    (if fault
        (x64-set-stop fault s)
      (x64-set-reg 4 addr
                   (x64-set-mem (mem-write addr 8 value (x64-mem s)) s)))))

; This function pops the quadword at ADDR and advances the stack
; pointer. When the destination is RSP, the popped value takes
; precedence. LEAVE obtains ADDR from RBP. See "POP" and "LEAVE."
(defun x64-pop-register (dst addr s)
  (let ((fault (x64-data-fault addr 8 :read s)))
    (if fault
        (x64-set-stop fault s)
      (x64-set-reg dst (mem-read addr 8 (x64-mem s))
                   (x64-set-reg 4 (+ addr 8) s)))))

; This function executes a near return. A noncanonical target faults
; before the instruction commits the new RIP and RSP. See "RET."
(defun x64-execute-return (s)
  (let* ((addr (x64-reg 4 s))
         (fault (x64-data-fault addr 8 :read s)))
    (if fault
        (x64-set-stop fault s)
      (let ((target (mem-read addr 8 (x64-mem s))))
        (if (x64-canonical-p target)
            (x64-set-rip target (x64-set-reg 4 (+ addr 8) s))
          (x64-set-stop :noncanonical-address s))))))

; This function installs a near branch target and pushes the return
; address for a call. See "JMP," "Jcc" and "CALL."
(defun x64-execute-branch (target callp next-rip s)
  (if (x64-canonical-p target)
      (let ((after (if callp (x64-push-value next-rip s) s)))
        (if (x64-stop after) after
          (x64-set-rip target after)))
    (x64-set-stop :noncanonical-address s)))

; This function gives the byte stride of a string instruction.
; See "LODS/LODSB/LODSW/LODSD/LODSQ" and "MOVS/MOVSB/MOVSW/MOVSD/MOVSQ."
(defun x64-string-increment (s)
  (if (equal (x64-flag 10 s) 1) -1 1))

; This function executes LODSB, loading AL and advancing RSI.
(defun x64-execute-lodsb (s)
  (let* ((addr (x64-reg 6 s))
         (fault (x64-data-fault addr 1 :read s)))
    (if fault
        (x64-set-stop fault s)
      (x64-write-register 8 0 (mem-read-byte addr (x64-mem s))
                          (x64-set-reg 6 (+ addr (x64-string-increment s))
                                       s)))))

; This function executes the remaining iterations of REP MOVSB. A
; fault retains completed iterations and leaves RIP at the instruction.
; See "REP/REPE/REPZ/REPNE/REPNZ" and "MOVS/MOVSB/MOVSW/MOVSD/MOVSQ."
(defun x64-repeat-movsb (count s)
  (declare (xargs :measure (nfix count)))
  (if (zp count)
      s
    (let* ((src (x64-reg 6 s))
           (dst (x64-reg 7 s))
           (fault (or (x64-data-fault src 1 :read s)
                      (x64-data-fault dst 1 :write s))))
      (if fault
          (x64-set-stop fault s)
        (let* ((memory (x64-mem s))
               (byte (mem-read-byte src memory))
               (increment (x64-string-increment s))
               (s (x64-set-mem (mem-write-byte dst byte memory) s))
               (s (x64-set-reg 6 (+ src increment) s))
               (s (x64-set-reg 7 (+ dst increment) s)))
          (x64-repeat-movsb (1- count)
                            (x64-set-reg 1 (1- count) s)))))))

; This function executes the instructions that have no explicit branch.
; The caller advances RIP after a successful instruction.
(defun x64-execute-sequential (instruction next-rip s)
  (let ((op (car instruction))
        (a (cadr instruction))
        (b (caddr instruction))
        (c (cadddr instruction))
        (d (car (cddddr instruction))))
    (case op
      (:mov (x64-execute-copy a a b c next-rip s))
      (:movzx (x64-execute-copy a b c d next-rip s))
      (:lea (x64-write-register a b (x64-effective-address c next-rip s) s))
      ((:add :or :adc :sbb :and :sub :xor :cmp :test)
       (x64-execute-binary op a b c next-rip s))
      ((:not :neg :inc :dec)
       (x64-execute-unary op a b next-rip s))
      ((:shl :shr :sar)
       (x64-execute-shift op a b c next-rip s))
      ((:mul :imul1)
       (x64-execute-multiply-pair op a b next-rip s))
      (:imul (x64-execute-imul a b b c next-rip s))
      (:imul3 (x64-execute-imul a b c d next-rip s))
      ((:div :idiv)
       (x64-execute-divide op a b next-rip s))
      (:cqo (x64-set-reg 2 (ash (bits-s 64 (x64-reg 0 s)) -63) s))
      ((:bsf :bsr) (x64-execute-scan op a b c next-rip s))
      (:bt (x64-execute-bt a b c next-rip s))
      (:setcc (x64-execute-setcc a b next-rip s))
      (:cmov (x64-execute-cmov a b c d next-rip s))
      (:xchg (x64-execute-xchg a b c s))
      (:push (x64-push-value (x64-operand-value 64 a next-rip s) s))
      (:pop (x64-pop-register a (x64-reg 4 s) s))
      (:leave (x64-pop-register 5 (x64-reg 5 s) s))
      (:lodsb (x64-execute-lodsb s))
      (:rep-movsb (x64-repeat-movsb (x64-reg 1 s) s))
      (:cld (x64-merge-flags #x400 0 s))
      (:nop s)
      (otherwise (x64-set-stop :unsupported-instruction s)))))

; This function gives the address following an instruction of LENGTH bytes.
(defun x64-next-rip (length s)
  (x64-word (+ (x64-rip s) (nfix length))))

; This function advances RIP after a successful sequential instruction.
(defun x64-advance-sequential (next-rip s)
  (if (x64-stop s) s
    (x64-set-rip next-rip s)))

; This function executes a decoded non-system instruction at RIP. Ordinary
; faults keep RIP at the faulting instruction. Explicit branches install
; their own target, and successful sequential instructions advance RIP.
(defun x64-execute (instruction length s)
  (if (x64-stop s)
      s
    (let ((op (car instruction))
          (next-rip (x64-next-rip length s)))
      (case op
        (:j (if (x64-condition-p (cadr instruction) s)
                (x64-execute-branch (x64-word (+ next-rip (caddr instruction)))
                                    nil next-rip s)
              (x64-set-rip next-rip s)))
        ((:jmp :call)
         (x64-execute-branch (x64-word (+ next-rip (cadr instruction)))
                             (eq op :call) next-rip s))
        ((:jmp-r :call-r)
         (x64-execute-branch (x64-reg (cadr instruction) s)
                             (eq op :call-r) next-rip s))
        (:ret (x64-execute-return s))
        (otherwise
         (x64-advance-sequential
          next-rip (x64-execute-sequential instruction next-rip s)))))))

; Writing a doubleword or quadword gives the unsigned value at that width.
(defthm x64-reg-of-write-wide-register
  (implies (or (equal width 32) (equal width 64))
           (equal (x64-reg n (x64-write-register width k value s))
                  (if (and (x64-reg-number-p n) (equal n k))
                      (bits-u width value)
                    (x64-reg n s)))))

(local (include-book "arithmetic-5/top" :dir :system))

(local
 (defthm x64-ash-one-double
   (equal (ash x 1) (* 2 (ifix x)))
   :hints (("Goal" :in-theory (enable ash)))))

(local
 (defthm x64-bits-at-zero-width
   (equal (bits-u 0 x) 0)
   :hints (("Goal" :in-theory (enable bits-u-is-loghead loghead)))))

(local
 (defthm x64-divide-bit-split
   (implies (posp n)
            (equal (bits-u n x)
                   (+ (bits-u (1- n) x)
                      (* (expt 2 (1- n)) (bits-bit (1- n) x)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance bits-u-split (lo (1- n)) (w 1)))
            :in-theory (enable bits-bit)))))

(local
 (defthm x64-expt-doubles
   (implies (posp n)
            (equal (expt 2 n) (* 2 (expt 2 (1- n)))))
   :rule-classes nil
   :hints (("Goal" :expand ((expt 2 n))))))

(local
 (defthm x64-bit-bounds
   (and (<= 0 (bits-bit bit x)) (<= (bits-bit bit x) 1))
   :rule-classes :linear
   :hints (("Goal" :use ((:instance bitp-of-bits-bit (i bit)))
            :in-theory (enable bitp)))))

; The final quotient remains a natural number.
(defthm x64-divide-bits-quotient-natural
  (implies (natp quotient)
           (natp (mv-nth 0 (x64-divide-bits n x divisor quotient remainder))))
  :rule-classes :type-prescription
  :hints (("Goal" :induct (x64-divide-bits n x divisor quotient remainder))))

; The final remainder lies in the half-open interval from zero to DIVISOR.
(defthm x64-divide-bits-remainder-bounds
  (implies (and (posp divisor) (natp remainder) (< remainder divisor))
           (and (natp (mv-nth 1 (x64-divide-bits n x divisor quotient remainder)))
                (< (mv-nth 1 (x64-divide-bits n x divisor quotient remainder))
                   divisor)))
  :rule-classes nil
  :hints (("Goal" :induct (x64-divide-bits n x divisor quotient remainder))))

; The final quotient and remainder recover the dividend. The dividend
; starts with DIVISOR times QUOTIENT plus REMAINDER, followed by the
; low N bits of X.
(defthm x64-divide-bits-recombines
  (implies
   (and (natp n) (posp divisor) (natp quotient)
        (natp remainder) (< remainder divisor))
   (equal (+ (* divisor (mv-nth 0
                              (x64-divide-bits n x divisor quotient remainder)))
             (mv-nth 1 (x64-divide-bits n x divisor quotient remainder)))
          (+ (* (+ (* divisor quotient) remainder) (expt 2 n))
             (bits-u n x))))
  :rule-classes nil
  :hints (("Goal" :induct (x64-divide-bits n x divisor quotient remainder)
           :in-theory (disable expt))
          ("Subgoal *1/2" :use (x64-divide-bit-split x64-expt-doubles))
          ("Subgoal *1/1" :use (x64-divide-bit-split x64-expt-doubles))))

(local
 (in-theory (disable floor mod ash x64-divide-bits x64-execute-divide
                     bits-u bits-bit)))

(local
 (defthm x64-floor-below-limit
   (implies (and (integerp x) (posp d) (integerp limit))
            (iff (< (floor x d) limit) (< x (* d limit))))
   :hints (("Goal" :nonlinearp t
            :use ((:instance acl2::linear-floor-bounds-1 (y d)))
            :in-theory (disable acl2::linear-floor-bounds-1)))))

(local
 (defthm x64-shift-one-is-power
   (implies (natp n)
            (equal (ash 1 n) (expt 2 n)))
   :hints (("Goal" :in-theory (e/d (ash) (acl2::ash-to-floor))))))

(local
 (defthm x64-division-bound-for-magnitudes
   (implies (and (natp magnitude) (natp divisor) (posp width))
            (equal
             (< magnitude (* divisor
                             (if signed
                                 (+ (ash 1 (1- width)) (if negative 1 0))
                               (ash 1 width))))
             (and (not (equal divisor 0))
                  (let ((quotient (floor magnitude divisor)))
                    (if signed
                        (signed-byte-p width (if negative (- quotient) quotient))
                      (unsigned-byte-p width quotient))))))
   :rule-classes nil
   :hints (("Goal" :in-theory
            (e/d (signed-byte-p unsigned-byte-p) (x64-floor-below-limit))
            :use ((:instance x64-floor-below-limit (x magnitude) (d divisor)
                             (limit (expt 2 width)))
                  (:instance x64-floor-below-limit (x magnitude) (d divisor)
                             (limit (expt 2 (1- width))))
                  (:instance x64-floor-below-limit (x magnitude) (d divisor)
                             (limit (1+ (expt 2 (1- width))))))))))

; The preflight test for DIV or IDIV is equivalent to the quotient
; fitting the destination after truncation toward zero.
(defthm x64-division-fits-p-of-quotient-bound
  (implies (and (posp width) (integerp dividend) (integerp divisor))
           (equal
            (x64-division-fits-p op width dividend divisor)
            (and (not (equal divisor 0))
                 (let ((magnitude (floor (abs dividend) (abs divisor))))
                   (if (eq op :idiv)
                       (signed-byte-p width
                                      (if (x64-quotient-negative-p dividend divisor)
                                          (- magnitude)
                                        magnitude))
                     (unsigned-byte-p width magnitude))))))
  :rule-classes nil
  :hints (("Goal" :use
           ((:instance x64-division-bound-for-magnitudes
                       (magnitude (abs dividend)) (divisor (abs divisor))
                       (signed (eq op :idiv))
                       (negative (x64-quotient-negative-p dividend divisor))))
           :in-theory (e/d (x64-division-fits-p)
                           (x64-quotient-negative-p floor)))))

(local
 (defthm x64-floor-of-recombined-quotient-and-remainder
   (implies (and (posp d) (natp r) (< r d) (natp q))
            (equal (floor (+ (* d q) r) d) q))
   :hints (("Goal" :nonlinearp t
            :in-theory (disable x64-floor-below-limit)
            :use ((:instance x64-floor-below-limit (x (+ (* d q) r)) (limit q))
                  (:instance x64-floor-below-limit (x (+ (* d q) r)) (limit (1+ q))))))))

(local
 (defthm x64-mod-of-recombined-quotient-and-remainder
   (implies (and (posp d) (natp r) (< r d) (natp q))
            (equal (mod (+ (* d q) r) d) r))
   :hints (("Goal" :use ((:instance acl2::floor-mod-elim (x (+ (* d q) r)) (y d)))))))

(local
 (defthm x64-euclidean-division-unique
   (implies (and (posp d) (natp r) (< r d) (natp q)
                 (equal dividend (+ (* d q) r)))
            (and (equal (floor dividend d) q)
                 (equal (mod dividend d) r)))
   :rule-classes nil))

; The unsigned division loop gives the Euclidean quotient and remainder
; of the dividend represented by its high part and its low N bits.
(defthm x64-divide-bits-quotient-and-remainder
  (implies
   (and (natp n) (posp divisor) (natp quotient) (natp remainder)
        (< remainder divisor))
   (let ((dividend (+ (* (+ (* divisor quotient) remainder) (expt 2 n))
                      (bits-u n x))))
     (and (equal (mv-nth 0 (x64-divide-bits n x divisor quotient remainder))
                 (floor dividend divisor))
          (equal (mv-nth 1 (x64-divide-bits n x divisor quotient remainder))
                 (mod dividend divisor)))))
  :rule-classes nil
  :hints (("Goal" :use
           (x64-divide-bits-recombines x64-divide-bits-remainder-bounds
            (:instance x64-euclidean-division-unique
                       (d divisor)
                       (q (mv-nth 0 (x64-divide-bits n x divisor quotient remainder)))
                       (r (mv-nth 1 (x64-divide-bits n x divisor quotient remainder)))
                       (dividend (+ (* (+ (* divisor quotient) remainder) (expt 2 n))
                                    (bits-u n x))))))))
