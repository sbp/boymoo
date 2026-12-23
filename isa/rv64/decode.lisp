(in-package "BOYMOO-ISA")

(include-book "../bits/bits")

; An instruction is a proper list headed by its mnemonic as a keyword.
; Register operands are numbers from 0 through 31. The register forms
; use destination, first source and second source order. The immediate
; forms use destination, first source and signed immediate order, with
; an unsigned count in the immediate shift forms. Loads follow this
; order with the base as the first source. Stores and branches instead
; put the base or first source first, the second source next and the
; signed byte displacement last. LUI, AUIPC and JAL have a destination
; and a signed immediate. Upper immediates include their low twelve
; zero bits. Branch and jump displacements include their low zero bit.
; A fence has its mode, predecessor set and successor set in that
; order. ECALL and EBREAK have no operands.
;
; A one-element list can also indicate a refusal. The three refusal
; tags are :UNDEFINED, :UNSUPPORTED and :TRUNCATED.

; Extract the destination register field from WORD.
(defund rv64-rd (word)
  (declare (xargs :verify-guards t))
  (bits-field 7 5 word))

; Extract the first source register field from WORD.
(defund rv64-rs1 (word)
  (declare (xargs :verify-guards t))
  (bits-field 15 5 word))

; Extract the second source register field from WORD.
(defund rv64-rs2 (word)
  (declare (xargs :verify-guards t))
  (bits-field 20 5 word))

; Extract the three-bit function field that subdivides a major opcode.
(defund rv64-funct3 (word)
  (declare (xargs :verify-guards t))
  (bits-field 12 3 word))

; Extract the seven-bit function field of a register instruction.
(defund rv64-funct7 (word)
  (declare (xargs :verify-guards t))
  (bits-field 25 7 word))

; The RISC-V Instruction Set Manual, Volume I, "Base Instruction
; Formats" and "Immediate Encoding Variants" in RV32I Base Integer
; Instruction Set give the formats shared by RV32I and RV64I.

; Extract the signed twelve-bit immediate of the I format.
(defund rv64-i-imm (word)
  (declare (xargs :verify-guards t))
  (bits-s 12 (bits-field 20 12 word)))

; Extract the signed twelve-bit displacement of the S format.
(defund rv64-s-imm (word)
  (declare (xargs :verify-guards t))
  (bits-s 12 (+ (ash (bits-field 25 7 word) 5)
                (bits-field 7 5 word))))

; Extract the signed thirteen-bit byte displacement of the B format.
(defund rv64-b-imm (word)
  (declare (xargs :verify-guards t))
  (bits-s 13 (+ (ash (bits-bit 31 word) 12)
                (ash (bits-bit 7 word) 11)
                (ash (bits-field 25 6 word) 5)
                (ash (bits-field 8 4 word) 1))))

; Extract the signed thirty-two-bit immediate of the U format.
(defund rv64-u-imm (word)
  (declare (xargs :verify-guards t))
  (bits-s 32 (ash (bits-field 12 20 word) 12)))

; Extract the signed twenty-one-bit byte displacement of the J format.
(defund rv64-j-imm (word)
  (declare (xargs :verify-guards t))
  (bits-s 21 (+ (ash (bits-bit 31 word) 20)
                (ash (bits-field 12 8 word) 12)
                (ash (bits-bit 20 word) 11)
                (ash (bits-field 21 10 word) 1))))

; Form an immediate instruction with the indicated mnemonic and immediate.
; A missing mnemonic indicates a form outside the model.
(defund rv64-i-form (mnemonic word immediate)
  (declare (xargs :verify-guards t))
  (if mnemonic
      (list mnemonic (rv64-rd word) (rv64-rs1 word) immediate)
    '(:unsupported)))

; Form a register instruction with the indicated mnemonic.
; A missing mnemonic indicates a form outside the model.
(defund rv64-r-form (mnemonic word)
  (declare (xargs :verify-guards t))
  (if mnemonic
      (list mnemonic (rv64-rd word) (rv64-rs1 word) (rv64-rs2 word))
    '(:unsupported)))

; Decode an RV64I load. Volume I describes the forms in "Load and Store
; Instructions" under RV32I and RV64I Base Integer Instruction Set.
(defund rv64-decode-load (word)
  (declare (xargs :verify-guards t))
  (rv64-i-form (case (rv64-funct3 word)
                 (0 :lb)
                 (1 :lh)
                 (2 :lw)
                 (3 :ld)
                 (4 :lbu)
                 (5 :lhu)
                 (6 :lwu)
                 (otherwise nil))
               word (rv64-i-imm word)))

; Decode an RV64I store. The register carrying the value is the second
; source. Volume I specifies the forms in "Load and Store Instructions".
(defund rv64-decode-store (word)
  (declare (xargs :verify-guards t))
  (let ((mnemonic (case (rv64-funct3 word)
                    (0 :sb)
                    (1 :sh)
                    (2 :sw)
                    (3 :sd)
                    (otherwise nil))))
    (if mnemonic
        (list mnemonic (rv64-rs1 word) (rv64-rs2 word) (rv64-s-imm word))
      '(:unsupported))))

; Decode a conditional branch. Volume I specifies the tests in
; "Conditional Branches" under RV32I Base Integer Instruction Set.
(defund rv64-decode-branch (word)
  (declare (xargs :verify-guards t))
  (let ((mnemonic (case (rv64-funct3 word)
                    (0 :beq)
                    (1 :bne)
                    (4 :blt)
                    (5 :bge)
                    (6 :bltu)
                    (7 :bgeu)
                    (otherwise nil))))
    (if mnemonic
        (list mnemonic (rv64-rs1 word) (rv64-rs2 word) (rv64-b-imm word))
      '(:unsupported))))

; Decode an arithmetic instruction with a twelve-bit immediate or a
; six-bit shift count. Volume I specifies these forms in "Integer
; Register-Immediate Instructions" under RV64I and RV32I.
(defund rv64-decode-op-imm (word)
  (declare (xargs :verify-guards t))
  (let* ((funct3 (rv64-funct3 word))
         (mnemonic (case funct3
                     (0 :addi)
                     (1 (if (equal (bits-field 26 6 word) 0) :slli nil))
                     (2 :slti)
                     (3 :sltiu)
                     (4 :xori)
                     (5 (case (bits-field 26 6 word)
                          (0 :srli)
                          (#x10 :srai)
                          (otherwise nil)))
                     (6 :ori)
                     (7 :andi)
                     (otherwise nil)))
         (immediate (if (or (equal funct3 1) (equal funct3 5))
                        (bits-field 20 6 word)
                      (rv64-i-imm word))))
    (rv64-i-form mnemonic word immediate)))

; Decode an immediate instruction on a thirty-two-bit value. Volume I,
; "Integer Register-Immediate Instructions", gives the five-bit counts
; and reserves shift encodings that set the next bit.
(defund rv64-decode-op-imm-32 (word)
  (declare (xargs :verify-guards t))
  (case (rv64-funct3 word)
    (0 (rv64-i-form :addiw word (rv64-i-imm word)))
    (1 (rv64-i-form (if (equal (rv64-funct7 word) 0) :slliw nil)
                    word (bits-field 20 5 word)))
    (5 (rv64-i-form (case (rv64-funct7 word)
                      (0 :srliw)
                      (#x20 :sraiw)
                      (otherwise nil))
                    word (bits-field 20 5 word)))
    (otherwise '(:unsupported))))

; Decode a register instruction on sixty-four-bit values. Volume I specifies
; the base forms in "Integer Register-Register Operations" and the
; multiplication forms in "Zmmul Extension for Integer Multiplication".
(defund rv64-decode-op (word)
  (declare (xargs :verify-guards t))
  (let* ((funct3 (rv64-funct3 word))
         (mnemonic (case (rv64-funct7 word)
                     (0 (case funct3
                          (0 :add)
                          (1 :sll)
                          (2 :slt)
                          (3 :sltu)
                          (4 :xor)
                          (5 :srl)
                          (6 :or)
                          (7 :and)
                          (otherwise nil)))
                     (#x20 (case funct3
                             (0 :sub)
                             (5 :sra)
                             (otherwise nil)))
                     (1 (case funct3
                          (0 :mul)
                          (1 :mulh)
                          (2 :mulhsu)
                          (3 :mulhu)
                          (otherwise nil)))
                     (otherwise nil))))
    (rv64-r-form mnemonic word)))

; Decode a register instruction on thirty-two-bit values. Volume I specifies
; the base forms in "Integer Register-Register Operations" under RV64I
; and MULW in "Zmmul Extension for Integer Multiplication".
(defund rv64-decode-op-32 (word)
  (declare (xargs :verify-guards t))
  (let* ((funct3 (rv64-funct3 word))
         (mnemonic (case (rv64-funct7 word)
                     (0 (case funct3
                          (0 :addw)
                          (1 :sllw)
                          (5 :srlw)
                          (otherwise nil)))
                     (#x20 (case funct3
                             (0 :subw)
                             (5 :sraw)
                             (otherwise nil)))
                     (1 (if (equal funct3 0) :mulw nil))
                     (otherwise nil))))
    (rv64-r-form mnemonic word)))

; Decode an RV64I fence. Volume I, "Memory Ordering Instructions", specifies
; the mode and the two sets of device input, device output, memory read
; and memory write. The base ISA ignores the register fields and
; treats reserved configurations as normal fences. The raw mode is
; retained in the result. FENCE.TSO has mode 8 with both sets equal to 3.
(defund rv64-decode-fence (word)
  (declare (xargs :verify-guards t))
  (if (equal (rv64-funct3 word) 0)
      (list :fence (bits-field 28 4 word) (bits-field 24 4 word)
            (bits-field 20 4 word))
    '(:unsupported)))

; Decode an environment call or breakpoint. Volume I specifies the complete
; encodings in "Environment Call and Breakpoints" under RV32I.
(defund rv64-decode-system (word)
  (declare (xargs :verify-guards t))
  (case word
    (#x00000073 '(:ecall))
    (#x00100073 '(:ebreak))
    (otherwise '(:unsupported))))

; Decode an RV64I or Zmmul instruction from an unsigned thirty-two-bit word.
; Volume I, "Instruction Length Encoding", marks the all-zero initial
; parcel and the all-ones word illegal for this instruction length.
; Opcode assignments are in "RV32/64G Instruction Set Listings".
(defund rv64-decode-word (word)
  (declare (xargs :verify-guards t))
  (if (and (natp word) (< word #x100000000))
      (case (bits-u 7 word)
        (#x03 (rv64-decode-load word))
        (#x0f (rv64-decode-fence word))
        (#x13 (rv64-decode-op-imm word))
        (#x17 (list :auipc (rv64-rd word) (rv64-u-imm word)))
        (#x1b (rv64-decode-op-imm-32 word))
        (#x23 (rv64-decode-store word))
        (#x33 (rv64-decode-op word))
        (#x37 (list :lui (rv64-rd word) (rv64-u-imm word)))
        (#x3b (rv64-decode-op-32 word))
        (#x63 (rv64-decode-branch word))
        (#x67 (rv64-i-form (if (equal (rv64-funct3 word) 0) :jalr nil)
                           word (rv64-i-imm word)))
        (#x6f (list :jal (rv64-rd word) (rv64-j-imm word)))
        (#x73 (rv64-decode-system word))
        (otherwise
         (if (or (equal (bits-u 16 word) 0) (equal word #xffffffff))
             '(:undefined)
           '(:unsupported))))
    '(:undefined)))

; Test whether X is an octet.
(defund rv64-octetp (x)
  (declare (xargs :verify-guards t))
  (and (natp x) (< x 256)))

; Decode the first four octets in BYTES, least significant first. A
; proper list with fewer than four elements is truncated.
(defund rv64-decode (bytes)
  (declare (xargs :verify-guards t))
  (if (and (consp bytes) (consp (cdr bytes))
           (consp (cddr bytes)) (consp (cdddr bytes)))
      (let ((byte0 (car bytes))
            (byte1 (cadr bytes))
            (byte2 (caddr bytes))
            (byte3 (cadddr bytes)))
        (if (and (rv64-octetp byte0) (rv64-octetp byte1)
                 (rv64-octetp byte2) (rv64-octetp byte3))
            (rv64-decode-word (bits-le-value (list byte0 byte1 byte2 byte3)))
          '(:undefined)))
    (if (true-listp bytes) '(:truncated) '(:undefined))))

; Test whether X can be stored in WIDTH unsigned bits.
(defund rv64-unsigned-operand-p (width x)
  (declare (xargs :verify-guards t))
  (equal x (bits-u width x)))

; Test whether X can be stored in WIDTH signed bits in two's complement.
(defund rv64-signed-operand-p (width x)
  (declare (xargs :verify-guards t))
  (equal x (bits-s width x)))

; Test whether INSTRUCTION belongs to the represented instruction syntax.
; Refusals are separate results. The tests include the low zeros of
; upper immediates and of branch and jump displacements.
(defund rv64-instruction-p (instruction)
  (declare (xargs :verify-guards t))
  (and (consp instruction)
       (true-listp instruction)
       (let ((mnemonic (car instruction))
             (first (cadr instruction))
             (second (caddr instruction))
             (third (cadddr instruction))
             (length (len instruction)))
         (case mnemonic
           ((:ecall :ebreak) (equal length 1))
           ((:lui :auipc)
            (and (equal length 3)
                 (rv64-unsigned-operand-p 5 first)
                 (rv64-signed-operand-p 32 second)
                 (equal (bits-u 12 second) 0)))
           (:jal
            (and (equal length 3)
                 (rv64-unsigned-operand-p 5 first)
                 (rv64-signed-operand-p 21 second)
                 (equal (bits-u 1 second) 0)))
           (:fence
            (and (equal length 4)
                 (rv64-unsigned-operand-p 4 first)
                 (rv64-unsigned-operand-p 4 second)
                 (rv64-unsigned-operand-p 4 third)))
           (otherwise
            (and (equal length 4)
                 (rv64-unsigned-operand-p 5 first)
                 (rv64-unsigned-operand-p 5 second)
                 (case mnemonic
                   ((:beq :bne :blt :bge :bltu :bgeu)
                    (and (rv64-signed-operand-p 13 third)
                         (equal (bits-u 1 third) 0)))
                   ((:jalr :lb :lh :lw :ld :lbu :lhu :lwu :sb :sh :sw :sd
                     :addi :slti :sltiu :xori :ori :andi :addiw)
                    (rv64-signed-operand-p 12 third))
                   ((:slli :srli :srai) (rv64-unsigned-operand-p 6 third))
                   ((:slliw :srliw :sraiw :add :sub :sll :slt :sltu :xor
                     :srl :sra :or :and :addw :subw :sllw :srlw :sraw
                     :mul :mulh :mulhsu :mulhu :mulw)
                    (rv64-unsigned-operand-p 5 third))
                   (otherwise nil))))))))

(local (include-book "ihs/logops-lemmas" :dir :system))

(local
 (defthm rv64-octetp-is-unsigned-byte-p
   (equal (rv64-octetp x) (unsigned-byte-p 8 x))
   :hints (("Goal" :in-theory (enable rv64-octetp unsigned-byte-p)))))

(defthm rv64-decode-when-short
  (implies (and (true-listp bytes) (< (len (double-rewrite bytes)) 4))
           (equal (rv64-decode bytes) '(:truncated)))
  :hints (("Goal" :in-theory (enable rv64-decode))))

(defthm rv64-decode-of-four-octets
  (implies (and (unsigned-byte-p 8 first) (unsigned-byte-p 8 second)
                (unsigned-byte-p 8 third) (unsigned-byte-p 8 fourth))
           (equal (rv64-decode (list* first second third fourth suffix))
                  (rv64-decode-word (bits-le-value (list first second third fourth)))))
  :hints (("Goal" :in-theory (enable rv64-decode))))

(defthmd rv64-decode-is-decode-word
  (implies (and (acl2::unsigned-byte-listp 8 bytes) (equal (len (double-rewrite bytes)) 4))
           (equal (rv64-decode bytes) (rv64-decode-word (bits-le-value bytes))))
  :hints (("Goal" :in-theory (enable rv64-decode acl2::unsigned-byte-listp)
           :cases ((consp bytes) (consp (cdr bytes))
                   (consp (cddr bytes)) (consp (cdddr bytes))))))

(defthm rv64-decode-of-bits-le-bytes
  (equal (rv64-decode (bits-le-bytes 4 word))
         (rv64-decode-word (bits-u 32 word)))
  :hints (("Goal" :in-theory (enable rv64-decode-is-decode-word))))

(local (include-book "arithmetic-5/top" :dir :system))

(local
 (defthm rv64-unsigned-operand-of-bits-field
   (implies (and (natp width) (<= (nfix field-width) width))
            (rv64-unsigned-operand-p width (bits-field start field-width word)))
   :hints (("Goal" :in-theory (enable rv64-unsigned-operand-p)))))

(local
 (defthm rv64-signed-operand-of-bits-s
   (implies (posp width)
            (rv64-signed-operand-p width (bits-s width x)))
   :hints (("Goal" :in-theory (enable rv64-signed-operand-p)))))

(local
 (defthm rv64-immediate-low-zeros
   (and (equal (bits-u 1 (rv64-b-imm word)) 0)
        (equal (bits-u 1 (rv64-j-imm word)) 0)
        (equal (bits-u 12 (rv64-u-imm word)) 0))
   :hints (("Goal" :in-theory (enable rv64-b-imm rv64-j-imm rv64-u-imm))
           (and stable-under-simplificationp
                '(:in-theory (enable bits-u-is-mod ash))))))

(local
 (defthm rv64-signed-immediates
   (and (rv64-signed-operand-p 12 (rv64-i-imm word))
        (rv64-signed-operand-p 12 (rv64-s-imm word))
        (rv64-signed-operand-p 13 (rv64-b-imm word))
        (rv64-signed-operand-p 21 (rv64-j-imm word))
        (rv64-signed-operand-p 32 (rv64-u-imm word)))
   :hints (("Goal" :in-theory (enable rv64-i-imm rv64-s-imm rv64-b-imm
                                      rv64-j-imm rv64-u-imm)))))

(defthm rv64-decode-word-when-outside-width
  (implies (not (unsigned-byte-p 32 word))
           (equal (rv64-decode-word word) '(:undefined)))
  :hints (("Goal" :in-theory (enable rv64-decode-word unsigned-byte-p))))

(defthm rv64-decode-word-result
  (or (rv64-instruction-p (rv64-decode-word word))
      (equal (rv64-decode-word word) '(:undefined))
      (equal (rv64-decode-word word) '(:unsupported)))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (enable rv64-decode-word rv64-instruction-p
                              rv64-decode-op rv64-decode-op-32
                              rv64-decode-op-imm rv64-decode-op-imm-32
                              rv64-decode-load rv64-decode-store
                              rv64-decode-branch rv64-decode-system rv64-decode-fence
                              rv64-i-form rv64-r-form rv64-rd rv64-rs1 rv64-rs2))))

(defthm rv64-decode-result
  (or (rv64-instruction-p (rv64-decode bytes))
      (equal (rv64-decode bytes) '(:undefined))
      (equal (rv64-decode bytes) '(:unsupported))
      (equal (rv64-decode bytes) '(:truncated)))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (enable rv64-decode)
           :use ((:instance rv64-decode-word-result
                            (word (bits-le-value
                                   (list (car bytes) (cadr bytes)
                                         (caddr bytes) (cadddr bytes)))))))))

; Concatenate width and value pairs below HIGH, least significant first.
(defmacro rv64-concatenate-fields (combine high &rest fields)
  (if (consp fields)
      `(,combine ,(caar fields) ,(cadar fields)
                 (rv64-concatenate-fields ,combine ,high ,@(cdr fields)))
    high))

; Pack an encoding in a theorem statement with ACL2's field operation.
(defmacro rv64-encoding (&rest fields)
  `(rv64-concatenate-fields acl2::logapp 0 ,@fields))

(local (in-theory (disable loghead logtail acl2::logapp unsigned-byte-p
                           acl2::associativity-of-logapp acl2::logapp-0)))

(local
 (defthm rv64-natp-of-logapp
   (implies (natp high)
            (natp (acl2::logapp width low high)))
   :rule-classes :type-prescription
   :hints (("Goal" :in-theory (enable acl2::logapp)))))

(local
 (defthm rv64-logapp-below-word-limit
   (implies (unsigned-byte-p 32 (acl2::logapp width low high))
            (< (acl2::logapp width low high) #x100000000))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

(local
 (defthm rv64-bits-u-of-logapp
   (implies (and (natp width) (natp low-width) (<= width low-width)
                 (integerp low) (integerp high))
            (equal (bits-u width (acl2::logapp low-width low high))
                   (bits-u width low)))
   :hints (("Goal" :in-theory (enable bits-u-is-loghead)))))

(local
 (defthm rv64-bits-field-past-logapp
   (implies (and (natp start) (natp low-width) (<= low-width start)
                 (integerp low) (integerp high))
            (equal (bits-field start width (acl2::logapp low-width low high))
                   (bits-field (- start low-width) width high)))
   :hints (("Goal" :in-theory (enable bits-field-is-loghead-of-logtail)))))

; State a register-format decoding theorem with arbitrary register operands.
(defmacro rv64-def-r-decode (name mnemonic opcode funct3 funct7)
  `(defthmd ,name
     (implies (and (unsigned-byte-p 5 rd) (unsigned-byte-p 5 rs1)
                   (unsigned-byte-p 5 rs2))
              (equal (rv64-decode-word
                      (rv64-concatenate-fields acl2::logapp ,funct7
                        (7 ,opcode) (5 rd) (3 ,funct3) (5 rs1) (5 rs2)))
                     (list ,mnemonic rd rs1 rs2)))
     :hints (("Goal"
              :in-theory (enable rv64-decode-word rv64-decode-op rv64-decode-op-32
                                 rv64-funct3 rv64-funct7 rv64-r-form
                                 rv64-rd rv64-rs1 rv64-rs2)))))

(rv64-def-r-decode rv64-decode-add :add #x33 0 0)
(rv64-def-r-decode rv64-decode-sub :sub #x33 0 #x20)
(rv64-def-r-decode rv64-decode-sll :sll #x33 1 0)
(rv64-def-r-decode rv64-decode-slt :slt #x33 2 0)
(rv64-def-r-decode rv64-decode-sltu :sltu #x33 3 0)
(rv64-def-r-decode rv64-decode-xor :xor #x33 4 0)
(rv64-def-r-decode rv64-decode-srl :srl #x33 5 0)
(rv64-def-r-decode rv64-decode-sra :sra #x33 5 #x20)
(rv64-def-r-decode rv64-decode-or :or #x33 6 0)
(rv64-def-r-decode rv64-decode-and :and #x33 7 0)
(rv64-def-r-decode rv64-decode-addw :addw #x3b 0 0)
(rv64-def-r-decode rv64-decode-subw :subw #x3b 0 #x20)
(rv64-def-r-decode rv64-decode-sllw :sllw #x3b 1 0)
(rv64-def-r-decode rv64-decode-srlw :srlw #x3b 5 0)
(rv64-def-r-decode rv64-decode-sraw :sraw #x3b 5 #x20)
(rv64-def-r-decode rv64-decode-mul :mul #x33 0 1)
(rv64-def-r-decode rv64-decode-mulh :mulh #x33 1 1)
(rv64-def-r-decode rv64-decode-mulhsu :mulhsu #x33 2 1)
(rv64-def-r-decode rv64-decode-mulhu :mulhu #x33 3 1)
(rv64-def-r-decode rv64-decode-mulw :mulw #x3b 0 1)

; State an immediate-format decoding theorem for a signed twelve-bit operand.
(defmacro rv64-def-i-decode (name mnemonic opcode funct3)
  `(defthmd ,name
     (implies (and (unsigned-byte-p 5 rd) (unsigned-byte-p 5 rs1)
                   (signed-byte-p 12 immediate))
              (equal (rv64-decode-word
                      (rv64-encoding (7 ,opcode) (5 rd) (3 ,funct3)
                                     (5 rs1) (12 immediate)))
                     (list ,mnemonic rd rs1 immediate)))
     :hints (("Goal"
              :in-theory (enable rv64-decode-word rv64-decode-load
                                 rv64-decode-op-imm rv64-decode-op-imm-32
                                 rv64-funct3 rv64-i-form rv64-i-imm
                                 rv64-rd rv64-rs1)))))

(rv64-def-i-decode rv64-decode-lb :lb #x03 0)
(rv64-def-i-decode rv64-decode-lh :lh #x03 1)
(rv64-def-i-decode rv64-decode-lw :lw #x03 2)
(rv64-def-i-decode rv64-decode-ld :ld #x03 3)
(rv64-def-i-decode rv64-decode-lbu :lbu #x03 4)
(rv64-def-i-decode rv64-decode-lhu :lhu #x03 5)
(rv64-def-i-decode rv64-decode-lwu :lwu #x03 6)
(rv64-def-i-decode rv64-decode-addi :addi #x13 0)
(rv64-def-i-decode rv64-decode-slti :slti #x13 2)
(rv64-def-i-decode rv64-decode-sltiu :sltiu #x13 3)
(rv64-def-i-decode rv64-decode-xori :xori #x13 4)
(rv64-def-i-decode rv64-decode-ori :ori #x13 6)
(rv64-def-i-decode rv64-decode-andi :andi #x13 7)
(rv64-def-i-decode rv64-decode-addiw :addiw #x1b 0)
(rv64-def-i-decode rv64-decode-jalr :jalr #x67 0)

; State an immediate shift decoding theorem for a five-bit or six-bit count.
(defmacro rv64-def-shift-decode (name mnemonic opcode funct3 width function)
  `(defthmd ,name
     (implies (and (unsigned-byte-p 5 rd) (unsigned-byte-p 5 rs1)
                   (unsigned-byte-p ,width count))
              (equal (rv64-decode-word
                      (rv64-concatenate-fields acl2::logapp ,function
                        (7 ,opcode) (5 rd) (3 ,funct3) (5 rs1) (,width count)))
                     (list ,mnemonic rd rs1 count)))
     :hints (("Goal"
              :in-theory (enable rv64-decode-word rv64-decode-op-imm
                                 rv64-decode-op-imm-32 rv64-funct3 rv64-funct7
                                 rv64-i-form rv64-rd rv64-rs1)))))

(rv64-def-shift-decode rv64-decode-slli :slli #x13 1 6 0)
(rv64-def-shift-decode rv64-decode-srli :srli #x13 5 6 0)
(rv64-def-shift-decode rv64-decode-srai :srai #x13 5 6 #x10)
(rv64-def-shift-decode rv64-decode-slliw :slliw #x1b 1 5 0)
(rv64-def-shift-decode rv64-decode-srliw :srliw #x1b 5 5 0)
(rv64-def-shift-decode rv64-decode-sraiw :sraiw #x1b 5 5 #x20)

(local
 (defthm rv64-upper-fields-value
   (implies (equal (bits-u 12 immediate) 0)
            (equal (ash (bits-field 12 20 immediate) 12)
                   (bits-u 32 immediate)))
   :hints (("Goal" :in-theory (enable ash)
            :use ((:instance bits-u-split (lo 12) (w 20) (x immediate)))))))

; State an upper-format decoding theorem for the signed, aligned immediate.
(defmacro rv64-def-u-decode (name mnemonic opcode)
  `(defthmd ,name
     (implies (and (unsigned-byte-p 5 rd) (signed-byte-p 32 immediate)
                   (equal (bits-u 12 immediate) 0))
              (equal (rv64-decode-word
                      (rv64-encoding (7 ,opcode) (5 rd)
                                     (20 (bits-field 12 20 immediate))))
                     (list ,mnemonic rd immediate)))
     :hints (("Goal"
              :in-theory (e/d (rv64-decode-word rv64-rd rv64-u-imm)
                              (ash acl2::ash-to-floor))))))

(rv64-def-u-decode rv64-decode-lui :lui #x37)
(rv64-def-u-decode rv64-decode-auipc :auipc #x17)

; The split fields reconstruct the low bits of each byte displacement.
(local (in-theory (disable acl2::|(+ y x)| acl2::|(+ y (+ x z))|
                           acl2::commutativity-2-of-+)))
(local
 (defthm rv64-store-fields-value
   (equal (+ (ash (bits-field 5 7 displacement) 5) (bits-u 5 displacement))
          (bits-u 12 displacement))
   :hints (("Goal" :in-theory (enable ash)
            :use ((:instance bits-u-split (lo 5) (w 7) (x displacement)))))))

(local
 (defthm rv64-branch-fields-value
   (implies (equal (bits-u 1 displacement) 0)
            (equal (+ (ash (bits-field 1 4 displacement) 1)
                      (ash (bits-field 5 6 displacement) 5)
                      (ash (bits-field 11 1 displacement) 11)
                      (ash (bits-field 12 1 displacement) 12))
                   (bits-u 13 displacement)))
   :hints (("Goal" :in-theory (enable ash)
            :use ((:instance bits-u-split (lo 1) (w 4) (x displacement))
                  (:instance bits-u-split (lo 5) (w 6) (x displacement))
                  (:instance bits-u-split (lo 11) (w 1) (x displacement))
                  (:instance bits-u-split (lo 12) (w 1) (x displacement)))))))

(local
 (defthm rv64-jump-fields-value
   (implies (equal (bits-u 1 displacement) 0)
            (equal (+ (ash (bits-field 1 10 displacement) 1)
                      (ash (bits-field 11 1 displacement) 11)
                      (ash (bits-field 12 8 displacement) 12)
                      (ash (bits-field 20 1 displacement) 20))
                   (bits-u 21 displacement)))
   :hints (("Goal" :in-theory (enable ash)
            :use ((:instance bits-u-split (lo 1) (w 10) (x displacement))
                  (:instance bits-u-split (lo 11) (w 1) (x displacement))
                  (:instance bits-u-split (lo 12) (w 8) (x displacement))
                  (:instance bits-u-split (lo 20) (w 1) (x displacement)))))))

(local (in-theory (e/d (acl2::|(+ y x)| acl2::|(+ y (+ x z))|
                        acl2::commutativity-2-of-+)
                       (ash acl2::ash-to-floor))))

; State a store decoding theorem for a signed twelve-bit displacement.
(defmacro rv64-def-s-decode (name mnemonic funct3)
  `(defthmd ,name
     (implies (and (unsigned-byte-p 5 rs1) (unsigned-byte-p 5 rs2)
                   (signed-byte-p 12 displacement))
              (equal (rv64-decode-word
                      (rv64-encoding (7 #x23) (5 (bits-u 5 displacement))
                                     (3 ,funct3) (5 rs1) (5 rs2)
                                     (7 (bits-field 5 7 displacement))))
                     (list ,mnemonic rs1 rs2 displacement)))
     :hints (("Goal"
              :in-theory (enable rv64-decode-word rv64-decode-store
                                 rv64-rs1 rv64-rs2 rv64-funct3 rv64-s-imm)))))

(rv64-def-s-decode rv64-decode-sb :sb 0)
(rv64-def-s-decode rv64-decode-sh :sh 1)
(rv64-def-s-decode rv64-decode-sw :sw 2)
(rv64-def-s-decode rv64-decode-sd :sd 3)

; State a branch decoding theorem for an even signed thirteen-bit displacement.
(defmacro rv64-def-b-decode (name mnemonic funct3)
  `(defthmd ,name
     (implies (and (unsigned-byte-p 5 rs1) (unsigned-byte-p 5 rs2)
                   (signed-byte-p 13 displacement)
                   (equal (bits-u 1 displacement) 0))
              (equal (rv64-decode-word
                      (rv64-encoding (7 #x63) (1 (bits-field 11 1 displacement))
                                     (4 (bits-field 1 4 displacement))
                                     (3 ,funct3) (5 rs1) (5 rs2)
                                     (6 (bits-field 5 6 displacement))
                                     (1 (bits-field 12 1 displacement))))
                     (list ,mnemonic rs1 rs2 displacement)))
     :hints (("Goal"
              :in-theory (enable rv64-decode-word rv64-decode-branch
                                 rv64-rs1 rv64-rs2 rv64-funct3 rv64-b-imm bits-bit)))))

(rv64-def-b-decode rv64-decode-beq :beq 0)
(rv64-def-b-decode rv64-decode-bne :bne 1)
(rv64-def-b-decode rv64-decode-blt :blt 4)
(rv64-def-b-decode rv64-decode-bge :bge 5)
(rv64-def-b-decode rv64-decode-bltu :bltu 6)
(rv64-def-b-decode rv64-decode-bgeu :bgeu 7)

(defthmd rv64-decode-jal
  (implies (and (unsigned-byte-p 5 rd) (signed-byte-p 21 displacement)
                (equal (bits-u 1 displacement) 0))
           (equal (rv64-decode-word
                   (rv64-encoding (7 #x6f) (5 rd) (8 (bits-field 12 8 displacement))
                                  (1 (bits-field 11 1 displacement))
                                  (10 (bits-field 1 10 displacement))
                                  (1 (bits-field 20 1 displacement))))
                  (list :jal rd displacement)))
  :hints (("Goal" :in-theory (enable rv64-decode-word rv64-rd rv64-j-imm bits-bit))))

(defthmd rv64-decode-fence-fields
  (implies (and (integerp rd) (integerp rs1)
                (unsigned-byte-p 4 mode) (unsigned-byte-p 4 pred)
                (unsigned-byte-p 4 succ))
           (equal (rv64-decode-word
                   (rv64-encoding (7 #x0f) (5 rd) (3 0) (5 rs1)
                                  (4 succ) (4 pred) (4 mode)))
                  (list :fence mode pred succ)))
  :hints (("Goal" :in-theory (enable rv64-decode-word rv64-decode-fence rv64-funct3))))

(defthmd rv64-decode-fence-tso
  (equal (rv64-decode-word #x8330000f) '(:fence 8 3 3)))

(defthmd rv64-decode-ecall
  (equal (rv64-decode-word #x00000073) '(:ecall)))

(defthmd rv64-decode-ebreak
  (equal (rv64-decode-word #x00100073) '(:ebreak)))

; Place the low WIDTH bits of LOW before the bits of HIGH.
(defund rv64-pack-field (width low high)
  (declare (xargs :verify-guards t))
  (+ (bits-u width low) (ash (ifix high) (nfix width))))

; Assemble the fields of an R-format instruction.
(defund rv64-encode-r (opcode funct3 funct7 rd rs1 rs2)
  (declare (xargs :verify-guards t))
  (rv64-concatenate-fields rv64-pack-field (bits-u 7 funct7)
    (7 opcode) (5 rd) (3 funct3) (5 rs1) (5 rs2)))

; Assemble the fields of an I-format instruction.
(defund rv64-encode-i (opcode funct3 rd rs1 immediate)
  (declare (xargs :verify-guards t))
  (rv64-concatenate-fields rv64-pack-field 0
    (7 opcode) (5 rd) (3 funct3) (5 rs1) (12 immediate)))

; Assemble an immediate shift with COUNT-WIDTH bits of shift count.
(defund rv64-encode-shift (opcode funct3 function count-width rd rs1 amount)
  (declare (xargs :verify-guards t))
  (rv64-concatenate-fields rv64-pack-field (bits-u (- 12 (nfix count-width)) function)
    (7 opcode) (5 rd) (3 funct3) (5 rs1) (count-width amount)))

; Assemble the split displacement of an S-format instruction.
(defund rv64-encode-s (funct3 rs1 rs2 displacement)
  (declare (xargs :verify-guards t))
  (rv64-concatenate-fields rv64-pack-field 0
    (7 #x23) (5 (bits-u 5 displacement)) (3 funct3) (5 rs1) (5 rs2)
    (7 (bits-field 5 7 displacement))))

; Assemble the split displacement of a B-format instruction.
(defund rv64-encode-b (funct3 rs1 rs2 displacement)
  (declare (xargs :verify-guards t))
  (rv64-concatenate-fields rv64-pack-field 0
    (7 #x63) (1 (bits-field 11 1 displacement))
    (4 (bits-field 1 4 displacement)) (3 funct3) (5 rs1) (5 rs2)
    (6 (bits-field 5 6 displacement)) (1 (bits-field 12 1 displacement))))

; Assemble a U-format instruction from its signed, aligned immediate.
(defund rv64-encode-u (opcode rd immediate)
  (declare (xargs :verify-guards t))
  (rv64-concatenate-fields rv64-pack-field 0
    (7 opcode) (5 rd) (20 (bits-field 12 20 immediate))))

; Assemble the split displacement of a J-format instruction.
(defund rv64-encode-j (rd displacement)
  (declare (xargs :verify-guards t))
  (rv64-concatenate-fields rv64-pack-field 0
    (7 #x6f) (5 rd) (8 (bits-field 12 8 displacement))
    (1 (bits-field 11 1 displacement)) (10 (bits-field 1 10 displacement))
    (1 (bits-field 20 1 displacement))))

; Encode the operands of a recognized instruction mnemonic.
(defund rv64-encode-operands (mnemonic first second third)
  (declare (xargs :verify-guards t))
  (case mnemonic
    (:lui (rv64-encode-u #x37 first second))
    (:auipc (rv64-encode-u #x17 first second))
    (:jal (rv64-encode-j first second))
    (:jalr (rv64-encode-i #x67 0 first second third))
    (:beq (rv64-encode-b 0 first second third))
    (:bne (rv64-encode-b 1 first second third))
    (:blt (rv64-encode-b 4 first second third))
    (:bge (rv64-encode-b 5 first second third))
    (:bltu (rv64-encode-b 6 first second third))
    (:bgeu (rv64-encode-b 7 first second third))
    (:lb (rv64-encode-i #x03 0 first second third))
    (:lh (rv64-encode-i #x03 1 first second third))
    (:lw (rv64-encode-i #x03 2 first second third))
    (:ld (rv64-encode-i #x03 3 first second third))
    (:lbu (rv64-encode-i #x03 4 first second third))
    (:lhu (rv64-encode-i #x03 5 first second third))
    (:lwu (rv64-encode-i #x03 6 first second third))
    (:sb (rv64-encode-s 0 first second third))
    (:sh (rv64-encode-s 1 first second third))
    (:sw (rv64-encode-s 2 first second third))
    (:sd (rv64-encode-s 3 first second third))
    (:addi (rv64-encode-i #x13 0 first second third))
    (:slti (rv64-encode-i #x13 2 first second third))
    (:sltiu (rv64-encode-i #x13 3 first second third))
    (:xori (rv64-encode-i #x13 4 first second third))
    (:ori (rv64-encode-i #x13 6 first second third))
    (:andi (rv64-encode-i #x13 7 first second third))
    (:addiw (rv64-encode-i #x1b 0 first second third))
    (:slli (rv64-encode-shift #x13 1 0 6 first second third))
    (:srli (rv64-encode-shift #x13 5 0 6 first second third))
    (:srai (rv64-encode-shift #x13 5 #x10 6 first second third))
    (:slliw (rv64-encode-shift #x1b 1 0 5 first second third))
    (:srliw (rv64-encode-shift #x1b 5 0 5 first second third))
    (:sraiw (rv64-encode-shift #x1b 5 #x20 5 first second third))
    (:add (rv64-encode-r #x33 0 0 first second third))
    (:sub (rv64-encode-r #x33 0 #x20 first second third))
    (:sll (rv64-encode-r #x33 1 0 first second third))
    (:slt (rv64-encode-r #x33 2 0 first second third))
    (:sltu (rv64-encode-r #x33 3 0 first second third))
    (:xor (rv64-encode-r #x33 4 0 first second third))
    (:srl (rv64-encode-r #x33 5 0 first second third))
    (:sra (rv64-encode-r #x33 5 #x20 first second third))
    (:or (rv64-encode-r #x33 6 0 first second third))
    (:and (rv64-encode-r #x33 7 0 first second third))
    (:addw (rv64-encode-r #x3b 0 0 first second third))
    (:subw (rv64-encode-r #x3b 0 #x20 first second third))
    (:sllw (rv64-encode-r #x3b 1 0 first second third))
    (:srlw (rv64-encode-r #x3b 5 0 first second third))
    (:sraw (rv64-encode-r #x3b 5 #x20 first second third))
    (:mul (rv64-encode-r #x33 0 1 first second third))
    (:mulh (rv64-encode-r #x33 1 1 first second third))
    (:mulhsu (rv64-encode-r #x33 2 1 first second third))
    (:mulhu (rv64-encode-r #x33 3 1 first second third))
    (:mulw (rv64-encode-r #x3b 0 1 first second third))
    (:fence (rv64-concatenate-fields rv64-pack-field 0
              (7 #x0f) (5 0) (3 0) (5 0) (4 third) (4 second) (4 first)))
    (:ecall #x00000073)
    (:ebreak #x00100073)
    (otherwise nil)))

; Return a word for INSTRUCTION or NIL for an invalid instruction.
; FENCE emits zero in its ignored register fields.
(defund rv64-encode-word (instruction)
  (declare (xargs :verify-guards t
                  :guard-hints (("Goal" :in-theory (enable rv64-instruction-p)))))
  (if (rv64-instruction-p instruction)
      (rv64-encode-operands (car instruction) (cadr instruction)
                           (caddr instruction) (cadddr instruction))
    nil))

(defthmd rv64-pack-field-is-logapp
  (equal (rv64-pack-field width low high) (acl2::logapp width low high))
  :hints (("Goal" :in-theory (enable rv64-pack-field acl2::logapp
                                     bits-u-is-loghead ash loghead))))

(local (in-theory (disable rv64-unsigned-operand-of-bits-field
                           rv64-signed-operand-of-bits-s)))

(local
 (defthmd rv64-unsigned-operand-meaning
   (implies (natp width)
            (equal (rv64-unsigned-operand-p width x)
                   (unsigned-byte-p width x)))
   :hints (("Goal"
            :in-theory (e/d (rv64-unsigned-operand-p)
                            (unsigned-byte-p-of-bits-u))
            :use ((:instance unsigned-byte-p-of-bits-u (m width) (n width)))))))

(local
 (defthmd rv64-signed-operand-meaning
   (implies (posp width)
            (equal (rv64-signed-operand-p width x)
                   (signed-byte-p width x)))
   :hints (("Goal"
            :in-theory (e/d (rv64-signed-operand-p)
                            (signed-byte-p-of-bits-s))
            :use ((:instance signed-byte-p-of-bits-s (n width)))))))

(local
 (defthm rv64-syntax-lists-by-length
   (implies (true-listp instruction)
            (and (implies (equal (len instruction) 1)
                          (equal (list (car instruction)) instruction))
                 (implies (equal (len instruction) 3)
                          (equal (list (car instruction) (cadr instruction)
                                       (caddr instruction))
                                 instruction))
                 (implies (equal (len instruction) 4)
                          (equal (list (car instruction) (cadr instruction)
                                       (caddr instruction) (cadddr instruction))
                                 instruction))))
   :rule-classes nil
   :hints (("Goal"
            :cases ((consp instruction) (consp (cdr instruction))
                    (consp (cddr instruction)) (consp (cdddr instruction))
                    (consp (cddddr instruction)))))))

(defthm rv64-decode-of-encode-word
  (implies (rv64-instruction-p instruction)
           (equal (rv64-decode-word (rv64-encode-word instruction)) instruction))
  :hints (("Goal"
           :use rv64-syntax-lists-by-length
           :in-theory
           (enable rv64-instruction-p rv64-encode-word rv64-encode-operands
                   rv64-pack-field-is-logapp
                   rv64-unsigned-operand-meaning rv64-signed-operand-meaning
                   rv64-encode-r rv64-encode-i rv64-encode-shift rv64-encode-s
                   rv64-encode-b rv64-encode-u rv64-encode-j
                   rv64-decode-lui rv64-decode-auipc rv64-decode-jal rv64-decode-jalr
                   rv64-decode-beq rv64-decode-bne rv64-decode-blt rv64-decode-bge
                   rv64-decode-bltu rv64-decode-bgeu
                   rv64-decode-lb rv64-decode-lh rv64-decode-lw rv64-decode-ld
                   rv64-decode-lbu rv64-decode-lhu rv64-decode-lwu
                   rv64-decode-sb rv64-decode-sh rv64-decode-sw rv64-decode-sd
                   rv64-decode-addi rv64-decode-slti rv64-decode-sltiu
                   rv64-decode-xori rv64-decode-ori rv64-decode-andi rv64-decode-addiw
                   rv64-decode-slli rv64-decode-srli rv64-decode-srai
                   rv64-decode-slliw rv64-decode-srliw rv64-decode-sraiw
                   rv64-decode-add rv64-decode-sub rv64-decode-sll rv64-decode-slt
                   rv64-decode-sltu rv64-decode-xor rv64-decode-srl rv64-decode-sra
                   rv64-decode-or rv64-decode-and
                   rv64-decode-addw rv64-decode-subw rv64-decode-sllw
                   rv64-decode-srlw rv64-decode-sraw
                   rv64-decode-mul rv64-decode-mulh rv64-decode-mulhsu
                   rv64-decode-mulhu rv64-decode-mulw
                   rv64-decode-fence-fields rv64-decode-ecall rv64-decode-ebreak))))

(defthm unsigned-byte-p-of-rv64-encode-word
  (implies (rv64-instruction-p instruction)
           (unsigned-byte-p 32 (rv64-encode-word instruction)))
  :hints (("Goal"
           :in-theory (disable rv64-decode-of-encode-word
                               rv64-decode-word-when-outside-width)
           :use (rv64-decode-of-encode-word
                 (:instance rv64-decode-word-when-outside-width
                            (word (rv64-encode-word instruction)))))))

(defthm rv64-decode-of-encode-bytes
  (implies (rv64-instruction-p instruction)
           (equal (rv64-decode (bits-le-bytes 4 (rv64-encode-word instruction)))
                  instruction))
  :rule-classes nil)
