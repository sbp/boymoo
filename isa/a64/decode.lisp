(in-package "BOYMOO-ISA")

(include-book "../bits/bits")

; The instruction encodings follow the A64 instruction set and shared
; pseudocode in the Arm Architecture Reference Manual for A-profile
; architecture (DDI 0487). Instruction operands use the encoded register
; numbers, signed byte displacements, and arithmetic immediates with any
; encoded shift already applied.

; Bit 31 selects the register width for the data-processing encodings.
(defun a64-decode-width (word)
  (if (equal (bits-bit 31 word) 0) 32 64))

; The shift field of a register operand selects one of four operations.
(defun a64-decode-shift (shift)
  (case shift
    (0 :lsl)
    (1 :lsr)
    (2 :asr)
    (otherwise :ror)))

; The two high operation bits select addition or subtraction and flags.
(defun a64-decode-add-sub-op (opc immediate)
  (if immediate
      (case opc
        (0 :add-imm)
        (1 :adds-imm)
        (2 :sub-imm)
        (otherwise :subs-imm))
    (case opc
      (0 :add-reg)
      (1 :adds-reg)
      (2 :sub-reg)
      (otherwise :subs-reg))))

; DecodeBitMasks selects an element size from the highest set bit of N
; concatenated with the six-bit complement of IMMS. Zero denotes an
; invalid element size.
(defun a64-mask-element-log (n imms)
  (cond ((equal n 1) 6)
        ((< imms 32) 5)
        ((< imms 48) 4)
        ((< imms 56) 3)
        ((< imms 60) 2)
        ((< imms 62) 1)
        (t 0)))

; Each doubling repeats the bit pattern in the next higher element.
(defun a64-mask-repeat (doublings size element)
  (declare (xargs :measure (nfix doublings)))
  (if (zp doublings)
      element
    (a64-mask-repeat (- doublings 1)
                     (* 2 size)
                     (+ element (ash element size)))))

; DecodeBitMasks for a logical immediate gives the replicated right
; rotation of a run of ones. NIL denotes a reserved encoding.
(defun a64-decode-mask (width n immr imms)
  (let* ((element-log (a64-mask-element-log n imms))
         (width-log (if (equal width 32) 5 6))
         (s (bits-u element-log imms))
         (r (bits-u element-log immr))
         (size (ash 1 element-log)))
    (if (or (equal element-log 0)
            (< width-log element-log)
            (equal s (- size 1)))
        nil
      (let* ((ones (- (ash 1 (+ s 1)) 1))
             (rotated (if (equal r 0)
                          ones
                        (+ (ash ones (- r))
                           (bits-u size (ash ones (- size r)))))))
        (a64-mask-repeat (- width-log element-log) size rotated)))))

; The address immediate is split between bits 30:29 and bits 23:5.
(defun a64-decode-address (word rd)
  (let ((offset (bits-s 21 (+ (ash (bits-field 5 19 word) 2)
                              (bits-field 29 2 word)))))
    (if (equal (bits-bit 31 word) 0)
        (list :adr rd offset)
      (list :adrp rd (ash offset 12)))))

; The move-wide immediate selects a 16-bit part of the destination.
(defun a64-decode-wide (word width opc rd)
  (let ((shift (* 16 (bits-field 21 2 word))))
    (if (or (equal opc 1) (<= width shift))
        (list :undefined word)
      (list (case opc (0 :movn) (2 :movz) (otherwise :movk))
            width rd (bits-field 5 16 word) shift))))

; The immediate logical instructions use the expanded write mask.
(defun a64-decode-logical-imm (word width opc rd rn)
  (let ((mask (a64-decode-mask width (bits-bit 22 word)
                              (bits-field 16 6 word)
                              (bits-field 10 6 word))))
    (if mask
        (list (case opc
                (0 :and-imm)
                (1 :orr-imm)
                (2 :eor-imm)
                (otherwise :ands-imm))
              width rd rn mask)
      (list :undefined word))))

; The bitfield instructions retain both immediate fields. The immediate
; shift aliases keep their shift names. LSL and LSR share the encoding
; of a shift by zero, which is represented as LSR.
(defun a64-decode-bitfield (word width opc rd rn)
  (let ((immr (bits-field 16 6 word))
        (imms (bits-field 10 6 word)))
    (cond
     ((or (equal opc 3)
          (not (equal (bits-bit 22 word) (bits-bit 31 word)))
          (<= width immr)
          (<= width imms))
      (list :undefined word))
     ((and (equal opc 0) (equal imms (- width 1)))
      (list :shift-imm width rd rn :asr immr))
     ((and (equal opc 2) (equal imms (- width 1)))
      (list :shift-imm width rd rn :lsr immr))
     ((and (equal opc 2) (equal immr (+ imms 1)))
      (list :shift-imm width rd rn :lsl (- width immr)))
     (t (list (case opc (0 :sbfm) (1 :bfm) (otherwise :ubfm))
              width rd rn immr imms)))))

; Bit 23 is part of the address immediate. For the other families bits
; 28:23 together select the immediate data-processing encoding.
(defun a64-decode-immediate (word)
  (let ((width (a64-decode-width word))
        (opc (bits-field 29 2 word))
        (rd (bits-field 0 5 word))
        (rn (bits-field 5 5 word)))
    (if (equal (bits-field 24 5 word) #x10)
        (a64-decode-address word rd)
      (case (bits-field 23 6 word)
        (#x22
         (list (a64-decode-add-sub-op opc t) width rd rn
               (ash (bits-field 10 12 word) (* 12 (bits-bit 22 word)))))
        (#x24 (a64-decode-logical-imm word width opc rd rn))
        (#x25 (a64-decode-wide word width opc rd))
        (#x26 (a64-decode-bitfield word width opc rd rn))
        (otherwise (list :not-modelled word))))))

; The logical register operations optionally complement the shifted
; second source before applying the operation.
(defun a64-decode-logical-reg (word width opc rd rn rm)
  (let ((amount (bits-field 10 6 word))
        (op (if (equal (bits-bit 21 word) 0)
                (case opc
                  (0 :and-reg) (1 :orr-reg) (2 :eor-reg) (otherwise :ands-reg))
              (case opc
                (0 :bic) (1 :orn) (2 :eon) (otherwise :bics)))))
    (if (<= width amount)
        (list :undefined word)
      (list op width rd rn rm (a64-decode-shift (bits-field 22 2 word))
            amount))))

; Shifted arithmetic accepts LSL, LSR and ASR within the operand width.
(defun a64-decode-arithmetic-reg (word width opc rd rn rm)
  (let ((shift (bits-field 22 2 word))
        (amount (bits-field 10 6 word)))
    (if (or (equal shift 3) (<= width amount))
        (list :undefined word)
      (list (a64-decode-add-sub-op opc nil) width rd rn rm
            (a64-decode-shift shift) amount))))

; Conditional compares select the flags of an arithmetic operation or a
; four-bit immediate. Bit 11 selects an immediate second operand.
(defun a64-decode-compare (word width rn operand)
  (let ((subtract (equal (bits-bit 30 word) 1))
        (immediate (equal (bits-bit 11 word) 1)))
    (list (if immediate
              (if subtract :ccmp-imm :ccmn-imm)
            (if subtract :ccmp-reg :ccmn-reg))
          width rn operand (bits-field 12 4 word) (bits-field 0 4 word))))

; Conditional select may increment, invert or negate the second source.
(defun a64-decode-select (word width rd rn rm)
  (let ((op (if (equal (bits-bit 30 word) 0)
                (if (equal (bits-bit 10 word) 0) :csel :csinc)
              (if (equal (bits-bit 10 word) 0) :csinv :csneg))))
    (list op width rd rn rm (bits-field 12 4 word))))

; The model includes the division and variable shift members of
; Data Processing (2 source).
(defun a64-decode-two-source (word width rd rn rm)
  (case (bits-field 10 6 word)
    (2 (list :udiv width rd rn rm))
    (3 (list :sdiv width rd rn rm))
    (8 (list :shift-var width rd rn rm :lsl))
    (9 (list :shift-var width rd rn rm :lsr))
    (10 (list :shift-var width rd rn rm :asr))
    (11 (list :shift-var width rd rn rm :ror))
    (otherwise (list :not-modelled word))))

; This register group includes arithmetic with carry, conditional
; comparison, conditional select, and data processing with one or two
; sources. Bits 23:21 identify the family.
(defun a64-decode-register-group (word width opc rd rn rm)
  (case (bits-field 21 3 word)
    (0 (if (equal (bits-field 10 6 word) 0)
           (list (case opc (0 :adc) (1 :adcs) (2 :sbc) (otherwise :sbcs))
                 width rd rn rm)
         (list :not-modelled word)))
    (2 (if (and (equal (bits-bit 29 word) 1)
                (equal (bits-bit 10 word) 0)
                (equal (bits-bit 4 word) 0))
           (a64-decode-compare word width rn rm)
         (list :not-modelled word)))
    (4 (if (and (equal (bits-bit 29 word) 0)
                (equal (bits-bit 11 word) 0))
           (a64-decode-select word width rd rn rm)
         (list :not-modelled word)))
    (6 (cond ((equal opc 0) (a64-decode-two-source word width rd rn rm))
             ((and (equal opc 2) (equal rm 0)
                   (equal (bits-field 10 6 word) 4))
              (list :clz width rd rn))
             (t (list :not-modelled word))))
    (otherwise (list :not-modelled word))))

; Three-source data processing includes multiplication with an
; accumulator and the high half of signed and unsigned products.
; The multiply-high cases cover the all-ones Ra field shown in their
; Arm encoding diagrams.
(defun a64-decode-multiply (word width opc rd rn rm)
  (let ((operation (bits-field 21 3 word)))
    (cond
     ((and (equal opc 0) (equal operation 0))
      (list (if (equal (bits-bit 15 word) 0) :madd :msub)
            width rd rn rm (bits-field 10 5 word)))
     ((and (equal width 64) (equal opc 0) (member-eq operation '(2 6))
           (equal (bits-field 10 6 word) 31))
      (list (if (equal operation 2) :smulh :umulh) rd rn rm))
     (t (list :not-modelled word)))))

; Bits 28:24 select the register data-processing group.
(defun a64-decode-register (word)
  (let ((width (a64-decode-width word))
        (opc (bits-field 29 2 word))
        (rd (bits-field 0 5 word))
        (rn (bits-field 5 5 word))
        (rm (bits-field 16 5 word)))
    (case (bits-field 24 5 word)
      (#xa (a64-decode-logical-reg word width opc rd rn rm))
      (#xb (if (equal (bits-bit 21 word) 0)
               (a64-decode-arithmetic-reg word width opc rd rn rm)
             (list :not-modelled word)))
      (#x1a (a64-decode-register-group word width opc rd rn rm))
      (#x1b (a64-decode-multiply word width opc rd rn rm))
      (otherwise (list :not-modelled word)))))

; The load and store pair addressing mode is in bits 24:23.
(defun a64-decode-pair-mode (mode)
  (case mode
    (1 :post)
    (2 :offset)
    (otherwise :pre)))

; Integer load and store pairs transfer two adjacent registers of the same
; size. A load to the same register twice or a writeback that overlaps either
; data register is constrained unpredictable.
(defun a64-decode-pair (word rt rn)
  (let ((size (bits-field 30 2 word))
        (mode (bits-field 23 2 word))
        (load (equal (bits-bit 22 word) 1))
        (rt2 (bits-field 10 5 word)))
    (cond
     ((equal size 3)
      (list :undefined word))
     ((or (equal size 1)
          (equal mode 0)
          (and load (equal rt rt2))
          (and (not (equal mode 2)) (not (equal rn 31))
               (or (equal rn rt) (equal rn rt2))))
      (list :not-modelled word))
     (t
      (let ((bytes (if (equal size 0) 4 8)))
        (list (if load :ldp :stp) bytes rt rt2 rn (a64-decode-pair-mode mode)
              (* bytes (bits-s 7 (bits-field 15 7 word)))))))))

; A register offset can use a 32-bit or 64-bit source, signed or unsigned.
; The scale bit selects between no shift and the size of the access.
(defun a64-decode-memory-reg (word size load rt rn)
  (let ((extend (case (bits-field 13 3 word)
                  (2 :uxtw)
                  (3 :uxtx)
                  (6 :sxtw)
                  (7 :sxtx)
                  (otherwise nil))))
    (if extend
        (list (if load :load-reg :store-reg) (ash 1 size) rt rn
              (bits-field 16 5 word) extend (* size (bits-bit 12 word)))
      (list :undefined word))))

; An unscaled immediate load or store can also update the base register.
; The unprivileged encoding and any writeback overlap are refused.
(defun a64-decode-memory-unscaled (word size load rt rn mode)
  (if (or (equal mode 2)
          (and (not (equal mode 0)) (not (equal rn 31)) (equal rn rt)))
      (list :not-modelled word)
    (list (if load :load :store) (ash 1 size) rt rn
          (case mode (0 :offset) (1 :post) (otherwise :pre))
          (bits-s 9 (bits-field 12 9 word)))))

; Decode ordinary integer loads and stores. Their unsigned immediate is
; scaled by the access size. Their signed immediate is already in bytes.
(defun a64-decode-memory (word)
  (let ((rt (bits-field 0 5 word))
        (rn (bits-field 5 5 word))
        (size (bits-field 30 2 word))
        (opc (bits-field 22 2 word))
        (group (bits-field 24 6 word)))
    (cond
     ((or (equal group #x28) (equal group #x29))
      (a64-decode-pair word rt rn))
     ((< 1 opc)
      (list :not-modelled word))
     ((equal group #x39)
      (list (if (equal opc 1) :load :store) (ash 1 size) rt rn :offset
            (ash (bits-field 10 12 word) size)))
     ((equal group #x38)
      (let ((mode (bits-field 10 2 word))
            (load (equal opc 1)))
        (cond
         ((equal (bits-bit 21 word) 0)
          (a64-decode-memory-unscaled word size load rt rn mode))
         ((equal mode 2)
          (a64-decode-memory-reg word size load rt rn))
         (t (list :not-modelled word)))))
     (t (list :not-modelled word)))))

; This group includes the conditional branch and the modelled system
; instructions. A branch displacement is relative to the instruction.
(defun a64-decode-conditional-or-system (word)
  (cond
   ((and (equal (bits-field 24 8 word) #x54) (equal (bits-bit 4 word) 0))
    (list :b-cond (bits-field 0 4 word)
          (ash (bits-s 19 (bits-field 5 19 word)) 2)))
   ((and (equal (bits-field 21 11 word) #x6a0)
         (equal (bits-field 0 5 word) 1))
    (list :svc (bits-field 5 16 word)))
   ((equal word #xd503201f)
    (list :nop))
   (t (list :not-modelled word))))

; Register branch encodings select BR, BLR or RET in bits 24:21.
(defun a64-decode-branch-register (word)
  (if (and (equal (bits-bit 31 word) 1)
           (equal (bits-field 10 11 word) #x7c0)
           (equal (bits-field 0 5 word) 0))
      (let ((rn (bits-field 5 5 word)))
        (case (bits-field 21 4 word)
          (0 (list :br rn))
          (1 (list :blr rn))
          (2 (list :ret rn))
          (otherwise (list :not-modelled word))))
    (list :not-modelled word)))

; Bits 30:26 identify B and BL. For these instructions bit 31 selects
; the link operation. The other families are selected by bits 30:25.
(defun a64-decode-branch (word)
  (if (equal (bits-field 26 5 word) 5)
      (list (if (equal (bits-bit 31 word) 0) :b :bl)
            (ash (bits-s 26 (bits-field 0 26 word)) 2))
    (case (bits-field 25 6 word)
      (#x1a (list (if (equal (bits-bit 24 word) 0) :cbz :cbnz)
                  (a64-decode-width word) (bits-field 0 5 word)
                  (ash (bits-s 19 (bits-field 5 19 word)) 2)))
      (#x1b (list (if (equal (bits-bit 24 word) 0) :tbz :tbnz)
                  (bits-field 0 5 word)
                  (+ (ash (bits-bit 31 word) 5) (bits-field 19 5 word))
                  (ash (bits-s 14 (bits-field 5 14 word)) 2)))
      (#x2a (a64-decode-conditional-or-system word))
      (#x2b (a64-decode-branch-register word))
      (otherwise (list :not-modelled word)))))

; The main encoding group is selected by bits 28:25.
(defun a64-decode-group (word)
  (case (bits-field 26 3 word)
    (4 (a64-decode-immediate word))
    (5 (a64-decode-branch word))
    ((2 6) (if (equal (bits-bit 25 word) 0)
               (a64-decode-memory word)
             (a64-decode-register word)))
    ((3 7) (if (equal (bits-bit 25 word) 0)
               (a64-decode-memory word)
             (list :not-modelled word)))
    (otherwise (list :not-modelled word))))

; A64 instructions are 32-bit words. Unknown encodings yield a refusal
; containing the original word. The permanently undefined UDF encoding
; occupies the words with their high sixteen bits zero.
(defund a64-decode (word)
  (if (or (not (natp word)) (< word #x10000) (<= #x100000000 word))
      (list :undefined word)
    (a64-decode-group word)))

; The decoder preserves an out-of-domain input in its undefined result.
(defthm a64-decode-invalid-word
  (implies (not (unsigned-byte-p 32 word))
           (equal (a64-decode word) (list :undefined word)))
  :hints (("Goal" :in-theory (enable a64-decode unsigned-byte-p))))

; All permanently undefined instructions produce the undefined result.
(defthm a64-decode-udf
  (implies (unsigned-byte-p 16 word)
           (equal (a64-decode word) (list :undefined word)))
  :hints (("Goal" :in-theory (enable a64-decode unsigned-byte-p))))

; In-range words above the UDF encodings use the main encoding groups.
(defthmd a64-decode-valid-word
  (implies (and (unsigned-byte-p 32 word) (<= #x10000 word))
           (equal (a64-decode word) (a64-decode-group word)))
  :hints (("Goal" :in-theory (e/d (a64-decode unsigned-byte-p)
                                 (a64-decode-group)))))

; The decoder always returns a proper list with a tag at its head.
(defthm a64-decode-result-list
  (let ((result (a64-decode word)))
    (and (consp result)
         (true-listp result)
         (keywordp (car result))))
  :hints (("Goal" :in-theory (e/d (a64-decode)
                                 (a64-decode-mask bits-field bits-bit)))))
