(in-package "BOYMOO-ISA")

(include-book "decode")
(include-book "../../compiler/a64")

; The correspondence theorems name the compiler's assembler functions.
; The hypotheses state the field bounds and label positions at which
; the assembler accepts an operand.

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic-5/top" :dir :system))

(local (in-theory (disable ash loghead logtail acl2::logapp logext
                           acl2::ash-to-floor)))

; Sign extension recovers a signed value from its low field.
(local
 (defthm a64-assembler-signed-low-field
   (implies (and (posp n) (signed-byte-p n value))
            (equal (logext n (loghead n value)) value))
   :hints (("Goal" :in-theory (disable signed-byte-p)))))

; Keep the low field and zero-valued fields until extraction is complete.
(local
 (in-theory (set-difference-theories
             (current-theory :here)
             (list (list :rewrite (intern$ "LOGAPP-OF-I-0" "BITOPS"))
                   (list :rewrite
                         (intern$ "CANCEL-LOGHEAD-UNDER-LOGEXT" "BITOPS"))))))

; The assembler's check preserves a field that fits.
(local
 (defthm a64-assembler-unsigned-field
   (implies (unsigned-byte-p n x)
            (equal (boymoo-compiler::a64-unsigned x n) x))
   :hints (("Goal" :in-theory (enable boymoo-compiler::a64-unsigned
                                     acl2::logtail-identity)))))

; Appending a field adds its low bits to the shifted high part.
(local
 (defthmd a64-assembler-pack-as-sum
   (equal (acl2::logapp n low high)
          (+ (loghead n low) (* (ifix high) (expt 2 (nfix n)))))
   :hints (("Goal" :in-theory (enable acl2::logapp)))))

; A left shift by a natural number multiplies by a power of two.
(local
 (defthmd a64-assembler-shift-left
   (implies (natp n)
            (equal (ash x n) (* (ifix x) (expt 2 n))))
   :hints (("Goal" :in-theory (enable ash)))))

; The low field cannot lower the value of the packed high part.
(local
 (defthm a64-assembler-packed-lower-bound
   (<= (* (ifix high) (expt 2 (nfix n))) (acl2::logapp n low high))
   :rule-classes :linear
   :hints (("Goal" :in-theory (enable a64-assembler-pack-as-sum)))))

; Appending a nonnegative high part preserves the lower bound of a
; low field that fits.
(local
 (defthm a64-assembler-packed-low-field-bound
   (implies (and (natp high) (unsigned-byte-p n low))
            (<= low (acl2::logapp n low high)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (enable a64-assembler-pack-as-sum)))))

; The low field cannot reach the next packed high part.
(local
 (defthm a64-assembler-packed-upper-bound
   (implies (natp n)
            (< (acl2::logapp n low high) (* (+ 1 (ifix high)) (expt 2 n))))
   :rule-classes :linear
   :hints (("Goal" :use ((:instance bits-u-upper-bound (x low)))
            :in-theory (enable a64-assembler-pack-as-sum
                               bits-u-is-loghead)))))

; Retain numeric bounds while the proof reasons with unsigned fields.
(local
 (defthm a64-assembler-field-upper-bound
   (implies (unsigned-byte-p n value)
            (< value (expt 2 n)))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

; The fields are given from least to most significant. Each pair gives a
; width and value. The last argument is the remaining high part.
(defmacro a64-packed-fields (field &rest more)
  (if (consp more)
      `(acl2::logapp ,(car field) ,(cadr field) (a64-packed-fields ,@more))
    field))

; Each listed register number fits in five bits.
(defmacro a64-assembler-registers (&rest registers)
  (if (consp registers)
      `(and (unsigned-byte-p 5 ,(car registers))
            (a64-assembler-registers ,@(cdr registers)))
    t))

; Put the assembler result in field order locally. The exported theorem
; states what the decoder gives for that result.
(defmacro a64-prove-assembly (name hypotheses assembled packed decoded)
  (let ((packing-lemma
         (intern-in-package-of-symbol
          (concatenate 'string (symbol-name name) "-PACKED") name)))
    `(progn
       (local
        (defthm ,packing-lemma
          (implies ,hypotheses (equal ,assembled ,packed))
          :rule-classes nil
          :hints (("Goal"
                   :in-theory
                   (e/d (a64-assembler-pack-as-sum a64-assembler-shift-left
                         distributivity)
                        (boymoo-compiler::a64-unsigned))))))
       (defthm ,name
         (implies ,hypotheses
                  (and (unsigned-byte-p 32 ,assembled)
                       (equal (a64-decode ,assembled) ,decoded)))
         :hints (("Goal"
                  :use ((:instance ,packing-lemma))
                  :in-theory
                  (e/d (a64-decode-valid-word a64-assembler-shift-left bits-bit
                        bits-field-is-loghead-of-logtail bits-s-is-logext
                        bits-u-is-loghead)
                       (boymoo-compiler::a64-word
                        a64-decode-invalid-word a64-decode-udf
                        unsigned-byte-p member-equal acl2::logxor-1-x))))))))

; The three move-wide items share the halfword and register fields.
(defmacro a64-prove-move-wide (name op fixed-high)
  `(a64-prove-assembly ,name
     (and (unsigned-byte-p 5 rd) (unsigned-byte-p 16 immediate)
          (or (equal shift 0) (equal shift 16)
              (equal shift 32) (equal shift 48)))
     (boymoo-compiler::a64-word (list ,op rd immediate shift) pc labels)
     (a64-packed-fields (5 rd) (16 immediate) (+ ,fixed-high (ash shift -4)))
     (list ,op 64 rd immediate shift)))

(a64-prove-move-wide a64-decode-assembled-movn :movn #x494)
(a64-prove-move-wide a64-decode-assembled-movz :movz #x694)
(a64-prove-move-wide a64-decode-assembled-movk :movk #x794)

; Arithmetic immediates and scaled unsigned offsets share a register
; pair and a 12-bit field.
(defmacro a64-prove-two-register-immediate (name item fixed-high decoded
                                                 rd rn immediate hypotheses)
  `(a64-prove-assembly ,name
     (and (a64-assembler-registers ,rd ,rn)
          (unsigned-byte-p 12 ,immediate)
          ,hypotheses)
     (boymoo-compiler::a64-word ,item pc labels)
     (a64-packed-fields (5 ,rd) (5 ,rn) (12 ,immediate) ,fixed-high)
     ,decoded))

(a64-prove-two-register-immediate a64-decode-assembled-mov-sp
  (list :mov-sp rd rn) #x244 (list :add-imm 64 rd rn 0) rd rn 0 t)

(a64-prove-two-register-immediate a64-decode-assembled-add
  (list :add rd rn imm) #x244 (list :add-imm 64 rd rn imm) rd rn imm t)

(a64-prove-two-register-immediate a64-decode-assembled-sub
  (list :sub rd rn imm) #x344 (list :sub-imm 64 rd rn imm) rd rn imm t)

(a64-prove-two-register-immediate a64-decode-assembled-adds
  (list :adds rd rn imm) #x2c4 (list :adds-imm 64 rd rn imm)
  rd rn imm (not (equal rn 31)))

(a64-prove-two-register-immediate a64-decode-assembled-subs
  (list :subs rd rn imm) #x3c4 (list :subs-imm 64 rd rn imm)
  rd rn imm (not (equal rn 31)))

(a64-prove-two-register-immediate a64-decode-assembled-cmp
  (list :cmp rn imm) #x3c4 (list :subs-imm 64 31 rn imm)
  31 rn imm (not (equal rn 31)))

(a64-prove-two-register-immediate a64-decode-assembled-cmn
  (list :cmn rn imm) #x2c4 (list :adds-imm 64 31 rn imm)
  31 rn imm (not (equal rn 31)))

; Three encoded register fields enclose the instruction's bits 15:10.
(defmacro a64-prove-three-register (name item fixed-high decoded rd rn rm
                                       bits-15-to-10)
  `(a64-prove-assembly ,name
     (and (a64-assembler-registers ,rd ,rn ,rm)
          (unsigned-byte-p 6 ,bits-15-to-10))
     (boymoo-compiler::a64-word ,item pc labels)
     (a64-packed-fields (5 ,rd) (5 ,rn) (6 ,bits-15-to-10) (5 ,rm) ,fixed-high)
     ,decoded))

(a64-prove-three-register a64-decode-assembled-mov
  (list :mov rd rm) #x550 (list :orr-reg 64 rd 31 rm :lsl 0) rd 31 rm 0)

(a64-prove-three-register a64-decode-assembled-add-reg
  (list :add-reg rd rn rm amount) #x458 (list :add-reg 64 rd rn rm :lsl amount)
  rd rn rm amount)

(a64-prove-three-register a64-decode-assembled-sub-reg
  (list :sub-reg rd rn rm amount) #x658 (list :sub-reg 64 rd rn rm :lsl amount)
  rd rn rm amount)

(a64-prove-three-register a64-decode-assembled-adds-reg
  (list :adds-reg rd rn rm amount) #x558 (list :adds-reg 64 rd rn rm :lsl amount)
  rd rn rm amount)

(a64-prove-three-register a64-decode-assembled-subs-reg
  (list :subs-reg rd rn rm amount) #x758 (list :subs-reg 64 rd rn rm :lsl amount)
  rd rn rm amount)

(a64-prove-three-register a64-decode-assembled-cmp-reg
  (list :cmp-reg rn rm) #x758 (list :subs-reg 64 31 rn rm :lsl 0) 31 rn rm 0)

(a64-prove-three-register a64-decode-assembled-neg
  (list :neg rd rm) #x658 (list :sub-reg 64 rd 31 rm :lsl 0) rd 31 rm 0)

(a64-prove-three-register a64-decode-assembled-and-reg
  (list :and-reg rd rn rm) #x450 (list :and-reg 64 rd rn rm :lsl 0) rd rn rm 0)

(a64-prove-three-register a64-decode-assembled-orr-reg
  (list :orr-reg rd rn rm) #x550 (list :orr-reg 64 rd rn rm :lsl 0) rd rn rm 0)

(a64-prove-three-register a64-decode-assembled-eor-reg
  (list :eor-reg rd rn rm) #x650 (list :eor-reg 64 rd rn rm :lsl 0) rd rn rm 0)

(a64-prove-three-register a64-decode-assembled-ands-reg
  (list :ands-reg rd rn rm) #x750 (list :ands-reg 64 rd rn rm :lsl 0) rd rn rm 0)

(a64-prove-three-register a64-decode-assembled-tst-reg
  (list :tst-reg rn rm) #x750 (list :ands-reg 64 31 rn rm :lsl 0) 31 rn rm 0)

(a64-prove-three-register a64-decode-assembled-mvn
  (list :mvn rd rm) #x551 (list :orn 64 rd 31 rm :lsl 0) rd 31 rm 0)

(a64-prove-three-register a64-decode-assembled-lslv
  (list :lslv rd rn rm) #x4d6 (list :shift-var 64 rd rn rm :lsl) rd rn rm 8)

(a64-prove-three-register a64-decode-assembled-lsrv
  (list :lsrv rd rn rm) #x4d6 (list :shift-var 64 rd rn rm :lsr) rd rn rm 9)

(a64-prove-three-register a64-decode-assembled-asrv
  (list :asrv rd rn rm) #x4d6 (list :shift-var 64 rd rn rm :asr) rd rn rm 10)

(a64-prove-three-register a64-decode-assembled-mul
  (list :mul rd rn rm) #x4d8 (list :madd 64 rd rn rm 31) rd rn rm 31)

(a64-prove-three-register a64-decode-assembled-smulh
  (list :smulh rd rn rm) #x4da (list :smulh rd rn rm) rd rn rm 31)

(a64-prove-three-register a64-decode-assembled-sdiv
  (list :sdiv rd rn rm) #x4d6 (list :sdiv 64 rd rn rm) rd rn rm 3)

(a64-prove-three-register a64-decode-assembled-udiv
  (list :udiv rd rn rm) #x4d6 (list :udiv 64 rd rn rm) rd rn rm 2)

; CLZ uses two register fields and an otherwise fixed word.
(a64-prove-assembly a64-decode-assembled-clz
  (a64-assembler-registers rd rn)
  (boymoo-compiler::a64-word (list :clz rd rn) pc labels)
  (a64-packed-fields (5 rd) (5 rn) #x36b004)
  (list :clz 64 rd rn))

; MSUB places its additional source in bits 14:10.
(a64-prove-assembly a64-decode-assembled-msub
  (a64-assembler-registers rd rn rm ra)
  (boymoo-compiler::a64-word (list :msub rd rn rm ra) pc labels)
  (a64-packed-fields (5 rd) (5 rn) (5 ra) (1 1) (5 rm) #x4d8)
  (list :msub 64 rd rn rm ra))

; An exact scaled offset fits when division by the scale loses no bits
; and the quotient lies in the signed field.
(defmacro a64-assembler-signed-offset-p (width scale offset)
  `(and (integerp ,offset)
        (equal (ash (ash ,offset (- ,scale)) ,scale) ,offset)
        (signed-byte-p ,width (ash ,offset (- ,scale)))))

; Discarding high bits uses the same low part in the assembler and the
; shared bit operations.
(local
 (defthm a64-assembler-low-bits
   (implies (and (natp n) (integerp x))
            (equal (boymoo-compiler::low-bits x n) (loghead n x)))
   :hints (("Goal" :use ((:instance bits-u-is-loghead))
            :in-theory (enable boymoo-compiler::low-bits bits-u)))))

; A signed one-bit integer is zero or minus one.
(local
 (defthm a64-assembler-signed-one-bit
   (equal (signed-byte-p 1 x) (or (equal x 0) (equal x -1)))))

; Shifting a signed field down to its sign bit leaves zero or minus one.
(local
 (defthm a64-assembler-signed-field-sign
   (implies (and (posp n) (signed-byte-p n x))
            (or (equal (logtail (- n 1) x) 0)
                (equal (logtail (- n 1) x) -1)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance a64-assembler-signed-one-bit
                                    (x (logtail (- n 1) x))))
            :in-theory (disable signed-byte-p
                                a64-assembler-signed-one-bit)))))

; The assembler stores the low bits of the signed scaled quotient.
(local
 (defthm a64-assembler-signed-scaled
   (implies (and (natp scale) (posp n)
                 (a64-assembler-signed-offset-p n scale offset))
            (equal (boymoo-compiler::a64-signed-scaled offset scale n)
                   (loghead n (ash offset (- scale)))))
   :hints (("Goal"
            :use ((:instance a64-assembler-signed-field-sign
                             (x (ash offset (- scale)))))
            :in-theory (e/d (boymoo-compiler::a64-signed-scaled)
                            (boymoo-compiler::low-bits
                             signed-byte-p))))))

; These helpers retain the field relationships proved above.
(local (in-theory (disable boymoo-compiler::low-bits
                           boymoo-compiler::a64-signed-scaled)))

; Unsigned-offset transfers scale their 12-bit immediate by the bytes
; transferred. The hypotheses require an exact scale.
(defmacro a64-prove-unsigned-transfer (name op fixed-high decoded-op bytes scale)
  `(a64-prove-two-register-immediate ,name
     (list ,op rt rn offset) ,fixed-high
     (list ,decoded-op ,bytes rt rn :offset offset)
     rt rn (ash offset (- ,scale))
     (equal (ash (ash offset (- ,scale)) ,scale) offset)))

(a64-prove-unsigned-transfer a64-decode-assembled-ldr :ldr #x3e5 :load 8 3)
(a64-prove-unsigned-transfer a64-decode-assembled-str :str #x3e4 :store 8 3)
(a64-prove-unsigned-transfer a64-decode-assembled-ldrb :ldrb #xe5 :load 1 0)
(a64-prove-unsigned-transfer a64-decode-assembled-strb :strb #xe4 :store 1 0)

; The assembler's register-offset transfers use an unshifted 64-bit index.
(a64-prove-three-register a64-decode-assembled-ldr-reg
  (list :ldr-reg rt rn rm) #x7c3 (list :load-reg 8 rt rn rm :uxtx 0)
  rt rn rm #x1a)

(a64-prove-three-register a64-decode-assembled-str-reg
  (list :str-reg rt rn rm) #x7c1 (list :store-reg 8 rt rn rm :uxtx 0)
  rt rn rm #x1a)

(a64-prove-three-register a64-decode-assembled-ldrb-reg
  (list :ldrb-reg rt rn rm) #x1c3 (list :load-reg 1 rt rn rm :uxtx 0)
  rt rn rm #x1a)

(a64-prove-three-register a64-decode-assembled-strb-reg
  (list :strb-reg rt rn rm) #x1c1 (list :store-reg 1 rt rn rm :uxtx 0)
  rt rn rm #x1a)

; An unscaled transfer uses a signed byte displacement in bits 20:12.
(defmacro a64-prove-unscaled-transfer (name op fixed-high decoded-op bytes)
  `(a64-prove-assembly ,name
     (and (a64-assembler-registers rt rn) (signed-byte-p 9 offset))
     (boymoo-compiler::a64-word (list ,op rt rn offset) pc labels)
     (a64-packed-fields (5 rt) (5 rn) (2 0) (9 (loghead 9 offset)) ,fixed-high)
     (list ,decoded-op ,bytes rt rn :offset offset)))

(a64-prove-unscaled-transfer a64-decode-assembled-ldur
  :ldur #x7c2 :load 8)

(a64-prove-unscaled-transfer a64-decode-assembled-stur
  :stur #x7c0 :store 8)

(a64-prove-unscaled-transfer a64-decode-assembled-ldurb
  :ldurb #x1c2 :load 1)

; A pair transfer uses three register fields and a signed multiple of
; eight bytes. When an operand combination is constrained unpredictable,
; the decoded result preserves the word and declines to model it.
(defmacro a64-prove-pair-transfer (name op fixed-high decoded-op mode overlap)
  `(a64-prove-assembly ,name
     (and (a64-assembler-registers rt rt2 rn)
          (a64-assembler-signed-offset-p 7 3 offset))
     (boymoo-compiler::a64-word (list ,op rt rt2 rn offset) pc labels)
     (a64-packed-fields (5 rt) (5 rn) (5 rt2)
                        (7 (loghead 7 (ash offset -3))) ,fixed-high)
     (if ,overlap
         (list :not-modelled
               (boymoo-compiler::a64-word (list ,op rt rt2 rn offset)
                                         pc labels))
       (list ,decoded-op 8 rt rt2 rn ,mode offset))))

(a64-prove-pair-transfer a64-decode-assembled-ldp
  :ldp #x2a5 :ldp :offset (equal rt rt2))

(a64-prove-pair-transfer a64-decode-assembled-stp
  :stp #x2a4 :stp :offset nil)

(a64-prove-pair-transfer a64-decode-assembled-ldp-post
  :ldp-post #x2a3 :ldp :post
  (or (equal rt rt2) (and (not (equal rn 31)) (or (equal rn rt) (equal rn rt2)))))

(a64-prove-pair-transfer a64-decode-assembled-stp-pre
  :stp-pre #x2a6 :stp :pre
  (and (not (equal rn 31)) (or (equal rn rt) (equal rn rt2))))

; A logical immediate with N set and rotation zero is a low-bit mask
; when its length is from one through sixty-three.
(local
 (defthm a64-decode-mask-low-bits
   (implies (and (posp width) (< width 64))
            (equal (a64-decode-mask 64 1 0 (- width 1))
                   (- (ash 1 width) 1)))
   :hints (("Goal" :in-theory (enable a64-decode-mask bits-u-is-loghead)))))

; The mask length minus one fits in IMMS.
(local
 (defthm a64-assembler-mask-length-field
   (implies (and (posp width) (< width 64))
            (unsigned-byte-p 6 (- width 1)))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

; AND with a low-bit mask uses AND (immediate) for a general destination.
(a64-prove-assembly a64-decode-assembled-and-mask
  (and (a64-assembler-registers rd rn) (not (equal rd 31))
       (posp width) (< width 64))
  (boymoo-compiler::a64-word (list :and-mask rd rn width) pc labels)
  (a64-packed-fields (5 rd) (5 rn) (6 (- width 1)) (5 0) #x492)
  (list :and-imm 64 rd rn (- (ash 1 width) 1)))

; The mask item with a zero-register destination emits an AND register.
(a64-prove-assembly a64-decode-assembled-and-mask-zero-register
  (and (a64-assembler-registers rn) (posp width) (< width 64))
  (boymoo-compiler::a64-word (list :and-mask 31 rn width) pc labels)
  (a64-packed-fields (5 31) (5 rn) (6 0) (5 31) #x450)
  (list :and-reg 64 31 rn 31 :lsl 0))

; TST with a low-bit mask is the flag-setting AND with destination 31.
(a64-prove-assembly a64-decode-assembled-tst-mask
  (and (a64-assembler-registers rn) (posp width) (< width 64))
  (boymoo-compiler::a64-word (list :tst-mask rn width) pc labels)
  (a64-packed-fields (5 31) (5 rn) (6 (- width 1)) (5 0) #x792)
  (list :ands-imm 64 31 rn (- (ash 1 width) 1)))

; Negation modulo 64 is subtraction from 64 for a nonzero field.
(local
 (defthm a64-assembler-negated-shift-field
   (implies (unsigned-byte-p 6 amount)
            (equal (loghead 6 (- amount))
                   (if (equal amount 0) 0 (- 64 amount))))
   :hints (("Goal" :in-theory (enable loghead)))))

; The destination field of LSL holds the difference from sixty-three.
(local
 (defthm a64-assembler-left-shift-destination-field
   (implies (unsigned-byte-p 6 amount)
            (unsigned-byte-p 6 (- 63 amount)))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

; For a nonzero shift, the rotation field holds its negation modulo 64.
(local
 (defthm a64-assembler-left-shift-source-field
   (implies (and (unsigned-byte-p 6 amount) (not (equal amount 0)))
            (unsigned-byte-p 6 (- 64 amount)))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

; Immediate LSL uses the UBFM alias. At zero it has the same encoding
; as LSR by zero.
(a64-prove-assembly a64-decode-assembled-lsl
  (and (a64-assembler-registers rd rn) (unsigned-byte-p 6 amount))
  (boymoo-compiler::a64-word (list :lsl rd rn amount) pc labels)
  (a64-packed-fields (5 rd) (5 rn) (6 (- 63 amount))
                     (6 (loghead 6 (- amount))) #x34d)
  (list :shift-imm 64 rd rn (if (equal amount 0) :lsr :lsl) amount))

; LSR and ASR use all destination bits below the end of the field.
(defmacro a64-prove-right-shift (name op fixed-high)
  `(a64-prove-assembly ,name
     (and (a64-assembler-registers rd rn) (unsigned-byte-p 6 amount))
     (boymoo-compiler::a64-word (list ,op rd rn amount) pc labels)
     (a64-packed-fields (5 rd) (5 rn) (6 63) (6 amount) ,fixed-high)
     (list :shift-imm 64 rd rn ,op amount)))

(a64-prove-right-shift a64-decode-assembled-lsr :lsr #x34d)
(a64-prove-right-shift a64-decode-assembled-asr :asr #x24d)

; The assembler recognizes fifteen names for the condition field.
(defmacro a64-assembler-condition-p (condition)
  `(member-equal ,condition
                 '(:eq :ne :hs :lo :mi :pl :vs :vc
                   :hi :ls :ge :lt :gt :le :al)))

; The numeric condition emitted by the assembler fits in four bits.
(local
 (defthm a64-assembler-condition-field
   (implies (a64-assembler-condition-p condition)
            (unsigned-byte-p 4 (boymoo-compiler::a64-condition condition)))))

; Flipping the low bit of a condition still gives a four-bit field.
(local
 (defthm a64-assembler-inverted-condition-field
   (implies (a64-assembler-condition-p condition)
            (unsigned-byte-p
             4 (acl2::binary-logxor (boymoo-compiler::a64-condition condition)
                                    1)))))

(local (in-theory (disable boymoo-compiler::a64-condition)))

; The conditional select item preserves the encoded condition.
(a64-prove-assembly a64-decode-assembled-csel
  (and (a64-assembler-registers rd rn rm) (a64-assembler-condition-p condition))
  (boymoo-compiler::a64-word (list :csel rd rn rm condition) pc labels)
  (a64-packed-fields (5 rd) (5 rn) (2 0)
                     (4 (boymoo-compiler::a64-condition condition))
                     (5 rm) #x4d4)
  (list :csel 64 rd rn rm (boymoo-compiler::a64-condition condition)))

; CSET uses CSINC with two zero sources and the inverted condition.
(a64-prove-assembly a64-decode-assembled-cset
  (and (a64-assembler-registers rd) (a64-assembler-condition-p condition)
       (not (equal condition :al)))
  (boymoo-compiler::a64-word (list :cset rd condition) pc labels)
  (a64-packed-fields
   (5 rd) (5 31) (2 1)
   (4 (acl2::binary-logxor (boymoo-compiler::a64-condition condition) 1))
   (5 31) #x4d4)
  (list :csinc 64 rd 31 31
        (acl2::binary-logxor (boymoo-compiler::a64-condition condition) 1)))

; The constant-true CSET item moves the immediate one.
(a64-prove-assembly a64-decode-assembled-cset-al
  (a64-assembler-registers rd)
  (boymoo-compiler::a64-word (list :cset rd :al) pc labels)
  (a64-packed-fields (5 rd) (16 1) #x694)
  (list :movz 64 rd 1 0))

; A relative reference uses the byte offset of a resolved label.
(defmacro a64-assembler-delta (label pc labels)
  `(- (boymoo-compiler::a64-offset ,label ,labels) ,pc))

; The label and program counter are integers and their difference fits
; the instruction's signed, possibly scaled, field.
(defmacro a64-assembler-relative-p (width scale label pc labels)
  `(and (integerp ,pc)
        (integerp (boymoo-compiler::a64-offset ,label ,labels))
        (a64-assembler-signed-offset-p
         ,width ,scale (a64-assembler-delta ,label ,pc ,labels))))

(local (in-theory (disable boymoo-compiler::a64-offset)))

; B and BL encode the same signed 26-bit displacement at scale four.
(defmacro a64-prove-direct-branch (name op fixed-high)
  `(a64-prove-assembly ,name
     (a64-assembler-relative-p 26 2 label pc labels)
     (boymoo-compiler::a64-word (list ,op label) pc labels)
     (a64-packed-fields
      (26 (loghead 26 (ash (a64-assembler-delta label pc labels) -2)))
      ,fixed-high)
     (list ,op (a64-assembler-delta label pc labels))))

(a64-prove-direct-branch a64-decode-assembled-b :b #x5)
(a64-prove-direct-branch a64-decode-assembled-bl :bl #x25)

; B.cond preserves the condition code and the signed displacement.
(a64-prove-assembly a64-decode-assembled-b-cond
  (and (a64-assembler-condition-p condition)
       (a64-assembler-relative-p 19 2 label pc labels))
  (boymoo-compiler::a64-word (list :b-cond condition label) pc labels)
  (a64-packed-fields
   (4 (boymoo-compiler::a64-condition condition)) (1 0)
   (19 (loghead 19 (ash (a64-assembler-delta label pc labels) -2)))
   #x54)
  (list :b-cond (boymoo-compiler::a64-condition condition)
        (a64-assembler-delta label pc labels)))

; The compiler emits the 64-bit compare-and-branch forms.
(defmacro a64-prove-compare-branch (name op fixed-high)
  `(a64-prove-assembly ,name
     (and (a64-assembler-registers rt)
          (a64-assembler-relative-p 19 2 label pc labels))
     (boymoo-compiler::a64-word (list ,op rt label) pc labels)
     (a64-packed-fields
      (5 rt) (19 (loghead 19 (ash (a64-assembler-delta label pc labels) -2)))
      ,fixed-high)
     (list ,op 64 rt (a64-assembler-delta label pc labels))))

(a64-prove-compare-branch a64-decode-assembled-cbz :cbz #xb4)
(a64-prove-compare-branch a64-decode-assembled-cbnz :cbnz #xb5)

; A low part and the shifted remaining high part reconstruct an integer.
(local
 (defthm a64-assembler-join-low-and-high
   (implies (and (natp n) (integerp x))
            (equal (+ (loghead n x) (* (expt 2 n) (logtail n x))) x))
   :hints (("Goal" :use ((:instance a64-assembler-pack-as-sum
                                    (low x) (high (logtail n x))))))))

; The top bit of a six-bit unsigned number is the entire high part
; above its low five bits.
(local
 (defthm a64-assembler-top-bit-of-index
   (implies (unsigned-byte-p 6 value)
            (equal (acl2::bool->bit (logbitp 5 value)) (logtail 5 value)))
   :hints (("Goal"
            :use ((:instance acl2::loghead-identity
                             (acl2::size 1) (acl2::i (logtail 5 value))))
            :in-theory (disable acl2::loghead-identity unsigned-byte-p)))))

; Reuniting the two bit index fields recovers the full index.
(local
 (defthm a64-assembler-join-bit-index
   (implies (unsigned-byte-p 6 value)
            (equal (+ (loghead 5 value) (* 32 (logtail 5 value))) value))
   :hints (("Goal" :use ((:instance a64-assembler-join-low-and-high
                                    (n 5) (x value)))))))

; TBZ and TBNZ split the bit index between bit 31 and bits 23:19.
(defmacro a64-prove-test-bit-branch (name op fixed-high)
  `(a64-prove-assembly ,name
     (and (a64-assembler-registers rt) (unsigned-byte-p 6 bit-index)
          (a64-assembler-relative-p 14 2 label pc labels))
     (boymoo-compiler::a64-word (list ,op rt bit-index label) pc labels)
     (a64-packed-fields
      (5 rt) (14 (loghead 14 (ash (a64-assembler-delta label pc labels) -2)))
      (5 (loghead 5 bit-index)) (7 ,fixed-high)
      (ash bit-index -5))
     (list ,op rt bit-index (a64-assembler-delta label pc labels))))

(a64-prove-test-bit-branch a64-decode-assembled-tbz :tbz #x36)
(a64-prove-test-bit-branch a64-decode-assembled-tbnz :tbnz #x37)

; The two ADR fields give the low twenty-one bits of the displacement.
(local
 (defthm a64-assembler-join-address-fields
   (equal (+ (loghead 2 offset) (* 4 (loghead 19 (logtail 2 offset))))
          (loghead 21 offset))
   :hints (("Goal" :use ((:instance a64-assembler-join-low-and-high
                                    (n 2) (x (loghead 21 offset))))))))

; The fixed address opcode puts every ADR and ADRP word above UDF.
(local
 (defthm a64-assembler-address-word-above-udf
   (implies (natp high)
            (<= #x10000 (a64-packed-fields (5 rd) (19 immhi) (5 #x10) high)))
   :rule-classes (:rewrite :linear)
   :hints (("Goal" :in-theory (enable a64-assembler-pack-as-sum)))))

; ADR encodes a signed byte displacement in two fields.
(a64-prove-assembly a64-decode-assembled-adr
  (and (a64-assembler-registers rd)
       (a64-assembler-relative-p 21 0 label pc labels))
  (boymoo-compiler::a64-word (list :adr rd label) pc labels)
  (a64-packed-fields
   (5 rd) (19 (logtail 2 (loghead 21 (a64-assembler-delta label pc labels))))
   (5 #x10) (2 (loghead 2 (a64-assembler-delta label pc labels))) 0)
  (list :adr rd (a64-assembler-delta label pc labels)))

; BR and BLR preserve the register in bits 9:5.
(defmacro a64-prove-indirect-branch (name op fixed-high)
  `(a64-prove-assembly ,name
     (a64-assembler-registers rn)
     (boymoo-compiler::a64-word (list ,op rn) pc labels)
     (a64-packed-fields (5 0) (5 rn) ,fixed-high)
     (list ,op rn)))

(a64-prove-indirect-branch a64-decode-assembled-br :br #x3587c0)
(a64-prove-indirect-branch a64-decode-assembled-blr :blr #x358fc0)

; A RET item branches to the link register.
(a64-prove-assembly a64-decode-assembled-ret
  t
  (boymoo-compiler::a64-word (list :ret) pc labels)
  #xd65f03c0
  (list :ret 30))

; The supervisor call preserves all sixteen immediate bits.
(a64-prove-assembly a64-decode-assembled-svc
  (unsigned-byte-p 16 immediate)
  (boymoo-compiler::a64-word (list :svc immediate) pc labels)
  (a64-packed-fields (5 1) (16 immediate) #x6a0)
  (list :svc immediate))

; The assembler accumulates byte characters. The first four characters
; represent one word in little-endian order.
(defund a64-assembler-read-word (chars)
  (bits-le-value (list (char-code (first chars))
                       (char-code (second chars))
                       (char-code (third chars))
                       (char-code (fourth chars)))))

; Converting a byte to a character and back preserves its eight bits.
(local
 (defthm a64-assembler-char-code-low-eight
   (equal (char-code (code-char (loghead 8 value))) (loghead 8 value))
   :hints (("Goal" :use ((:instance bits-u-upper-bound (n 8) (x value)))
            :in-theory (enable bits-u-is-loghead)))))

; Reading the four bytes written by PREPEND-WORD gives the low 32 bits.
(defthm a64-assembler-read-prepended-word
  (implies (integerp word)
           (equal (a64-assembler-read-word
                   (boymoo-compiler::prepend-word word 4 chars))
                  (bits-u 32 word)))
  :hints (("Goal"
           :expand ((:free (count tail)
                           (boymoo-compiler::prepend-word word count tail)))
           :use ((:instance bits-u-split (lo 8) (w 8) (x word))
                 (:instance bits-u-split (lo 16) (w 8) (x word))
                 (:instance bits-u-split (lo 24) (w 8) (x word)))
           :in-theory (enable a64-assembler-read-word
                              bits-u-is-loghead
                              bits-field-is-loghead-of-logtail))))

; The four emitted characters precede an unchanged tail.
(defthm a64-assembler-tail-after-prepended-word
  (equal (nthcdr 4 (boymoo-compiler::prepend-word word 4 chars)) chars)
  :hints (("Goal"
           :expand ((:free (count tail)
                           (boymoo-compiler::prepend-word word count tail))))))

; For a single-word instruction, the assembler's emitted bytes recover
; the word to which the per-item correspondence theorems apply.
(defthm a64-assembler-read-single-emission
  (implies
   (and (not (member-equal (car item) '(:quad :adr-far)))
        (not (and (member-equal (car item) '(:adds :subs :cmp :cmn))
                  (boymoo-compiler::a64-zero-source-p item)))
        (unsigned-byte-p 32 (boymoo-compiler::a64-word item pc labels)))
   (equal (a64-assembler-read-word (boymoo-compiler::a64-emit item pc labels chars))
          (boymoo-compiler::a64-word item pc labels)))
  :hints (("Goal"
           :in-theory (e/d (boymoo-compiler::a64-emit)
                           (boymoo-compiler::prepend-word
                            boymoo-compiler::a64-word
                            boymoo-compiler::a64-zero-source-p)))))

; This view decodes the first two words of a character list.
(defund a64-decode-emitted-pair (chars)
  (list (a64-decode (a64-assembler-read-word chars))
        (a64-decode (a64-assembler-read-word (nthcdr 4 chars)))))

; Two prepended words appear in their written order.
(defthm a64-decode-two-prepended-words
  (implies (and (unsigned-byte-p 32 first) (unsigned-byte-p 32 second))
           (equal (a64-decode-emitted-pair
                   (boymoo-compiler::prepend-word
                    first 4 (boymoo-compiler::prepend-word second 4 chars)))
                  (list (a64-decode first) (a64-decode second))))
  :hints (("Goal"
           :in-theory (e/d (a64-decode-emitted-pair)
                           (boymoo-compiler::prepend-word)))))

; A signed page displacement is split in the same manner as the byte
; displacement of ADR. The decoder returns the displacement in bytes.
(a64-prove-assembly a64-decode-assembled-adr-page-word
  (and (a64-assembler-registers rd) (signed-byte-p 21 pages))
  (boymoo-compiler::a64-adr #x90000000 rd pages)
  (a64-packed-fields (5 rd) (19 (logtail 2 (loghead 21 pages)))
                     (5 #x10) (2 (loghead 2 pages)) 1)
  (list :adrp rd (ash pages 12)))

; The page delta uses the page of the label and the page of the first
; emitted instruction.
(defmacro a64-assembler-page-delta (label pc labels)
  `(- (ash (boymoo-compiler::a64-offset ,label ,labels) -12)
      (ash ,pc -12)))

; The second word of a far address uses the ordinary ADD immediate
; encoding when the destination is a general register.
(local
 (defthm a64-assembler-far-address-add-word
   (equal (boymoo-compiler::a64-uimm #x91000000 rd rd immediate 0)
          (boymoo-compiler::a64-word (list :add rd rd immediate) 0 nil))
   :hints (("Goal" :in-theory (e/d (boymoo-compiler::a64-word)
                                  (boymoo-compiler::a64-uimm))))))

; The far address item emits a page-relative address and the low part.
; A zero-register destination discards the results of both instructions.
(defthm a64-decode-assembled-adr-far
  (implies
   (and (a64-assembler-registers rd)
        (integerp pc)
        (integerp (boymoo-compiler::a64-offset label labels))
        (signed-byte-p 21 (a64-assembler-page-delta label pc labels)))
   (equal
    (a64-decode-emitted-pair
     (boymoo-compiler::a64-emit (list :adr-far rd label) pc labels chars))
    (list (list :adrp rd (ash (a64-assembler-page-delta label pc labels) 12))
          (if (equal rd 31)
              (list :orr-reg 64 31 31 31 :lsl 0)
            (list :add-imm 64 rd rd
                  (bits-u 12 (boymoo-compiler::a64-offset label labels)))))))
  :hints (("Goal"
           :in-theory (e/d (boymoo-compiler::a64-emit bits-u-is-loghead)
                           (boymoo-compiler::a64-adr
                            boymoo-compiler::a64-uimm
                            boymoo-compiler::a64-word
                            boymoo-compiler::prepend-word)))))

; A move-wide word loads an immediate into the destination for the
; arithmetic expansion with a zero source.
(local
 (a64-prove-assembly a64-decode-assembler-zero-source-move
   (and (a64-assembler-registers rd) (unsigned-byte-p 16 immediate))
   (boymoo-compiler::a64-wide #xd2800000 rd immediate 0)
   (a64-packed-fields (5 rd) (16 immediate) #x694)
   (list :movz 64 rd immediate 0)))

; Subtraction from the zero register produces the result and flags.
(local
 (a64-prove-assembly a64-decode-assembler-zero-source-subtract
   (a64-assembler-registers rd)
   (boymoo-compiler::a64-rrr #xeb000000 rd 31 rd)
   (a64-packed-fields (5 rd) (5 31) (6 0) (5 rd) #x758)
   (list :subs-reg 64 rd 31 rd :lsl 0)))

; Testing the moved immediate sets the flags without changing the result.
(local
 (a64-prove-assembly a64-decode-assembler-zero-source-test
   (a64-assembler-registers rd)
   (boymoo-compiler::a64-rrr #xea000000 31 rd rd)
   (a64-packed-fields (5 31) (5 rd) (6 0) (5 rd) #x750)
   (list :ands-reg 64 31 rd rd :lsl 0)))

; An immediate flag-setting operation whose source is zero emits two
; words. A retained result uses MOVZ followed by a register operation.
; A discarded result uses TST and a conditional compare whose condition
; is false after TST, so its four immediate flags take effect.
(defmacro a64-prove-zero-source-arithmetic (name op second-op flag-zero
                                                flag-nonzero)
  `(defthm ,name
     (implies
      (and (a64-assembler-registers rd) (unsigned-byte-p 12 immediate))
      (equal
       (a64-decode-emitted-pair
        (boymoo-compiler::a64-emit (list ,op rd 31 immediate) pc labels chars))
       (if (equal rd 31)
           (list (list :ands-reg 64 31 31 31 :lsl 0)
                 (list :ccmp-reg 64 31 31 1
                       (if (equal immediate 0) ,flag-zero ,flag-nonzero)))
         (list
          (list :movz 64 rd immediate 0)
          ,second-op))))
     :hints (("Goal"
              :in-theory
              (e/d (boymoo-compiler::a64-emit
                    boymoo-compiler::a64-zero-source-p
                    boymoo-compiler::a64-zero-source-words)
                   (boymoo-compiler::a64-unsigned
                    boymoo-compiler::a64-wide
                    boymoo-compiler::a64-rrr
                    boymoo-compiler::prepend-word))))))

(a64-prove-zero-source-arithmetic a64-decode-assembled-adds-zero-source
  :adds (list :ands-reg 64 31 rd rd :lsl 0) 4 0)

(a64-prove-zero-source-arithmetic a64-decode-assembled-subs-zero-source
  :subs (list :subs-reg 64 rd 31 rd :lsl 0) 6 8)

; A compare whose source is zero uses TST and the compare's fallback flags.
(defmacro a64-prove-zero-source-compare (name op flag-zero flag-nonzero)
  `(defthm ,name
     (implies
      (unsigned-byte-p 12 immediate)
      (equal
       (a64-decode-emitted-pair
        (boymoo-compiler::a64-emit (list ,op 31 immediate) pc labels chars))
       (list (list :ands-reg 64 31 31 31 :lsl 0)
             (list :ccmp-reg 64 31 31 1
                   (if (equal immediate 0) ,flag-zero ,flag-nonzero)))))
     :hints (("Goal"
              :in-theory
              (e/d (boymoo-compiler::a64-emit
                    boymoo-compiler::a64-zero-source-p
                    boymoo-compiler::a64-zero-source-words)
                   (boymoo-compiler::a64-unsigned
                    boymoo-compiler::prepend-word))))))

(a64-prove-zero-source-compare a64-decode-assembled-cmp-zero-source :cmp 6 8)
(a64-prove-zero-source-compare a64-decode-assembled-cmn-zero-source :cmn 4 0)
