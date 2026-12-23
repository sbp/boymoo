(in-package "BOYMOO-ISA")

(include-book "decode")
(include-book "x64" :dir :boymoo-compiler)

; The compiler book defines the bytes of the assembly language. The
; theorems below use those definitions, including the choice of each
; immediate and displacement size. A suffix is arbitrary in every
; theorem about an instruction or pair of instructions.

(local (include-book "ihs/logops-lemmas" :dir :system))
(local (include-book "arithmetic-5/top" :dir :system))


; The proof uses the direct field formulas and one-way byte conversions.
(local
 (in-theory (disable bits-le-bytes-of-bits-le-value
                     bits-field-of-zero-index
                     bits-u-of-low-bits-of-bits-s)))

(local
 (in-theory (disable ash loghead logext logtail acl2::logapp
                     boymoo-compiler::low-bits
                     x64-decode-byte x64-decode-unsigned x64-decode-signed
                     x64-decode-immediate x64-decode-rex)))

; This rule uses the shared bit operation for the compiler's low bits.
(local
 (defthm x64-assembly-low-bits
   (implies (and (natp width) (integerp x))
            (equal (boymoo-compiler::low-bits x width) (bits-u width x)))
   :hints (("Goal" :in-theory (enable boymoo-compiler::low-bits bits-u)))))

; The high part of a word of bytes starts at byte one.
(local
 (defthm x64-assembly-split-le
   (implies (and (posp size) (integerp x))
            (equal (+ (bits-u 8 x)
                      (* 256 (bits-u (+ -8 (* 8 size)) (floor x 256))))
                   (bits-u (* 8 size) x)))
   :hints (("Goal"
            :use ((:instance bits-u-split (lo 8) (w (* 8 (1- size)))))
            :in-theory (enable bits-field)))))

; A byte at the front of the cursor is read in one unit of its limit.
(local
 (defthm x64-assembly-read-byte
   (implies (and (posp remaining) (unsigned-byte-p 8 byte))
            (and (equal (mv-nth 0
                                (x64-decode-byte
                                 (cons remaining (cons byte tail))))
                        byte)
                 (equal (mv-nth 1
                                (x64-decode-byte
                                 (cons remaining (cons byte tail))))
                        (cons (1- remaining) tail))))
   :hints (("Goal" :in-theory (enable x64-decode-byte)))))

; This induction removes the least significant byte of the word.
(local
 (defun x64-assembly-le-induct (size remaining x)
   (declare (xargs :measure (nfix size)))
   (if (zp size)
       (list remaining x)
     (x64-assembly-le-induct (1- size) (1- remaining) (ash x -8)))))

; The unsigned reader consumes exactly the bytes of a compiler field.
(local
 (defthm x64-assembly-read-unsigned
   (implies (and (natp size) (natp remaining) (<= size remaining)
                 (integerp x))
            (and (equal (mv-nth 0
                                (x64-decode-unsigned
                                 size
                                 (cons remaining
                                       (append (boymoo-compiler::x64-le x size)
                                               tail))))
                        (bits-u (* 8 size) x))
                 (equal (mv-nth 1
                                (x64-decode-unsigned
                                 size
                                 (cons remaining
                                       (append (boymoo-compiler::x64-le x size)
                                               tail))))
                        (cons (- remaining size) tail))))
   :hints (("Goal" :in-theory (enable x64-decode-unsigned)
            :induct (x64-assembly-le-induct size remaining x)))))

; This rule gives the length of a little-endian compiler field.
(local
 (defthm x64-assembly-le-length
   (equal (len (boymoo-compiler::x64-le x size)) (nfix size))))

(local (in-theory (disable boymoo-compiler::x64-le)))

; A signed reader interprets the same bytes as a two's-complement word.
(local
 (defthm x64-assembly-read-signed
   (implies (and (natp size) (<= size remaining) (natp remaining)
                 (integerp x))
            (and (equal (mv-nth 0
                                (x64-decode-signed
                                 size
                                 (cons remaining
                                       (append (boymoo-compiler::x64-le x size)
                                               tail))))
                        (bits-s (* 8 size) (bits-u (* 8 size) x)))
                 (equal (mv-nth 1
                                (x64-decode-signed
                                 size
                                 (cons remaining
                                       (append (boymoo-compiler::x64-le x size)
                                               tail))))
                        (cons (- remaining size) tail))))
   :hints (("Goal" :in-theory (enable x64-decode-signed)))))

; The fields of a byte consisting of two, three and three bits are
; disjoint. ModRM and SIB use this layout.
(local
 (defthm x64-assembly-fields-2-3-3
   (implies (and (unsigned-byte-p 2 high) (unsigned-byte-p 3 middle)
                 (unsigned-byte-p 3 low))
            (let ((byte (+ (* 64 high) (* 8 middle) low)))
              (and (unsigned-byte-p 8 byte)
                   (equal (bits-field 6 2 byte) high)
                   (equal (bits-field 3 3 byte) middle)
                   (equal (bits-u 3 byte) low))))
   :hints (("Goal" :in-theory (enable bits-field bits-u-is-mod)))))

; The split register number is recovered from its low bits and its
; extension bit.
(local
 (defthm x64-assembly-register-number
   (implies (boymoo-compiler::x64-register-p reg)
            (and (bitp (boymoo-compiler::x64-high-bit reg))
                 (equal (+ (bits-u 3 reg)
                           (* 8 (boymoo-compiler::x64-high-bit reg)))
                        reg)))
   :hints (("Goal" :in-theory (enable bits-u-is-mod)))))

; The MOV and arithmetic forms that write a byte register request REX
; for the four low byte registers that otherwise name high bytes.
(local
 (defthm x64-assembly-read-register
   (implies (and (boymoo-compiler::x64-register-p reg)
                 (equal extension (boymoo-compiler::x64-high-bit reg))
                 (or (not (equal width 8))
                     (not (equal (bits-u 8 rex) 0))
                     (and (equal extension 0)
                          (not (boymoo-compiler::x64-byte-register-p reg)))))
            (equal (x64-decode-register (bits-u 3 reg) extension width rex)
                   reg))
   :hints (("Goal" :in-theory (enable bits-u-is-mod)))))

; This function gives the effective REX byte for an assembler ModRM
; instruction. Zero means the compiler omits the prefix.
(local
 (defund x64-assembly-rex (w force reg rm)
   (let ((fields (boymoo-compiler::x64-rex-bits w reg rm)))
     (if (or force (not (equal fields 0)))
         (+ #x40 fields)
       0))))

; REX uses four independent bits, including in the absence of a prefix.
(local
 (defthm x64-assembly-rex-field-values
   (implies (and (bitp w) (bitp r) (bitp x) (bitp b))
            (let* ((fields (+ (* 8 w) (* 4 r) (* 2 x) b))
                   (rex (if (or force (not (equal fields 0)))
                            (+ #x40 fields)
                          0)))
              (and (or (equal rex 0) (and (<= #x40 rex) (<= rex #x4f)))
                   (unsigned-byte-p 8 rex)
                   (equal (bits-bit 8 rex) 0)
                   (equal (bits-bit 3 rex) w)
                   (equal (bits-bit 2 rex) r)
                   (equal (bits-bit 1 rex) x)
                   (equal (bits-bit 0 rex) b)
                   (implies (or force (equal w 1) (equal r 1)
                                (equal x 1) (equal b 1))
                            (not (equal rex 0))))))
   :hints (("Goal" :in-theory (enable bitp)
            :cases ((equal w 0) (equal r 0) (equal x 0) (equal b 0))))))

; These rules identify the decoded REX fields for an assembler operand.
(local
 (defthm x64-assembly-rex-fields
   (implies
    (and (bitp w) (boymoo-compiler::x64-register-p reg)
         (boymoo-compiler::x64-rm-p rm))
    (let* ((rex (x64-assembly-rex w force reg rm))
           (base (if (integerp rm) rm (cadr rm)))
           (index (and (not (integerp rm)) (consp (cdddr rm)) (caddr rm))))
      (and (or (equal rex 0) (and (<= #x40 rex) (<= rex #x4f)))
           (unsigned-byte-p 8 rex)
           (equal (bits-bit 8 rex) 0)
           (equal (bits-bit 3 rex) w)
           (equal (bits-bit 2 rex) (boymoo-compiler::x64-high-bit reg))
           (equal (bits-bit 1 rex)
                  (if index (boymoo-compiler::x64-high-bit index) 0))
           (equal (bits-bit 0 rex) (boymoo-compiler::x64-high-bit base))
           (implies (or force (equal w 1)
                        (equal (boymoo-compiler::x64-high-bit reg) 1)
                        (and index (equal (boymoo-compiler::x64-high-bit index) 1))
                        (equal (boymoo-compiler::x64-high-bit base) 1))
                    (not (equal rex 0))))))
   :hints (("Goal" :in-theory (enable x64-assembly-rex bitp)
            :do-not-induct t))))

; The decoder's operand syntax gives absent fields explicit values.
(defund x64-assembly-operand (operand)
  (cond ((atom operand) operand)
        ((eq (car operand) :i) (list :i (cadr operand)))
        ((not (eq (car operand) :m)) operand)
        ((consp (cdddr operand))
         (list :m (cadr operand) (caddr operand) (cadddr operand)
               (car (cddddr operand))))
        (t (list :m (cadr operand) nil 1 (caddr operand)))))

; Reading an absent displacement consumes no bytes and gives zero.
(local
 (defthm x64-assembly-read-no-displacement
   (and (equal (mv-nth 0 (x64-decode-signed 0 cursor)) 0)
        (equal (mv-nth 1 (x64-decode-signed 0 cursor)) cursor))
   :hints (("Goal" :in-theory (enable x64-decode-signed x64-decode-unsigned)))))

; The compiler's signed-field test has the same bounds as signed-byte-p.
(local
 (defthm x64-assembly-signed-field
   (implies (posp width)
            (equal (boymoo-compiler::x64-signed-p x width)
                   (signed-byte-p width x)))
   :hints (("Goal" :in-theory (enable signed-byte-p acl2::ash-to-floor)))))

; The SIB scale field encodes the exponent of the index multiplier.
(local
 (defthm x64-assembly-sib-scale
   (implies (member-equal scale '(1 2 4 8))
            (equal (ash 1 (boymoo-compiler::x64-scale-bits scale)) scale))))

(local
 (in-theory (disable boymoo-compiler::x64-scale-bits
                     boymoo-compiler::x64-signed-p
                     boymoo-compiler::x64-high-bit
                     x64-decode-register)))

; This function puts the three fields of a ModRM or SIB byte together.
(local
 (defund x64-assembly-pack-2-3-3 (high middle low)
   (+ (* 64 high) (* 8 middle) low)))

; A decoder field reader inverts the corresponding packed field.
(local
 (defthm x64-assembly-fields-of-pack
   (implies (and (unsigned-byte-p 2 high) (unsigned-byte-p 3 middle)
                 (unsigned-byte-p 3 low))
            (let ((byte (x64-assembly-pack-2-3-3 high middle low)))
              (and (unsigned-byte-p 8 byte)
                   (equal (bits-field 6 2 byte) high)
                   (equal (bits-field 3 3 byte) middle)
                   (equal (bits-u 3 byte) low))))
   :hints (("Goal" :in-theory (enable x64-assembly-pack-2-3-3)
            :use x64-assembly-fields-2-3-3))))

; This equation exposes the fields of the ModRM and SIB bytes.
(local
 (defthm x64-assembly-modrm-layout
   (implies
    (and (boymoo-compiler::x64-register-p reg)
         (boymoo-compiler::x64-rm-p rm))
    (equal
     (boymoo-compiler::x64-modrm reg rm)
     (let ((reg-field (bits-u 3 reg)))
       (if (integerp rm)
           (list (x64-assembly-pack-2-3-3 3 reg-field (bits-u 3 rm)))
         (let* ((indexed (consp (cdddr rm)))
                (disp (if indexed (car (cddddr rm)) (caddr rm)))
                (base (bits-u 3 (cadr rm)))
                (mode (cond ((and (equal disp 0) (not (equal base 5))) 0)
                            ((signed-byte-p 8 disp) 1)
                            (t 2)))
                (field (boymoo-compiler::x64-le
                        disp (x64-decode-disp-size mode))))
           (cond (indexed
                  (list* (x64-assembly-pack-2-3-3 mode reg-field 4)
                         (x64-assembly-pack-2-3-3
                          (boymoo-compiler::x64-scale-bits (cadddr rm))
                          (bits-u 3 (caddr rm)) base)
                         field))
                 ((equal base 4)
                  (list* (x64-assembly-pack-2-3-3 mode reg-field 4) #x24 field))
                 (t (cons (x64-assembly-pack-2-3-3 mode reg-field base)
                          field))))))))
   :hints (("Goal" :in-theory (enable x64-assembly-pack-2-3-3)
            :do-not-induct t))))

(local (in-theory (disable boymoo-compiler::x64-modrm)))

; A scale exponent always fits in the two high bits of a SIB byte.
(local
 (defthm x64-assembly-sib-scale-width
   (unsigned-byte-p 2 (boymoo-compiler::x64-scale-bits scale))
   :hints (("Goal" :in-theory (enable boymoo-compiler::x64-scale-bits)))))

; The first byte of the compiler's ModRM field carries the register or
; opcode extension in its middle three bits. The complete field fits
; in six bytes, including an optional SIB and signed displacement.
(local
 (defthm x64-assembly-modrm-fields
   (implies (and (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm))
            (let ((bytes (boymoo-compiler::x64-modrm reg rm)))
              (and (consp bytes)
                   (unsigned-byte-p 8 (car bytes))
                   (equal (bits-field 3 3 (car bytes)) (bits-u 3 reg))
                   (<= (len bytes) 6))))
   :hints (("Goal" :do-not-induct t))))

; A high register requires a REX prefix in either ModRM field.
(local
 (defthm x64-assembly-rex-for-extended-register
   (implies (and (bitp w) (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm)
                 (or (<= 8 reg) (and (integerp rm) (<= 8 rm))))
            (not (equal (x64-assembly-rex w force reg rm) 0)))
   :hints (("Goal" :in-theory (enable x64-assembly-rex
                                      boymoo-compiler::x64-high-bit bitp)))))

; A register whose number fits in three bits has no extension bit.
(local
 (defthm x64-assembly-high-bit-when-small
   (implies (and (integerp reg) (< reg 8))
            (equal (boymoo-compiler::x64-high-bit reg) 0))
   :hints (("Goal" :in-theory (enable boymoo-compiler::x64-high-bit)))))

; A register whose number fits in two bits never needs byte renaming.
(local
 (defthm x64-assembly-read-small-register
   (implies (and (natp reg) (< reg 4))
            (equal (x64-decode-register reg 0 width rex) reg))
   :hints (("Goal" :in-theory (enable x64-decode-register)))))

; The decoded register number also recovers a low field fixed by a
; addressing-mode test, such as ModRM.r/m equal to 4 or 5.
(local
 (defthm x64-assembly-register-from-low-field
   (implies (and (boymoo-compiler::x64-register-p reg)
                 (equal (bits-u 3 reg) low))
            (equal (+ low (* 8 (boymoo-compiler::x64-high-bit reg))) reg))
   :hints (("Goal" :use x64-assembly-register-number))))

; The ModRM r/m field and the bytes that follow it yield the assembler's
; register or memory operand. An eight-bit register needs its proper REX
; interpretation.
(local
 (defthm x64-assembly-read-rm
   (implies
    (and (bitp w) (boymoo-compiler::x64-register-p reg)
         (boymoo-compiler::x64-rm-p rm)
         (natp remaining) (<= 5 remaining)
         (or (not (integerp rm))
             (not (equal width 8))
             (not (boymoo-compiler::x64-byte-register-p rm))
             (not (equal (x64-assembly-rex w force reg rm) 0))))
    (let ((bytes (boymoo-compiler::x64-modrm reg rm)))
      (mv-let (operand next)
        (x64-decode-rm (car bytes) (x64-assembly-rex w force reg rm)
                       width (cons remaining (append (cdr bytes) tail)))
        (and (equal operand (x64-assembly-operand rm))
             (equal next (cons (- remaining (len (cdr bytes))) tail))))))
   :hints (("Goal" :in-theory (enable x64-assembly-operand)
            :do-not-induct t))))

(local
 (in-theory (disable x64-assembly-modrm-layout x64-decode-rm)))

; The complete ModRM, SIB and displacement field fits within six bytes.
(local
 (defthm x64-assembly-modrm-length-bound
   (implies (and (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm))
            (<= (len (boymoo-compiler::x64-modrm reg rm)) 6))
   :rule-classes :linear
   :hints (("Goal" :use x64-assembly-modrm-fields))))

; At most five bytes can follow ModRM before the next instruction field.
(local
 (defthm x64-assembly-modrm-tail-length-bound
   (implies (and (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm))
            (<= (len (cdr (boymoo-compiler::x64-modrm reg rm))) 5))
   :rule-classes :linear
   :hints (("Goal" :in-theory (enable x64-assembly-modrm-layout)))))

; Reading the first byte of a known prefix keeps its remaining bytes.
(local
 (defthm x64-assembly-read-byte-from-prefix
   (implies (and (posp remaining) (consp prefix)
                 (unsigned-byte-p 8 (car prefix)))
            (mv-let (byte next)
              (x64-decode-byte (cons remaining (append prefix tail)))
              (and (equal byte (car prefix))
                   (equal next (cons (1- remaining)
                                     (append (cdr prefix) tail))))))
   :hints (("Goal" :in-theory (enable x64-decode-byte)))))

; The reg field of an assembler ModRM byte decodes the register itself.
(local
 (defthm x64-assembly-read-reg-field
   (implies
    (and (bitp w) (boymoo-compiler::x64-register-p reg)
         (boymoo-compiler::x64-rm-p rm)
         (or (not (equal width 8))
             (not (boymoo-compiler::x64-byte-register-p reg))
             (not (equal (x64-assembly-rex w force reg rm) 0))))
    (equal (x64-decode-reg-field
            (car (boymoo-compiler::x64-modrm reg rm))
            (x64-assembly-rex w force reg rm) width)
           reg))
   :hints (("Goal" :do-not-induct t))))

; The two-operand reader consumes the ModRM, SIB and displacement
; bytes and recovers the assembler's register and r/m operands.
(local
 (defthm x64-assembly-read-reg-rm
   (implies
    (and (bitp w) (boymoo-compiler::x64-register-p reg)
         (boymoo-compiler::x64-rm-p rm)
         (natp remaining) (<= 6 remaining)
         (or (not (equal reg-width 8))
             (not (boymoo-compiler::x64-byte-register-p reg))
             (not (equal (x64-assembly-rex w force reg rm) 0)))
         (or (not (equal rm-width 8))
             (not (boymoo-compiler::x64-byte-register-p rm))
             (not (equal (x64-assembly-rex w force reg rm) 0))))
    (let ((bytes (boymoo-compiler::x64-modrm reg rm)))
      (mv-let (reg-result rm-result next)
        (x64-decode-reg-rm (x64-assembly-rex w force reg rm) reg-width rm-width
                           (cons remaining (append bytes tail)))
        (and (equal reg-result reg)
             (equal rm-result (x64-assembly-operand rm))
             (equal next (cons (- remaining (len bytes)) tail))))))
   :hints (("Goal" :in-theory (disable x64-decode-reg-field)
            :do-not-induct t))))

; The immediate reader consumes a compiler field and applies its
; architectural sign-extension rule.
(local
 (defthm x64-assembly-read-immediate
   (implies (and (natp size) (natp remaining) (<= size remaining)
                 (integerp x))
            (mv-let (imm next)
              (x64-decode-immediate
               size signedp
               (cons remaining (append (boymoo-compiler::x64-le x size) tail)))
              (and (equal imm
                          (list :i (if signedp
                                       (bits-s (* 8 size) x)
                                     (bits-u (* 8 size) x))))
                   (equal next (cons (- remaining size) tail)))))
   :hints (("Goal" :in-theory (enable x64-decode-immediate)))))

; This function gives the bytes before the opcode for an effective REX.
(local
 (defund x64-assembly-prefix (rex)
   (if (equal rex 0) nil (list rex))))

; The first opcode follows either zero or one prefix bytes.
(local
 (defthm x64-assembly-prefix-length
   (equal (len (x64-assembly-prefix rex))
          (if (equal rex 0) 0 1))
   :hints (("Goal" :in-theory (enable x64-assembly-prefix)))))

; If the next byte is an opcode, the scanner consumes it and stops.
(local
 (defthm x64-assembly-scan-opcode
   (implies (and (posp remaining) (unsigned-byte-p 8 opcode)
                 (or (< opcode #x40) (< #x4f opcode)))
            (mv-let (byte prefix next)
              (x64-decode-rex (cons remaining (cons opcode tail)) rex)
              (and (equal byte opcode) (equal prefix rex)
                   (equal next (cons (1- remaining) tail)))))
   :hints (("Goal" :expand ((x64-decode-rex
                             (cons remaining (cons opcode tail)) rex))))))

; A REX byte immediately before the opcode is consumed first.
(local
 (defthm x64-assembly-scan-rex-opcode
   (implies (and (natp remaining) (<= 2 remaining)
                 (unsigned-byte-p 8 rex) (<= #x40 rex) (<= rex #x4f)
                 (unsigned-byte-p 8 opcode) (or (< opcode #x40) (< #x4f opcode)))
            (mv-let (byte prefix next)
              (x64-decode-rex (list* remaining rex opcode tail) 0)
              (and (equal byte opcode) (equal prefix rex)
                   (equal next (cons (- remaining 2) tail)))))
   :hints (("Goal" :expand ((x64-decode-rex (list* remaining rex opcode tail) 0))))))

; This predicate recognizes an absent prefix or a single REX byte.
(local
 (defund x64-assembly-valid-rex-p (rex)
   (or (equal rex 0)
       (and (unsigned-byte-p 8 rex) (<= #x40 rex) (<= rex #x4f)))))

; The compiler elects to omit REX or writes a byte in the REX range.
(local
 (defthm x64-assembly-valid-rex
   (implies (and (bitp w) (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm))
            (x64-assembly-valid-rex-p (x64-assembly-rex w force reg rm)))
   :hints (("Goal" :in-theory (enable x64-assembly-valid-rex-p)
            :use x64-assembly-rex-fields))))

; The prefix scanner reads a primary opcode after the optional REX.
(local
 (defthm x64-assembly-read-opcode
   (implies
    (and (x64-assembly-valid-rex-p rex)
         (unsigned-byte-p 8 opcode)
         (or (< opcode #x40) (< #x4f opcode))
         (natp remaining) (<= 2 remaining))
    (mv-let (op prefix next)
      (x64-decode-rex
       (cons remaining (append (x64-assembly-prefix rex) (cons opcode tail)))
       0)
      (and (equal op opcode)
           (equal prefix rex)
           (equal next (cons (- remaining (+ 1 (len (x64-assembly-prefix rex))))
                             tail)))))
   :hints (("Goal" :in-theory (enable x64-assembly-prefix x64-assembly-valid-rex-p)))))

; The compiler puts REX, opcode, ModRM and any further fields in order.
(local
 (defthm x64-assembly-op-layout
   (implies (and (bitp w) (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm))
            (equal (boymoo-compiler::x64-op w force opcode reg rm rest)
                   (append (x64-assembly-prefix (x64-assembly-rex w force reg rm))
                           opcode (boymoo-compiler::x64-modrm reg rm) rest)))
   :hints (("Goal" :in-theory (enable x64-assembly-prefix x64-assembly-rex
                                      boymoo-compiler::x64-high-bit bitp)))))

; The compiler's short register form puts the register in the opcode.
(local
 (defthm x64-assembly-short-op-layout
   (implies (and (bitp w) (boymoo-compiler::x64-register-p reg))
            (equal (boymoo-compiler::x64-short-op w opcode reg rest)
                   (append (x64-assembly-prefix (x64-assembly-rex w nil 0 reg))
                           (cons (+ opcode (bits-u 3 reg)) rest))))
   :hints (("Goal" :in-theory (enable x64-assembly-prefix x64-assembly-rex
                                      boymoo-compiler::x64-high-bit bitp)))))

(local
 (in-theory (disable boymoo-compiler::x64-op boymoo-compiler::x64-short-op
                     x64-decode-reg-rm x64-decode-reg-field)))

; This function resumes decoding after reading the primary opcode.
(local
 (defund x64-assembly-after-opcode (opcode rex bytes)
   (mv-let (instruction next)
     (x64-decode-opcode opcode rex
                        (cons (- 14 (len (x64-assembly-prefix rex))) bytes))
     (x64-decode-finish instruction next))))

; Opening the public decoder consumes the prefix and the primary opcode.
(local
 (defthm x64-assembly-decode-prefixed
   (implies
    (and (x64-assembly-valid-rex-p rex)
         (unsigned-byte-p 8 opcode)
         (or (< opcode #x40) (< #x4f opcode)))
    (equal (mv-list 3
                    (x64-decode (append (x64-assembly-prefix rex)
                                        (cons opcode bytes))))
           (mv-list 3 (x64-assembly-after-opcode opcode rex bytes))))
   :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode)
                                    (x64-decode-primary x64-decode-finish))))))

; A suffix appends after the instruction's final field.
(local
 (defthm x64-assembly-append-associative
   (equal (append (append x y) z) (append x y z))))

; A byte access on the compiler's four low-byte aliases forces REX.
(local
 (defthm x64-assembly-rex-when-forced
   (implies (and force (bitp w) (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm))
            (not (equal (x64-assembly-rex w force reg rm) 0)))
   :hints (("Goal" :in-theory (enable x64-assembly-rex
                                      boymoo-compiler::x64-high-bit bitp)))))

; This function gives the decoded form of MOV when the assembler writes
; the shortest immediate encoding for a register.
(defund x64-assembly-register-move (reg value)
  (let ((unsigned (bits-u 64 value)))
    (cond ((< unsigned #x100000000)
           (list :mov 32 reg (list :i unsigned)))
          ((<= #xffffffff80000000 unsigned)
           (list :mov 64 reg (list :i (bits-s 32 unsigned))))
          (t (list :mov 64 reg (list :i unsigned))))))

; This function gives the instruction corresponding to an assembly item
; that encodes one instruction without referring to a label.
(defund x64-assembly-instruction (item)
  (let* ((op (car item))
         (a (cadr item))
         (b (caddr item))
         (c (cadddr item))
         (dst (x64-assembly-operand a))
         (src (x64-assembly-operand b)))
    (case op
      (:mov
       (if (and (integerp a) (consp b) (eq (car b) :i))
           (x64-assembly-register-move a (cadr b))
         (list :mov 64 dst src)))
      (:movzx8 (list :movzx 32 8 a src))
      (:movzx32 (list :mov 32 a src))
      (:st8 (list :mov 8 dst
                  (if (consp b) (list :i (bits-u 8 (cadr b))) b)))
      ((:lea :imul :bsf :bsr) (list op 64 a src))
      ((:add :or :adc :sbb :and :sub :xor :cmp :test :shl :shr :sar :bt)
       (list op 64 dst src))
      ((:not :neg :mul :imul1 :div :idiv) (list op 64 dst))
      (:imul3 (list :imul3 64 a src (x64-assembly-operand c)))
      (:cmov (list :cmov 64 a b (x64-assembly-operand c)))
      ((:jmp-r :call-r :push :pop) (list op a))
      ((:ret :syscall :cqo) (list op))
      (otherwise nil))))

; A REX prefix contains at most one byte.
(local
 (defthm x64-assembly-prefix-length-bound
   (<= (len (x64-assembly-prefix rex)) 1)
   :rule-classes :linear))

; Lengths add when the assembler concatenates byte fields.
(local
 (defthm x64-assembly-len-append
   (equal (len (append x y)) (+ (len x) (len y)))))

(local (in-theory (disable x64-assembly-prefix-length)))

; The zero-extending byte move writes a 32-bit register from the byte
; selected by the compiler's register or memory operand.
(local
 (defthm x64-assembly-decode-movzx8
   (implies (boymoo-compiler::x64-movzx8 reg src)
            (equal (mv-list 3 (x64-decode
                               (append (boymoo-compiler::x64-movzx8 reg src) tail)))
                   (list :ok (list :movzx 32 8 reg (x64-assembly-operand src))
                         (len (boymoo-compiler::x64-movzx8 reg src)))))
   :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode)
                                    (x64-decode))
            :do-not-induct t))))

; This macro states the decoder equality for one compiler encoding and
; its expected syntax. A field that took part in the encoding remains
; available to the proof regardless of the following bytes.
(local
 (defmacro x64-assembly-prove-encoding (name bytes valid instruction &key cases enable disable)
   `(defthm ,name
      (implies ,valid
               (equal (mv-list 3 (x64-decode (append ,bytes tail)))
                      (list :ok ,instruction (len ,bytes))))
      :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode ,@enable)
                                     (x64-decode ,@disable))
               :do-not-induct t ,@(and cases (list :cases cases)))))))

; A register already has the decoder's operand representation.
(local
 (defthm x64-assembly-operand-of-register
   (implies (integerp reg)
            (equal (x64-assembly-operand reg) reg))
   :hints (("Goal" :in-theory (enable x64-assembly-operand)))))

; A memory operand remains a list in the decoder's syntax.
(local
 (defthm x64-assembly-operand-is-memory
   (implies (boymoo-compiler::x64-memory-p memory)
            (and (consp (x64-assembly-operand memory))
                 (equal (car (x64-assembly-operand memory)) :m)))
   :hints (("Goal" :in-theory (enable x64-assembly-operand)))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-movzx32 (boymoo-compiler::x64-movzx32 reg src)
  (boymoo-compiler::x64-movzx32 reg src)
  (list :mov 32 reg (x64-assembly-operand src))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-st8 (boymoo-compiler::x64-st8 dst src)
  (boymoo-compiler::x64-st8 dst src)
  (list :mov 8 (x64-assembly-operand dst)
        (if (consp src) (list :i (bits-u 8 (cadr src))) src))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-lea (boymoo-compiler::x64-op 1 nil '(#x8d) reg rm nil)
  (and (boymoo-compiler::x64-register-p reg) (boymoo-compiler::x64-memory-p rm))
  (list :lea 64 reg (x64-assembly-operand rm))))

; The three low bits of a register opcode hold only the register field.
(local
 (defthm x64-assembly-short-op-field
   (implies (unsigned-byte-p 3 low)
            (and (equal (bits-u 3 (+ #x50 low)) low)
                 (equal (bits-u 3 (+ #x58 low)) low)
                 (equal (bits-u 3 (+ #xb8 low)) low)))
   :hints (("Goal" :in-theory (enable bits-u-is-mod)))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-push-pop (boymoo-compiler::x64-push-pop opcode reg)
  (and (member-equal opcode '(#x50 #x58))
       (boymoo-compiler::x64-push-pop opcode reg))
  (list (if (equal opcode #x50) :push :pop) reg)
  :cases ((equal opcode #x50))))

; A register r/m operand selects ModRM mode 11.
(local
 (defthm x64-assembly-modrm-register-mode
   (implies (and (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-register-p rm))
            (and (equal (bits-field 6 2
                                    (car (boymoo-compiler::x64-modrm reg rm)))
                        3)
                 (equal (len (cdr (boymoo-compiler::x64-modrm reg rm))) 0)
                 (equal (len (boymoo-compiler::x64-modrm reg rm)) 1)))
   :hints (("Goal" :in-theory (enable x64-assembly-modrm-layout)))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-indirect
  (boymoo-compiler::x64-op 0 nil '(#xff) extension reg nil)
  (and (boymoo-compiler::x64-register-p reg) (member-equal extension '(2 4)))
  (list (if (equal extension 2) :call-r :jmp-r) reg)
  :cases ((equal extension 2))))

; A bare opcode has no REX prefix.
(local
 (defthm x64-assembly-decode-bare-opcode
   (implies (and (unsigned-byte-p 8 opcode)
                 (or (< opcode #x40) (< #x4f opcode)))
            (equal (mv-list 3 (x64-decode (cons opcode bytes)))
                   (mv-list 3 (x64-assembly-after-opcode opcode 0 bytes))))
   :hints (("Goal" :use ((:instance x64-assembly-decode-prefixed (rex 0)))
            :in-theory (e/d (x64-assembly-valid-rex-p) (x64-decode))))))

; An explicit REX byte precedes the primary opcode in accumulator forms.
(local
 (defthm x64-assembly-decode-explicit-rex
   (implies (and (unsigned-byte-p 8 rex) (<= #x40 rex) (<= rex #x4f)
                 (unsigned-byte-p 8 opcode)
                 (or (< opcode #x40) (< #x4f opcode)))
            (equal (mv-list 3 (x64-decode (list* rex opcode bytes)))
                   (mv-list 3 (x64-assembly-after-opcode opcode rex bytes))))
   :hints (("Goal" :use x64-assembly-decode-prefixed
            :in-theory (e/d (x64-assembly-valid-rex-p x64-assembly-prefix)
                            (x64-decode))))))

; An assembler immediate already specifies the value carried in its
; decoded operand, with the operand list in its canonical form.
(local
 (defthm x64-assembly-operand-of-immediate
   (implies (boymoo-compiler::x64-immediate-p imm)
            (equal (x64-assembly-operand imm) (list :i (cadr imm))))
   :hints (("Goal" :in-theory (enable x64-assembly-operand)))))

; An explicit byte supplies the immediate without sign extension for
; the shift and BT encodings.
(local
 (defthm x64-assembly-read-unsigned-immediate-byte
   (implies (and (posp remaining) (unsigned-byte-p 8 byte))
            (mv-let (imm next)
              (x64-decode-immediate 1 nil (list* remaining byte tail))
              (and (equal imm (list :i byte))
                   (equal next (cons (1- remaining) tail)))))
   :hints (("Goal" :in-theory (enable boymoo-compiler::x64-le)
            :use ((:instance x64-assembly-read-immediate
                             (size 1) (signedp nil) (x byte)))))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-arithmetic (boymoo-compiler::x64-arithmetic number dst src)
  (and (member-equal number '(0 1 2 3 4 5 6 7))
       (boymoo-compiler::x64-arithmetic number dst src))
  (list (x64-decode-alu-op number) 64
        (x64-assembly-operand dst) (x64-assembly-operand src))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-test (boymoo-compiler::x64-test dst src)
  (boymoo-compiler::x64-test dst src)
  (list :test 64 (x64-assembly-operand dst) (x64-assembly-operand src))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-unary (boymoo-compiler::x64-unary 1 '(#xf7) extension rm)
  (and (member-equal extension '(2 3 4 5 6 7))
       (boymoo-compiler::x64-unary 1 '(#xf7) extension rm))
  (list (case extension
          (2 :not) (3 :neg) (4 :mul) (5 :imul1) (6 :div) (otherwise :idiv))
        64 (x64-assembly-operand rm))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-register-rm
  (boymoo-compiler::x64-reg-rm (list #x0f opcode) reg rm)
  (and (member-equal opcode '(#xaf #xbc #xbd))
       (boymoo-compiler::x64-reg-rm (list #x0f opcode) reg rm))
  (list (case opcode (#xaf :imul) (#xbc :bsf) (otherwise :bsr))
        64 reg (x64-assembly-operand rm))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-imul3 (boymoo-compiler::x64-imul3 reg rm imm)
  (boymoo-compiler::x64-imul3 reg rm imm)
  (list :imul3 64 reg (x64-assembly-operand rm) (x64-assembly-operand imm))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-shift (boymoo-compiler::x64-shift extension dst count)
  (and (member-equal extension '(4 5 7))
       (boymoo-compiler::x64-shift extension dst count))
  (list (case extension (4 :shl) (5 :shr) (otherwise :sar))
        64 (x64-assembly-operand dst) (x64-assembly-operand count))
  :enable (x64-assembly-operand)))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-bt (boymoo-compiler::x64-bt dst index)
  (boymoo-compiler::x64-bt dst index)
  (list :bt 64 (x64-assembly-operand dst) (x64-assembly-operand index))))

; The decoder recovers every condition that the assembler accepts.
(local
 (defthm x64-assembly-condition-fields
   (implies (boymoo-compiler::x64-condition condition)
            (let ((number (boymoo-compiler::x64-condition condition)))
              (and (unsigned-byte-p 4 number)
                   (equal (x64-decode-condition number) condition)
                   (equal (bits-u 4 (+ #x40 number)) number)
                   (equal (bits-u 4 (+ #x70 number)) number)
                   (equal (bits-u 4 (+ #x80 number)) number)
                   (equal (bits-u 4 (+ #x90 number)) number))))))

; An accepted condition occupies the low four bits of its opcode.
(local
 (defthm x64-assembly-condition-integer
   (implies (boymoo-compiler::x64-condition condition)
            (integerp (boymoo-compiler::x64-condition condition)))))

(local
 (defthm x64-assembly-condition-range
   (implies (boymoo-compiler::x64-condition condition)
            (and (<= 0 (boymoo-compiler::x64-condition condition))
                 (< (boymoo-compiler::x64-condition condition) 16)))
   :rule-classes :linear))

(local (in-theory (disable boymoo-compiler::x64-condition)))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-cmov (boymoo-compiler::x64-cmov condition reg rm)
  (boymoo-compiler::x64-cmov condition reg rm)
  (list :cmov 64 condition reg (x64-assembly-operand rm))))

; If an unsigned 64-bit immediate fits in 32 bits, truncating it to
; those bits preserves the value.
(local
 (defthm x64-assembly-mov-fits-dword
   (implies (< (bits-u 64 value) #x100000000)
            (equal (bits-u 32 value) (bits-u 64 value)))
   :hints (("Goal" :in-theory (disable bits-u-of-bits-u)
            :use ((:instance bits-u-of-bits-u (m 32) (n 64) (x value)))))))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-mov (boymoo-compiler::x64-mov dst src)
  (boymoo-compiler::x64-mov dst src)
  (x64-assembly-instruction (list :mov dst src))
  :enable (x64-assembly-instruction x64-assembly-register-move)))

; This function gives the SETcc prefix of the two-instruction SET item.
(defund x64-assembly-set-prefix (condition reg)
  (boymoo-compiler::x64-op
   0 (boymoo-compiler::x64-byte-register-p reg)
   (list #x0f (+ #x90 (boymoo-compiler::x64-condition condition))) 0 reg nil))

(local
 (x64-assembly-prove-encoding
  x64-assembly-decode-setcc (x64-assembly-set-prefix condition reg)
  (and (boymoo-compiler::x64-condition condition)
       (boymoo-compiler::x64-register-p reg))
  (list :setcc condition reg)
  :enable (x64-assembly-set-prefix)))

; The encoder emits SETcc and MOVZX with the same byte register.
(local
 (defthm x64-assembly-set-pair
   (implies (and (boymoo-compiler::x64-condition condition)
                 (boymoo-compiler::x64-register-p reg))
            (equal (boymoo-compiler::x64-set condition reg)
                   (append (x64-assembly-set-prefix condition reg)
                           (boymoo-compiler::x64-movzx8 reg reg))))
   :hints (("Goal" :in-theory (enable x64-assembly-set-prefix)))))

; A legal register can be both the source and destination of MOVZX.
(local
 (defthm x64-assembly-movzx8-of-register-is-encoded
   (implies (boymoo-compiler::x64-register-p reg)
            (consp (boymoo-compiler::x64-movzx8 reg reg)))))

; Skipping all bytes of a prefix leaves the original suffix.
(local
 (defthm x64-assembly-nthcdr-past-prefix
   (equal (nthcdr (len prefix) (append prefix tail)) tail)))

(local
 (in-theory (disable boymoo-compiler::x64-movzx8
                     boymoo-compiler::x64-movzx32
                     boymoo-compiler::x64-st8 boymoo-compiler::x64-mov
                     boymoo-compiler::x64-arithmetic boymoo-compiler::x64-test
                     boymoo-compiler::x64-unary boymoo-compiler::x64-reg-rm
                     boymoo-compiler::x64-imul3 boymoo-compiler::x64-shift
                     boymoo-compiler::x64-bt boymoo-compiler::x64-cmov
                     boymoo-compiler::x64-push-pop)))

; Every compiler item that produces one instruction without a label
; decodes to its normalized instruction and exact byte length.
(defthm x64-decode-of-assembler-encode
  (let ((bytes (boymoo-compiler::x64-encode item)))
    (implies (and bytes (not (eq (car item) :set)))
             (equal (mv-list 3 (x64-decode (append bytes tail)))
                    (list :ok (x64-assembly-instruction item) (len bytes)))))
  :hints (("Goal" :in-theory (e/d (x64-assembly-instruction
                                  x64-assembly-after-opcode)
                                 (x64-decode))
           :do-not-induct t)))

; The two decoded instructions for SET use the same register, and their
; lengths account for all bytes of the item.
(defthm x64-decode-of-assembler-set
  (let ((bytes (boymoo-compiler::x64-encode (list :set condition reg))))
    (implies
     bytes
     (let ((stream (append bytes tail)))
       (mv-let (status first length) (x64-decode stream)
         (and (eq status :ok)
              (equal first (list :setcc condition reg))
              (mv-let (status second rest-length) (x64-decode (nthcdr length stream))
                (and (eq status :ok)
                     (equal second (list :movzx 32 8 reg reg))
                     (equal (+ length rest-length) (len bytes)))))))))
  :hints (("Goal" :in-theory (disable x64-decode
                               x64-assembly-decode-movzx8
                               x64-assembly-movzx8-of-register-is-encoded)
           :use ((:instance x64-assembly-decode-movzx8 (src reg))
                 x64-assembly-movzx8-of-register-is-encoded)
           :do-not-induct t)))

; The assembler inserts characters in its output image. These are the
; octets represented by a list of such characters.
(defund x64-assembly-octets (chars)
  (if (consp chars)
      (cons (char-code (car chars)) (x64-assembly-octets (cdr chars)))
    nil))

(local (include-book "std/typed-lists/unsigned-byte-listp" :dir :system))

; The assembler's little-endian field consists of octets.
(local
 (defthm x64-assembly-octets-of-le
   (implies (integerp x)
            (acl2::unsigned-byte-listp 8 (boymoo-compiler::x64-le x size)))
   :hints (("Goal" :in-theory (enable boymoo-compiler::x64-le)
            :induct (boymoo-compiler::x64-le x size)))))

; Prepending encoded octets as characters preserves their values.
(local
 (defthm x64-assembly-octets-of-prepend-bytes
   (implies (acl2::unsigned-byte-listp 8 bytes)
            (equal (x64-assembly-octets
                    (boymoo-compiler::x64-prepend-bytes bytes chars))
                   (append bytes (x64-assembly-octets chars))))
   :hints (("Goal" :in-theory (enable x64-assembly-octets)
            :induct (boymoo-compiler::x64-prepend-bytes bytes chars)))))

; A relative encoding places the signed displacement after its opcodes.
(local
 (defthm x64-assembly-emit-relative-octets
   (implies (and (posp size) (integerp pc)
                 (acl2::unsigned-byte-listp 8 opcode)
                 (integerp (boymoo-compiler::a64-offset label labels))
                 (signed-byte-p (* 8 size)
                                (- (boymoo-compiler::a64-offset label labels)
                                   (+ pc (len opcode) size))))
            (equal (x64-assembly-octets
                    (boymoo-compiler::x64-emit-relative
                     opcode label pc size labels chars))
                   (append opcode
                           (boymoo-compiler::x64-le
                            (- (boymoo-compiler::a64-offset label labels)
                               (+ pc (len opcode) size)) size)
                           (x64-assembly-octets chars))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::a64-offset)))))

(local
 (in-theory (disable boymoo-compiler::a64-offset
                     boymoo-compiler::x64-emit-relative
                     boymoo-compiler::x64-prepend-bytes)))

; The short jump has a signed one-byte displacement.
(defthm x64-decode-of-assembler-jmp
  (let ((delta (- (boymoo-compiler::a64-offset label labels) (+ pc 2))))
    (implies (and (integerp pc)
                  (integerp (boymoo-compiler::a64-offset label labels))
                  (signed-byte-p 8 delta))
             (equal (mv-list 3 (x64-decode
                                (x64-assembly-octets
                                 (boymoo-compiler::x64-emit
                                  (list :jmp label) pc labels chars))))
                    (list :ok (list :jmp delta) 2))))
  :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode) (x64-decode))
           :do-not-induct t)))

; The near jump has a signed four-byte displacement.
(defthm x64-decode-of-assembler-jmp-near
  (let ((delta (- (boymoo-compiler::a64-offset label labels) (+ pc 5))))
    (implies (and (integerp pc)
                  (integerp (boymoo-compiler::a64-offset label labels))
                  (signed-byte-p 32 delta))
             (equal (mv-list 3 (x64-decode
                                (x64-assembly-octets
                                 (boymoo-compiler::x64-emit
                                  (list :jmp-near label) pc labels chars))))
                    (list :ok (list :jmp delta) 5))))
  :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode) (x64-decode))
           :do-not-induct t)))

; The short conditional jump preserves the condition and label.
(defthm x64-decode-of-assembler-j
  (let ((delta (- (boymoo-compiler::a64-offset label labels) (+ pc 2))))
    (implies (and (integerp pc)
                  (integerp (boymoo-compiler::a64-offset label labels))
                  (boymoo-compiler::x64-condition condition)
                  (signed-byte-p 8 delta))
             (equal (mv-list 3 (x64-decode
                                (x64-assembly-octets
                                 (boymoo-compiler::x64-emit
                                  (list :j condition label) pc labels chars))))
                    (list :ok (list :j condition delta) 2))))
  :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode) (x64-decode))
           :do-not-induct t)))

; The near conditional jump uses the 0F opcode map.
(defthm x64-decode-of-assembler-j-near
  (let ((delta (- (boymoo-compiler::a64-offset label labels) (+ pc 6))))
    (implies (and (integerp pc)
                  (integerp (boymoo-compiler::a64-offset label labels))
                  (boymoo-compiler::x64-condition condition)
                  (signed-byte-p 32 delta))
             (equal (mv-list 3 (x64-decode
                                (x64-assembly-octets
                                 (boymoo-compiler::x64-emit
                                  (list :j-near condition label) pc labels chars))))
                    (list :ok (list :j condition delta) 6))))
  :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode) (x64-decode))
           :do-not-induct t)))

; The direct call has a signed four-byte displacement.
(defthm x64-decode-of-assembler-call
  (let ((delta (- (boymoo-compiler::a64-offset label labels) (+ pc 5))))
    (implies (and (integerp pc)
                  (integerp (boymoo-compiler::a64-offset label labels))
                  (signed-byte-p 32 delta))
             (equal (mv-list 3 (x64-decode
                                (x64-assembly-octets
                                 (boymoo-compiler::x64-emit
                                  (list :call label) pc labels chars))))
                    (list :ok (list :call delta) 5))))
  :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode) (x64-decode))
           :do-not-induct t)))

; The REX and ModRM fields of the label-address encoding select a
; 64-bit destination, the destination register and a RIP-relative base.
(local
 (defthm x64-assembly-lea-label-fields
   (implies (boymoo-compiler::x64-register-p reg)
            (let ((rex (+ #x48 (* 4 (boymoo-compiler::x64-high-bit reg))))
                  (modrm (+ 5 (* 8 (bits-u 3 reg)))))
              (and (unsigned-byte-p 8 rex) (<= #x40 rex) (<= rex #x4f)
                   (equal (x64-decode-width rex) 64)
                   (unsigned-byte-p 8 modrm)
                   (equal (bits-field 6 2 modrm) 0)
                   (equal (bits-u 3 modrm) 5)
                   (equal (x64-decode-reg-field modrm rex 64) reg))))
   :hints (("Goal"
            :use ((:instance x64-assembly-fields-2-3-3
                             (high 0) (middle (bits-u 3 reg)) (low 5))
                  (:instance x64-assembly-register-number))
            :in-theory (enable x64-decode-reg-field x64-decode-register
                               boymoo-compiler::x64-high-bit)
            :cases ((<= 8 reg))))))

; A label-address item gives the difference between the label and the
; address following the seven-byte instruction.
(defthm x64-decode-of-assembler-lea-label
  (let ((delta (- (boymoo-compiler::a64-offset label labels) (+ pc 7))))
    (implies (and (integerp pc)
                  (integerp (boymoo-compiler::a64-offset label labels))
                  (boymoo-compiler::x64-register-p reg)
                  (signed-byte-p 32 delta))
             (equal (mv-list 3 (x64-decode
                                (x64-assembly-octets
                                 (boymoo-compiler::x64-emit
                                  (list :lea-label reg label) pc labels chars))))
                    (list :ok (list :lea 64 reg (list :m :rip nil 1 delta)) 7))))
  :hints (("Goal" :in-theory (e/d (x64-assembly-after-opcode
                                  x64-decode-reg-rm x64-decode-rm
                                  x64-assembly-prefix-length)
                                 (x64-decode))
           :do-not-induct t)))

; A right shift by a nonnegative distance gives the corresponding
; high part of an integer.
(local
 (defthmd x64-assembly-right-shift-as-logtail
   (implies (and (integerp x) (integerp shift) (<= shift 0))
            (equal (ash x shift) (logtail (- shift) x)))
   :hints (("Goal" :in-theory (enable logtail)))))

; Reading a byte and then shifting right advances one more byte
; than shifting the original word by the remaining distance.
(local
 (defthm x64-assembly-right-shift-after-byte
   (implies (and (integerp x) (integerp shift) (<= shift 0))
            (equal (ash (ash x -8) shift) (ash x (+ -8 shift))))
   :hints (("Goal" :in-theory (e/d (x64-assembly-right-shift-as-logtail)
                                    (acl2::ash-to-floor))))))

; Shifting an integer by zero preserves the word.
(local
 (defthm x64-assembly-ash-zero
   (implies (integerp x) (equal (ash x 0) x))
   :hints (("Goal" :in-theory (enable ash)))))

; The last byte of a nonempty little-endian field follows the shorter
; field containing its lower bytes.
(local
 (defthmd x64-assembly-le-last
   (implies (and (integerp x) (posp size))
            (equal (boymoo-compiler::x64-le x size)
                   (append (boymoo-compiler::x64-le x (1- size))
                           (list (bits-u 8 (ash x (* -8 (1- size))))))))
   :hints (("Goal" :in-theory (e/d (boymoo-compiler::x64-le)
                                    (acl2::ash-to-floor))
            :induct (boymoo-compiler::x64-le x size)))))

; A zero-byte field contributes no bytes.
(local
 (defthm x64-assembly-le-when-zero
   (equal (boymoo-compiler::x64-le x 0) nil)
   :hints (("Goal" :in-theory (enable boymoo-compiler::x64-le)))))

; The image writer's word insertion encodes the same byte field.
(local
 (defthm x64-assembly-octets-of-prepend-word
   (implies (and (integerp x) (natp size))
            (equal (x64-assembly-octets
                    (boymoo-compiler::prepend-word x size chars))
                   (append (boymoo-compiler::x64-le x size)
                           (x64-assembly-octets chars))))
   :hints (("Goal" :in-theory (e/d (x64-assembly-le-last x64-assembly-octets)
                                    (acl2::ash-to-floor))
            :induct (boymoo-compiler::prepend-word x size chars)))))

; A word packed from a list of octets is a natural number.
(local
 (defthm x64-assembly-pack-natural
   (implies (acl2::unsigned-byte-listp 8 bytes)
            (natp (boymoo-compiler::x64-pack bytes)))
   :rule-classes (:rewrite :type-prescription)))

; The least significant byte of a packed word is the head of the list.
; Its higher bits are the word packed from the list's remaining bytes.
(local
 (defthm x64-assembly-pack-step
   (implies (and (consp bytes) (acl2::unsigned-byte-listp 8 bytes))
            (and (equal (bits-u 8 (boymoo-compiler::x64-pack bytes)) (car bytes))
                 (equal (ash (boymoo-compiler::x64-pack bytes) -8)
                        (boymoo-compiler::x64-pack (cdr bytes)))))
   :hints (("Goal" :in-theory (enable bits-u-is-mod)))))

; A packed instruction recovers the original octets in order.
(local
 (defthm x64-assembly-le-of-pack
   (implies (acl2::unsigned-byte-listp 8 bytes)
            (equal (boymoo-compiler::x64-le
                    (boymoo-compiler::x64-pack bytes) (len bytes))
                   bytes))
   :hints (("Goal" :in-theory (e/d (boymoo-compiler::x64-le)
                                    (boymoo-compiler::x64-pack acl2::ash-to-floor))
            :induct (len bytes)))))

; Every byte of the compiler's ModRM and optional SIB and displacement
; fields is an octet.
(local
 (defthm x64-assembly-octets-of-modrm
   (implies (and (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm))
            (acl2::unsigned-byte-listp 8 (boymoo-compiler::x64-modrm reg rm)))
   :hints (("Goal" :in-theory (enable x64-assembly-modrm-layout)))))

; A present REX prefix is an octet.
(local
 (defthm x64-assembly-octets-of-prefix
   (implies (x64-assembly-valid-rex-p rex)
            (acl2::unsigned-byte-listp 8 (x64-assembly-prefix rex)))
   :hints (("Goal" :in-theory (enable x64-assembly-prefix
                                      x64-assembly-valid-rex-p)))))

; A compiler encoding with ModRM consists of octets when its opcode
; and immediate bytes do.
(local
 (defthm x64-assembly-octets-of-op
   (implies (and (bitp w) (boymoo-compiler::x64-register-p reg)
                 (boymoo-compiler::x64-rm-p rm)
                 (acl2::unsigned-byte-listp 8 opcode)
                 (acl2::unsigned-byte-listp 8 rest))
            (acl2::unsigned-byte-listp
             8 (boymoo-compiler::x64-op w force opcode reg rm rest)))))

; The register field in a short opcode occupies the low three bits.
(local
 (defthm x64-assembly-octets-of-short-op
   (implies (and (bitp w) (boymoo-compiler::x64-register-p reg)
                 (natp opcode) (<= opcode #xf8)
                 (acl2::unsigned-byte-listp 8 rest))
            (acl2::unsigned-byte-listp
             8 (boymoo-compiler::x64-short-op w opcode reg rest)))))

; An instruction item without a label has an encoding made of octets.
(local
 (defthm x64-assembly-octets-of-encode
   (acl2::unsigned-byte-listp 8 (boymoo-compiler::x64-encode item))
   :hints (("Goal" :in-theory
            (enable boymoo-compiler::x64-movzx8 boymoo-compiler::x64-movzx32
                    boymoo-compiler::x64-st8 boymoo-compiler::x64-mov
                    boymoo-compiler::x64-arithmetic boymoo-compiler::x64-test
                    boymoo-compiler::x64-unary boymoo-compiler::x64-reg-rm
                    boymoo-compiler::x64-imul3 boymoo-compiler::x64-shift
                    boymoo-compiler::x64-bt boymoo-compiler::x64-cmov
                    boymoo-compiler::x64-push-pop x64-assembly-set-prefix)
            :do-not-induct t))))

; The fixed encodings are proper lists as well as lists of octets.
(defthm x64-assembler-encoding-is-byte-list
  (true-listp (boymoo-compiler::x64-encode item))
  :rule-classes :type-prescription
  :hints (("Goal" :use x64-assembly-octets-of-encode
           :in-theory (disable x64-assembly-octets-of-encode
                               boymoo-compiler::x64-encode))))

; The SETcc prefix finishes at its last byte.
(local
 (defthm x64-assembly-set-prefix-is-byte-list
   (implies (boymoo-compiler::x64-register-p reg)
            (true-listp (x64-assembly-set-prefix condition reg)))
   :hints (("Goal" :in-theory (enable x64-assembly-set-prefix
                                      boymoo-compiler::x64-modrm)))))

; A valid SET consists of an exact SETcc followed by the independently
; encoded byte extension of that register.
(defthm x64-assembler-encoding-of-set
  (let ((bytes (boymoo-compiler::x64-encode (list :set condition reg)))
        (setcc (x64-assembly-set-prefix condition reg))
        (extend (boymoo-compiler::x64-encode (list :movzx8 reg reg))))
    (implies bytes
             (and (boymoo-compiler::x64-register-p reg)
                  extend
                  (true-listp setcc)
                  (equal bytes (append setcc extend))
                  (equal (mv-list 3 (x64-decode setcc))
                         (list :ok (list :setcc condition reg) (len setcc))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-assembly-decode-setcc (tail nil))
                       x64-assembly-movzx8-of-register-is-encoded)
           :in-theory (disable x64-decode x64-assembly-decode-setcc
                               x64-assembly-movzx8-of-register-is-encoded)
           :do-not-induct t)))

; A successful fixed encoder accepts only instruction items. Labels,
; relative operands and literal data are handled by the layout instead.
(local
 (defthm x64-assembly-valid-fixed-item
   (implies (boymoo-compiler::x64-encode item)
            (and (true-listp item)
                 (not (member-equal (car item)
                                    '(:label :jmp :j :call :lea-label
                                      :quad :bytes :align :image)))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::x64-set
                                      x64-assembly-set-pair)
            :do-not-induct t))))

; A fixed instruction enters the layout with its length and packed word.
(local
 (defthm x64-assembly-fixed-layout-item
   (let ((bytes (boymoo-compiler::x64-encode item)))
     (implies bytes
              (equal (boymoo-compiler::x64-checked item)
                     (list* :code (len bytes) (boymoo-compiler::x64-pack bytes)))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::x64-encode
                                      x64-assembly-valid-fixed-item)
            :use x64-assembly-valid-fixed-item
            :do-not-induct t))))

; Character insertion of a packed octet list writes the original list.
(local
 (defthm x64-assembly-octets-of-packed-word
   (implies (acl2::unsigned-byte-listp 8 bytes)
            (equal (x64-assembly-octets
                    (boymoo-compiler::prepend-word
                     (boymoo-compiler::x64-pack bytes) (len bytes) chars))
                   (append bytes (x64-assembly-octets chars))))
   :hints (("Goal"
            :use (x64-assembly-pack-natural
                  (:instance x64-assembly-octets-of-prepend-word
                             (x (boymoo-compiler::x64-pack bytes)) (size (len bytes))))
            :in-theory (disable boymoo-compiler::prepend-word
                                boymoo-compiler::x64-pack
                                x64-assembly-pack-natural
                                x64-assembly-octets-of-prepend-word)))))

; The image writer emits the exact octets of each fixed instruction
; item. The decoder theorems about X64-ENCODE therefore apply to those
; same octets at the item's position in the image.
(defthm x64-assembler-emits-fixed-encoding
  (let ((bytes (boymoo-compiler::x64-encode item)))
    (implies bytes
             (equal (x64-assembly-octets
                     (boymoo-compiler::x64-emit
                      (boymoo-compiler::x64-checked item) pc labels chars))
                    (append bytes (x64-assembly-octets chars)))))
  :hints (("Goal" :in-theory (disable boymoo-compiler::x64-encode
                                     boymoo-compiler::x64-checked
                                     boymoo-compiler::x64-pack
                                     boymoo-compiler::prepend-word)
           :do-not-induct t)))

; A label has no extent and records the current image offset.
(defthm x64-assembler-label-layout
  (let ((item (list :label label)))
    (and (equal (boymoo-compiler::x64-size item) 0)
         (equal (mv-list 3 (boymoo-compiler::x64-layout (list item) pc labels reversed))
                (list pc
                      (boymoo-compiler::table-put
                       label pc (boymoo-compiler::label-hash label) 16 labels)
                      (cons item reversed)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable boymoo-compiler::table-put
                                     boymoo-compiler::label-hash))))

; A quadword emits the eight low octets in little-endian order.
(defthm x64-assembler-quad-emission
  (let ((item (list :quad value)))
    (implies (boymoo-compiler::x64-checked item)
             (and (equal (boymoo-compiler::x64-size item) 8)
                  (equal (x64-assembly-octets (boymoo-compiler::x64-emit item pc labels chars))
                         (append (boymoo-compiler::x64-le value 8)
                                 (x64-assembly-octets chars))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable boymoo-compiler::prepend-word))))

; Inserting padding characters adds that many zero octets.
(local
 (defthm x64-assembly-octets-of-zeroes
   (equal (x64-assembly-octets (boymoo-compiler::x64-prepend-zeroes size chars))
          (make-list-ac size 0 (x64-assembly-octets chars)))
   :hints (("Goal" :in-theory (e/d (x64-assembly-octets make-list-ac)
                                  (acl2::make-list-ac-removal))
            :induct (boymoo-compiler::x64-prepend-zeroes size chars)))))

; An alignment item emits the least number of zeroes that gives the
; requested multiple. The padding size is the low part of minus PC.
(defthm x64-assembler-alignment-layout
  (let* ((item (list :align alignment))
         (checked (boymoo-compiler::x64-checked item))
         (bits (cadr checked))
         (size (bits-u bits (- pc)))
         (laid-out (list :pad bits size)))
    (implies (and checked (natp pc))
             (and (equal alignment (ash 1 bits))
                  (equal (boymoo-compiler::x64-size laid-out) size)
                  (equal (mv-list 3 (boymoo-compiler::x64-layout
                                     (list checked) pc labels reversed))
                         (list (+ pc size) labels (cons laid-out reversed)))
                  (equal (x64-assembly-octets
                          (boymoo-compiler::x64-emit laid-out pc labels chars))
                         (make-list-ac size 0 (x64-assembly-octets chars))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable boymoo-compiler::x64-prepend-zeroes))))

; A counted padding fragment is a string of that many zero characters.
(local
 (defthm x64-assembly-image-zero-string
   (equal (boymoo-compiler::image-zeroes size chars)
          (coerce (make-list-ac size (code-char 0) chars) 'string))
   :hints (("Goal" :in-theory (e/d (make-list-ac) (acl2::make-list-ac-removal))
            :induct (boymoo-compiler::image-zeroes size chars)))))

; The size of a byte string is rounded up to the next multiple of four.
(local
 (defthm x64-assembly-rounded-byte-count
   (implies (natp size)
            (equal (boymoo-compiler::aligned-size size 2)
                   (+ size (mod (- size) 4))))
   :hints (("Goal" :in-theory (enable acl2::ash-to-floor)))))

; A BYTES item writes the string and its zero padding as fragments.
(defthm x64-assembler-bytes-emission
  (let* ((item (list :bytes text))
         (length (length text))
         (padding (mod (- length) 4)))
    (implies (stringp text)
             (and (equal (boymoo-compiler::x64-checked item) item)
                  (equal (boymoo-compiler::x64-size item) (+ length padding))
                  (equal (boymoo-compiler::x64-write
                          (list item) (+ pc length padding) labels chunks)
                         (append (if (zp length) nil (list text))
                                 (if (zp padding) nil
                                   (list (coerce (make-list-ac padding (code-char 0) nil)
                                                 'string)))
                                 chunks)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable boymoo-compiler::aligned-size
                                     boymoo-compiler::image-zeroes))))

; The compiler's reverse with an accumulator is REVAPPEND.
(local
 (defthm x64-assembly-reverse-onto
   (equal (boymoo-compiler::reverse-onto items rest) (revappend items rest))
   :hints (("Goal" :induct (boymoo-compiler::reverse-onto items rest)
            :in-theory (disable acl2::revappend-removal)))))

; Reversing twice restores the fragment order before the suffix.
(local
 (defthm x64-assembly-reverse-twice
   (equal (revappend (revappend items middle) rest)
          (revappend middle (append items rest)))
   :hints (("Goal" :induct (revappend items middle)
            :in-theory (disable acl2::revappend-removal)))))

; An IMAGE item uses its declared size and emits its supplied fragments
; in order.
(defthm x64-assembler-image-emission
  (let ((item (list :image size fragments)))
    (implies (and (natp size) (true-listp fragments) (true-listp chunks))
             (and (equal (boymoo-compiler::x64-checked item) item)
                  (equal (boymoo-compiler::x64-size item) size)
                  (equal (boymoo-compiler::x64-write (list item) (+ pc size) labels chunks)
                         (append fragments chunks)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable boymoo-compiler::reverse-onto
                                     acl2::revappend-removal))))
