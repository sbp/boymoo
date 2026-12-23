(in-package "BOYMOO-ISA")

(include-book "../bits/bits")

; The Intel 64 and IA-32 Architectures Software Developer's Manual,
; Volume 2, "Instruction Format" and Appendix A, "Opcode Map", define
; the fields read here. The instruction entries give the operand and
; immediate sizes for each encoding. The decoder uses 64-bit addresses.

; A cursor is (REMAINING . BYTES), where REMAINING is the number of
; bytes still allowed in the instruction. A failure keyword in place
; of the cursor is carried through all subsequent field reads.

; This function reads a byte within the 15-byte limit of an instruction.
(defun x64-decode-byte (cursor)
  (if (atom cursor)
      (mv 0 cursor)
    (let ((remaining (car cursor))
          (bytes (cdr cursor)))
      (cond ((zp remaining) (mv 0 :overlong))
            ((null bytes) (mv 0 :need-more))
            ((and (consp bytes) (natp (car bytes)) (< (car bytes) 256))
             (mv (car bytes) (cons (1- remaining) (cdr bytes))))
            (t (mv 0 :invalid))))))

; This function reads an unsigned little-endian value of SIZE bytes.
(defun x64-decode-unsigned (size cursor)
  (declare (xargs :measure (nfix size)))
  (if (or (zp size) (atom cursor))
      (mv 0 cursor)
    (mv-let (low cursor) (x64-decode-byte cursor)
      (mv-let (high cursor) (x64-decode-unsigned (1- size) cursor)
        (mv (+ low (ash high 8)) cursor)))))

; This function reads a two's-complement value of SIZE bytes.
(defun x64-decode-signed (size cursor)
  (mv-let (value cursor) (x64-decode-unsigned size cursor)
    (mv (bits-s (* 8 (nfix size)) value) cursor)))

; This function reads a SIZE-byte immediate with the indicated extension.
(defun x64-decode-immediate (size signedp cursor)
  (mv-let (value cursor) (x64-decode-unsigned size cursor)
    (mv (list :i (if signedp (bits-s (* 8 (nfix size)) value) value))
        cursor)))

; This function reads the opcode after any REX prefix. Multiple REX
; prefixes are classified outside the supported encodings.
(defun x64-decode-rex (cursor rex)
  (declare (xargs :measure (nfix (car cursor))))
  (mv-let (byte next) (x64-decode-byte cursor)
    (if (and (<= #x40 byte) (<= byte #x4f))
        (x64-decode-rex next (if (equal rex 0) byte :multiple))
      (mv byte rex next))))

; Lower field readers use the low octet for REX and bit 8 for the
; legacy operand-size override. An absent REX has a zero low octet.

; This function gives the operand size, with REX.W taking precedence.
(defun x64-decode-width (rex)
  (cond ((equal (bits-bit 3 rex) 1) 64)
        ((equal (bits-bit 8 rex) 1) 16)
        (t 32)))

; This function gives the register in a three-bit field and its REX
; extension. A present REX prefix selects the low bytes in place of AH,
; CH, DH and BH, even if every extension bit is zero.
(defun x64-decode-register (field extension width rex)
  (if (and (equal width 8) (equal (bits-u 8 rex) 0) (<= 4 field))
      (list :hi8 (- field 4))
    (+ field (* 8 extension))))

; This function gives the register from the reg field of a ModRM byte.
(defun x64-decode-reg-field (modrm rex width)
  (x64-decode-register (bits-field 3 3 modrm) (bits-bit 2 rex) width rex))

; This function gives the extension of an opcode encoded in ModRM.reg.
(defun x64-decode-extension (modrm)
  (bits-field 3 3 modrm))

; This function constructs a memory operand and reads its displacement.
(defun x64-decode-memory (base index scale size cursor)
  (mv-let (disp cursor) (x64-decode-signed size cursor)
    (mv (list :m base index scale disp) cursor)))

; This function gives the displacement size when ModRM.mod specifies it.
(defun x64-decode-disp-size (mode)
  (case mode (1 1) (2 4) (otherwise 0)))

; This function reads the scale-index-base byte of a memory operand.
; The no-base encoding is independent of REX.B. Only the unextended
; index field 4 stands for the absence of an index.
(defun x64-decode-sib (mode rex cursor)
  (mv-let (sib cursor) (x64-decode-byte cursor)
    (let* ((index (+ (bits-field 3 3 sib) (* 8 (bits-bit 1 rex))))
           (base (bits-u 3 sib))
           (no-base (and (equal mode 0) (equal base 5))))
      (x64-decode-memory
       (if no-base nil (+ base (* 8 (bits-bit 0 rex))))
       (if (equal index 4) nil index)
       (if (equal index 4) 1 (ash 1 (bits-field 6 2 sib)))
       (if no-base 4 (x64-decode-disp-size mode))
       cursor))))

; This function reads the register or memory operand selected by ModRM.
; With mode 00 and r/m field 101, the base is the following RIP even if
; REX.B is set. A SIB byte can instead select an address without a base.
(defun x64-decode-rm (modrm rex width cursor)
  (let ((mode (bits-field 6 2 modrm))
        (rm (bits-u 3 modrm))
        (extension (bits-bit 0 rex)))
    (cond ((equal mode 3)
           (mv (x64-decode-register rm extension width rex) cursor))
          ((equal rm 4)
           (x64-decode-sib mode rex cursor))
          ((and (equal mode 0) (equal rm 5))
           (x64-decode-memory :rip nil 1 4 cursor))
          (t (x64-decode-memory (+ rm (* 8 extension)) nil 1
                                (x64-decode-disp-size mode) cursor)))))

; This function reads both operands of an instruction with a ModRM byte.
(defun x64-decode-reg-rm (rex reg-width rm-width cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (mv-let (rm cursor) (x64-decode-rm modrm rex rm-width cursor)
      (mv (x64-decode-reg-field modrm rex reg-width) rm cursor))))

; This function gives an arithmetic or logic operation from its number
; in the one-byte opcode map.
(defun x64-decode-alu-op (number)
  (case number
    (0 :add) (1 :or) (2 :adc) (3 :sbb)
    (4 :and) (5 :sub) (6 :xor) (7 :cmp)
    (otherwise nil)))

; This function gives the condition from its low four opcode bits.
(defun x64-decode-condition (number)
  (case number
    (0 :o) (1 :no) (2 :b) (3 :ae)
    (4 :e) (5 :ne) (6 :be) (7 :a)
    (8 :s) (9 :ns) (10 :p) (11 :np)
    (12 :l) (13 :ge) (14 :le) (15 :g)
    (otherwise nil)))

; This function decodes a binary operation with both operands in ModRM.
(defun x64-decode-binary (op width reg-destination-p rex cursor)
  (mv-let (reg rm cursor) (x64-decode-reg-rm rex width width cursor)
    (mv (if reg-destination-p
            (list op width reg rm)
          (list op width rm reg))
        cursor)))

; This function decodes an immediate source and a known destination.
(defun x64-decode-binary-immediate (op width dst size signedp cursor)
  (mv-let (src cursor) (x64-decode-immediate size signedp cursor)
    (mv (list op width dst src) cursor)))

; This function gives the immediate size for an arithmetic operand when
; the opcode does not specify an eight-bit sign-extended immediate.
(defun x64-decode-alu-immediate-size (width)
  (if (equal width 64) 4 (ash width -3)))

; This function decodes one of the six primary forms of a binary
; arithmetic or logic operation, including the accumulator immediates.
(defun x64-decode-alu (opcode rex cursor)
  (let* ((op (x64-decode-alu-op (ash opcode -3)))
         (form (bits-u 3 opcode))
         (width (if (equal (bits-bit 0 form) 0)
                    8
                  (x64-decode-width rex))))
    (if (< form 4)
        (x64-decode-binary op width (<= 2 form) rex cursor)
      (x64-decode-binary-immediate
       op width 0 (x64-decode-alu-immediate-size width) (equal width 64)
       cursor))))

; This function decodes immediate arithmetic and logic in opcode group 1.
(defun x64-decode-alu-group (opcode rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (let* ((op (x64-decode-alu-op (x64-decode-extension modrm)))
           (short (equal opcode #x83))
           (width (if (equal opcode #x80) 8 (x64-decode-width rex))))
      (mv-let (rm cursor) (x64-decode-rm modrm rex width cursor)
        (x64-decode-binary-immediate
         op width rm (if short 1 (x64-decode-alu-immediate-size width))
         (or short (equal width 64)) cursor)))))

; This function decodes a MOV from an immediate to a ModRM operand.
(defun x64-decode-mov-group (width rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (if (equal (x64-decode-extension modrm) 0)
        (mv-let (rm cursor) (x64-decode-rm modrm rex width cursor)
          (x64-decode-binary-immediate
           :mov width rm (x64-decode-alu-immediate-size width)
           (equal width 64) cursor))
      (mv nil cursor))))

; This function decodes a MOV from an immediate to an opcode register.
(defun x64-decode-mov-opcode (opcode rex cursor)
  (let* ((width (if (< opcode #xb8) 8 (x64-decode-width rex)))
         (reg (x64-decode-register (bits-u 3 opcode) (bits-bit 0 rex)
                                   width rex)))
    (x64-decode-binary-immediate :mov width reg (ash width -3) nil cursor)))

; This function decodes LEA. The register form of ModRM raises #UD.
(defun x64-decode-lea (rex cursor)
  (let ((width (x64-decode-width rex)))
    (mv-let (reg rm cursor) (x64-decode-reg-rm rex width width cursor)
      (mv (if (integerp rm) :invalid (list :lea width reg rm)) cursor))))

; This function decodes IMUL with a separate destination and immediate.
(defun x64-decode-imul-immediate (opcode rex cursor)
  (let* ((width (x64-decode-width rex))
         (short (equal opcode #x6b))
         (size (if short 1 (x64-decode-alu-immediate-size width))))
    (mv-let (reg rm cursor) (x64-decode-reg-rm rex width width cursor)
      (mv-let (imm cursor)
        (x64-decode-immediate size (or short (equal width 64)) cursor)
        (mv (list :imul3 width reg rm imm) cursor)))))

; This function decodes TEST and the unary operations in opcode group 3.
(defun x64-decode-group-3 (width rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (let ((extension (x64-decode-extension modrm)))
      (if (equal extension 1)
          (mv nil cursor)
        (mv-let (rm cursor) (x64-decode-rm modrm rex width cursor)
          (case extension
            (0 (x64-decode-binary-immediate
                :test width rm (x64-decode-alu-immediate-size width)
                (equal width 64) cursor))
            (2 (mv (list :not width rm) cursor))
            (3 (mv (list :neg width rm) cursor))
            (4 (mv (list :mul width rm) cursor))
            (5 (mv (list :imul1 width rm) cursor))
            (6 (mv (list :div width rm) cursor))
            (7 (mv (list :idiv width rm) cursor))
            (otherwise (mv nil cursor))))))))

; This function decodes a shift by one, by CL or by an immediate byte.
(defun x64-decode-shift (opcode rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (let ((op (case (x64-decode-extension modrm)
                (4 :shl) (5 :shr) (7 :sar) (otherwise nil)))
          (width (if (equal (bits-bit 0 opcode) 0)
                     8
                   (x64-decode-width rex))))
      (if op
          (mv-let (rm cursor) (x64-decode-rm modrm rex width cursor)
            (case opcode
              ((#xc0 #xc1)
               (mv-let (count cursor) (x64-decode-immediate 1 nil cursor)
                 (mv (list op width rm count) cursor)))
              ((#xd0 #xd1) (mv (list op width rm '(:i 1)) cursor))
              (otherwise (mv (list op width rm :cl) cursor))))
        (mv nil cursor)))))

; This function decodes a near indirect jump, call or push, or INC or
; DEC from opcode group 4 or 5. The stack and control forms here use a
; register operand and the 64-bit stack or instruction-pointer size.
(defun x64-decode-group-4-5 (opcode rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (let ((extension (x64-decode-extension modrm)))
      (cond ((< extension 2)
             (let ((width (if (equal opcode #xfe) 8 (x64-decode-width rex))))
               (mv-let (rm cursor) (x64-decode-rm modrm rex width cursor)
                 (mv (list (if (equal extension 0) :inc :dec) width rm)
                     cursor))))
            ((and (equal opcode #xff) (equal (bits-bit 8 rex) 0)
                  (equal (bits-field 6 2 modrm) 3)
                  (member-equal extension '(2 4 6)))
             (mv-let (rm cursor) (x64-decode-rm modrm rex 64 cursor)
               (mv (list (case extension (2 :call-r) (4 :jmp-r)
                                         (otherwise :push))
                         rm)
                   cursor)))
            (t (mv nil cursor))))))

; This function decodes the ModRM encoding of POP with a register operand.
(defun x64-decode-pop-rm (rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (if (and (equal (x64-decode-extension modrm) 0)
             (equal (bits-field 6 2 modrm) 3))
        (mv-let (rm cursor) (x64-decode-rm modrm rex 64 cursor)
          (mv (list :pop rm) cursor))
      (mv nil cursor))))

; This function decodes an exchange using an opcode register and the
; accumulator. Opcode 90 without REX.B set is a no-operation.
(defun x64-decode-xchg-opcode (opcode rex cursor)
  (let ((reg (+ (bits-u 3 opcode) (* 8 (bits-bit 0 rex)))))
    (mv (if (equal reg 0)
            '(:nop)
          (list :xchg (x64-decode-width rex) 0 reg))
        cursor)))

; This function decodes an exchange between two ModRM registers.
(defun x64-decode-xchg-modrm (width rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (if (equal (bits-field 6 2 modrm) 3)
        (mv-let (rm cursor) (x64-decode-rm modrm rex width cursor)
          (mv (list :xchg width rm (x64-decode-reg-field modrm rex width))
              cursor))
      (mv nil cursor))))

; This function decodes a direct jump or call with a relative offset.
(defun x64-decode-relative (op condition size cursor)
  (mv-let (disp cursor) (x64-decode-signed size cursor)
    (mv (if condition (list op condition disp) (list op disp))
        cursor)))

; This function decodes immediate BT, the modeled form of opcode group 8.
(defun x64-decode-group-8 (rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (if (equal (x64-decode-extension modrm) 4)
        (let ((width (x64-decode-width rex)))
          (mv-let (rm cursor) (x64-decode-rm modrm rex width cursor)
            (x64-decode-binary-immediate :bt width rm 1 nil cursor)))
      (mv nil cursor))))

; A multi-byte NOP carries a ModRM operand for its length. The
; instruction leaves memory untouched even for a memory operand.
(defun x64-decode-multibyte-nop (rex cursor)
  (mv-let (modrm cursor) (x64-decode-byte cursor)
    (if (equal (x64-decode-extension modrm) 0)
        (mv-let (operand cursor) (x64-decode-rm modrm rex 32 cursor)
          (declare (ignore operand))
          (mv '(:nop) cursor))
      (mv nil cursor))))

; This function decodes the supported entries of the 0F opcode map.
(defun x64-decode-0f-opcode (opcode rex cursor)
  (let ((width (x64-decode-width rex)))
    (cond ((and (equal (bits-bit 8 rex) 1)
                (or (equal opcode #x05)
                    (and (<= #x80 opcode) (<= opcode #x8f))))
           (mv nil cursor))
          ((and (<= #x40 opcode) (<= opcode #x4f))
           (mv-let (reg rm cursor) (x64-decode-reg-rm rex width width cursor)
             (mv (list :cmov width (x64-decode-condition (bits-u 4 opcode))
                       reg rm)
                 cursor)))
          ((and (<= #x80 opcode) (<= opcode #x8f))
           (x64-decode-relative :j (x64-decode-condition (bits-u 4 opcode))
                                4 cursor))
          ((and (<= #x90 opcode) (<= opcode #x9f))
           (mv-let (modrm cursor) (x64-decode-byte cursor)
             (mv-let (rm cursor) (x64-decode-rm modrm rex 8 cursor)
               (mv (list :setcc (x64-decode-condition (bits-u 4 opcode)) rm)
                   cursor))))
          (t
           (case opcode
             (#x05 (mv '(:syscall) cursor))
             (#x0b (mv :invalid cursor))
             (#x1f (x64-decode-multibyte-nop rex cursor))
             (#xaf (x64-decode-binary :imul width t rex cursor))
             ((#xb6 #xb7)
              (let ((source-width (if (equal opcode #xb6) 8 16)))
                (if (< source-width width)
                    (mv-let (reg rm cursor)
                      (x64-decode-reg-rm rex width source-width cursor)
                      (mv (list :movzx width source-width reg rm) cursor))
                  (mv nil cursor))))
             (#xba (x64-decode-group-8 rex cursor))
             (#xbc (x64-decode-binary :bsf width t rex cursor))
             (#xbd (x64-decode-binary :bsr width t rex cursor))
             (otherwise (mv nil cursor)))))))

; The escape byte 0F is followed by an opcode from the extended map.
(defun x64-decode-0f (rex cursor)
  (mv-let (opcode cursor) (x64-decode-byte cursor)
    (x64-decode-0f-opcode opcode rex cursor)))

; This function decodes MOVSB with the F3 repeat prefix. An optional
; single REX prefix follows F3 and leaves the byte operand size intact.
(defun x64-decode-repeat (cursor)
  (mv-let (opcode rex cursor) (x64-decode-rex cursor 0)
    (mv (and (equal opcode #xa4) (not (eq rex :multiple)) '(:rep-movsb))
        cursor)))

; This function decodes the supported entries of the primary opcode map.
(defun x64-decode-primary (opcode rex cursor)
  (let ((width (x64-decode-width rex)))
    (cond ((and (< opcode #x40) (< (bits-u 3 opcode) 6))
           (x64-decode-alu opcode rex cursor))
          ((and (<= #x50 opcode) (<= opcode #x5f))
           (mv (list (if (< opcode #x58) :push :pop)
                     (+ (bits-u 3 opcode) (* 8 (bits-bit 0 rex))))
               cursor))
          ((and (<= #x70 opcode) (<= opcode #x7f))
           (x64-decode-relative :j (x64-decode-condition (bits-u 4 opcode))
                                1 cursor))
          ((and (<= #x90 opcode) (<= opcode #x97))
           (x64-decode-xchg-opcode opcode rex cursor))
          ((and (<= #xb0 opcode) (<= opcode #xbf))
           (x64-decode-mov-opcode opcode rex cursor))
          (t
           (case opcode
             (#x0f (x64-decode-0f rex cursor))
             ((#x68 #x6a)
              (mv-let (src cursor)
                (x64-decode-immediate (if (equal opcode #x6a) 1 4) t cursor)
                (mv (list :push src) cursor)))
             ((#x69 #x6b) (x64-decode-imul-immediate opcode rex cursor))
             ((#x80 #x81 #x83) (x64-decode-alu-group opcode rex cursor))
             (#x84 (x64-decode-binary :test 8 nil rex cursor))
             (#x85 (x64-decode-binary :test width nil rex cursor))
             (#x86 (x64-decode-xchg-modrm 8 rex cursor))
             (#x87 (x64-decode-xchg-modrm width rex cursor))
             (#x88 (x64-decode-binary :mov 8 nil rex cursor))
             (#x89 (x64-decode-binary :mov width nil rex cursor))
             (#x8a (x64-decode-binary :mov 8 t rex cursor))
             (#x8b (x64-decode-binary :mov width t rex cursor))
             (#x8d (x64-decode-lea rex cursor))
             (#x8f (x64-decode-pop-rm rex cursor))
             (#x99 (mv (and (equal width 64) '(:cqo)) cursor))
             (#xa8 (x64-decode-binary-immediate :test 8 0 1 nil cursor))
             (#xa9 (x64-decode-binary-immediate
                     :test width 0 (x64-decode-alu-immediate-size width)
                      (equal width 64) cursor))
             (#xac (mv '(:lodsb) cursor))
             ((#xc0 #xc1 #xd0 #xd1 #xd2 #xd3)
              (x64-decode-shift opcode rex cursor))
             (#xc3 (mv '(:ret) cursor))
             (#xc6 (x64-decode-mov-group 8 rex cursor))
             (#xc7 (x64-decode-mov-group width rex cursor))
             (#xc9 (mv '(:leave) cursor))
             (#xe8 (x64-decode-relative :call nil 4 cursor))
             (#xe9 (x64-decode-relative :jmp nil 4 cursor))
             (#xeb (x64-decode-relative :jmp nil 1 cursor))
             (#xf3 (if (equal rex 0)
                       (x64-decode-repeat cursor)
                     (mv nil cursor)))
             (#xf6 (x64-decode-group-3 8 rex cursor))
             (#xf7 (x64-decode-group-3 width rex cursor))
             (#xfc (mv '(:cld) cursor))
             ((#xfe #xff) (x64-decode-group-4-5 opcode rex cursor))
             (otherwise (mv nil cursor)))))))

; A 66 prefix changes the operand size of the integer data operations.
; The prefixed stack, control-transfer and string forms are outside
; this subset. An optional REX prefix follows the legacy prefix.
(defun x64-decode-size-override (cursor)
  (mv-let (opcode rex cursor) (x64-decode-rex cursor 0)
    (if (or (eq rex :multiple)
            (and (<= #x50 opcode) (<= opcode #x5f))
            (and (<= #x70 opcode) (<= opcode #x7f))
            (member-equal opcode '(#x68 #x6a #x8f #x99 #xac #xc3 #xc9
                                    #xe8 #xe9 #xeb #xf3 #xfc)))
        (mv nil cursor)
      (x64-decode-primary opcode (+ #x100 rex) cursor))))

; This function dispatches the first opcode, including a supported
; legacy operand-size prefix in its position before any REX.
(defun x64-decode-opcode (opcode rex cursor)
  (if (and (equal opcode #x66) (equal rex 0))
      (x64-decode-size-override cursor)
    (x64-decode-primary opcode rex cursor)))

; This function returns the result and length after the field reads.
(defun x64-decode-finish (instruction cursor)
  (cond ((atom cursor) (mv cursor nil 0))
        ((eq instruction :invalid) (mv :invalid nil 0))
        ((atom instruction) (mv :unsupported nil 0))
        (t (mv :ok instruction (- 15 (car cursor))))))

; This function decodes one x86-64 instruction at the head of BYTES.
; It gives three values, the result keyword, instruction, and length.
; Only :OK supplies an instruction and a nonzero length. :NEED-MORE
; asks for another byte, :OVERLONG means a field would cross the limit,
; :INVALID signals a known invalid encoding or input, and :UNSUPPORTED
; means that the encoding is outside the modeled subset.
(defun x64-decode (bytes)
  (mv-let (opcode rex cursor) (x64-decode-rex (cons 15 bytes) 0)
    (if (or (atom cursor) (eq rex :multiple))
        (x64-decode-finish nil cursor)
      (mv-let (instruction cursor) (x64-decode-opcode opcode rex cursor)
        (x64-decode-finish instruction cursor)))))

; Proofs about the result of decoding.

; These bounds describe the unread part of an instruction. REMAINING
; cannot exceed UPPER, and REMAINING minus the number of available
; bytes cannot fall below LOWER. A failure carries its keyword.
(local
 (defund x64-decode-cursor-bounded-p (cursor upper lower)
   (if (consp cursor)
       (and (natp (car cursor))
            (<= (car cursor) (nfix upper))
            (<= (ifix lower) (- (car cursor) (len (cdr cursor)))))
     (member-eq cursor '(:need-more :overlong :invalid)))))

(local
 (in-theory (disable x64-decode-byte x64-decode-unsigned x64-decode-signed
                     x64-decode-immediate x64-decode-rex x64-decode-memory
                     x64-decode-sib x64-decode-rm x64-decode-reg-rm
                     x64-decode-binary x64-decode-binary-immediate
                     x64-decode-alu x64-decode-alu-group x64-decode-mov-group
                     x64-decode-mov-opcode x64-decode-lea
                     x64-decode-imul-immediate x64-decode-group-3
                     x64-decode-shift x64-decode-group-4-5 x64-decode-pop-rm
                     x64-decode-xchg-opcode x64-decode-xchg-modrm
                     x64-decode-relative x64-decode-group-8
                     x64-decode-0f-opcode x64-decode-multibyte-nop x64-decode-0f x64-decode-repeat
                     x64-decode-primary x64-decode-size-override x64-decode-opcode)))

(local
 (defthm x64-decode-byte-reduces-bound
   (implies (x64-decode-cursor-bounded-p cursor (1+ (nfix upper)) lower)
            (x64-decode-cursor-bounded-p
             (mv-nth 1 (x64-decode-byte cursor)) upper lower))
   :hints (("Goal" :in-theory (enable x64-decode-byte
                                      x64-decode-cursor-bounded-p)))))

; This macro proves preservation of a cursor bound by a field reader.
(local
 (defmacro x64-decode-prove-bound (name position call)
   `(defthm ,name
      (implies (x64-decode-cursor-bounded-p cursor upper lower)
               (x64-decode-cursor-bounded-p (mv-nth ,position ,call) upper lower))
      :hints (("Goal" :in-theory (enable ,(car call)))))))

(local
 (defthm x64-decode-byte-preserves-bound
   (implies (x64-decode-cursor-bounded-p cursor upper lower)
            (x64-decode-cursor-bounded-p
             (mv-nth 1 (x64-decode-byte cursor)) upper lower))
   :hints (("Goal" :in-theory (enable x64-decode-byte
                                      x64-decode-cursor-bounded-p)))))

(local
 (defthm x64-decode-unsigned-preserves-bound
   (implies (x64-decode-cursor-bounded-p cursor upper lower)
            (x64-decode-cursor-bounded-p
             (mv-nth 1 (x64-decode-unsigned size cursor)) upper lower))
   :hints (("Goal" :in-theory (enable x64-decode-unsigned)
           :induct (x64-decode-unsigned size cursor)))))

(local
 (defthm x64-decode-rex-reduces-bound
   (implies (x64-decode-cursor-bounded-p cursor (1+ (nfix upper)) lower)
            (x64-decode-cursor-bounded-p
             (mv-nth 2 (x64-decode-rex cursor rex)) upper lower))
   :hints (("Goal" :in-theory (enable x64-decode-rex)
           :induct (x64-decode-rex cursor rex)))))

(local
 (defthm x64-decode-rex-preserves-bound
   (implies (x64-decode-cursor-bounded-p cursor upper lower)
            (x64-decode-cursor-bounded-p
             (mv-nth 2 (x64-decode-rex cursor rex)) upper lower))
   :hints (("Goal" :in-theory (enable x64-decode-rex)
           :induct (x64-decode-rex cursor rex)))))

; This append preserves a terminal input error while extending a proper
; list of bytes with its future input.
(local
 (defund x64-decode-input-append (bytes suffix)
   (cond ((consp bytes) (cons (car bytes)
                             (x64-decode-input-append (cdr bytes) suffix)))
         ((null bytes) suffix)
         (t bytes))))

; This function extends the cursor's available input.
(local
 (defund x64-decode-extend-cursor (cursor suffix)
   (if (consp cursor)
       (cons (car cursor) (x64-decode-input-append (cdr cursor) suffix))
     cursor)))

(local
 (defthm x64-decode-extend-cursor-consp
   (equal (consp (x64-decode-extend-cursor cursor suffix)) (consp cursor))
   :hints (("Goal" :in-theory (enable x64-decode-extend-cursor)))))

(local
 (defthm x64-decode-extend-atom-cursor
   (implies (atom cursor)
            (equal (x64-decode-extend-cursor cursor suffix) cursor))
   :hints (("Goal" :in-theory (enable x64-decode-extend-cursor)))))

; A reader propagates a request for the next byte.
(local
 (defmacro x64-decode-prove-waiting (name position call)
   `(defthm ,name
      (implies (equal cursor :need-more)
               (equal (mv-nth ,position ,call) :need-more))
      :rule-classes
      (:rewrite
       (:forward-chaining
        :corollary (implies (not (equal (mv-nth ,position ,call) :need-more))
                           (not (equal cursor :need-more)))
        :trigger-terms ((mv-nth ,position ,call))))
      :hints (("Goal" :in-theory (enable ,(car call)))))))

(local
 (x64-decode-prove-waiting x64-decode-byte-propagates-waiting 1
                          (x64-decode-byte cursor)))
(local
 (x64-decode-prove-waiting x64-decode-unsigned-propagates-waiting 1
                          (x64-decode-unsigned size cursor)))
(local
 (x64-decode-prove-waiting x64-decode-rex-propagates-waiting 2
                          (x64-decode-rex cursor rex)))

; A completed field read is the same with additional input bytes.
(local
 (defmacro x64-decode-prove-extension (name position call &key enable induct cases)
   (let ((extended (subst '(x64-decode-extend-cursor cursor suffix) 'cursor call)))
     `(defthm ,name
        (implies (not (equal (mv-nth ,position ,call) :need-more))
                 (and (equal (mv-nth 0 ,extended) (mv-nth 0 ,call))
                      ,@(and (equal position 2)
                          `((equal (mv-nth 1 ,extended) (mv-nth 1 ,call))))
                      (equal (mv-nth ,position ,extended)
                             (x64-decode-extend-cursor (mv-nth ,position ,call)
                                                       suffix))))
        :hints (("Goal" :in-theory (enable ,(car call) ,@enable)
                 ,@(and induct (list :induct call))
                 ,@(and cases (list :cases cases))))))))

(local
 (x64-decode-prove-extension x64-decode-byte-with-extension 1
                            (x64-decode-byte cursor)
                            :enable (x64-decode-extend-cursor x64-decode-input-append)))
(local
 (x64-decode-prove-extension x64-decode-unsigned-with-extension 1
                            (x64-decode-unsigned size cursor) :induct t))
(local
 (x64-decode-prove-extension x64-decode-rex-with-extension 2
                            (x64-decode-rex cursor rex) :induct t))

; Each field reader preserves the cursor bounds, propagates a request
; for input, and agrees with additional input once its read finishes.
(local
 (defmacro x64-decode-prove-field-reader (position call &key wait-for)
   (let ((reader (car call))
         (cases (and wait-for (list (list 'equal wait-for :need-more)))))
     `(progn
        (x64-decode-prove-bound
         ,(acl2::packn-pos (list reader "-PRESERVES-BOUND") reader) ,position ,call)
        (x64-decode-prove-waiting
         ,(acl2::packn-pos (list reader "-PROPAGATES-WAITING") reader) ,position ,call)
        (x64-decode-prove-extension
         ,(acl2::packn-pos (list reader "-WITH-EXTENSION") reader) ,position ,call
         :cases ,cases)))))

(local (x64-decode-prove-field-reader 1 (x64-decode-signed size cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-immediate size signedp cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-memory base index scale size cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-sib mode rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-rm modrm rex width cursor)))
(local (x64-decode-prove-field-reader 2 (x64-decode-reg-rm rex reg-width rm-width cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-binary op width direction rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-binary-immediate op width dst size signedp cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-alu opcode rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-alu-group opcode rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-mov-group width rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-mov-opcode opcode rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-lea rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-imul-immediate opcode rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-group-3 width rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-shift opcode rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-group-4-5 opcode rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-pop-rm rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-xchg-opcode opcode rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-xchg-modrm width rex cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-relative op condition size cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-group-8 rex cursor)))
(local
 (x64-decode-prove-field-reader 1 (x64-decode-multibyte-nop rex cursor)
                               :wait-for (mv-nth 1 (x64-decode-byte cursor))))
(local (x64-decode-prove-field-reader 1 (x64-decode-0f-opcode opcode rex cursor)))
(local
 (x64-decode-prove-field-reader 1 (x64-decode-0f rex cursor)
                               :wait-for (mv-nth 1 (x64-decode-byte cursor))))
(local (x64-decode-prove-field-reader 1 (x64-decode-repeat cursor)))
(local (x64-decode-prove-field-reader 1 (x64-decode-primary opcode rex cursor)))
(local
 (x64-decode-prove-field-reader 1 (x64-decode-size-override cursor)
                               :wait-for (mv-nth 2 (x64-decode-rex cursor 0))))
(local (x64-decode-prove-field-reader 1 (x64-decode-opcode opcode rex cursor)))

(local
 (defthm x64-decode-initial-cursor-bound
   (x64-decode-cursor-bounded-p (cons 15 bytes) 15 (- 15 (len bytes)))
   :hints (("Goal" :in-theory (enable x64-decode-cursor-bounded-p)))))

; These invariants describe the three returned values.
(local
 (defund x64-decode-result-p (result lower)
   (let ((status (mv-nth 0 result))
         (instruction (mv-nth 1 result))
         (length (mv-nth 2 result)))
     (if (eq status :ok)
         (and (consp instruction) (posp length) (<= length 15)
              (<= length (- 15 (ifix lower))))
       (and (member-eq status '(:need-more :overlong :invalid :unsupported))
            (equal instruction nil) (equal length 0))))))

(local
 (defthm x64-decode-finish-result
   (implies (x64-decode-cursor-bounded-p cursor 14 lower)
            (x64-decode-result-p (mv-list 3 (x64-decode-finish instruction cursor))
                                 lower))
   :hints (("Goal" :in-theory (enable x64-decode-cursor-bounded-p
                                      x64-decode-result-p)))))

(local
 (defthm x64-decode-result-within-input
   (x64-decode-result-p (mv-list 3 (x64-decode bytes)) (- 15 (len bytes)))
   :hints (("Goal" :in-theory (disable x64-decode-finish)))))

; Success gives an instruction of length 1 through 15 within the input.
; Each refusal gives an explicit reason and no instruction or length.
(defthm x64-decode-result
  (mv-let (status instruction length) (x64-decode bytes)
    (if (eq status :ok)
        (and (consp instruction) (posp length) (<= length 15)
             (<= length (len bytes)))
      (and (member-eq status '(:need-more :overlong :invalid :unsupported))
           (equal instruction nil)
           (equal length 0))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (x64-decode-result-p)
                                  (x64-decode x64-decode-result-within-input))
           :use x64-decode-result-within-input)))

(local
 (defthm x64-decode-input-append-of-list
   (implies (true-listp bytes)
            (equal (x64-decode-input-append bytes suffix)
                   (append bytes suffix)))
   :hints (("Goal" :in-theory (enable x64-decode-input-append)))))

(local
 (defthm x64-decode-extend-of-list
   (implies (true-listp bytes)
            (equal (cons remaining (append bytes suffix))
                   (x64-decode-extend-cursor (cons remaining bytes) suffix)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable x64-decode-extend-cursor)))))

(local
 (defthm x64-decode-finish-of-extension
   (equal (mv-list 3 (x64-decode-finish instruction
                                      (x64-decode-extend-cursor cursor suffix)))
          (mv-list 3 (x64-decode-finish instruction cursor)))
   :hints (("Goal" :in-theory (enable x64-decode-extend-cursor)))))

(local
 (defthm x64-decode-finish-waits-exactly
   (equal (equal (mv-nth 0 (x64-decode-finish instruction cursor)) :need-more)
          (equal cursor :need-more))))

; Further bytes leave every completed decode unchanged.
(defthmd x64-decode-append-after-completion
  (implies (and (true-listp bytes)
                (not (eq (mv-nth 0 (x64-decode bytes)) :need-more)))
           (equal (mv-list 3 (x64-decode (append bytes suffix)))
                  (mv-list 3 (x64-decode bytes))))
  :hints (("Goal" :in-theory (disable x64-decode-finish binary-append)
           :use ((:instance x64-decode-extend-of-list (remaining 15)))
           :do-not-induct t)))

; Before the end of a successfully decoded instruction, the decoder
; requests another byte.
(defthmd x64-decode-proper-prefix-needs-more
  (implies (and (true-listp prefix)
                (eq (mv-nth 0 (x64-decode (append prefix suffix))) :ok)
                (< (len prefix)
                   (mv-nth 2 (x64-decode (append prefix suffix)))))
           (eq (mv-nth 0 (x64-decode prefix)) :need-more))
  :hints (("Goal" :in-theory (disable x64-decode binary-append
                                     x64-decode-append-after-completion)
           :use ((:instance x64-decode-append-after-completion (bytes prefix))
                 (:instance x64-decode-result (bytes prefix))))))
