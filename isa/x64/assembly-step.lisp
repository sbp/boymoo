(in-package "BOYMOO-ISA")

(include-book "decode-assembly")
(include-book "run")

(local
 (in-theory (disable boymoo-compiler::x64-encode
                     x64-decode x64-step x64-instruction-at-p
                     x64-executable-bytes-at-p x64-stop x64-rip x64-mem
                     x64-decode-of-assembler-encode)))

; At an exact, executable encoding, the instruction fetch agrees with
; the abstract instruction of the assembler item.
(defthm x64-assembly-instruction-at-fixed
  (let ((bytes (boymoo-compiler::x64-encode item)))
    (implies (and bytes (not (eq (car item) :set))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (x64-instruction-at-p bytes (x64-assembly-instruction item) s)))
  :rule-classes nil
  :hints (("Goal" :use
           ((:instance x64-instruction-at-p-when-executable
                       (bytes (boymoo-compiler::x64-encode item)))
            (:instance x64-decode-result
                       (bytes (boymoo-compiler::x64-encode item)))
            (:instance x64-decode-of-assembler-encode (tail nil))))))

; Translating character bytes to octets preserves their count.
(local
 (defthm x64-assembly-length-of-octets
   (equal (len (x64-assembly-octets chars)) (len chars))
   :hints (("Goal" :in-theory (enable x64-assembly-octets)))))

; Prepending opcode bytes adds their number to the buffered length.
(local
 (defthm x64-assembly-length-of-prepend-bytes
   (equal (len (boymoo-compiler::x64-prepend-bytes bytes chars))
          (+ (len bytes) (len chars)))))

; The length of a displacement field is its specified width in bytes.
(local
 (defthm x64-assembly-length-of-field
   (equal (len (boymoo-compiler::x64-le value size)) (nfix size))))

; Lengths add when the assembler concatenates byte fields.
(local
 (defthm x64-assembly-length-of-append
   (equal (len (append prefix suffix)) (+ (len prefix) (len suffix)))))

; The signed displacement contributes exactly SIZE bytes to the length
; of a relative instruction.
(local
 (defthm x64-assembly-length-of-relative
   (implies (and (integerp pc) (posp size)
                 (integerp (boymoo-compiler::a64-offset label labels))
                 (boymoo-compiler::x64-signed-p
                  (- (boymoo-compiler::a64-offset label labels)
                     (+ pc (len opcode) size))
                  (* 8 size)))
            (equal (len (boymoo-compiler::x64-emit-relative
                         opcode label pc size labels chars))
                   (+ (len opcode) size (len chars))))
   :hints (("Goal" :in-theory (disable boymoo-compiler::a64-offset
                                      boymoo-compiler::x64-prepend-bytes
                                      boymoo-compiler::x64-le
                                      boymoo-compiler::x64-signed-p)))))

(local (include-book "arithmetic-5/top" :dir :system))

; Adding the assembler's relative displacement to the next RIP gives
; the address of the label at the same load base as the instruction.
(local
 (defthm x64-assembly-relative-target
   (implies (and (natp size) (integerp pc) (integerp offset))
            (equal (x64-word (+ (x64-next-rip size s) (- offset (+ pc size))))
                   (x64-word (+ (x64-rip s) (- offset pc)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable x64-word x64-next-rip)
            :use ((:instance bits-u-of-+-of-bits-u-right
                             (n 64) (x (- offset (+ pc size)))
                             (y (+ size (x64-rip s)))))))))

(local
 (in-theory (disable x64-next-rip x64-advance-sequential
                     x64-execute-copy x64-execute-binary
                     x64-execute-branch x64-execute-return x64-syscall
                     x64-write-register x64-set-reg x64-set-rip x64-reg
                     x64-effective-address x64-operand-value
                     x64-word)))

; The MOV encoding copies the source at the chosen width. Register
; immediates use the width and value chosen by the shortest encoding.
(local
 (defthm x64-assembly-mov-step-with-width
   (let* ((item (list :mov dst src))
          (bytes (boymoo-compiler::x64-encode item))
          (instruction (x64-assembly-instruction item))
          (width (cadr instruction))
          (next-rip (x64-next-rip (len bytes) s)))
     (implies (and bytes (not (x64-stop s))
                   (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
              (equal (x64-step s)
                     (x64-advance-sequential
                      next-rip
                      (x64-execute-copy width width (caddr instruction)
                                        (cadddr instruction) next-rip s)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable x64-assembly-instruction
                                      x64-assembly-register-move)
            :use ((:instance x64-assembly-instruction-at-fixed (item (list :mov dst src)))
                  (:instance x64-step-of-mov
                             (bytes (boymoo-compiler::x64-encode (list :mov dst src)))
                             (width (cadr (x64-assembly-instruction (list :mov dst src))))
                             (dst (caddr (x64-assembly-instruction (list :mov dst src))))
                             (src (cadddr (x64-assembly-instruction (list :mov dst src))))))))))

; A 64-bit value in the sign-extended doubleword range is recovered
; from its low doubleword by sign extension.
(local
 (defthm x64-assembly-signed-dword-in-word
   (implies (and (unsigned-byte-p 64 word) (<= #xffffffff80000000 word))
            (equal (bits-u 64 (bits-s 32 word)) word))
   :hints (("Goal"
            :in-theory (disable bits-s-of-bits-u bits-u-of-+-of-bits-u-right)
            :use ((:instance bits-u-of-+-of-bits-u-right
                             (n 32) (x word) (y (- #x10000000000000000)))
                  (:instance bits-u-of-+-of-bits-u-right
                             (n 64) (x (- word #x10000000000000000))
                             (y #x10000000000000000))
                  (:instance bits-s-of-bits-u (n 32) (x word))
                  (:instance bits-s-of-bits-u (n 32) (x (- word #x10000000000000000))))))))

; A doubleword or quadword register immediate writes the entire register.
(local
 (defthm x64-assembly-copy-wide-immediate
   (implies (and (integerp reg) (or (equal width 32) (equal width 64)))
            (equal (x64-execute-copy width width reg (list :i value) next-rip s)
                   (x64-set-reg reg (bits-u width value) s)))
   :hints (("Goal" :in-theory (enable x64-execute-copy x64-operand-fault
                                      x64-operand-value x64-set-operand x64-write-register)))))

; A word below two to the thirty-second power equals its low doubleword.
(local
 (defthm x64-assembly-small-word-equals-dword
   (implies (< (bits-u 64 value) #x100000000)
            (equal (bits-u 32 value) (bits-u 64 value)))
   :hints (("Goal" :in-theory (disable bits-u-of-bits-u)
            :use ((:instance bits-u-of-bits-u (m 32) (n 64) (x value)))))))

; The encoded MOV has the same effect as copying the assembly operands.
(local
 (defthm x64-assembly-mov-at-source-width
   (let* ((instruction (x64-assembly-instruction (list :mov dst src)))
          (width (cadr instruction)))
     (equal (x64-execute-copy width width (caddr instruction) (cadddr instruction) next-rip s)
            (x64-execute-copy 64 64 (x64-assembly-operand dst)
                              (x64-assembly-operand src) next-rip s)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable x64-assembly-instruction
                                      x64-assembly-register-move x64-assembly-operand)))))

; An assembled MOV copies the source as a quadword, including every
; permitted immediate bit pattern.
(defthm x64-step-of-assembled-mov
  (let* ((item (list :mov dst src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-copy 64 64 (x64-assembly-operand dst)
                                               (x64-assembly-operand src) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use (x64-assembly-mov-step-with-width
                       (:instance x64-assembly-mov-at-source-width
                                  (next-rip (x64-next-rip
                                             (len (boymoo-compiler::x64-encode
                                                   (list :mov dst src))) s)))))))

; MOVZX8 reads a byte and writes its unsigned value to the whole register.
(defthm x64-step-of-assembled-movzx8
  (let* ((item (list :movzx8 reg src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-copy 32 8 reg (x64-assembly-operand src)
                                               next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :movzx8 reg src)))
                 (:instance x64-step-of-movzx
                            (bytes (boymoo-compiler::x64-encode (list :movzx8 reg src)))
                            (width 32) (source-width 8) (dst reg)
                            (src (x64-assembly-operand src)))))))

; MOVZX32 reads a low doubleword and writes its unsigned value to the
; whole register.
(defthm x64-step-of-assembled-movzx32
  (let* ((item (list :movzx32 reg src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-copy 32 32 reg (x64-assembly-operand src)
                                               next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :movzx32 reg src)))
                 (:instance x64-step-of-mov
                            (bytes (boymoo-compiler::x64-encode (list :movzx32 reg src)))
                            (width 32) (dst reg) (src (x64-assembly-operand src)))))))

; ST8 stores a register's low byte or the low byte of an immediate.
(defthm x64-step-of-assembled-st8
  (let* ((item (list :st8 dst src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s))
         (source (if (consp src) (list :i (bits-u 8 (cadr src))) src)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-copy 8 8 (x64-assembly-operand dst)
                                               source next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :st8 dst src)))
                 (:instance x64-step-of-mov
                            (bytes (boymoo-compiler::x64-encode (list :st8 dst src)))
                            (width 8) (dst (x64-assembly-operand dst))
                            (src (if (consp src) (list :i (bits-u 8 (cadr src))) src)))))))

; LEA writes the assembly memory operand's address as a 64-bit word.
(defthm x64-step-of-assembled-lea
  (let* ((item (list :lea reg operand))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip
                     (x64-write-register 64 reg
                      (x64-effective-address (x64-assembly-operand operand) next-rip s) s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :lea reg operand)))
                 (:instance x64-step-of-lea
                            (bytes (boymoo-compiler::x64-encode (list :lea reg operand)))
                            (width 64) (dst reg) (operand (x64-assembly-operand operand)))))))

; Arithmetic, logic and comparisons use 64-bit operands. The binary
; operation also accounts for condition flags and operand faults.
(defthm x64-step-of-assembled-binary
  (let* ((item (list op dst src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and (member-eq op '(:add :or :adc :sbb :and :sub :xor :cmp :test))
                  bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-binary op 64 (x64-assembly-operand dst)
                                                 (x64-assembly-operand src) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list op dst src)))
                 (:instance x64-step-of-binary
                            (bytes (boymoo-compiler::x64-encode (list op dst src)))
                            (width 64) (dst (x64-assembly-operand dst))
                            (src (x64-assembly-operand src)))))))

; Indirect branches read the target from the old register. The call
; also uses the address following the item as its return address.
(defthm x64-step-of-assembled-register-branch
  (let* ((item (list op reg))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and (member-eq op '(:jmp-r :call-r)) bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-execute-branch (x64-reg reg s) (eq op :call-r) next-rip s))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list op reg)))
                 (:instance x64-step-of-register-branch
                            (bytes (boymoo-compiler::x64-encode (list op reg))))))))

; RET takes the continuation from the stack.
(defthm x64-step-of-assembled-ret
  (let ((bytes (boymoo-compiler::x64-encode '(:ret))))
    (implies (and (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s) (x64-execute-return s))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item '(:ret)))
                 (:instance x64-step-of-ret
                            (bytes (boymoo-compiler::x64-encode '(:ret))))))))

; The item's final layout size is exactly the number of emitted bytes
; when the label is in reach.
(local
 (defthm x64-assembly-relative-byte-count
   (let* ((op (car item))
          (size (boymoo-compiler::x64-size item))
          (label (if (member-eq op '(:jmp :jmp-near :call))
                     (cadr item)
                   (caddr item)))
          (offset (boymoo-compiler::a64-offset label labels)))
     (implies (and (member-eq op '(:jmp :jmp-near :j :j-near :call :lea-label))
                   (integerp pc) (integerp offset)
                   (signed-byte-p (if (member-eq op '(:jmp :j)) 8 32)
                                  (- offset (+ pc size))))
              (equal (len (x64-assembly-octets
                           (boymoo-compiler::x64-emit item pc labels nil)))
                     size)))
   :hints (("Goal" :in-theory (disable boymoo-compiler::a64-offset
                                      boymoo-compiler::x64-condition
                                      boymoo-compiler::x64-emit-relative)
            :do-not-induct t))))

(local
 (in-theory (disable x64-assembly-length-of-octets
                     boymoo-compiler::a64-offset boymoo-compiler::x64-emit
                     boymoo-compiler::x64-emit-relative boymoo-compiler::x64-condition
                     x64-decode-of-assembler-jmp x64-decode-of-assembler-jmp-near
                     x64-decode-of-assembler-j x64-decode-of-assembler-j-near
                     x64-decode-of-assembler-call x64-decode-of-assembler-lea-label
                     x64-condition-p)))

; A direct jump takes the label address for either final layout size.
(defthm x64-step-of-assembled-jmp
  (let* ((item (list (if near :jmp-near :jmp) label))
         (size (if near 5 2))
         (offset (boymoo-compiler::a64-offset label labels))
         (bytes (x64-assembly-octets (boymoo-compiler::x64-emit item pc labels nil))))
    (implies (and (integerp pc) (integerp offset)
                  (signed-byte-p (if near 32 8) (- offset (+ pc size)))
                  (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-execute-branch (x64-word (+ (x64-rip s) (- offset pc)))
                                        nil (x64-next-rip size s) s))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance x64-decode-of-assembler-jmp (chars nil))
                 (:instance x64-decode-of-assembler-jmp-near (chars nil))
                 (:instance x64-assembly-relative-target
                            (size (if near 5 2))
                            (offset (boymoo-compiler::a64-offset label labels)))
                 (:instance x64-instruction-at-p-when-executable
                            (bytes (x64-assembly-octets
                                    (boymoo-compiler::x64-emit
                                     (list (if near :jmp-near :jmp) label) pc labels nil))))
                 (:instance x64-step-of-relative-branch
                            (op :jmp)
                            (disp (- (boymoo-compiler::a64-offset label labels)
                                     (+ pc (if near 5 2))))
                            (bytes (x64-assembly-octets
                                    (boymoo-compiler::x64-emit
                                     (list (if near :jmp-near :jmp) label) pc labels nil)))))
           :cases (near))))

; A conditional jump takes the label address if its condition holds
; and advances past the item otherwise.
(defthm x64-step-of-assembled-j
  (let* ((item (list (if near :j-near :j) condition label))
         (size (if near 6 2))
         (offset (boymoo-compiler::a64-offset label labels))
         (bytes (x64-assembly-octets (boymoo-compiler::x64-emit item pc labels nil)))
         (next-rip (x64-next-rip size s)))
    (implies (and (integerp pc) (integerp offset)
                  (boymoo-compiler::x64-condition condition)
                  (signed-byte-p (if near 32 8) (- offset (+ pc size)))
                  (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (if (x64-condition-p condition s)
                        (x64-execute-branch (x64-word (+ (x64-rip s) (- offset pc)))
                                            nil next-rip s)
                      (x64-set-rip next-rip s)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance x64-decode-of-assembler-j (chars nil))
                 (:instance x64-decode-of-assembler-j-near (chars nil))
                 (:instance x64-assembly-relative-target
                            (size (if near 6 2))
                            (offset (boymoo-compiler::a64-offset label labels)))
                 (:instance x64-instruction-at-p-when-executable
                            (bytes (x64-assembly-octets
                                    (boymoo-compiler::x64-emit
                                     (list (if near :j-near :j) condition label) pc labels nil))))
                 (:instance x64-step-of-jcc
                            (disp (- (boymoo-compiler::a64-offset label labels)
                                     (+ pc (if near 6 2))))
                            (bytes (x64-assembly-octets
                                    (boymoo-compiler::x64-emit
                                     (list (if near :j-near :j) condition label) pc labels nil)))))
           :cases (near))))

; A direct call uses the label address and a return address immediately
; after the five-byte item.
(defthm x64-step-of-assembled-call
  (let* ((offset (boymoo-compiler::a64-offset label labels))
         (bytes (x64-assembly-octets
                 (boymoo-compiler::x64-emit (list :call label) pc labels nil))))
    (implies (and (integerp pc) (integerp offset)
                  (signed-byte-p 32 (- offset (+ pc 5)))
                  (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-execute-branch (x64-word (+ (x64-rip s) (- offset pc)))
                                        t (x64-next-rip 5 s) s))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance x64-decode-of-assembler-call (chars nil))
                 (:instance x64-assembly-relative-target
                            (size 5) (offset (boymoo-compiler::a64-offset label labels)))
                 (:instance x64-instruction-at-p-when-executable
                            (bytes (x64-assembly-octets
                                    (boymoo-compiler::x64-emit (list :call label) pc labels nil))))
                 (:instance x64-step-of-relative-branch
                            (op :call)
                            (disp (- (boymoo-compiler::a64-offset label labels) (+ pc 5)))
                            (bytes (x64-assembly-octets
                                    (boymoo-compiler::x64-emit
                                     (list :call label) pc labels nil))))))))

; LEA-LABEL writes the label address at the instruction's load base.
(defthm x64-step-of-assembled-lea-label
  (let* ((offset (boymoo-compiler::a64-offset label labels))
         (bytes (x64-assembly-octets
                 (boymoo-compiler::x64-emit (list :lea-label reg label) pc labels nil))))
    (implies (and (boymoo-compiler::x64-register-p reg)
                  (integerp pc) (integerp offset)
                  (signed-byte-p 32 (- offset (+ pc 7)))
                  (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     (x64-next-rip 7 s)
                     (x64-write-register 64 reg
                      (x64-word (+ (x64-rip s) (- offset pc))) s)))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (enable x64-effective-address x64-reg)
           :use ((:instance x64-decode-of-assembler-lea-label (chars nil))
                 (:instance x64-assembly-relative-target
                            (size 7) (offset (boymoo-compiler::a64-offset label labels)))
                 (:instance x64-instruction-at-p-when-executable
                            (bytes (x64-assembly-octets
                                    (boymoo-compiler::x64-emit
                                     (list :lea-label reg label) pc labels nil))))
                 (:instance x64-step-of-lea
                            (width 64) (dst reg)
                            (operand (list :m :rip nil 1
                                           (- (boymoo-compiler::a64-offset label labels) (+ pc 7))))
                            (bytes (x64-assembly-octets
                                    (boymoo-compiler::x64-emit
                                     (list :lea-label reg label) pc labels nil))))))))

(local
 (in-theory (disable x64-execute-unary x64-execute-shift
                     x64-execute-multiply-pair x64-execute-imul x64-execute-divide
                     x64-execute-scan x64-execute-bt x64-execute-cmov
                     x64-push-value x64-pop-register)))

; NOT and NEG transform their 64-bit destination.
(defthm x64-step-of-assembled-unary
  (let* ((item (list op dst))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and (member-eq op '(:not :neg)) bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-unary op 64 (x64-assembly-operand dst) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list op dst)))
                 (:instance x64-step-of-unary
                            (bytes (boymoo-compiler::x64-encode (list op dst)))
                            (width 64) (dst (x64-assembly-operand dst)))))))

; SHL, SHR and SAR use the immediate count or the CL register.
(defthm x64-step-of-assembled-shift
  (let* ((item (list op dst count))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and (member-eq op '(:shl :shr :sar)) bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-shift op 64 (x64-assembly-operand dst)
                                                (x64-assembly-operand count) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list op dst count)))
                 (:instance x64-step-of-shift
                            (bytes (boymoo-compiler::x64-encode (list op dst count)))
                            (width 64) (dst (x64-assembly-operand dst))
                            (count (x64-assembly-operand count)))))))

; MUL and IMUL1 give the unsigned or signed product in RDX:RAX.
(defthm x64-step-of-assembled-multiply-pair
  (let* ((item (list op src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and (member-eq op '(:mul :imul1)) bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-multiply-pair
                               op 64 (x64-assembly-operand src) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list op src)))
                 (:instance x64-step-of-multiply-pair
                            (bytes (boymoo-compiler::x64-encode (list op src)))
                            (width 64) (src (x64-assembly-operand src)))))))

; IMUL multiplies the destination's old value by the source.
(defthm x64-step-of-assembled-imul
  (let* ((item (list :imul reg src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-imul 64 reg reg (x64-assembly-operand src) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :imul reg src)))
                 (:instance x64-step-of-imul
                            (bytes (boymoo-compiler::x64-encode (list :imul reg src)))
                            (width 64) (dst reg) (src (x64-assembly-operand src)))))))

; IMUL3 uses the source and the signed immediate as the factors.
(defthm x64-step-of-assembled-imul3
  (let* ((item (list :imul3 reg src imm))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-imul 64 reg (x64-assembly-operand src)
                                                (x64-assembly-operand imm) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :imul3 reg src imm)))
                 (:instance x64-step-of-imul3
                            (bytes (boymoo-compiler::x64-encode (list :imul3 reg src imm)))
                            (width 64) (dst reg) (src (x64-assembly-operand src))
                            (imm (x64-assembly-operand imm)))))))

; DIV and IDIV give the quotient and remainder of RDX:RAX in RAX and
; RDX when the divisor is nonzero and the quotient fits.
(defthm x64-step-of-assembled-divide
  (let* ((item (list op src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and (member-eq op '(:div :idiv)) bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-divide op 64 (x64-assembly-operand src) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list op src)))
                 (:instance x64-step-of-divide
                            (bytes (boymoo-compiler::x64-encode (list op src)))
                            (width 64) (src (x64-assembly-operand src)))))))

; CQO fills RDX with the sign bit of RAX.
(defthm x64-step-of-assembled-cqo
  (let* ((bytes (boymoo-compiler::x64-encode '(:cqo)))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-set-reg 2 (ash (bits-s 64 (x64-reg 0 s)) -63) s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item '(:cqo)))
                 (:instance x64-step-of-cqo (bytes (boymoo-compiler::x64-encode '(:cqo))))))))

; BSF and BSR scan from the low or high end of the 64-bit source.
(defthm x64-step-of-assembled-scan
  (let* ((item (list op reg src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and (member-eq op '(:bsf :bsr)) bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-scan op 64 reg (x64-assembly-operand src) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list op reg src)))
                 (:instance x64-step-of-scan
                            (bytes (boymoo-compiler::x64-encode (list op reg src)))
                            (width 64) (dst reg) (src (x64-assembly-operand src)))))))

; BT transfers the selected bit to carry.
(defthm x64-step-of-assembled-bt
  (let* ((item (list :bt operand imm))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-bt 64 (x64-assembly-operand operand)
                                             (x64-assembly-operand imm) next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :bt operand imm)))
                 (:instance x64-step-of-bt
                            (bytes (boymoo-compiler::x64-encode (list :bt operand imm)))
                            (width 64) (dst (x64-assembly-operand operand))
                            (imm (x64-assembly-operand imm)))))))

; CMOV reads its source and copies it when the condition holds.
(defthm x64-step-of-assembled-cmov
  (let* ((item (list :cmov condition reg src))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-execute-cmov 64 condition reg (x64-assembly-operand src)
                                                next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :cmov condition reg src)))
                 (:instance x64-step-of-cmov
                            (bytes (boymoo-compiler::x64-encode (list :cmov condition reg src)))
                            (width 64) (dst reg) (src (x64-assembly-operand src)))))))

; PUSH puts the original register value below the old stack pointer.
(defthm x64-step-of-assembled-push
  (let* ((item (list :push reg))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential
                     next-rip (x64-push-value (x64-operand-value 64 reg next-rip s) s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :push reg)))
                 (:instance x64-step-of-push
                            (bytes (boymoo-compiler::x64-encode (list :push reg))) (src reg))))))

; POP reads the quadword at the old stack pointer.
(defthm x64-step-of-assembled-pop
  (let* ((item (list :pop reg))
         (bytes (boymoo-compiler::x64-encode item))
         (next-rip (x64-next-rip (len bytes) s)))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-advance-sequential next-rip (x64-pop-register reg (x64-reg 4 s) s)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item (list :pop reg)))
                 (:instance x64-step-of-pop
                            (bytes (boymoo-compiler::x64-encode (list :pop reg))) (dst reg))))))

; SYSCALL gives the Linux binding the continuation after the item.
(defthm x64-step-of-assembled-syscall
  (let ((bytes (boymoo-compiler::x64-encode '(:syscall))))
    (implies (and (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-step s)
                    (x64-syscall (x64-next-rip (len bytes) s) s))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-assembly-instruction)
           :use ((:instance x64-assembly-instruction-at-fixed (item '(:syscall)))
                 (:instance x64-step-of-syscall
                            (bytes (boymoo-compiler::x64-encode '(:syscall))))))))

; A nonempty executable range starts at a 64-bit address.
(local
 (defthm x64-assembly-executable-start-address
   (implies (and (consp bytes) (x64-executable-bytes-at-p addr bytes memory))
            (unsigned-byte-p 64 addr))
   :rule-classes nil
   :hints (("Goal" :expand (x64-executable-bytes-at-p addr bytes memory)
            :in-theory (e/d (x64-canonical-p) (mem-allowed-p mem-read-byte))))))

; Advancing RIP wraps to a 64-bit address.
(local
 (defthm x64-assembly-word-of-next-rip
   (equal (x64-word (x64-next-rip size s)) (x64-next-rip size s))
   :hints (("Goal" :in-theory (enable x64-word x64-next-rip)))))

; Writing a general register preserves the executable memory and the
; stop reason.
(local
 (defthm x64-assembly-register-write-fields
   (and (equal (x64-mem (x64-write-register width reg value s)) (x64-mem s))
        (equal (x64-stop (x64-write-register width reg value s)) (x64-stop s)))
   :hints (("Goal" :in-theory (enable x64-write-register)))))

; This function describes the intermediate state of the two-instruction
; SET item.
(local
 (defund x64-assembly-set-middle (condition reg prefix s)
   (x64-set-rip (x64-next-rip (len prefix) s)
                (x64-write-register 8 reg (if (x64-condition-p condition s) 1 0) s))))

; The first instruction of SET writes the selected register's low byte.
(local
 (defthm x64-assembly-setcc-step
   (let ((prefix (x64-assembly-set-prefix condition reg)))
     (implies (and (boymoo-compiler::x64-encode (list :set condition reg))
                   (not (x64-stop s))
                   (x64-executable-bytes-at-p (x64-rip s) prefix (x64-mem s)))
              (equal (x64-step s) (x64-assembly-set-middle condition reg prefix s))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable x64-assembly-set-middle
                                      x64-execute-setcc x64-operand-fault
                                      x64-set-operand x64-advance-sequential)
            :use (x64-assembler-encoding-of-set
                  (:instance x64-decode-result
                             (bytes (x64-assembly-set-prefix condition reg)))
                  (:instance x64-instruction-at-p-when-executable
                             (bytes (x64-assembly-set-prefix condition reg)))
                  (:instance x64-step-of-setcc
                             (bytes (x64-assembly-set-prefix condition reg))
                             (dst reg)))))))

(local (include-book "std/lists/update-nth" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; The library's XOR associativity can be instantiated with equal masks.
(local
 (defthm x64-assembly-associate-xor
   (equal (logxor (logxor a b) c) (logxor a b c))
   :rule-classes nil))

; Applying the same XOR mask twice recovers the integer.
(local
 (defthm x64-assembly-double-xor
   (equal (logxor mask mask value) (ifix value))
   :hints (("Goal" :in-theory (disable acl2::binary-logxor)
            :use ((:instance x64-assembly-associate-xor
                             (a mask) (b mask) (c value)))))))

; The low byte after a low-byte register write is the given value
; truncated to one byte.
(local
 (defthm x64-assembly-read-register-after-byte-write
   (implies (x64-reg-number-p reg)
            (equal (x64-read-register 8 reg (x64-write-register 8 reg value s))
                   (bits-u 8 value)))
   :hints (("Goal" :in-theory (e/d (x64-read-register x64-write-register x64-word
                                    bits-u-is-loghead)
                                   (acl2::binary-logxor loghead))))))

; Advancing the instruction pointer preserves each register part.
(local
 (defthm x64-assembly-register-value-after-rip-write
   (equal (x64-read-register width reg (x64-set-rip addr s))
          (x64-read-register width reg s))
   :hints (("Goal" :in-theory (enable x64-read-register)))))

; Extending a low byte into the same register writes just that register.
(local
 (defthm x64-assembly-copy-register-byte
   (implies (integerp reg)
            (equal (x64-execute-copy 32 8 reg reg next-rip s)
                   (x64-set-reg reg (x64-read-register 8 reg s) s)))
   :hints (("Goal" :in-theory (enable x64-execute-copy x64-operand-value x64-operand-fault
                                      x64-set-operand x64-read-register x64-write-register)))))

; Updates to a register and RIP can be put in either order.
(local
 (defthm x64-assembly-register-write-after-rip
   (equal (x64-set-reg reg value (x64-set-rip addr s))
          (x64-set-rip addr (x64-set-reg reg value s)))
   :hints (("Goal" :in-theory (enable x64-set-reg x64-set-rip)))))

; A full write to the same register replaces the partial write.
(local
 (defthm x64-assembly-register-write-replaces-byte
   (implies (integerp reg)
            (equal (x64-set-reg reg value (x64-write-register 8 reg byte s))
                   (x64-set-reg reg value s)))
   :hints (("Goal" :in-theory (enable x64-set-reg x64-write-register)))))

; The last write to RIP selects its value.
(local
 (defthm x64-assembly-rip-write-replaces-rip
   (equal (x64-set-rip after (x64-set-rip before s))
          (x64-set-rip after s))
   :hints (("Goal" :in-theory (enable x64-set-rip)))))

; Two sequential advances use the sum of their instruction lengths.
(local
 (defthm x64-assembly-next-rip-composes
   (implies (and (natp first) (natp second))
            (equal (x64-next-rip second (x64-set-rip (x64-next-rip first s) middle))
                   (x64-next-rip (+ first second) s)))
   :hints (("Goal" :in-theory (enable x64-next-rip x64-word)
            :use ((:instance bits-u-of-+-of-bits-u-right
                             (n 64) (x second) (y (+ first (x64-rip s)))))))))

; Two units of fuel apply two steps, with stopped states fixed.
(local
 (defthm x64-assembly-run-two
   (equal (x64-run 2 s) (x64-step (x64-step s)))
   :hints (("Goal" :expand ((x64-run 2 s)
                            (x64-run 1 (x64-step s))
                            (x64-run 0 (x64-step (x64-step s))))))))

; Both SET instructions have their respective bytes at their entry
; addresses in the original memory.
(local
 (defthm x64-assembly-set-executable-pieces
   (let ((bytes (boymoo-compiler::x64-encode (list :set condition reg)))
         (prefix (x64-assembly-set-prefix condition reg))
         (suffix (boymoo-compiler::x64-encode (list :movzx8 reg reg))))
     (implies (and bytes
                   (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
              (and (x64-executable-bytes-at-p (x64-rip s) prefix (x64-mem s))
                   (x64-executable-bytes-at-p
                    (x64-next-rip (len prefix) s) suffix (x64-mem s)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable x64-next-rip)
            :use (x64-assembler-encoding-of-set
                  (:instance x64-assembly-executable-start-address
                             (addr (x64-rip s)) (memory (x64-mem s))
                             (bytes (boymoo-compiler::x64-encode (list :set condition reg))))
                  (:instance x64-executable-bytes-at-p-of-append
                             (addr (x64-rip s)) (memory (x64-mem s))
                             (prefix (x64-assembly-set-prefix condition reg))
                             (suffix (boymoo-compiler::x64-encode (list :movzx8 reg reg)))))))))

; The second instruction of SET extends the byte written by the first.
(local
 (defthm x64-assembly-set-movzx-step
   (let ((bytes (boymoo-compiler::x64-encode (list :set condition reg)))
         (prefix (x64-assembly-set-prefix condition reg)))
     (implies (and bytes (not (x64-stop s))
                   (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
              (equal (x64-step (x64-assembly-set-middle condition reg prefix s))
                     (x64-set-rip
                      (x64-next-rip (len bytes) s)
                      (x64-set-reg reg (if (x64-condition-p condition s) 1 0) s)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (x64-assembly-set-middle x64-advance-sequential
                                    x64-assembly-operand)
                                   (x64-read-register))
            :use (x64-assembler-encoding-of-set x64-assembly-set-executable-pieces
                  (:instance x64-step-of-assembled-movzx8
                             (src reg)
                             (s (x64-assembly-set-middle
                                 condition reg (x64-assembly-set-prefix condition reg) s))))))))

; SET evaluates the condition in the initial state and writes its
; truth value to the whole register. RIP advances past both instructions.
(defthm x64-run-of-assembled-set
  (let ((bytes (boymoo-compiler::x64-encode (list :set condition reg))))
    (implies (and bytes (not (x64-stop s))
                  (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s)))
             (equal (x64-run 2 s)
                    (x64-set-rip (x64-next-rip (len bytes) s)
                                 (x64-set-reg reg (if (x64-condition-p condition s) 1 0) s)))))
  :rule-classes nil
  :hints (("Goal" :use (x64-assembly-set-executable-pieces x64-assembly-setcc-step
                        x64-assembly-set-movzx-step))))
