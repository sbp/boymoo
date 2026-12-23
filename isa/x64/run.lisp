(in-package "BOYMOO-ISA")

(include-book "decode")
(include-book "execute")
(include-book "linux")

(local
 (in-theory (disable x64-decode x64-canonical-p mem-allowed-p mem-read-byte
                     x64-word x64-execute x64-syscall)))

; This function asks the decoder whether it needs another instruction
; byte. It checks canonicality and execute permission before each byte
; requested. Bytes past the end of the instruction have no effect.
; See the Intel 64 and IA-32 Architectures Software Developer's Manual,
; Volume 2, "Instruction Format" and Volume 3A, "Access Rights."
(defun x64-fetch-decode (addr left reversed memory)
  (declare (xargs :measure (nfix left)))
  (mv-let (status instruction length)
    (x64-decode (revappend reversed nil))
    (case status
      (:ok (mv nil instruction length))
      (:invalid (mv :undefined-instruction nil 0))
      (:overlong (mv :instruction-length nil 0))
      (:need-more
       (cond ((zp left) (mv :instruction-length nil 0))
             ((not (x64-canonical-p addr)) (mv :noncanonical-address nil 0))
             ((not (mem-allowed-p addr 1 4 memory)) (mv :fetch-fault nil 0))
             (t (x64-fetch-decode (x64-word (1+ addr)) (1- left)
                                  (cons (mem-read-byte addr memory) reversed)
                                  memory))))
      (otherwise (mv :unsupported-instruction nil 0)))))

; This function fetches and decodes the instruction at RIP.
(defun x64-fetch (s)
  (x64-fetch-decode (x64-rip s) 15 nil (x64-mem s)))

; This function performs one instruction, with SYSCALL delegated to
; the Linux binding. Terminal states are fixed points.
(defun x64-step (s)
  (if (x64-stop s)
      s
    (mv-let (fault instruction length) (x64-fetch s)
      (cond (fault (x64-set-stop fault s))
            ((eq (car instruction) :syscall)
             (x64-syscall (x64-next-rip length s) s))
            (t (x64-execute instruction length s))))))

; This function performs up to STEPS instructions. A stopped state
; records its terminal reason. A running result has exhausted the fuel.
(defun x64-run (steps s)
  (declare (xargs :measure (nfix steps)))
  (if (or (zp steps) (x64-stop s))
      s
    (x64-run (1- steps) (x64-step s))))

; A stopped state has no further transitions.
(defthm x64-step-of-stopped
  (implies (x64-stop s)
           (equal (x64-step s) s)))

; A stopped state is a fixed point for any fuel count.
(defthm x64-run-of-stopped
  (implies (x64-stop s)
           (equal (x64-run steps s) s)))

; A run can be split at any intermediate fuel count.
(defthm x64-run-add
  (implies (and (natp first) (natp second))
           (equal (x64-run (+ first second) s)
                  (x64-run second (x64-run first s))))
  :hints (("Goal" :induct (x64-run first s)
           :in-theory (disable x64-step))))

; These predicates describe an instruction at the head of executable memory.

; This predicate checks the executable bytes and every proper prefix.
; Each proper prefix must request another byte from the decoder.
(defun x64-instruction-bytes-at-p (addr left bytes reversed memory)
  (declare (xargs :measure (acl2-count bytes)))
  (if (consp bytes)
      (and (not (zp left))
           (x64-canonical-p addr)
           (mem-allowed-p addr 1 4 memory)
           (equal (mem-read-byte addr memory) (car bytes))
           (mv-let (status instruction length)
             (x64-decode (revappend reversed nil))
             (declare (ignore instruction length))
             (and (eq status :need-more)
                  (x64-instruction-bytes-at-p
                   (x64-word (1+ addr)) (1- left) (cdr bytes)
                   (cons (car bytes) reversed) memory))))
    (null bytes)))

; This predicate holds when BYTES form the entire decoded instruction
; at RIP and each of those bytes has execute permission.
(defun x64-instruction-at-p (bytes instruction s)
  (and (x64-instruction-bytes-at-p (x64-rip s) 15 bytes nil (x64-mem s))
       (mv-let (status decoded length)
         (x64-decode bytes)
         (and (eq status :ok)
              (equal decoded instruction)
              (equal length (len bytes))))))

; Fetch obtains a complete instruction from its prescribed bytes.
(local
 (defthm x64-fetch-decode-known-bytes
   (implies
    (and (x64-instruction-bytes-at-p addr left bytes reversed memory)
         (equal (mv-nth 0 (x64-decode (revappend reversed bytes))) :ok))
    (equal
     (x64-fetch-decode addr left reversed memory)
     (list nil
           (mv-nth 1 (x64-decode (revappend reversed bytes)))
           (mv-nth 2 (x64-decode (revappend reversed bytes))))))
   :rule-classes nil
   :hints (("Goal" :induct (x64-instruction-bytes-at-p
                            addr left bytes reversed memory)
            :in-theory (disable acl2::revappend-removal)))))

; A step at a known instruction has the corresponding instruction effect.
(defthm x64-step-of-instruction-at-p
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes instruction s))
           (equal (x64-step s)
                  (if (eq (car instruction) :syscall)
                      (x64-syscall (x64-next-rip (len bytes) s) s)
                    (x64-execute instruction (len bytes) s))))
  :rule-classes nil
  :hints (("Goal" :use
           ((:instance x64-fetch-decode-known-bytes
                       (addr (x64-rip s)) (left 15) (reversed nil)
                       (memory (x64-mem s)))))))


(local
 (in-theory (disable x64-step x64-instruction-at-p x64-next-rip
                     x64-advance-sequential x64-execute-copy
                     x64-effective-address x64-write-register
                     x64-execute-binary x64-execute-unary x64-execute-shift
                     x64-execute-multiply-pair x64-execute-imul
                     x64-execute-divide x64-execute-scan x64-execute-bt
                     x64-execute-setcc x64-execute-cmov x64-execute-xchg
                     x64-push-value x64-pop-register x64-operand-value
                     x64-execute-lodsb x64-repeat-movsb x64-merge-flags
                     x64-condition-p x64-execute-branch x64-execute-return)))

; The bytes at ADDR match the given list and can all be fetched.
(defun x64-executable-bytes-at-p (addr bytes memory)
  (declare (xargs :measure (acl2-count bytes)))
  (if (consp bytes)
      (and (x64-canonical-p addr)
           (mem-allowed-p addr 1 4 memory)
           (equal (mem-read-byte addr memory) (car bytes))
           (x64-executable-bytes-at-p (x64-word (1+ addr)) (cdr bytes) memory))
    (null bytes)))

(local
 (defthmd x64-word-when-unsigned
   (implies (unsigned-byte-p 64 addr)
            (equal (x64-word addr) addr))
   :hints (("Goal" :in-theory (enable x64-word)))))

(local
 (defthmd x64-word-is-unsigned
   (unsigned-byte-p 64 (x64-word addr))
   :hints (("Goal" :in-theory (enable x64-word)))))

(local
 (defthmd x64-word-after-word-offset
   (implies (and (integerp addr) (integerp offset))
            (equal (x64-word (+ offset (x64-word addr)))
                   (x64-word (+ offset addr))))
   :hints (("Goal" :in-theory (enable x64-word)))))

; A sequence of executable bytes splits at a known instruction boundary.
(defthm x64-executable-bytes-at-p-of-append
  (implies (and (true-listp prefix) (unsigned-byte-p 64 addr))
           (equal (x64-executable-bytes-at-p addr (append prefix suffix) memory)
                  (and (x64-executable-bytes-at-p addr prefix memory)
                       (x64-executable-bytes-at-p (x64-word (+ (len prefix) addr))
                                                  suffix memory))))
  :rule-classes nil
  :hints (("Goal" :induct (x64-executable-bytes-at-p addr prefix memory)
           :in-theory (enable x64-word-when-unsigned x64-word-is-unsigned
                              x64-word-after-word-offset))))

(local
 (defthm x64-len-revappend
   (equal (len (revappend reversed rest)) (+ (len reversed) (len rest)))
   :hints (("Goal" :induct (revappend reversed rest)
            :in-theory (disable acl2::revappend-removal)))))

(local
 (defthm x64-length-positive-of-cons
   (implies (consp xs) (< 0 (len xs)))
   :rule-classes :linear
   :hints (("Goal" :expand (len xs)))))

(local
 (defthm x64-decode-needs-more-for-reversed-prefix
   (implies (and (consp rest)
                 (equal (mv-nth 0 (x64-decode (revappend reversed rest))) :ok)
                 (equal (mv-nth 2 (x64-decode (revappend reversed rest)))
                        (+ (len reversed) (len rest))))
            (equal (mv-nth 0 (x64-decode (revappend reversed nil))) :need-more))
   :hints (("Goal" :use
            ((:instance x64-decode-proper-prefix-needs-more
                        (prefix (revappend reversed nil)) (suffix rest)))
            :do-not-induct t))))

(local
 (defthm x64-instruction-bytes-at-p-when-executable
   (implies (and (x64-executable-bytes-at-p addr bytes memory)
                 (<= (len bytes) (nfix left))
                 (equal (mv-nth 0 (x64-decode (revappend reversed bytes))) :ok)
                 (equal (mv-nth 2 (x64-decode (revappend reversed bytes)))
                        (+ (len reversed) (len bytes))))
            (x64-instruction-bytes-at-p addr left bytes reversed memory))
   :hints (("Goal" :induct (x64-instruction-bytes-at-p
                            addr left bytes reversed memory)
            :in-theory (disable acl2::revappend-removal)))))

; A completed decode and matching executable bytes establish the
; hypothesis of the instruction step lemmas.
(defthm x64-instruction-at-p-when-executable
  (implies (and (x64-executable-bytes-at-p (x64-rip s) bytes (x64-mem s))
                (equal (mv-nth 0 (x64-decode bytes)) :ok)
                (equal (mv-nth 2 (x64-decode bytes)) (len bytes))
                (<= (len bytes) 15))
           (x64-instruction-at-p bytes (mv-nth 1 (x64-decode bytes)) s))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-instruction-at-p)
           :use ((:instance x64-instruction-bytes-at-p-when-executable
                            (addr (x64-rip s)) (left 15) (reversed nil)
                            (memory (x64-mem s)))))))

; A MOV copies its source at the destination width.
(defthm x64-step-of-mov
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :mov width dst src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-copy width width dst src next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :mov width dst src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A MOVZX copies a narrower source as an unsigned value.
(defthm x64-step-of-movzx
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :movzx width source-width dst src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-copy width source-width dst src next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :movzx width source-width dst src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A LEA writes the effective address.
(defthm x64-step-of-lea
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :lea width dst operand) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-write-register width dst
                             (x64-effective-address operand next-rip s) s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :lea width dst operand))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A binary arithmetic or logic instruction uses its operand width.
(defthm x64-step-of-binary
  (implies (and (not (x64-stop s))
                (member-eq op '(:add :or :adc :sbb :and :sub :xor :cmp :test))
                (x64-instruction-at-p bytes (list op width dst src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-binary op width dst src next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list op width dst src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A unary instruction transforms its destination at the specified width.
(defthm x64-step-of-unary
  (implies (and (not (x64-stop s))
                (member-eq op '(:not :neg :inc :dec))
                (x64-instruction-at-p bytes (list op width dst) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-unary op width dst next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list op width dst))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A shift uses its encoded count operand.
(defthm x64-step-of-shift
  (implies (and (not (x64-stop s))
                (member-eq op '(:shl :shr :sar))
                (x64-instruction-at-p bytes (list op width dst count) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-shift op width dst count next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list op width dst count))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A one-operand multiply delivers both halves of the product.
(defthm x64-step-of-multiply-pair
  (implies (and (not (x64-stop s))
                (member-eq op '(:mul :imul1))
                (x64-instruction-at-p bytes (list op width src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-multiply-pair op width src next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list op width src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A two-operand IMUL uses the old destination as a factor.
(defthm x64-step-of-imul
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :imul width dst src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-imul width dst dst src next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :imul width dst src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A three-operand IMUL uses the source and the immediate as its factors.
(defthm x64-step-of-imul3
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :imul3 width dst src imm) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-imul width dst src imm next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :imul3 width dst src imm))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A divide checks its divisor and the representability of the quotient.
(defthm x64-step-of-divide
  (implies (and (not (x64-stop s))
                (member-eq op '(:div :idiv))
                (x64-instruction-at-p bytes (list op width src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-divide op width src next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list op width src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; CQO copies the sign of RAX to all bits of RDX.
(defthm x64-step-of-cqo
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes '(:cqo) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-set-reg 2 (ash (bits-s 64 (x64-reg 0 s)) -63) s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction '(:cqo))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A bit scan reads the source and searches in the indicated direction.
(defthm x64-step-of-scan
  (implies (and (not (x64-stop s))
                (member-eq op '(:bsf :bsr))
                (x64-instruction-at-p bytes (list op width dst src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-scan op width dst src next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list op width dst src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; BT reads its source and updates the carry flag.
(defthm x64-step-of-bt
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :bt width dst imm) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-bt width dst imm next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :bt width dst imm))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; SETcc stores the truth of the decoded condition.
(defthm x64-step-of-setcc
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :setcc condition dst) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-setcc condition dst next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :setcc condition dst))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; CMOVcc fetches its source and then tests the condition.
(defthm x64-step-of-cmov
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :cmov width condition dst src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-cmov width condition dst src next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :cmov width condition dst src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; XCHG exchanges the two register values.
(defthm x64-step-of-xchg
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :xchg width left right) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-xchg width left right s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :xchg width left right))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; PUSH stores the old operand below the stack pointer.
(defthm x64-step-of-push
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :push src) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-push-value (x64-operand-value 64 src next-rip s) s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :push src))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; POP reads a quadword at the old stack pointer.
(defthm x64-step-of-pop
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :pop dst) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-pop-register dst (x64-reg 4 s) s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :pop dst))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; LEAVE restores the frame pointer from the stack at RBP.
(defthm x64-step-of-leave
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes '(:leave) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-pop-register 5 (x64-reg 5 s) s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction '(:leave))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; LODSB loads the byte at RSI and advances RSI.
(defthm x64-step-of-lodsb
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes '(:lodsb) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-execute-lodsb s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction '(:lodsb))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; REP MOVSB transfers the number of bytes in RCX.
(defthm x64-step-of-rep-movsb
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes '(:rep-movsb) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-repeat-movsb (x64-reg 1 s) s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction '(:rep-movsb))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; CLD clears the direction flag.
(defthm x64-step-of-cld
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes '(:cld) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-advance-sequential
                     next-rip (x64-merge-flags #x400 0 s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction '(:cld))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; NOP advances RIP to the next instruction.
(defthm x64-step-of-nop
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes '(:nop) s))
           (equal (x64-step s)
                  (x64-set-rip (x64-next-rip (len bytes) s) s)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction '(:nop))))
           :in-theory (enable x64-execute x64-execute-sequential x64-advance-sequential))))

; A conditional jump tests its condition before taking the relative target.
(defthm x64-step-of-jcc
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes (list :j condition disp) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (if (x64-condition-p condition s)
                        (x64-execute-branch (x64-word (+ next-rip disp))
                                            nil next-rip s)
                      (x64-set-rip next-rip s)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list :j condition disp))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; A relative jump or call uses a displacement from the next RIP.
(defthm x64-step-of-relative-branch
  (implies (and (not (x64-stop s))
                (member-eq op '(:jmp :call))
                (x64-instruction-at-p bytes (list op disp) s))
           (equal (x64-step s)
                  (let ((next-rip (x64-next-rip (len bytes) s)))
                    (x64-execute-branch (x64-word (+ next-rip disp))
                                        (eq op :call) next-rip s))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list op disp))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; An indirect register jump or call uses the old register value.
(defthm x64-step-of-register-branch
  (implies (and (not (x64-stop s))
                (member-eq op '(:jmp-r :call-r))
                (x64-instruction-at-p bytes (list op reg) s))
           (equal (x64-step s)
                  (x64-execute-branch (x64-reg reg s) (eq op :call-r)
                                      (x64-next-rip (len bytes) s) s)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction (list op reg))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; RET reads its target from the stack.
(defthm x64-step-of-ret
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes '(:ret) s))
           (equal (x64-step s)
                  (x64-execute-return s)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction '(:ret))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; SYSCALL gives the system binding the continuation address.
(defthm x64-step-of-syscall
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes '(:syscall) s))
           (equal (x64-step s)
                  (x64-syscall (x64-next-rip (len bytes) s) s)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance x64-step-of-instruction-at-p
                                     (instruction '(:syscall))))
           :in-theory (enable x64-execute x64-execute-sequential))))

; This predicate checks the source and destination byte addresses of a
; string copy in their traversal order. The memory permissions used by
; the check are those at instruction entry.
(defun x64-movsb-range-safe-p (count src dst stride memory)
  (declare (xargs :measure (nfix count)))
  (or (zp count)
      (and (x64-canonical-p src)
           (x64-canonical-p dst)
           (mem-allowed-p src 1 1 memory)
           (mem-allowed-p dst 1 2 memory)
           (x64-movsb-range-safe-p (1- count)
                                   (x64-word (+ src stride))
                                   (x64-word (+ dst stride))
                                   stride memory))))

; This predicate gives sufficient conditions for a decoded instruction
; to complete. The Linux call book describes the system-call conditions.
(defun x64-instruction-safe-p (instruction length s)
  (let ((op (car instruction))
        (a (cadr instruction))
        (b (caddr instruction))
        (c (cadddr instruction))
        (d (car (cddddr instruction)))
        (next (x64-next-rip length s)))
    (case op
      (:mov (and (not (x64-operand-fault a c next :read s))
                 (not (x64-operand-fault a b next :write s))))
      (:movzx (and (not (x64-operand-fault b d next :read s))
                   (not (x64-operand-fault a c next :write s))))
      ((:add :or :adc :sbb :and :sub :xor)
       (and (not (x64-operand-fault a b next :read-write s))
            (not (x64-operand-fault a c next :read s))))
      ((:cmp :test)
       (and (not (x64-operand-fault a b next :read s))
            (not (x64-operand-fault a c next :read s))))
      ((:not :neg :inc :dec :shl :shr :sar)
       (not (x64-operand-fault a b next :read-write s)))
      ((:mul :imul1 :bt) (not (x64-operand-fault a b next :read s)))
      ((:imul :imul3)
       (and (not (x64-operand-fault a (if (eq op :imul) b c) next :read s))
            (not (x64-operand-fault a (if (eq op :imul) c d) next :read s))))
      ((:div :idiv)
       (and (not (x64-operand-fault a b next :read s))
            (mv-let (dividend divisor) (x64-divide-inputs op a b next s)
              (x64-division-fits-p op a dividend divisor))))
      ((:bsf :bsr) (not (x64-operand-fault a c next :read s)))
      (:cmov (not (x64-operand-fault a d next :read s)))
      (:setcc (not (x64-operand-fault 8 b next :write s)))
      ((:lea :cqo :xchg :cld :nop) t)
      (:jmp (x64-canonical-p (x64-word (+ next a))))
      (:jmp-r (x64-canonical-p (x64-reg a s)))
      (:j (or (not (x64-condition-p a s))
              (x64-canonical-p (x64-word (+ next b)))))
      ((:call :call-r)
       (and (x64-canonical-p (if (eq op :call) (x64-word (+ next a))
                              (x64-reg a s)))
            (not (x64-data-fault (x64-word (- (x64-reg 4 s) 8)) 8 :write s))))
      (:push (not (x64-data-fault (x64-word (- (x64-reg 4 s) 8)) 8 :write s)))
      (:pop (not (x64-data-fault (x64-reg 4 s) 8 :read s)))
      (:leave (not (x64-data-fault (x64-reg 5 s) 8 :read s)))
      (:ret (and (not (x64-data-fault (x64-reg 4 s) 8 :read s))
                 (x64-canonical-p (mem-read (x64-reg 4 s) 8 (x64-mem s)))))
      (:lodsb (not (x64-data-fault (x64-reg 6 s) 1 :read s)))
      (:rep-movsb (x64-movsb-range-safe-p (x64-reg 1 s) (x64-reg 6 s)
                                        (x64-reg 7 s) (x64-string-increment s)
                                        (x64-mem s)))
      (otherwise nil))))

(local
 (in-theory (disable x64-reg x64-set-reg x64-set-rip x64-stop x64-set-stop
                     x64-mem x64-set-mem x64-rflags x64-set-rflags
                     x64-choices x64-set-choices
                     x64-data-fault x64-operand-fault
                     mem-write mem-write-byte mem-read mem-read-byte
                     x64-division-fits-p x64-divide-inputs x64-divide-bits
                     x64-operand-value x64-binary-result
                     x64-add-result x64-sub-result x64-dividend
                     x64-shift-count x64-shift-carry x64-shift-overflow
                     x64-scan-bit x64-result-flags)))

(local
 (defthm x64-stop-through-writes
   (and (equal (x64-stop (x64-write-register width reg value s)) (x64-stop s))
        (equal (x64-stop (x64-set-operand width operand value next s)) (x64-stop s))
        (equal (x64-stop (x64-merge-flags mask value s)) (x64-stop s))
        (equal (x64-stop (x64-merge-chosen-flags mask value undefined choice s)) (x64-stop s))
        (equal (x64-stop (x64-write-flags mask value undefined s)) (x64-stop s))
        (equal (x64-stop (x64-write-pair width high low s)) (x64-stop s))
        (equal (x64-stop (mv-nth 1 (x64-take-choice s))) (x64-stop s))
        (equal (x64-stop (x64-advance-sequential next s)) (x64-stop s)))
   :hints (("Goal" :in-theory (enable x64-write-register x64-advance-sequential
                                      x64-merge-flags x64-take-choice)))))

(local
 (defthm x64-movsb-range-safe-p-after-write-byte
   (equal (x64-movsb-range-safe-p count src dst stride
                                  (mem-write-byte addr value memory))
          (x64-movsb-range-safe-p count src dst stride memory))
   :hints (("Goal" :induct (x64-movsb-range-safe-p count src dst stride memory)))))

(local
 (defthm x64-data-byte-read-allowed
   (implies (and (x64-canonical-p addr)
                 (mem-allowed-p addr 1 1 (x64-mem s)))
            (not (x64-data-fault addr 1 :read s)))
   :hints (("Goal" :in-theory (enable x64-data-fault bits-and-is-loghead-of-logand)))))

(local
 (defthm x64-data-byte-write-allowed
   (implies (and (x64-canonical-p addr)
                 (mem-allowed-p addr 1 2 (x64-mem s)))
            (not (x64-data-fault addr 1 :write s)))
   :hints (("Goal" :in-theory (enable x64-data-fault bits-and-is-loghead-of-logand)))))

(local
 (defthm x64-movsb-range-safe-p-when-positive
   (implies (not (zp count))
            (equal (x64-movsb-range-safe-p count src dst stride memory)
                   (and (x64-canonical-p src)
                        (x64-canonical-p dst)
                        (mem-allowed-p src 1 1 memory)
                        (mem-allowed-p dst 1 2 memory)
                        (x64-movsb-range-safe-p (1- count)
                                                (x64-word (+ src stride))
                                                (x64-word (+ dst stride))
                                                stride memory))))
   :rule-classes ((:rewrite :backchain-limit-lst 0))
   :hints (("Goal" :expand ((x64-movsb-range-safe-p count src dst stride memory))))))

(local
 (defthm x64-repeat-movsb-when-safe
   (implies (x64-movsb-range-safe-p count (x64-reg 6 s) (x64-reg 7 s)
                                    (x64-string-increment s) (x64-mem s))
            (equal (x64-stop (x64-repeat-movsb count s)) (x64-stop s)))
   :hints (("Goal" :induct (x64-repeat-movsb count s)
            :in-theory (enable x64-repeat-movsb)))))

; A safe ordinary instruction finishes without a fault.
(defthm x64-execute-when-safe
  (implies (x64-instruction-safe-p instruction length s)
           (equal (x64-stop (x64-execute instruction length s)) (x64-stop s)))
  :hints (("Goal" :in-theory
           (enable x64-execute x64-execute-sequential x64-execute-branch
                   x64-execute-return x64-push-value x64-pop-register
                   x64-execute-copy x64-execute-binary x64-execute-unary
                   x64-execute-shift x64-execute-cmov x64-execute-setcc
                   x64-execute-multiply-pair x64-execute-imul
                   x64-execute-divide x64-execute-scan x64-execute-bt
                   x64-execute-xchg x64-execute-lodsb))))

; A safe instruction at RIP completes when fetch supplies its full bytes.
(defthm x64-step-when-safe
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes instruction s)
                (x64-instruction-safe-p instruction (len bytes) s))
           (not (x64-stop (x64-step s))))
  :rule-classes nil
  :hints (("Goal" :use x64-step-of-instruction-at-p)))

(local
 (in-theory (disable x64-fix-rflags x64-signed-result-p)))

; A named RFLAGS bit is one of the variable positions in the flags word.
(defun x64-variable-flag-p (bit)
  (and (natp bit) (< bit 22)
       (equal (bits-bit bit #x3f7fd5) 1)))

(local (include-book "centaur/bitops/ihs-extensions" :dir :system))

(local
 (defthm x64-fix-rflags-at-variable-bit
   (implies (x64-variable-flag-p bit)
            (equal (bits-bit bit (x64-fix-rflags x))
                   (bits-bit bit x)))
   :hints (("Goal"
            :cases ((equal bit 0) (equal bit 1) (equal bit 2) (equal bit 3)
                    (equal bit 4) (equal bit 5) (equal bit 6) (equal bit 7)
                    (equal bit 8) (equal bit 9) (equal bit 10) (equal bit 11)
                    (equal bit 12) (equal bit 13) (equal bit 14) (equal bit 15)
                    (equal bit 16) (equal bit 17) (equal bit 18) (equal bit 19)
                    (equal bit 20) (equal bit 21))
            :in-theory (enable x64-fix-rflags bits-bit-is-logbitp
                               bits-or-is-loghead-of-logior
                               bits-and-is-loghead-of-logand)))))

; A masked write preserves a variable flag outside the selected positions.
(defthm x64-flag-of-merge-flags-outside-mask
  (implies (and (x64-variable-flag-p bit)
                (equal (bits-bit bit mask) 0))
           (equal (bits-bit bit (x64-rflags (x64-merge-flags mask value s)))
                  (bits-bit bit (x64-rflags s))))
  :hints (("Goal" :in-theory
           (e/d (x64-merge-flags bits-bit-is-logbitp
                 bits-and-is-loghead-of-logand)
                (x64-rflags x64-set-rflags x64-fix-rflags)))))

; The selected register is either a full register or a legacy high byte.
(defun x64-register-target-p (n operand)
  (equal n (if (consp operand) (cadr operand) operand)))

; This predicate selects a register when the operand also admits memory.
(defun x64-operand-register-target-p (n operand)
  (and (not (and (consp operand) (eq (car operand) :m)))
       (x64-register-target-p n operand)))

; This predicate recognizes a byte in a consecutive memory span.
(defun x64-byte-in-span-p (address base count)
  (and (<= (nfix base) (nfix address))
       (< (nfix address) (+ (nfix base) (nfix count)))))

; This predicate recognizes a byte that a memory destination can write.
(defun x64-operand-byte-target-p (address width operand next-rip s)
  (and (consp operand)
       (eq (car operand) :m)
       (x64-byte-in-span-p address
                           (x64-effective-address operand next-rip s)
                           (ash width -3))))

(local
 (defthm x64-mem-read-byte-outside-write-span
   (implies (not (x64-byte-in-span-p address base count))
            (equal (mem-read-byte address (mem-write base count value memory))
                   (mem-read-byte address memory)))
   :hints (("Goal" :induct (mem-write base count value memory)
            :in-theory (enable mem-write)))))

(local
 (defthm x64-register-of-write-register-other
   (implies (and (x64-reg-number-p n)
                 (not (x64-register-target-p n operand)))
            (equal (x64-reg n (x64-write-register width operand val s))
                   (x64-reg n s)))
   :hints (("Goal" :in-theory (enable x64-write-register)))))

(local
 (defthm x64-register-of-set-operand-other
   (implies (and (x64-reg-number-p n)
                 (not (x64-operand-register-target-p n operand)))
            (equal (x64-reg n (x64-set-operand width operand val next-rip s))
                   (x64-reg n s)))))

(local
 (defthm x64-byte-of-set-operand-other
   (implies (not (x64-operand-byte-target-p address width operand next-rip s))
            (equal (mem-read-byte address
                                  (x64-mem (x64-set-operand width operand val next-rip s)))
                   (mem-read-byte address (x64-mem s))))
   :hints (("Goal" :in-theory (enable x64-write-register)))))

(local
 (defthm x64-write-register-fields
   (and (equal (x64-rflags (x64-write-register width reg value s)) (x64-rflags s))
        (equal (x64-mem (x64-write-register width reg value s)) (x64-mem s))
        (equal (x64-rflags (x64-set-operand width operand value next s)) (x64-rflags s)))
   :hints (("Goal" :in-theory (enable x64-write-register x64-set-operand)))))

(local
 (defthm x64-choice-and-flag-writer-fields
   (and
    (equal (x64-reg n (mv-nth 1 (x64-take-choice s))) (x64-reg n s))
    (equal (x64-rflags (mv-nth 1 (x64-take-choice s))) (x64-rflags s))
    (equal (x64-mem (mv-nth 1 (x64-take-choice s))) (x64-mem s))
    (equal (x64-reg n (x64-merge-flags mask value s)) (x64-reg n s))
    (equal (x64-mem (x64-merge-flags mask value s)) (x64-mem s))
    (equal (x64-reg n (x64-merge-chosen-flags mask value undefined choice s)) (x64-reg n s))
    (equal (x64-mem (x64-merge-chosen-flags mask value undefined choice s)) (x64-mem s))
    (equal (x64-reg n (x64-write-flags mask value undefined s)) (x64-reg n s))
    (equal (x64-mem (x64-write-flags mask value undefined s)) (x64-mem s)))
   :hints (("Goal" :in-theory (enable x64-merge-flags x64-merge-chosen-flags
                                      x64-write-flags x64-take-choice)))))

(local
 (defthm x64-flag-of-chosen-flag-writes-outside-mask
   (implies (and (x64-variable-flag-p bit) (equal (bits-bit bit mask) 0))
            (and (equal (bits-bit bit (x64-rflags
                                       (x64-merge-chosen-flags mask value undefined choice s)))
                        (bits-bit bit (x64-rflags s)))
                 (equal (bits-bit bit (x64-rflags (x64-write-flags mask value undefined s)))
                        (bits-bit bit (x64-rflags s)))))
   :hints (("Goal" :in-theory
            (e/d (x64-merge-chosen-flags x64-write-flags) (x64-merge-flags))))))

(local
 (defthm x64-advance-sequential-fields
   (and (equal (x64-reg n (x64-advance-sequential next s)) (x64-reg n s))
        (equal (x64-rflags (x64-advance-sequential next s)) (x64-rflags s))
        (equal (x64-mem (x64-advance-sequential next s)) (x64-mem s)))
   :hints (("Goal" :in-theory (enable x64-advance-sequential)))))

; This predicate recognizes a general register that the ordinary
; instruction may write. Partial register writes name the full register.
(defun x64-instruction-register-target-p (n instruction s)
  (let ((op (car instruction))
        (a (cadr instruction))
        (b (caddr instruction))
        (c (cadddr instruction)))
    (case op
      ((:mov :add :or :adc :sbb :and :sub :xor :not :neg :inc :dec)
       (x64-operand-register-target-p n b))
      (:movzx (x64-operand-register-target-p n c))
      ((:lea :imul :imul3 :bsf :bsr) (x64-register-target-p n b))
      ((:shl :shr :sar)
       (and (or (equal a 32) (not (equal (x64-shift-count a c s) 0)))
            (x64-operand-register-target-p n b)))
      (:setcc (x64-operand-register-target-p n b))
      (:cmov (and (or (equal a 32) (x64-condition-p b s))
                  (x64-register-target-p n c)))
      (:xchg (or (x64-register-target-p n b) (x64-register-target-p n c)))
      ((:mul :imul1 :div :idiv) (or (equal n 0) (and (not (equal a 8)) (equal n 2))))
      (:cqo (equal n 2))
      ((:push :call :call-r :ret) (equal n 4))
      (:pop (or (equal n 4) (equal n a)))
      (:leave (or (equal n 4) (equal n 5)))
      (:lodsb (or (equal n 0) (equal n 6)))
      (:rep-movsb (and (not (zp (x64-reg 1 s))) (member-equal n '(1 6 7))))
      (otherwise nil))))

; These bits are the named RFLAGS positions the instruction may change.
; An architectural undefined result counts as a write to its flag.
(defun x64-instruction-flag-mask (instruction s)
  (case (car instruction)
    ((:add :or :adc :sbb :and :sub :xor :cmp :test :neg
      :mul :imul1 :imul :imul3 :div :idiv :bsf :bsr) *x64-status-mask*)
    ((:inc :dec) #x8d4)
    (:bt #x895)
    (:cld #x400)
    ((:shl :shr :sar)
     (if (equal (x64-shift-count (cadr instruction) (cadddr instruction) s) 0)
         0
       *x64-status-mask*))
    (otherwise 0)))

; This predicate recognizes a destination address in a repeated byte
; copy. The destination advances modulo 2^64.
(defun x64-movsb-byte-target-p (address count dst stride)
  (declare (xargs :measure (nfix count)))
  (and (not (zp count))
       (or (equal (nfix address) (nfix dst))
           (x64-movsb-byte-target-p address (1- count)
                                    (x64-word (+ dst stride)) stride))))

; This predicate recognizes a byte that the ordinary instruction may
; write. For a repeated string instruction it includes all requested
; destination bytes, even if a fault interrupts a transfer.
(defun x64-instruction-byte-target-p (address instruction length s)
  (let ((op (car instruction))
        (a (cadr instruction))
        (b (caddr instruction))
        (c (cadddr instruction))
        (next (x64-next-rip length s)))
    (case op
      ((:mov :add :or :adc :sbb :and :sub :xor :not :neg :inc :dec)
       (x64-operand-byte-target-p address a b next s))
      (:movzx (x64-operand-byte-target-p address a c next s))
      ((:shl :shr :sar)
       (and (not (equal (x64-shift-count a c s) 0))
            (x64-operand-byte-target-p address a b next s)))
      (:setcc (x64-operand-byte-target-p address 8 b next s))
      ((:push :call :call-r)
       (x64-byte-in-span-p address (x64-word (- (x64-reg 4 s) 8)) 8))
      (:rep-movsb (x64-movsb-byte-target-p address (x64-reg 1 s) (x64-reg 7 s)
                                          (x64-string-increment s)))
      (otherwise nil))))

(local
 (defthm x64-repeat-movsb-zero
   (equal (x64-repeat-movsb 0 s) s)
   :hints (("Goal" :in-theory (enable x64-repeat-movsb)))))

(local
 (defthm x64-repeat-movsb-preserves-registers-and-flags
   (and
    (implies (and (x64-reg-number-p n) (not (member-equal n '(1 6 7))))
             (equal (x64-reg n (x64-repeat-movsb count s)) (x64-reg n s)))
    (equal (x64-rflags (x64-repeat-movsb count s)) (x64-rflags s)))
   :hints (("Goal" :induct (x64-repeat-movsb count s)
            :in-theory (enable x64-repeat-movsb)))))

(local
 (defthm x64-movsb-byte-target-p-when-positive
   (implies (not (zp count))
            (equal (x64-movsb-byte-target-p address count dst stride)
                   (or (equal (nfix address) (nfix dst))
                       (x64-movsb-byte-target-p address (1- count)
                                                (x64-word (+ dst stride)) stride))))
   :rule-classes ((:rewrite :backchain-limit-lst 0))
   :hints (("Goal" :expand ((x64-movsb-byte-target-p address count dst stride))))))

(local
 (defthm x64-repeat-movsb-preserves-other-bytes
   (implies (not (x64-movsb-byte-target-p address count (x64-reg 7 s)
                                         (x64-string-increment s)))
            (equal (mem-read-byte address (x64-mem (x64-repeat-movsb count s)))
                   (mem-read-byte address (x64-mem s))))
   :hints (("Goal" :induct (x64-repeat-movsb count s)
            :in-theory (enable x64-repeat-movsb)))))

; Execution preserves a general register outside its write set.
(defthmd x64-execute-preserves-register
  (implies (and (x64-reg-number-p n)
                (not (x64-instruction-register-target-p n instruction s)))
           (equal (x64-reg n (x64-execute instruction length s))
                  (x64-reg n s)))
  :hints (("Goal" :in-theory
           (enable x64-execute x64-execute-sequential x64-execute-branch
                   x64-execute-return x64-push-value x64-pop-register
                   x64-execute-copy x64-execute-binary x64-execute-unary
                   x64-execute-shift x64-execute-cmov x64-execute-setcc
                   x64-execute-multiply-pair x64-execute-imul
                   x64-execute-divide x64-execute-scan x64-execute-bt
                   x64-execute-xchg x64-execute-lodsb))))

; Execution preserves a named flag outside its write mask.
(defthmd x64-execute-preserves-flag
  (implies (and (x64-variable-flag-p bit)
                (equal (bits-bit bit (x64-instruction-flag-mask instruction s)) 0))
           (equal (x64-flag bit (x64-execute instruction length s))
                  (x64-flag bit s)))
  :hints (("Goal" :in-theory
           (enable x64-execute x64-execute-sequential x64-execute-branch
                   x64-execute-return x64-push-value x64-pop-register
                   x64-execute-copy x64-execute-binary x64-execute-unary
                   x64-execute-shift x64-execute-cmov x64-execute-setcc
                   x64-execute-multiply-pair x64-execute-imul
                   x64-execute-divide x64-execute-scan x64-execute-bt
                   x64-execute-xchg x64-execute-lodsb))))

; Execution preserves a byte outside its write set, even when a fault
; interrupts the instruction.
(defthmd x64-execute-preserves-byte
  (implies (not (x64-instruction-byte-target-p address instruction length s))
           (equal (mem-read-byte address (x64-mem (x64-execute instruction length s)))
                  (mem-read-byte address (x64-mem s))))
  :hints (("Goal" :in-theory
           (enable x64-execute x64-execute-sequential x64-execute-branch
                   x64-execute-return x64-push-value x64-pop-register
                   x64-execute-copy x64-execute-binary x64-execute-unary
                   x64-execute-shift x64-execute-cmov x64-execute-setcc
                   x64-execute-multiply-pair x64-execute-imul
                   x64-execute-divide x64-execute-scan x64-execute-bt
                   x64-execute-xchg x64-execute-lodsb))))

; A decoded ordinary step preserves a general register outside its write set.
(defthm x64-step-preserves-register
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes instruction s)
                (not (eq (car instruction) :syscall))
                (x64-reg-number-p n)
                (not (x64-instruction-register-target-p n instruction s)))
           (equal (x64-reg n (x64-step s)) (x64-reg n s)))
  :rule-classes nil
  :hints (("Goal" :use x64-step-of-instruction-at-p
           :in-theory (enable x64-execute-preserves-register))))

; A decoded ordinary step preserves a flag outside its write mask.
(defthm x64-step-preserves-flag
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes instruction s)
                (not (eq (car instruction) :syscall))
                (x64-variable-flag-p bit)
                (equal (bits-bit bit (x64-instruction-flag-mask instruction s)) 0))
           (equal (x64-flag bit (x64-step s)) (x64-flag bit s)))
  :rule-classes nil
  :hints (("Goal" :use x64-step-of-instruction-at-p
           :in-theory (e/d (x64-execute-preserves-flag) (x64-flag)))))

; A decoded ordinary step preserves every byte outside its write set.
(defthm x64-step-preserves-byte
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes instruction s)
                (not (eq (car instruction) :syscall))
                (not (x64-instruction-byte-target-p address instruction (len bytes) s)))
           (equal (mem-read-byte address (x64-mem (x64-step s)))
                  (mem-read-byte address (x64-mem s))))
  :rule-classes nil
  :hints (("Goal" :use x64-step-of-instruction-at-p
           :in-theory (enable x64-execute-preserves-byte))))

(local
 (in-theory (disable x64-fetch x64-fetch-decode x64-rip x64-execute-sequential
                     x64-read-register x64-set-operand x64-merge-chosen-flags
                     x64-write-flags x64-write-pair x64-take-choice
                     x64-quotient-negative-p)))

; A fault from an ordinary instruction is precise. A repeated string
; instruction can retain the effects of iterations that finished.
(defthm x64-execute-precise-stop
  (implies (and (not (x64-stop s))
                (not (eq (car instruction) :rep-movsb))
                (x64-stop (x64-execute instruction length s)))
           (equal (x64-execute instruction length s)
                  (x64-set-stop (x64-stop (x64-execute instruction length s)) s)))
  :rule-classes nil
  :hints (("Goal" :in-theory
           (enable x64-execute x64-execute-sequential x64-advance-sequential
                   x64-execute-branch x64-execute-return x64-push-value
                   x64-pop-register x64-execute-copy x64-execute-binary
                   x64-execute-unary x64-execute-shift x64-execute-cmov
                   x64-execute-setcc x64-execute-multiply-pair
                   x64-execute-imul x64-execute-divide x64-execute-scan
                   x64-execute-bt x64-execute-xchg x64-execute-lodsb))))

(local
 (defthm x64-rip-after-repeated-copy
   (equal (x64-rip (x64-repeat-movsb count s)) (x64-rip s))
   :hints (("Goal" :induct (x64-repeat-movsb count s)
            :in-theory (enable x64-repeat-movsb)))))

(local
 (defthm x64-execute-keeps-rip-on-stop
   (implies (and (not (x64-stop s))
                 (x64-stop (x64-execute instruction length s)))
            (equal (x64-rip (x64-execute instruction length s)) (x64-rip s)))
   :hints (("Goal" :cases ((equal (car instruction) :rep-movsb))
            :use x64-execute-precise-stop)
           ("Subgoal 1" :in-theory (enable x64-execute x64-execute-sequential
                                           x64-advance-sequential)))))

; An instruction fetch fault sets the terminal reason.
(defthm x64-step-of-fetch-fault
  (implies (and (not (x64-stop s)) (mv-nth 0 (x64-fetch s)))
           (equal (x64-step s) (x64-set-stop (mv-nth 0 (x64-fetch s)) s)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable x64-step))))

; A stopped ordinary step retains RIP, including an interrupted byte copy.
(defthm x64-step-keeps-rip-on-ordinary-stop
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes instruction s)
                (not (eq (car instruction) :syscall))
                (x64-stop (x64-step s)))
           (equal (x64-rip (x64-step s)) (x64-rip s)))
  :rule-classes nil
  :hints (("Goal" :use x64-step-of-instruction-at-p)))

; A stopped ordinary step has only the terminal reason changed. REP
; MOVSB may already have committed complete iterations.
(defthm x64-step-of-precise-stop
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes instruction s)
                (not (member-eq (car instruction) '(:syscall :rep-movsb)))
                (x64-stop (x64-step s)))
           (equal (x64-step s) (x64-set-stop (x64-stop (x64-step s)) s)))
  :rule-classes nil
  :hints (("Goal" :use (x64-step-of-instruction-at-p
                          (:instance x64-execute-precise-stop (length (len bytes)))))))

(local
 (in-theory (disable x64-instruction-byte-target-p x64-movsb-byte-target-p
                     mem-read-bytes mem-read-value mem-read-bytes-reversed ash)))

; This predicate checks that every byte of a read lies outside the
; instruction's memory write set.
(defun x64-instruction-unwritten-span-p (addr count instruction length s)
  (declare (xargs :measure (nfix count)))
  (or (zp count)
      (and (not (x64-instruction-byte-target-p addr instruction length s))
           (x64-instruction-unwritten-span-p (1+ addr) (1- count) instruction length s))))

(local
 (defthm x64-read-value-of-unwritten-span
   (implies (x64-instruction-unwritten-span-p addr count instruction length s)
            (equal (mem-read-value addr count
                                   (x64-mem (x64-execute instruction length s))
                                   shift acc)
                   (mem-read-value addr count (x64-mem s) shift acc)))
   :hints (("Goal" :induct (mem-read-value addr count (x64-mem s) shift acc)
            :in-theory (enable mem-read-value x64-execute-preserves-byte)))))

(local
 (defthm x64-read-bytes-reversed-of-unwritten-span
   (implies (x64-instruction-unwritten-span-p addr count instruction length s)
            (equal (mem-read-bytes-reversed addr count
                                            (x64-mem (x64-execute instruction length s)) acc)
                   (mem-read-bytes-reversed addr count (x64-mem s) acc)))
   :hints (("Goal" :induct (mem-read-bytes-reversed addr count (x64-mem s) acc)
            :in-theory (enable mem-read-bytes-reversed x64-execute-preserves-byte)))))

; A decoded ordinary step preserves both byte-list and numeric reads
; from an unwritten span.
(defthm x64-step-preserves-memory-reads
  (implies (and (not (x64-stop s))
                (x64-instruction-at-p bytes instruction s)
                (not (eq (car instruction) :syscall))
                (x64-instruction-unwritten-span-p (nfix addr) count instruction (len bytes) s))
           (and (equal (mem-read-bytes addr count (x64-mem (x64-step s)))
                       (mem-read-bytes addr count (x64-mem s)))
                (equal (mem-read addr count (x64-mem (x64-step s)))
                       (mem-read addr count (x64-mem s)))))
  :rule-classes nil
  :hints (("Goal" :use x64-step-of-instruction-at-p
           :in-theory (e/d (mem-read-bytes mem-read)
                           (mem-read-bytes-reversed mem-read-value
                            x64-instruction-unwritten-span-p)))))
