(in-package "BOYMOO-ISA")

(include-book "assembler")
(include-book "run")

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic-5/top" :dir :system))
(local (include-book "std/lists/update-nth" :dir :system))

; An emitted word is present when its little-endian value is in four
; executable bytes at an aligned address in the process profile.
(defund a64-assembler-word-at-p (chars address memory)
  (and (natp address)
       (equal (bits-u 2 address) 0)
       (a64-user-span-p address 4)
       (mem-allowed-p address 4 4 memory)
       (equal (mem-read address 4 memory) (a64-assembler-read-word chars))))

; The first word of an assembler item is present at the machine PC.
; SOURCE-PC and LABELS are those used to assemble the item.
(defmacro a64-assembler-item-word-at-p (item source-pc labels machine)
  `(a64-assembler-word-at-p
    (boymoo-compiler::a64-emit ,item ,source-pc ,labels nil)
    (a64-pc ,machine) (a64-memory ,machine)))

; Two consecutive words use the old memory and consecutive addresses.
(defund a64-assembler-two-words-at-p (chars machine)
  (and (a64-assembler-word-at-p chars (a64-pc machine) (a64-memory machine))
       (a64-assembler-word-at-p (nthcdr 4 chars) (+ (a64-pc machine) 4)
                                (a64-memory machine))))

(local
 (in-theory (disable
             a64-pc a64-memory a64-nzcv a64-sp a64-registers
             a64-read-reg a64-write-reg a64-set-pc a64-set-nzcv
             a64-set-memory a64-set-sp a64-condition-holds-p
             a64-add-with-carry a64-result-nzcv a64-shift-value
             mem-read mem-read-bytes mem-read-byte mem-allowed-p
             ash acl2::ash-to-floor
             boymoo-compiler::a64-emit boymoo-compiler::a64-word
             boymoo-compiler::a64-offset boymoo-compiler::prepend-word)))

; A left shift by a natural count has an ordinary integer value.
(local
 (defthmd a64-assembler-exec-shift-left
   (implies (natp count)
            (equal (ash value count) (* (ifix value) (expt 2 count))))
   :hints (("Goal" :in-theory (enable ash)))))

; The word read from four bytes is their little-endian value.
(defthmd a64-assembler-mem-read-four
  (equal (mem-read address 4 memory)
         (bits-le-value (mem-read-bytes address 4 memory)))
  :hints (("Goal"
           :expand ((:free (addr n shift acc)
                           (mem-read-value addr n memory shift acc))
                    (:free (addr n acc)
                           (mem-read-bytes-reversed addr n memory acc)))
           :in-theory (enable mem-read mem-read-bytes
                              a64-assembler-exec-shift-left))))

; Explicit byte equality suffices to establish the word premise.
(defthmd a64-assembler-word-at-p-from-bytes
  (implies
   (and (natp address)
        (equal (bits-u 2 address) 0)
        (a64-user-span-p address 4)
        (mem-allowed-p address 4 4 memory)
        (equal (mem-read-bytes address 4 memory)
               (list (char-code (first chars)) (char-code (second chars))
                     (char-code (third chars)) (char-code (fourth chars)))))
   (a64-assembler-word-at-p chars address memory))
  :hints (("Goal" :in-theory (enable a64-assembler-word-at-p
                                     a64-assembler-mem-read-four
                                     a64-assembler-read-word))))

; At the bytes of an emitted word, fetch returns that word's decoding.
(defthmd a64-fetch-of-assembler-word
  (implies (a64-assembler-word-at-p chars (a64-pc machine) (a64-memory machine))
           (equal (a64-fetch machine)
                  (a64-decode (a64-assembler-read-word chars))))
  :hints (("Goal" :in-theory (enable a64-assembler-word-at-p))))

; Compose the assembler's byte and word correspondence with the
; corresponding CPU family step. Enable only the effect used on the
; right side of the theorem.
(defmacro a64-define-assembled-step (name item bounds decoded step effect
                                         &optional effect-theory extra-instances)
  `(defthmd ,name
     (implies (and ,bounds (a64-assembler-item-word-at-p ,item pc labels machine))
              (equal (a64-cpu-step machine) ,effect))
     :hints (("Goal"
              :use ((:instance a64-fetch-of-assembler-word
                               (chars (boymoo-compiler::a64-emit ,item pc labels nil)))
                    (:instance ,step (op (car ,decoded)) (args (cdr ,decoded)))
                    ,@extra-instances)
              :in-theory (e/d ,effect-theory
                              (a64-fetch-when-executable a64-cpu-step-of-stop))))))

; A move-wide item chooses one of the four halfword positions.
(defmacro a64-assembler-wide-bounds (rd immediate shift)
  `(and (a64-assembler-registers ,rd)
        (unsigned-byte-p 16 ,immediate)
        (or (equal ,shift 0) (equal ,shift 16)
            (equal ,shift 32) (equal ,shift 48))))

; A move-wide item writes a full register and advances to the next word.
(defmacro a64-define-assembled-wide-step (name op value)
  `(a64-define-assembled-step ,name
     (list ,op rd immediate shift)
     (a64-assembler-wide-bounds rd immediate shift)
     (list ,op 64 rd immediate shift)
     a64-cpu-step-of-move-wide
     (mv nil (a64-advance-pc (a64-write-reg rd 64 nil ,value machine)))
     (a64-exec-move-wide)))

(a64-define-assembled-wide-step a64-cpu-step-of-assembled-movz :movz
  (ash immediate shift))

(a64-define-assembled-wide-step a64-cpu-step-of-assembled-movn :movn
  (lognot (ash immediate shift)))

(a64-define-assembled-wide-step a64-cpu-step-of-assembled-movk :movk
  (+ (ash immediate shift)
     (bits-and 64 (a64-read-reg rd 64 nil machine)
               (lognot (ash #xffff shift)))))

; The zero register reads as zero and discards writes.
(local
 (defthm a64-assembler-read-zero-register
   (equal (a64-read-reg 31 width nil machine) 0)
   :hints (("Goal" :in-theory (enable a64-read-reg)))))

(local
 (defthm a64-assembler-write-zero-register
   (equal (a64-write-reg 31 width nil value machine) machine)
   :hints (("Goal" :in-theory (enable a64-write-reg)))))

; Register access uses the truth value of the SP selection.
(local
 (defthm a64-assembler-read-reg-use-sp
   (implies (iff use-sp other)
            (equal (a64-read-reg reg width use-sp machine)
                   (a64-read-reg reg width other machine)))
   :rule-classes :congruence
   :hints (("Goal" :in-theory (enable a64-read-reg)))))

(local
 (defthm a64-assembler-write-reg-use-sp
   (implies (iff use-sp other)
            (equal (a64-write-reg reg width use-sp value machine)
                   (a64-write-reg reg width other value machine)))
   :rule-classes :congruence
   :hints (("Goal" :in-theory (enable a64-write-reg)))))

; A 64-bit register read already has its range reduced.
(local
 (defthm a64-assembler-unsigned-register
   (unsigned-byte-p 64 (a64-read-reg reg 64 use-sp machine))
   :hints (("Goal" :in-theory (enable a64-read-reg)))))

; A zero shift preserves a 64-bit operand.
(local
 (defthm a64-assembler-logical-left-zero
   (implies (unsigned-byte-p 64 value)
            (equal (a64-shift-value :lsl 64 value 0) value))
   :hints (("Goal" :in-theory (enable a64-shift-value bits-shl)))))

; OR with zero copies a 64-bit operand.
(local
 (defthm a64-assembler-or-zero
   (implies (unsigned-byte-p 64 value)
            (equal (bits-or 64 0 value) value))
   :hints (("Goal" :in-theory (enable bits-or-is-loghead-of-logior)))))

; Ordinary register MOV copies the source, using zero for encoding 31.
(a64-define-assembled-step a64-cpu-step-of-assembled-mov
  (list :mov rd rm) (a64-assembler-registers rd rm)
  (list :orr-reg 64 rd 31 rm :lsl 0) a64-cpu-step-of-logical
  (mv nil (a64-advance-pc (a64-write-reg rd 64 nil
                                        (a64-read-reg rm 64 nil machine) machine)))
  (a64-exec-logical))

; MOV-SP copies the source using SP for encoding 31.
(a64-define-assembled-step a64-cpu-step-of-assembled-mov-sp
  (list :mov-sp rd rn) (a64-assembler-registers rd rn)
  (list :add-imm 64 rd rn 0) a64-cpu-step-of-arithmetic
  (mv nil (a64-advance-pc (a64-write-reg rd 64 t
                                        (a64-read-reg rn 64 t machine) machine)))
  (a64-exec-arithmetic))

; Adding the complemented operand and one gives the modular difference.
(local
 (defthm a64-assembler-subtraction-bits
   (implies (and (integerp left) (integerp right))
            (equal (bits-u 64 (+ 1 left (bits-not 64 right)))
                   (bits-u 64 (- left right))))
   :hints (("Goal"
            :use ((:instance bits-u-of-+-of-bits-u-right
                             (n 64) (x (+ 1 left)) (y (lognot right))))
            :in-theory (enable bits-not lognot)))))

; The state write retains only the low bits of the arithmetic result.
(local
 (defthm a64-assembler-write-difference
   (implies (and (integerp left) (integerp right))
            (equal (a64-write-reg rd 64 use-sp
                                  (+ 1 left (bits-not 64 right)) machine)
                   (a64-write-reg rd 64 use-sp (- left right) machine)))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance a64-assembler-subtraction-bits))
            :in-theory (enable a64-write-reg)))))

; Flag-setting arithmetic exposes the result and flags of AddWithCarry.
; The other forms write the ordinary sum or difference.
(defmacro a64-define-assembled-arithmetic
    (name item bounds decoded rd use-sp left right subtract set-flags)
  (let ((next
         (if set-flags
             `(mv-let (value flags)
                (a64-add-with-carry 64 ,left
                                    ,(if subtract `(bits-not 64 ,right) right)
                                    ,(if subtract 1 0))
                (a64-set-nzcv flags (a64-write-reg ,rd 64 nil value machine)))
           `(a64-write-reg ,rd 64 ,use-sp
                           ,(if subtract `(- ,left ,right) `(+ ,left ,right))
                           machine))))
    `(a64-define-assembled-step ,name ,item ,bounds ,decoded
       a64-cpu-step-of-arithmetic
       (mv nil (a64-advance-pc ,next))
       (a64-exec-arithmetic)
       ,(if (and subtract (not set-flags))
            `((:instance a64-assembler-write-difference
                         (rd ,rd) (use-sp ,use-sp) (left ,left) (right ,right)))
          nil))))

; Immediate arithmetic uses SP for its source. Flag-writing items with a
; zero source have a separate two-word expansion.
(defmacro a64-define-assembled-immediate-arithmetic
    (name item op rd rn subtract set-flags)
  `(a64-define-assembled-arithmetic ,name ,item
     (and (a64-assembler-registers ,rd ,rn)
          (unsigned-byte-p 12 immediate)
          ,(if set-flags `(not (equal ,rn 31)) t))
     (list ,op 64 ,rd ,rn immediate)
     ,rd ,(not set-flags) (a64-read-reg ,rn 64 t machine) immediate
     ,subtract ,set-flags))

(a64-define-assembled-immediate-arithmetic a64-cpu-step-of-assembled-add
  (list :add rd rn immediate) :add-imm rd rn nil nil)
(a64-define-assembled-immediate-arithmetic a64-cpu-step-of-assembled-sub
  (list :sub rd rn immediate) :sub-imm rd rn t nil)
(a64-define-assembled-immediate-arithmetic a64-cpu-step-of-assembled-adds
  (list :adds rd rn immediate) :adds-imm rd rn nil t)
(a64-define-assembled-immediate-arithmetic a64-cpu-step-of-assembled-subs
  (list :subs rd rn immediate) :subs-imm rd rn t t)
(a64-define-assembled-immediate-arithmetic a64-cpu-step-of-assembled-cmp
  (list :cmp rn immediate) :subs-imm 31 rn t t)
(a64-define-assembled-immediate-arithmetic a64-cpu-step-of-assembled-cmn
  (list :cmn rn immediate) :adds-imm 31 rn nil t)

; Register arithmetic uses a left shift and the ordinary zero-register
; interpretation of encoding 31.
(defmacro a64-define-assembled-register-arithmetic
    (name item op rd rn rm amount subtract set-flags)
  `(a64-define-assembled-arithmetic ,name ,item
     (and (a64-assembler-registers ,rd ,rn ,rm) (unsigned-byte-p 6 ,amount))
     (list ,op 64 ,rd ,rn ,rm :lsl ,amount)
     ,rd nil (a64-read-reg ,rn 64 nil machine)
     (a64-shift-value :lsl 64 (a64-read-reg ,rm 64 nil machine) ,amount)
     ,subtract ,set-flags))

(a64-define-assembled-register-arithmetic a64-cpu-step-of-assembled-add-reg
  (list :add-reg rd rn rm amount) :add-reg rd rn rm amount nil nil)
(a64-define-assembled-register-arithmetic a64-cpu-step-of-assembled-sub-reg
  (list :sub-reg rd rn rm amount) :sub-reg rd rn rm amount t nil)
(a64-define-assembled-register-arithmetic a64-cpu-step-of-assembled-adds-reg
  (list :adds-reg rd rn rm amount) :adds-reg rd rn rm amount nil t)
(a64-define-assembled-register-arithmetic a64-cpu-step-of-assembled-subs-reg
  (list :subs-reg rd rn rm amount) :subs-reg rd rn rm amount t t)
(a64-define-assembled-register-arithmetic a64-cpu-step-of-assembled-cmp-reg
  (list :cmp-reg rn rm) :subs-reg 31 rn rm 0 t t)
(a64-define-assembled-register-arithmetic a64-cpu-step-of-assembled-neg
  (list :neg rd rm) :sub-reg rd 31 rm 0 t nil)

; Scaled immediate transfers use a nonnegative twelve-bit displacement
; in units of the access size. The effect uses its byte displacement.
(defmacro a64-define-assembled-scaled-transfer
    (name item access size scale load)
  `(a64-define-assembled-step ,name
     (list ,item rt rn offset)
     (and (a64-assembler-registers rt rn)
          (unsigned-byte-p 12 (ash offset (- ,scale)))
          (equal (ash (ash offset (- ,scale)) ,scale) offset))
     (list ,access ,size rt rn :offset offset)
     a64-cpu-step-of-single-transfer
     (a64-exec-transfer ,load ,size rt nil rn :offset offset machine)))

(a64-define-assembled-scaled-transfer a64-cpu-step-of-assembled-ldr
  :ldr :load 8 3 t)
(a64-define-assembled-scaled-transfer a64-cpu-step-of-assembled-str
  :str :store 8 3 nil)
(a64-define-assembled-scaled-transfer a64-cpu-step-of-assembled-ldrb
  :ldrb :load 1 0 t)
(a64-define-assembled-scaled-transfer a64-cpu-step-of-assembled-strb
  :strb :store 1 0 nil)

; Unscaled transfers use a signed nine-bit byte displacement.
(defmacro a64-define-assembled-unscaled-transfer (name item access size load)
  `(a64-define-assembled-step ,name
     (list ,item rt rn offset)
     (and (a64-assembler-registers rt rn) (signed-byte-p 9 offset))
     (list ,access ,size rt rn :offset offset)
     a64-cpu-step-of-single-transfer
     (a64-exec-transfer ,load ,size rt nil rn :offset offset machine)))

(a64-define-assembled-unscaled-transfer a64-cpu-step-of-assembled-ldur
  :ldur :load 8 t)
(a64-define-assembled-unscaled-transfer a64-cpu-step-of-assembled-stur
  :stur :store 8 nil)
(a64-define-assembled-unscaled-transfer a64-cpu-step-of-assembled-ldurb
  :ldurb :load 1 t)

; The assembler's register offsets add the unscaled full register.
(defmacro a64-define-assembled-register-transfer (name item access size load)
  `(a64-define-assembled-step ,name
     (list ,item rt rn rm)
     (a64-assembler-registers rt rn rm)
     (list ,access ,size rt rn rm :uxtx 0)
     a64-cpu-step-of-register-offset-transfer
     (a64-exec-transfer ,load ,size rt nil rn :offset
                        (a64-read-reg rm 64 nil machine) machine)
     (a64-extend-offset)))

(a64-define-assembled-register-transfer a64-cpu-step-of-assembled-ldr-reg
  :ldr-reg :load-reg 8 t)
(a64-define-assembled-register-transfer a64-cpu-step-of-assembled-str-reg
  :str-reg :store-reg 8 nil)
(a64-define-assembled-register-transfer a64-cpu-step-of-assembled-ldrb-reg
  :ldrb-reg :load-reg 1 t)
(a64-define-assembled-register-transfer a64-cpu-step-of-assembled-strb-reg
  :strb-reg :store-reg 1 nil)

; Pair transfers apply the checked transfer to a pair of registers.
; If the encoding overlaps operands in a constrained-unpredictable
; way, the CPU stops with the original state and word.
(defmacro a64-define-assembled-pair-transfer (name op access mode load overlap)
  (let ((item `(list ,op rt rt2 rn offset)))
    `(defthmd ,name
       (implies (and (a64-assembler-registers rt rt2 rn)
                     (a64-assembler-signed-offset-p 7 3 offset)
                     (a64-assembler-item-word-at-p ,item pc labels machine))
                (equal (a64-cpu-step machine)
                       (if ,overlap
                           (mv (list :not-modelled
                                     (boymoo-compiler::a64-word ,item pc labels))
                               machine)
                         (a64-exec-transfer ,load 8 rt rt2 rn ,mode offset machine))))
       :hints (("Goal"
                :use ((:instance a64-fetch-of-assembler-word
                                 (chars (boymoo-compiler::a64-emit ,item pc labels nil)))
                      (:instance a64-cpu-step-of-pair-transfer
                                 (op ,access) (args (list 8 rt rt2 rn ,mode offset)))
                      (:instance a64-cpu-step-of-stop))
                :in-theory (disable a64-fetch-when-executable a64-cpu-step-of-stop))))))

(a64-define-assembled-pair-transfer a64-cpu-step-of-assembled-ldp
  :ldp :ldp :offset t (equal rt rt2))
(a64-define-assembled-pair-transfer a64-cpu-step-of-assembled-stp
  :stp :stp :offset nil nil)
(a64-define-assembled-pair-transfer a64-cpu-step-of-assembled-ldp-post
  :ldp-post :ldp :post t
  (or (equal rt rt2) (and (not (equal rn 31)) (or (equal rn rt) (equal rn rt2)))))
(a64-define-assembled-pair-transfer a64-cpu-step-of-assembled-stp-pre
  :stp-pre :stp :pre nil
  (and (not (equal rn 31)) (or (equal rn rt) (equal rn rt2))))

; These equations give the memory and register effects of the checked
; transfers used by the assembled load and store rules.
(defthmd a64-assembled-load-when-ready
  (let* ((base (a64-read-reg rn 64 t machine))
         (updated (bits-u 64 (+ base offset)))
         (address (if (eq mode :post) base updated))
         (width (if (equal bytes 8) 64 32))
         (memory (a64-memory machine))
         (first (a64-write-reg rt width nil (mem-read address bytes memory) machine))
         (loaded (if rt2
                     (a64-write-reg rt2 width nil (mem-read (+ address bytes) bytes memory)
                                    first)
                   first)))
    (implies
     (not (mv-nth 0 (a64-exec-transfer t bytes rt rt2 rn mode offset machine)))
     (equal (a64-exec-transfer t bytes rt rt2 rn mode offset machine)
            (mv nil (a64-advance-pc
                     (if (member-eq mode '(:pre :post))
                         (a64-write-reg rn 64 t updated loaded)
                       loaded))))))
  :hints (("Goal" :in-theory (enable a64-exec-transfer a64-load-registers))))

(defthmd a64-assembled-store-when-ready
  (let* ((base (a64-read-reg rn 64 t machine))
         (updated (bits-u 64 (+ base offset)))
         (address (if (eq mode :post) base updated))
         (width (if (equal bytes 8) 64 32))
         (old-memory (a64-memory machine))
         (first (mem-write address bytes (a64-read-reg rt width nil machine) old-memory))
         (memory (if rt2
                     (mem-write (+ address bytes) bytes
                                (a64-read-reg rt2 width nil machine) first)
                   first))
         (stored (a64-set-memory memory machine)))
    (implies
     (not (mv-nth 0 (a64-exec-transfer nil bytes rt rt2 rn mode offset machine)))
     (equal (a64-exec-transfer nil bytes rt rt2 rn mode offset machine)
            (mv nil (a64-advance-pc
                     (if (member-eq mode '(:pre :post))
                         (a64-write-reg rn 64 t updated stored)
                       stored))))))
  :hints (("Goal" :in-theory (e/d (a64-exec-transfer a64-store-registers)
                                 (mem-write)))))

; The branch family gives the next machine directly, including the link
; register update for calls.
(defmacro a64-define-assembled-branch (name item bounds decoded next)
  `(a64-define-assembled-step ,name ,item ,bounds ,decoded
     a64-cpu-step-of-branch
     (mv nil ,next)
     (a64-exec-branch)))

; B and BL add the assembled displacement to the actual PC.
(defmacro a64-define-assembled-direct-branch (name op link)
  `(a64-define-assembled-branch ,name
     (list ,op label) (a64-assembler-relative-p 26 2 label pc labels)
     (list ,op (a64-assembler-delta label pc labels))
     (a64-set-pc (+ (a64-pc machine) (a64-assembler-delta label pc labels))
                 ,(if link
                      '(a64-write-reg 30 64 nil (+ (a64-pc machine) 4) machine)
                    'machine))))

(a64-define-assembled-direct-branch a64-cpu-step-of-assembled-b :b nil)
(a64-define-assembled-direct-branch a64-cpu-step-of-assembled-bl :bl t)

; A condition determines whether the assembled branch displacement is used.
(a64-define-assembled-branch a64-cpu-step-of-assembled-b-cond
  (list :b-cond condition label)
  (and (a64-assembler-condition-p condition)
       (a64-assembler-relative-p 19 2 label pc labels))
  (list :b-cond (boymoo-compiler::a64-condition condition)
        (a64-assembler-delta label pc labels))
  (a64-set-pc (+ (a64-pc machine)
                 (if (a64-condition-holds-p
                      (boymoo-compiler::a64-condition condition) (a64-nzcv machine))
                     (a64-assembler-delta label pc labels)
                   4))
              machine))

; Compare-and-branch tests all 64 bits of the register supplied by the item.
(defmacro a64-define-assembled-compare-branch (name op zero)
  `(a64-define-assembled-branch ,name
     (list ,op rt label)
     (and (a64-assembler-registers rt)
          (a64-assembler-relative-p 19 2 label pc labels))
     (list ,op 64 rt (a64-assembler-delta label pc labels))
     (a64-set-pc (+ (a64-pc machine)
                    (if (equal (equal (a64-read-reg rt 64 nil machine) 0) ,zero)
                        (a64-assembler-delta label pc labels)
                      4))
                 machine)))

(a64-define-assembled-compare-branch a64-cpu-step-of-assembled-cbz :cbz t)
(a64-define-assembled-compare-branch a64-cpu-step-of-assembled-cbnz :cbnz nil)

; Test-and-branch chooses the register width by the tested bit index.
(defmacro a64-define-assembled-test-bit-branch (name op zero)
  `(a64-define-assembled-branch ,name
     (list ,op rt bit-index label)
     (and (a64-assembler-registers rt)
          (unsigned-byte-p 6 bit-index)
          (a64-assembler-relative-p 14 2 label pc labels))
     (list ,op rt bit-index (a64-assembler-delta label pc labels))
     (let ((value (a64-read-reg rt (if (< bit-index 32) 32 64) nil machine)))
       (a64-set-pc (+ (a64-pc machine)
                      (if (equal (equal (bits-bit bit-index value) 0) ,zero)
                          (a64-assembler-delta label pc labels)
                        4))
                   machine))))

(a64-define-assembled-test-bit-branch a64-cpu-step-of-assembled-tbz :tbz t)
(a64-define-assembled-test-bit-branch a64-cpu-step-of-assembled-tbnz :tbnz nil)

; An indirect branch reads its target before altering the link register.
(a64-define-assembled-branch a64-cpu-step-of-assembled-br
  (list :br rn) (a64-assembler-registers rn) (list :br rn)
  (a64-set-pc (a64-read-reg rn 64 nil machine) machine))

(a64-define-assembled-branch a64-cpu-step-of-assembled-blr
  (list :blr rn) (a64-assembler-registers rn) (list :blr rn)
  (a64-set-pc (a64-read-reg rn 64 nil machine)
              (a64-write-reg 30 64 nil (+ (a64-pc machine) 4) machine)))

(a64-define-assembled-branch a64-cpu-step-of-assembled-ret
  (list :ret) t (list :ret 30)
  (a64-set-pc (a64-read-reg 30 64 nil machine) machine))

; ADR materializes the machine PC plus the assembler's label displacement.
(a64-define-assembled-step a64-cpu-step-of-assembled-adr
  (list :adr rd label)
  (and (a64-assembler-registers rd)
       (a64-assembler-relative-p 21 0 label pc labels))
  (list :adr rd (a64-assembler-delta label pc labels))
  a64-cpu-step-of-address
  (mv nil (a64-advance-pc
           (a64-write-reg rd 64 nil
                          (+ (a64-pc machine) (a64-assembler-delta label pc labels))
                          machine)))
  (a64-exec-address))

; The CPU requests the indicated supervisor call at its current PC.
(defthmd a64-cpu-step-of-assembled-svc
  (implies
   (and (unsigned-byte-p 16 immediate)
        (a64-assembler-item-word-at-p (list :svc immediate) pc labels machine))
   (equal (a64-cpu-step machine) (mv (list :svc immediate) machine)))
  :hints (("Goal"
           :use ((:instance a64-fetch-of-assembler-word
                            (chars (boymoo-compiler::a64-emit
                                    (list :svc immediate) pc labels nil)))
                 (:instance a64-cpu-step-of-stop))
           :in-theory (disable a64-fetch-when-executable a64-cpu-step-of-stop))))

; A platform step passes the original state and immediate to the
; operating system. A returning call advances the PC one word.
(defthmd a64-step-of-assembled-svc
  (implies
   (and (unsigned-byte-p 16 immediate)
        (a64-assembler-item-word-at-p (list :svc immediate) pc labels machine))
   (equal (a64-step platform machine)
          (mv-let (reason next) (a64-svc platform immediate machine)
            (if reason
                (mv reason next)
              (mv nil (a64-set-pc (+ (a64-pc machine) 4) next))))))
  :hints (("Goal"
           :use ((:instance a64-fetch-of-assembler-word
                            (chars (boymoo-compiler::a64-emit
                                    (list :svc immediate) pc labels nil)))
                 (:instance a64-step-of-supervisor-call))
           :in-theory (disable a64-fetch-when-executable a64-svc))))

; Logical operations produce a word. Their flag-setting variants derive
; N and Z from that word and clear C and V.
(defmacro a64-define-assembled-logical
    (name item bounds decoded rd use-sp value set-flags)
  (let ((next
         (if set-flags
             `(let ((word ,value))
                (a64-set-nzcv (a64-result-nzcv 64 word nil nil)
                              (a64-write-reg ,rd 64 nil word machine)))
           `(a64-write-reg ,rd 64 ,use-sp ,value machine))))
    `(a64-define-assembled-step ,name ,item ,bounds ,decoded
       a64-cpu-step-of-logical
       (mv nil (a64-advance-pc ,next))
       (a64-exec-logical))))

; Assembled register logical operations use the unshifted registers.
(defmacro a64-define-assembled-register-logical
    (name item op rd rn rm operation set-flags)
  `(a64-define-assembled-logical ,name
     ,item (a64-assembler-registers ,rd ,rn ,rm)
     (list ,op 64 ,rd ,rn ,rm :lsl 0)
     ,rd nil (,operation 64 (a64-read-reg ,rn 64 nil machine)
                             (a64-read-reg ,rm 64 nil machine))
     ,set-flags))

(a64-define-assembled-register-logical a64-cpu-step-of-assembled-and-reg
  (list :and-reg rd rn rm) :and-reg rd rn rm bits-and nil)
(a64-define-assembled-register-logical a64-cpu-step-of-assembled-orr-reg
  (list :orr-reg rd rn rm) :orr-reg rd rn rm bits-or nil)
(a64-define-assembled-register-logical a64-cpu-step-of-assembled-eor-reg
  (list :eor-reg rd rn rm) :eor-reg rd rn rm bits-xor nil)
(a64-define-assembled-register-logical a64-cpu-step-of-assembled-ands-reg
  (list :ands-reg rd rn rm) :ands-reg rd rn rm bits-and t)
(a64-define-assembled-register-logical a64-cpu-step-of-assembled-tst-reg
  (list :tst-reg rn rm) :ands-reg 31 rn rm bits-and t)

; MVN stores the complement of the source register.
(a64-define-assembled-logical a64-cpu-step-of-assembled-mvn
  (list :mvn rd rm) (a64-assembler-registers rd rm)
  (list :orn 64 rd 31 rm :lsl 0)
  rd nil (bits-not 64 (a64-read-reg rm 64 nil machine)) nil)

; The low-mask items keep the low WIDTH bits before the write or flag test.
(a64-define-assembled-logical a64-cpu-step-of-assembled-and-mask
  (list :and-mask rd rn width)
  (and (a64-assembler-registers rd rn) (not (equal rd 31))
       (posp width) (< width 64))
  (list :and-imm 64 rd rn (- (ash 1 width) 1))
  rd t (bits-and 64 (a64-read-reg rn 64 nil machine) (- (ash 1 width) 1)) nil)

(a64-define-assembled-logical a64-cpu-step-of-assembled-and-mask-zero-register
  (list :and-mask 31 rn width)
  (and (a64-assembler-registers rn) (posp width) (< width 64))
  (list :and-reg 64 31 rn 31 :lsl 0)
  31 nil 0 nil)

(a64-define-assembled-logical a64-cpu-step-of-assembled-tst-mask
  (list :tst-mask rn width)
  (and (a64-assembler-registers rn) (posp width) (< width 64))
  (list :ands-imm 64 31 rn (- (ash 1 width) 1))
  31 nil (bits-and 64 (a64-read-reg rn 64 nil machine) (- (ash 1 width) 1)) t)

; A zero logical right shift preserves a 64-bit operand.
(local
 (defthm a64-assembler-logical-right-zero
   (implies (unsigned-byte-p 64 value)
            (equal (a64-shift-value :lsr 64 value 0) value))
   :hints (("Goal" :in-theory (enable a64-shift-value bits-lshr)))))

; The immediate shift count is the assembler's six-bit operand.
(defmacro a64-define-assembled-immediate-shift (name op)
  `(a64-define-assembled-step ,name
     (list ,op rd rn amount)
     (and (a64-assembler-registers rd rn) (unsigned-byte-p 6 amount))
     (list :shift-imm 64 rd rn
           ,(if (eq op :lsl) '(if (equal amount 0) :lsr :lsl) op)
           amount)
     a64-cpu-step-of-shift
     (mv nil (a64-advance-pc
              (a64-write-reg rd 64 nil
                             (a64-shift-value ,op 64
                                              (a64-read-reg rn 64 nil machine) amount)
                             machine)))
     (a64-exec-shift)))

(a64-define-assembled-immediate-shift a64-cpu-step-of-assembled-lsl :lsl)
(a64-define-assembled-immediate-shift a64-cpu-step-of-assembled-lsr :lsr)
(a64-define-assembled-immediate-shift a64-cpu-step-of-assembled-asr :asr)

; A variable shift uses the low six bits of the count register.
(defmacro a64-define-assembled-register-shift (name op kind)
  `(a64-define-assembled-step ,name
     (list ,op rd rn rm)
     (a64-assembler-registers rd rn rm)
     (list :shift-var 64 rd rn rm ,kind)
     a64-cpu-step-of-shift
     (mv nil (a64-advance-pc
              (a64-write-reg rd 64 nil
                             (a64-shift-value ,kind 64 (a64-read-reg rn 64 nil machine)
                                              (bits-u 6 (a64-read-reg rm 64 nil machine)))
                             machine)))
     (a64-exec-shift)))

(a64-define-assembled-register-shift a64-cpu-step-of-assembled-lslv :lslv :lsl)
(a64-define-assembled-register-shift a64-cpu-step-of-assembled-lsrv :lsrv :lsr)
(a64-define-assembled-register-shift a64-cpu-step-of-assembled-asrv :asrv :asr)

(local (in-theory (disable a64-bit-length a64-unsigned-quotient a64-signed-quotient
                           integer-length floor truncate)))

; CLZ counts the high zero bits preceding the integer's significant bits.
(a64-define-assembled-step a64-cpu-step-of-assembled-clz
  (list :clz rd rn) (a64-assembler-registers rd rn)
  (list :clz 64 rd rn) a64-cpu-step-of-clz
  (mv nil (a64-advance-pc
           (a64-write-reg rd 64 nil (- 64 (integer-length (a64-read-reg rn 64 nil machine)))
                          machine)))
  (a64-exec-clz a64-bit-length-is-integer-length))

; MUL writes the low half of the product of its two operands.
(a64-define-assembled-step a64-cpu-step-of-assembled-mul
  (list :mul rd rn rm) (a64-assembler-registers rd rn rm)
  (list :madd 64 rd rn rm 31) a64-cpu-step-of-multiply
  (mv nil (a64-advance-pc
           (a64-write-reg rd 64 nil
                          (* (a64-read-reg rn 64 nil machine)
                             (a64-read-reg rm 64 nil machine))
                          machine)))
  (a64-exec-multiply))

; MSUB writes the low half of the accumulator less the product.
(a64-define-assembled-step a64-cpu-step-of-assembled-msub
  (list :msub rd rn rm ra) (a64-assembler-registers rd rn rm ra)
  (list :msub 64 rd rn rm ra) a64-cpu-step-of-multiply
  (mv nil (a64-advance-pc
           (a64-write-reg rd 64 nil
                          (- (a64-read-reg ra 64 nil machine)
                             (* (a64-read-reg rn 64 nil machine)
                                (a64-read-reg rm 64 nil machine)))
                          machine)))
  (a64-exec-multiply))

; SMULH writes the high half of the signed product.
(a64-define-assembled-step a64-cpu-step-of-assembled-smulh
  (list :smulh rd rn rm) (a64-assembler-registers rd rn rm)
  (list :smulh rd rn rm) a64-cpu-step-of-smulh
  (mv nil (a64-advance-pc
           (a64-write-reg
            rd 64 nil
            (ash (* (bits-s 64 (a64-read-reg rn 64 nil machine))
                    (bits-s 64 (a64-read-reg rm 64 nil machine)))
                 -64)
            machine)))
  (a64-exec-smulh))

; Unsigned division rounds down and gives zero for a zero divisor.
(a64-define-assembled-step a64-cpu-step-of-assembled-udiv
  (list :udiv rd rn rm) (a64-assembler-registers rd rn rm)
  (list :udiv 64 rd rn rm) a64-cpu-step-of-divide
  (let ((divisor (a64-read-reg rm 64 nil machine)))
    (mv nil (a64-advance-pc
             (a64-write-reg rd 64 nil
                            (if (equal divisor 0) 0
                              (floor (a64-read-reg rn 64 nil machine) divisor))
                            machine))))
  (a64-exec-divide a64-unsigned-quotient-is-floor))

; Signed division rounds toward zero and gives zero for a zero divisor.
(a64-define-assembled-step a64-cpu-step-of-assembled-sdiv
  (list :sdiv rd rn rm) (a64-assembler-registers rd rn rm)
  (list :sdiv 64 rd rn rm) a64-cpu-step-of-divide
  (let ((divisor (bits-s 64 (a64-read-reg rm 64 nil machine))))
    (mv nil (a64-advance-pc
             (a64-write-reg rd 64 nil
                            (if (equal divisor 0) 0
                              (truncate (bits-s 64 (a64-read-reg rn 64 nil machine))
                                        divisor))
                            machine))))
  (a64-exec-divide a64-signed-quotient-is-truncate))

; CSEL copies the first or second register according to the condition.
(a64-define-assembled-step a64-cpu-step-of-assembled-csel
  (list :csel rd rn rm condition)
  (and (a64-assembler-registers rd rn rm) (a64-assembler-condition-p condition))
  (list :csel 64 rd rn rm (boymoo-compiler::a64-condition condition))
  a64-cpu-step-of-select
  (mv nil (a64-advance-pc
           (a64-write-reg rd 64 nil
                          (a64-read-reg
                           (if (a64-condition-holds-p (boymoo-compiler::a64-condition condition)
                                                      (a64-nzcv machine))
                               rn rm)
                           64 nil machine)
                          machine)))
  (a64-exec-select))

; The inverse condition used by the CSET alias interchanges both outcomes.
(local
 (defthm a64-assembler-inverted-condition-holds
   (implies (and (a64-assembler-condition-p condition) (not (equal condition :al)))
            (equal (a64-condition-holds-p
                    (acl2::binary-logxor (boymoo-compiler::a64-condition condition) 1) nzcv)
                   (not (a64-condition-holds-p
                         (boymoo-compiler::a64-condition condition) nzcv))))
   :hints (("Goal" :in-theory (enable a64-condition-holds-p)))))

(local (in-theory (disable boymoo-compiler::a64-condition acl2::logxor-1-x)))

; CSET writes one when the condition holds and zero otherwise.
(a64-define-assembled-step a64-cpu-step-of-assembled-cset
  (list :cset rd condition)
  (and (a64-assembler-registers rd)
       (a64-assembler-condition-p condition)
       (not (equal condition :al)))
  (list :csinc 64 rd 31 31
        (acl2::binary-logxor (boymoo-compiler::a64-condition condition) 1))
  a64-cpu-step-of-select
  (mv nil (a64-advance-pc
           (a64-write-reg rd 64 nil
                          (if (a64-condition-holds-p
                               (boymoo-compiler::a64-condition condition) (a64-nzcv machine))
                              1 0)
                          machine)))
  (a64-exec-select)
  ((:instance a64-assembler-inverted-condition-holds (nzcv (a64-nzcv machine)))))

; The always-true CSET form is a move of one.
(a64-define-assembled-step a64-cpu-step-of-assembled-cset-al
  (list :cset rd :al) (a64-assembler-registers rd)
  (list :movz 64 rd 1 0) a64-cpu-step-of-move-wide
  (mv nil (a64-advance-pc (a64-write-reg rd 64 nil 1 machine)))
  (a64-exec-move-wide))

; A completed CPU step consumes one unit of the run budget.
(defthmd a64-run-after-completed-cpu-step
  (implies (and (posp steps)
                (equal (a64-cpu-step machine) (mv nil next)))
           (equal (a64-run steps platform machine)
                  (a64-run (- steps 1) platform next)))
  :hints (("Goal"
           :use ((:instance a64-step-when-cpu-result)
                 (:instance a64-run-when-step-completes))
           :in-theory (e/d (a64-macos-sp-alignment-stop-p)
                           (a64-cpu-step-completion)))))

; Two decoded ordinary instructions also give a two-step platform run
; when the first preserves the code and advances one word.
(defthmd a64-run-two-assembler-words
  (implies
   (and (a64-assembler-two-words-at-p chars machine)
        (equal (a64-decode-emitted-pair chars)
               (list first-instruction second-instruction))
        (equal (a64-execute first-instruction machine) (mv nil middle))
        (equal (a64-pc middle) (+ (a64-pc machine) 4))
        (equal (a64-memory middle) (a64-memory machine))
        (equal (a64-execute second-instruction middle) (mv nil next)))
   (equal (a64-run 2 platform machine) (mv :limit next)))
  :hints (("Goal"
           :use ((:instance a64-fetch-of-assembler-word)
                 (:instance a64-fetch-of-assembler-word
                            (chars (nthcdr 4 chars)) (machine middle))
                 (:instance a64-run-after-completed-cpu-step
                            (steps 2) (next middle))
                 (:instance a64-run-after-completed-cpu-step
                            (steps 1) (machine middle)))
           :in-theory (e/d (a64-assembler-two-words-at-p a64-decode-emitted-pair
                           a64-cpu-step)
                           (a64-fetch-when-executable a64-cpu-step-of-stop)))))

; The fetchable address has room for the next sequential PC in 64 bits.
(local
 (defthm a64-assembler-word-pc-bounds
   (implies (a64-assembler-word-at-p chars address memory)
            (and (natp address) (unsigned-byte-p 64 (+ address 4))))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable a64-assembler-word-at-p unsigned-byte-p)))))

; Two fetchable consecutive words have room for both PC advances.
(local
 (defthm a64-assembler-two-word-pc-bounds
   (implies (a64-assembler-two-words-at-p chars machine)
            (and (natp (a64-pc machine))
                 (unsigned-byte-p 64 (+ (a64-pc machine) 4))
                 (unsigned-byte-p 64 (+ (a64-pc machine) 8))))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable a64-assembler-two-words-at-p
                                      a64-assembler-word-at-p unsigned-byte-p)))))

; The sequential PC update preserves memory. Its address is reduced to
; the architectural register width.
(local
 (defthm a64-assembler-advance-pc-fields
   (and (equal (a64-pc (a64-advance-pc machine))
               (bits-u 64 (+ (a64-pc machine) 4)))
        (equal (a64-memory (a64-advance-pc machine)) (a64-memory machine))
        (equal (a64-nzcv (a64-advance-pc machine)) (a64-nzcv machine)))
   :hints (("Goal" :in-theory (enable a64-advance-pc)))))

; Advancing the PC preserves the source register view.
(local
 (defthm a64-assembler-read-register-after-advance
   (equal (a64-read-reg reg width use-sp (a64-advance-pc machine))
          (a64-read-reg reg width use-sp machine))
   :hints (("Goal" :in-theory (enable a64-advance-pc a64-read-reg)))))

; Two successive PC writes leave the last address.
(local
 (defthm a64-assembler-set-pc-twice
   (equal (a64-set-pc new (a64-set-pc old machine))
          (a64-set-pc new machine))
   :hints (("Goal" :in-theory (enable a64-set-pc)))))

; A register write and a PC write affect different fields.
(local
 (defthm a64-assembler-register-write-after-pc
   (equal (a64-write-reg rd width use-sp value (a64-set-pc pc machine))
          (a64-set-pc pc (a64-write-reg rd width use-sp value machine)))
   :hints (("Goal" :in-theory (enable a64-write-reg a64-set-sp a64-set-pc
                                     a64-registers)))))

; A flag write commutes with a PC write.
(local
 (defthm a64-assembler-flags-after-pc
   (equal (a64-set-nzcv flags (a64-set-pc pc machine))
          (a64-set-pc pc (a64-set-nzcv flags machine)))
   :hints (("Goal" :in-theory (enable a64-set-nzcv a64-set-pc)))))

; Two flag writes leave the last flags.
(local
 (defthm a64-assembler-flags-twice
   (equal (a64-set-nzcv flags (a64-set-nzcv old machine))
          (a64-set-nzcv flags machine))
   :hints (("Goal" :in-theory (enable a64-set-nzcv)))))

; Reading an operand does not depend on a separately installed PC.
(local
 (defthm a64-assembler-read-register-after-set-pc
   (equal (a64-read-reg reg width use-sp (a64-set-pc pc machine))
          (a64-read-reg reg width use-sp machine))
   :hints (("Goal" :in-theory (enable a64-read-reg)))))

; For a general destination the SP selection does not affect writes.
(local
 (defthm a64-assembler-write-reg-without-sp
   (implies (and use-sp (not (equal rd 31)))
            (equal (a64-write-reg rd width use-sp value machine)
                   (a64-write-reg rd width nil value machine)))
   :hints (("Goal" :in-theory (enable a64-write-reg)))))

; A second write to the same register replaces the first value.
(local
 (defthm a64-assembler-write-reg-twice
   (equal (a64-write-reg rd width use-sp value
                         (a64-write-reg rd old-width use-sp old machine))
          (a64-write-reg rd width use-sp value machine))
   :hints (("Goal" :in-theory (enable a64-write-reg a64-set-sp a64-registers)))))

; The first far-address word adds its signed page displacement to the
; current machine page. The second word supplies the address's low bits.
(defmacro a64-assembler-far-page (label source-pc labels address)
  `(+ (ash (ash ,address -12) 12)
      (ash (a64-assembler-page-delta ,label ,source-pc ,labels) 12)))

; A far-address item executes both words before advancing eight bytes.
(defthmd a64-run-of-assembled-adr-far
  (let ((chars (boymoo-compiler::a64-emit (list :adr-far rd label) pc labels nil)))
    (implies
     (and (a64-assembler-registers rd)
          (integerp pc)
          (integerp (boymoo-compiler::a64-offset label labels))
          (signed-byte-p 21 (a64-assembler-page-delta label pc labels))
          (a64-assembler-two-words-at-p chars machine))
     (equal
      (a64-run 2 platform machine)
      (mv :limit
          (a64-set-pc
           (+ (a64-pc machine) 8)
           (a64-write-reg
            rd 64 nil
            (+ (bits-u 64 (a64-assembler-far-page label pc labels (a64-pc machine)))
               (bits-u 12 (boymoo-compiler::a64-offset label labels)))
            machine))))))
  :hints (("Goal"
           :use ((:instance a64-assembler-two-word-pc-bounds
                            (chars (boymoo-compiler::a64-emit
                                    (list :adr-far rd label) pc labels nil)))
                 (:instance a64-run-two-assembler-words
                            (chars (boymoo-compiler::a64-emit
                                    (list :adr-far rd label) pc labels nil))
                            (first-instruction
                             (list :adrp rd (ash (a64-assembler-page-delta label pc labels) 12)))
                            (second-instruction
                             (if (equal rd 31)
                                 (list :orr-reg 64 31 31 31 :lsl 0)
                               (list :add-imm 64 rd rd
                                     (bits-u 12 (boymoo-compiler::a64-offset label labels)))))
                            (middle
                             (a64-advance-pc
                              (a64-write-reg rd 64 nil
                                             (a64-assembler-far-page label pc labels (a64-pc machine))
                                             machine)))
                            (next
                             (a64-set-pc
                              (+ (a64-pc machine) 8)
                              (a64-write-reg
                               rd 64 nil
                               (+ (bits-u 64
                                          (a64-assembler-far-page label pc labels (a64-pc machine)))
                                  (bits-u 12 (boymoo-compiler::a64-offset label labels)))
                               machine)))))
           :in-theory (enable a64-execute a64-exec-address a64-exec-arithmetic
                              a64-exec-logical a64-advance-pc))))

; Adding a whole number of pages shifts the page index by that count.
(local
 (defthm a64-assembler-page-of-rebased-offset
   (implies (and (integerp base-page) (integerp offset))
            (equal (ash (+ (ash base-page 12) offset) -12)
                   (+ base-page (ash offset -12))))
   :hints (("Goal"
            :in-theory (e/d (a64-assembler-exec-shift-left acl2::ash-to-floor
                              acl2::|(floor (+ x y) z)|)
                             (acl2::right-shift-to-logtail))))))

; A label's page index and low bits reconstitute its byte address.
(local
 (defthm a64-assembler-far-address-with-base
   (implies
    (and (integerp base-page) (integerp pc) (integerp target)
         (equal address (+ (ash base-page 12) pc)))
    (equal (+ (ash (ash address -12) 12)
              (ash (- (ash target -12) (ash pc -12)) 12)
              (bits-u 12 target))
           (+ (ash base-page 12) target)))
   :hints (("Goal"
            :use ((:instance a64-assembler-page-of-rebased-offset (offset pc)))
            :in-theory (e/d (bits-u a64-assembler-exec-shift-left)
                             (acl2::right-shift-to-logtail
                              a64-assembler-page-of-rebased-offset))))))

; A 64-bit register write reduces the entire address to its low bits.
(local
 (defthm a64-assembler-write-reg-add-truncated
   (implies (and (integerp left) (integerp right))
            (equal (a64-write-reg rd 64 nil (+ (bits-u 64 left) right) machine)
                   (a64-write-reg rd 64 nil (+ left right) machine)))
   :hints (("Goal" :in-theory (enable a64-write-reg)))))

; At a page-aligned code placement, ADR-far computes the relocated label.
; BASE-PAGE is the code placement address in units of 4096 bytes.
(defthmd a64-run-of-assembled-adr-far-at-base
  (let ((target (boymoo-compiler::a64-offset label labels))
        (chars (boymoo-compiler::a64-emit (list :adr-far rd label) pc labels nil)))
    (implies
     (and (a64-assembler-registers rd)
          (integerp pc) (integerp target) (integerp base-page)
          (equal (a64-pc machine) (+ (ash base-page 12) pc))
          (signed-byte-p 21 (a64-assembler-page-delta label pc labels))
          (a64-assembler-two-words-at-p chars machine))
     (equal (a64-run 2 platform machine)
            (mv :limit
                (a64-set-pc (+ (a64-pc machine) 8)
                            (a64-write-reg rd 64 nil (+ (ash base-page 12) target)
                                           machine))))))
  :hints (("Goal"
           :use ((:instance a64-run-of-assembled-adr-far)
                 (:instance a64-assembler-far-address-with-base
                            (address (a64-pc machine))
                            (target (boymoo-compiler::a64-offset label labels)))
                 (:instance a64-assembler-write-reg-add-truncated
                            (left (a64-assembler-far-page label pc labels (a64-pc machine)))
                            (right (bits-u 12 (boymoo-compiler::a64-offset label labels)))))
           :in-theory (disable acl2::right-shift-to-logtail
                               a64-assembler-far-address-with-base
                               a64-assembler-write-reg-add-truncated))))

; With a discarded result, the zero test produces Z set and the
; following conditional comparison installs the fallback flags.
(defmacro a64-define-assembled-zero-source-compare (name item flags-zero flags-other)
  (let ((flags `(if (equal immediate 0) ,flags-zero ,flags-other)))
    `(defthmd ,name
       (implies
        (and (unsigned-byte-p 12 immediate)
             (a64-assembler-two-words-at-p
              (boymoo-compiler::a64-emit ,item pc labels nil) machine))
        (equal (a64-run 2 platform machine)
               (mv :limit (a64-set-pc (+ (a64-pc machine) 8)
                                     (a64-set-nzcv ,flags machine)))))
       :hints (("Goal"
                :use ((:instance a64-assembler-two-word-pc-bounds
                                 (chars (boymoo-compiler::a64-emit ,item pc labels nil)))
                      (:instance a64-run-two-assembler-words
                                 (chars (boymoo-compiler::a64-emit ,item pc labels nil))
                                 (first-instruction (list :ands-reg 64 31 31 31 :lsl 0))
                                 (second-instruction (list :ccmp-reg 64 31 31 1 ,flags))
                                 (middle (a64-advance-pc (a64-set-nzcv 4 machine)))
                                 (next (a64-set-pc (+ (a64-pc machine) 8)
                                                   (a64-set-nzcv ,flags machine)))))
                :in-theory (enable a64-execute a64-exec-logical
                                   a64-exec-conditional-compare a64-result-nzcv
                                   a64-condition-holds-p a64-advance-pc))))))

(a64-define-assembled-zero-source-compare a64-run-of-assembled-cmp-zero-source
  (list :cmp 31 immediate) 6 8)
(a64-define-assembled-zero-source-compare a64-run-of-assembled-cmn-zero-source
  (list :cmn 31 immediate) 4 0)
(a64-define-assembled-zero-source-compare a64-run-of-assembled-adds-zero-register
  (list :adds 31 31 immediate) 4 0)
(a64-define-assembled-zero-source-compare a64-run-of-assembled-subs-zero-register
  (list :subs 31 31 immediate) 6 8)

; A word ANDed with itself retains the same word.
(local
 (defthm a64-assembler-and-same
   (implies (unsigned-byte-p 64 value)
            (equal (bits-and 64 value value) value))
   :hints (("Goal" :in-theory (enable bits-and-is-loghead-of-logand)))))

; When the result is retained, the first word moves the immediate and
; the second word computes the flags or the negated result and flags.
(defmacro a64-define-assembled-zero-source-result
    (name op second-instruction on-original-machine)
  (let* ((item `(list ,op rd 31 immediate))
         (next `(a64-set-pc (+ (a64-pc machine) 8) ,on-original-machine)))
    `(defthmd ,name
       (implies
        (and (a64-assembler-registers rd) (not (equal rd 31))
             (unsigned-byte-p 12 immediate)
             (a64-assembler-two-words-at-p
              (boymoo-compiler::a64-emit ,item pc labels nil) machine))
        (equal (a64-run 2 platform machine) (mv :limit ,next)))
       :hints (("Goal"
                :use ((:instance a64-assembler-two-word-pc-bounds
                                 (chars (boymoo-compiler::a64-emit ,item pc labels nil)))
                      (:instance a64-run-two-assembler-words
                                 (chars (boymoo-compiler::a64-emit ,item pc labels nil))
                                 (first-instruction (list :movz 64 rd immediate 0))
                                 (second-instruction ,second-instruction)
                                 (middle (a64-advance-pc (a64-write-reg rd 64 nil immediate machine)))
                                 (next ,next)))
                :in-theory (enable a64-execute a64-exec-move-wide a64-exec-logical
                                   a64-exec-arithmetic a64-advance-pc))))))

(a64-define-assembled-zero-source-result a64-run-of-assembled-adds-zero-source
  :adds (list :ands-reg 64 31 rd rd :lsl 0)
  (a64-set-nzcv (a64-result-nzcv 64 immediate nil nil)
                (a64-write-reg rd 64 nil immediate machine)))

(a64-define-assembled-zero-source-result a64-run-of-assembled-subs-zero-source
  :subs (list :subs-reg 64 rd 31 rd :lsl 0)
  (mv-let (value flags) (a64-add-with-carry 64 0 (bits-not 64 immediate) 1)
    (a64-set-nzcv flags (a64-write-reg rd 64 nil value machine))))

; A move-wide item has one destination, one sixteen-bit immediate and
; a halfword position in a 64-bit register.
(defund a64-assembler-wide-item-p (item)
  (let ((op (first item))
        (rd (second item))
        (immediate (third item))
        (shift (fourth item)))
    (and (equal item (list op rd immediate shift))
         (member-eq op '(:movn :movz :movk))
         (natp rd) (< rd 32)
         (natp immediate) (< immediate 65536)
         (member-equal shift '(0 16 32 48)))))

; The state update of a move-wide item writes the named halfword and
; applies the item's rule for the remaining bits.
(defund a64-assembler-wide-state (item machine)
  (let* ((op (first item))
         (rd (second item))
         (shift (fourth item))
         (placed (ash (third item) shift))
         (value (case op
                  (:movz placed)
                  (:movn (lognot placed))
                  (otherwise
                   (+ placed
                      (bits-and 64 (a64-read-reg rd 64 nil machine)
                                (lognot (ash #xffff shift))))))))
    (a64-advance-pc (a64-write-reg rd 64 nil value machine))))

; Every move-wide item in a sequence occupies one executable word.
(defund a64-assembler-wide-sequence-at-p (items source-pc address memory)
  (if (consp items)
      (and (a64-assembler-wide-item-p (car items))
           (a64-assembler-word-at-p
            (boymoo-compiler::a64-emit (car items) source-pc nil nil)
            address memory)
           (a64-assembler-wide-sequence-at-p
            (cdr items) (+ source-pc 4) (+ address 4) memory))
    (equal items nil)))

; Apply the successive halfword operations to the register state.
(defund a64-assembler-wide-sequence-state (items machine)
  (if (consp items)
      (a64-assembler-wide-sequence-state
       (cdr items) (a64-assembler-wide-state (car items) machine))
    machine))

; One assembled move-wide item has its indicated register effect.
(defthmd a64-cpu-step-of-assembled-wide-item
  (implies (and (a64-assembler-wide-item-p item)
                (a64-assembler-item-word-at-p item pc nil machine))
           (equal (a64-cpu-step machine)
                  (mv nil (a64-assembler-wide-state item machine))))
  :hints (("Goal"
           :use ((:instance a64-cpu-step-of-assembled-movz
                            (rd (second item)) (immediate (third item))
                            (shift (fourth item)) (labels nil))
                 (:instance a64-cpu-step-of-assembled-movn
                            (rd (second item)) (immediate (third item))
                            (shift (fourth item)) (labels nil))
                 (:instance a64-cpu-step-of-assembled-movk
                            (rd (second item)) (immediate (third item))
                            (shift (fourth item)) (labels nil)))
           :in-theory (enable a64-assembler-wide-item-p a64-assembler-wide-state))))

; A move-wide update preserves the code memory and changes the PC by four.
(local
 (defthm a64-assembler-wide-state-fields
   (and (equal (a64-memory (a64-assembler-wide-state item machine))
               (a64-memory machine))
        (equal (a64-pc (a64-assembler-wide-state item machine))
               (bits-u 64 (+ (a64-pc machine) 4))))
   :hints (("Goal" :in-theory (enable a64-assembler-wide-state)))))

; The induction advances the assembler and machine addresses together.
(local
 (defun a64-assembler-wide-induction (items pc machine)
   (if (consp items)
       (a64-assembler-wide-induction (cdr items) (+ pc 4)
                                     (a64-assembler-wide-state (car items) machine))
     (list pc machine))))

; Execute a sequence of assembled MOVZ, MOVN and MOVK instructions.
; Each destination takes the value obtained by the successive operations.
(defthmd a64-run-of-assembled-wide-sequence
  (implies
   (a64-assembler-wide-sequence-at-p
    items pc (a64-pc machine) (a64-memory machine))
   (equal (a64-run (len items) platform machine)
          (mv :limit (a64-assembler-wide-sequence-state items machine))))
  :hints (("Goal"
           :induct (a64-assembler-wide-induction items pc machine)
           :in-theory (e/d (a64-assembler-wide-sequence-at-p a64-assembler-wide-sequence-state)
                           (a64-run-of-sum)))
          ("Subgoal *1/1"
           :use ((:instance a64-assembler-word-pc-bounds
                            (chars (boymoo-compiler::a64-emit (car items) pc nil nil))
                            (address (a64-pc machine)) (memory (a64-memory machine)))
                 (:instance a64-cpu-step-of-assembled-wide-item (item (car items)))
                 (:instance a64-run-after-completed-cpu-step
                            (steps (len items))
                            (next (a64-assembler-wide-state (car items) machine)))))))

; A new label records the current layout position and emits no bytes.
(defthmd a64-assembler-layout-of-label
  (let ((hash (boymoo-compiler::label-hash label)))
    (implies (not (boymoo-compiler::table-get label hash 16 labels))
             (equal (boymoo-compiler::a64-layout (cons (list :label label) items)
                                                pc labels reversed)
                    (boymoo-compiler::a64-layout
                     items pc (boymoo-compiler::table-put label pc hash 16 labels)
                     reversed))))
  :hints (("Goal" :expand ((boymoo-compiler::a64-layout (cons (list :label label) items)
                                                         pc labels reversed))
                  :in-theory (disable boymoo-compiler::label-hash
                                      boymoo-compiler::table-get
                                      boymoo-compiler::table-put))))

; These are the integer bounds checked by the quad emitter.
(local
 (defthm a64-assembler-quad-range
   (implies (and (integerp value) (<= (- (expt 2 63)) value) (< value (expt 2 64)))
            (or (and (<= 0 value) (equal (ash value -64) 0))
                (equal (ash value -63) -1)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable acl2::ash-to-floor)))))

; The compiler's byte extraction selects the indicated bit field.
(local
 (defthm a64-assembler-prepended-low-byte
   (implies (integerp value)
            (equal (boymoo-compiler::low-bits value 8) (bits-u 8 value)))
   :hints (("Goal" :in-theory (enable boymoo-compiler::low-bits bits-u)))))

; Shifting before extracting a byte selects its position in the word.
(local
 (defthm a64-assembler-prepended-byte-field
   (implies (and (natp low) (integerp value))
            (equal (bits-u 8 (logtail low value))
                   (bits-field low 8 value)))
   :hints (("Goal" :in-theory (enable bits-field-is-loghead-of-logtail
                                     bits-u-is-loghead)))))

; A quad emits the low 64 bits in little-endian byte order.
(defthmd a64-assembler-emit-quad
  (implies
   (and (integerp value) (<= (- (expt 2 63)) value) (< value (expt 2 64)))
   (equal (boymoo-compiler::a64-emit (list :quad value) pc labels tail)
          (list* (code-char (bits-field 0 8 value)) (code-char (bits-field 8 8 value))
                 (code-char (bits-field 16 8 value)) (code-char (bits-field 24 8 value))
                 (code-char (bits-field 32 8 value)) (code-char (bits-field 40 8 value))
                 (code-char (bits-field 48 8 value)) (code-char (bits-field 56 8 value))
                 tail)))
  :hints (("Goal" :use a64-assembler-quad-range
                  :expand ((:free (count rest)
                                  (boymoo-compiler::prepend-word value count rest)))
                  :in-theory (e/d (boymoo-compiler::a64-emit)
                                  (boymoo-compiler::low-bits)))))

; The string is written ahead of its zero padding and the following data.
(defthmd a64-assembler-write-bytes
  (implies
   (stringp text)
   (let* ((size (length text))
          (padding (- (boymoo-compiler::aligned-size size 2) size)))
     (equal (boymoo-compiler::a64-write (list (list :bytes text)) end labels tail)
            (append (if (posp size) (list text) nil)
                    (if (posp padding) (list (boymoo-compiler::image-zeroes padding nil)) nil)
                    tail))))
  :hints (("Goal" :in-theory (disable boymoo-compiler::aligned-size
                                     boymoo-compiler::image-zeroes))))

; The image writer preserves the supplied fragments in order.
(local
 (defthm a64-assembler-reverse-onto
   (equal (boymoo-compiler::reverse-onto fragments tail) (revappend fragments tail))))

(defthmd a64-assembler-write-image
  (implies (and (true-listp fragments) (true-listp tail))
           (equal (boymoo-compiler::a64-write (list (list :image size fragments))
                                             end labels tail)
                  (append fragments tail))))
