(in-package "BOYMOO-COMPILER")

(include-book "a64")

(set-verify-guards-eagerness 0)

; The assembler for x86-64: assembly items to bytes, as a64.lisp is for
; aarch64. It writes only integer instructions of the original x86-64,
; with cmov, in the forms that the system's assembler (clang) chooses for
; the same instructions, and compiler/test-x64.sh compares the two.
;
; Operands:
;
;   R  a register, an integer from 0 to 15, as x86-64 numbers them:
;      0 rax, 1 rcx, 2 rdx, 3 rbx, 4 rsp, 5 rbp, 6 rsi, 7 rdi, 8 to 15 r8
;      to r15.
;   I  an immediate (:i N), N from -2^31 to 2^31 - 1 and sign-extended to
;      64 bits, except where said.
;   M  memory: (:m B D) is the address B + D, and (:m B X S D) the address
;      B + X * S + D, where B is any register, X a register other than 4,
;      S is 1, 2, 4 or 8, and D is from -2^31 to 2^31 - 1.
;   L  a label: any datum, compared with equal.
;   C  a condition, of the flags as x86-64 sets them:
;      :o :no :b :ae :e :ne :be :a :s :ns :l :ge :le :g.
;
; Items, on 64-bit operands unless said:
;
;   (:label L)            the place L
;   (:mov DST SRC)        DST is R or M, SRC is R, I or M, not both M. To
;                         a register, I may be any integer from -2^63 to
;                         2^64 - 1, taken modulo 2^64, and the shortest of
;                         mov r32, imm32 and mov r64, simm32 and
;                         mov r64, imm64 is written (never xor, which
;                         would change the flags). To memory, I is signed
;                         32-bit.
;   (:movzx8 R SRC)       the byte at M, or the low byte of a register,
;                         zero-extended
;   (:movzx32 R SRC)      the low 32 bits of R or M, zero-extended
;   (:st8 M SRC)          stores the low byte of a register, or an I from
;                         -128 to 255
;   (:lea R M)            the address M
;   (:lea-label R L)      the address of L, lea r64, [rip + rel32]
;   (:add DST SRC), and likewise :sub :and :or :xor :adc :sbb :cmp
;                         DST is R or M, SRC is R, I or M, not both M
;   (:test A B)           A is R or M, B is R or I
;   (:neg D), (:not D)    D is R or M
;   (:imul R SRC)         R := the low 64 bits of R * SRC; SRC R or M
;   (:imul3 R SRC I)      R := SRC * I; SRC R or M
;   (:mul SRC), (:imul1 SRC)
;                         rdx:rax := rax * SRC, unsigned or signed;
;                         SRC R or M
;   (:div SRC), (:idiv SRC)
;                         rax := rdx:rax / SRC and rdx := the remainder,
;                         unsigned or signed; SRC R or M
;   (:cqo)                rdx := the sign of rax in every bit
;   (:shl D CNT), (:shr D CNT), (:sar D CNT)
;                         D is R or M; CNT is (:i N), N from 0 to 63, or
;                         :cl
;   (:bsr R SRC), (:bsf R SRC)
;                         the index of the highest or lowest set bit of
;                         SRC (R or M)
;   (:bt A (:i N))        the carry flag := bit N of A (R or M), N from 0
;                         to 63
;   (:set C R)            R := 1 if C holds, else 0, by setcc and movzx,
;                         which keep the flags
;   (:cmov C R SRC)       R := SRC if C holds; SRC R or M
;   (:jmp L), (:j C L)    a jump to L, in the short form (a displacement of
;                         8 bits) when it reaches, else the near form
;   (:call L)             a call of L, rel32
;   (:jmp-r R), (:call-r R), (:ret), (:syscall)
;                         a jump or call through a register; return;
;                         system call
;   (:push R), (:pop R)
;   (:bytes S)            the bytes of the string S, then zero bytes to a
;                         multiple of 4, as on aarch64
;   (:align N)            zero bytes to a multiple of N, a power of 2 from
;                         1 to 4,096
;   (:quad N)             a word of 64 bits, the least significant byte
;                         first, N from -2^63 to 2^64 - 1
;   (:image SIZE FRAGMENTS)
;                         SIZE bytes, held as a list of strings in order,
;                         as on aarch64
;
; The items :label, :bytes, :quad and :image mean what they mean to
; a64.lisp, so that the static block lays out as it does there.
;
; The assembler rejects a label defined twice or not at all, an item it
; does not know, and an operand or field out of its range, naming the item.
; It lays out the items deterministically: every jump to a label starts in
; its short form, and each round of the layout widens to the near form
; every short jump whose target is out of its reach, until no jump changes.
; A jump is never narrowed again, so the rounds end, and the layout is the
; same for the same items.
;
; In the package BOYMOO-COMPILER, (X64-ASSEMBLE-IMAGE ITEMS ENTRY) gives
; the bytes as an image, their number with a list of strings in order, and
; the offset of the label ENTRY, as two values; (X64-ASSEMBLE ITEMS ENTRY)
; gives the bytes as a string and that offset; (X64-BYTES ITEMS) gives the
; bytes alone; and (X64-REJECTED-ITEM ITEMS NIL) gives the tail of ITEMS
; that begins with the first item that the assembler rejects for itself,
; labels defined nowhere being taken as defined, or nil when there is none.

; == Operands ==

(defun x64-register-p (x)
  (and (integerp x) (<= 0 x) (< x 16)))

(defun x64-signed-p (x width)
  (and (integerp x)
       (<= (- (ash 1 (- width 1))) x)
       (< x (ash 1 (- width 1)))))

; An item or operand that is a true list of a keyword and N fields.
(defun x64-fields-p (x n)
  (and (true-listp x) (equal (len x) (+ n 1))))

(defun x64-immediate-p (x)
  (and (x64-fields-p x 1) (eq (car x) :i) (integerp (cadr x))))

(defun x64-immediate32-p (x)
  (and (x64-immediate-p x) (x64-signed-p (cadr x) 32)))

(defun x64-memory-p (x)
  (and (true-listp x)
       (eq (car x) :m)
       (x64-register-p (cadr x))
       (or (and (x64-fields-p x 2)
                (x64-signed-p (caddr x) 32))
           (and (x64-fields-p x 4)
                (x64-register-p (caddr x))
                (not (equal (caddr x) 4))
                (member (cadddr x) '(1 2 4 8))
                (x64-signed-p (car (cddddr x)) 32)))))

(defun x64-rm-p (x)
  (or (x64-register-p x) (x64-memory-p x)))

(defun x64-byte-register-p (x)
  (and (integerp x) (<= 4 x) (<= x 7)))

(defun x64-condition (condition)
  (case condition
    (:o 0) (:no 1) (:b 2) (:ae 3) (:e 4) (:ne 5) (:be 6) (:a 7)
    (:s 8) (:ns 9) (:l 12) (:ge 13) (:le 14) (:g 15)
    (otherwise nil)))

; == Encodings ==

; The N bytes of X, the least significant first; X may be negative.
(defun x64-le (x n)
  (declare (xargs :measure (nfix n)))
  (if (zp n)
      nil
    (cons (low-bits x 8) (x64-le (ash x -8) (- n 1)))))

(defun x64-high-bit (x)
  (if (< 7 x) 1 0))

(defun x64-scale-bits (scale)
  (case scale (1 0) (2 1) (4 2) (otherwise 3)))

; The ModRM byte, any SIB byte and any displacement for the register or
; opcode extension REG and the register or memory operand RM. A base whose
; low three bits are 4 (rsp, r12) needs a SIB byte, and one whose low three
; bits are 5 (rbp, r13) needs a displacement, of 8 bits when it is 0.
(defun x64-modrm (reg rm)
  (let ((r (* 8 (low-bits reg 3))))
    (if (integerp rm)
        (list (+ #xc0 r (low-bits rm 3)))
      (let* ((indexed (consp (cdddr rm)))
             (disp (if indexed (car (cddddr rm)) (caddr rm)))
             (b (low-bits (cadr rm) 3))
             (field (cond ((and (equal disp 0) (not (equal b 5))) 0)
                          ((x64-signed-p disp 8) 1)
                          (t 2)))
             (tail (case field
                     (0 nil)
                     (1 (x64-le disp 1))
                     (otherwise (x64-le disp 4)))))
        (cond (indexed
               (list* (+ (* 64 field) r 4)
                      (+ (* 64 (x64-scale-bits (cadddr rm)))
                         (* 8 (low-bits (caddr rm) 3)) b)
                      tail))
              ((equal b 4) (list* (+ (* 64 field) r 4) #x24 tail))
              (t (cons (+ (* 64 field) r b) tail)))))))

; The bits W, R, X and B of a REX prefix.
(defun x64-rex-bits (w reg rm)
  (+ (* 8 w) (* 4 (x64-high-bit reg))
     (if (integerp rm)
         (x64-high-bit rm)
       (+ (if (consp (cdddr rm)) (* 2 (x64-high-bit (caddr rm))) 0)
          (x64-high-bit (cadr rm))))))

; An instruction with a ModRM byte: a REX prefix when one is needed, or
; when FORCE asks for one so that registers 4 to 7 name their low bytes,
; the bytes OPCODE, the ModRM byte and what follows it, and the bytes TAIL.
(defun x64-op (w force opcode reg rm tail)
  (let ((rex (x64-rex-bits w reg rm)))
    (append (if (or force (not (equal rex 0))) (list (+ #x40 rex)) nil)
            (append opcode (append (x64-modrm reg rm) tail)))))

; An instruction whose opcode holds a register: push, pop, mov r, imm.
(defun x64-short-op (w opcode r tail)
  (let ((rex (+ (* 8 w) (x64-high-bit r))))
    (append (if (equal rex 0) nil (list (+ #x40 rex)))
            (cons (+ opcode (low-bits r 3)) tail))))

; The eight operations of arithmetic and logic, numbered as x86-64 numbers
; them: add 0, or 1, adc 2, sbb 3, and 4, sub 5, xor 6, cmp 7. An
; immediate of 8 bits takes the short form; otherwise rax takes the form
; without a ModRM byte.
(defun x64-arithmetic (op dst src)
  (cond ((and (x64-rm-p dst) (x64-register-p src))
         (x64-op 1 nil (list (+ (* 8 op) 1)) src dst nil))
        ((and (x64-register-p dst) (x64-memory-p src))
         (x64-op 1 nil (list (+ (* 8 op) 3)) dst src nil))
        ((and (x64-rm-p dst) (x64-immediate32-p src))
         (let ((n (cadr src)))
           (cond ((x64-signed-p n 8) (x64-op 1 nil '(#x83) op dst (x64-le n 1)))
                 ((equal dst 0) (list* #x48 (+ (* 8 op) 5) (x64-le n 4)))
                 (t (x64-op 1 nil '(#x81) op dst (x64-le n 4))))))
        (t nil)))

(defun x64-mov (dst src)
  (cond ((and (x64-rm-p dst) (x64-register-p src))
         (x64-op 1 nil '(#x89) src dst nil))
        ((and (x64-register-p dst) (x64-memory-p src))
         (x64-op 1 nil '(#x8b) dst src nil))
        ((and (x64-register-p dst) (x64-immediate-p src)
              (<= (- (ash 1 63)) (cadr src)) (< (cadr src) (ash 1 64)))
         (let ((u (low-bits (cadr src) 64)))
           (cond ((< u (ash 1 32)) (x64-short-op 0 #xb8 dst (x64-le u 4)))
                 ((<= (- (ash 1 64) (ash 1 31)) u)
                  (x64-op 1 nil '(#xc7) 0 dst (x64-le u 4)))
                 (t (x64-short-op 1 #xb8 dst (x64-le u 8))))))
        ((and (x64-memory-p dst) (x64-immediate32-p src))
         (x64-op 1 nil '(#xc7) 0 dst (x64-le (cadr src) 4)))
        (t nil)))

(defun x64-movzx8 (r src)
  (and (x64-register-p r) (x64-rm-p src)
       (x64-op 0 (x64-byte-register-p src) '(#x0f #xb6) r src nil)))

(defun x64-movzx32 (r src)
  (cond ((and (x64-register-p r) (x64-register-p src))
         (x64-op 0 nil '(#x89) src r nil))
        ((and (x64-register-p r) (x64-memory-p src))
         (x64-op 0 nil '(#x8b) r src nil))
        (t nil)))

(defun x64-st8 (dst src)
  (cond ((and (x64-memory-p dst) (x64-register-p src))
         (x64-op 0 (x64-byte-register-p src) '(#x88) src dst nil))
        ((and (x64-memory-p dst) (x64-immediate-p src)
              (<= -128 (cadr src)) (< (cadr src) 256))
         (x64-op 0 nil '(#xc6) 0 dst (x64-le (cadr src) 1)))
        (t nil)))

(defun x64-test (a b)
  (cond ((and (x64-rm-p a) (x64-register-p b))
         (x64-op 1 nil '(#x85) b a nil))
        ((and (x64-rm-p a) (x64-immediate32-p b))
         (if (equal a 0)
             (list* #x48 #xa9 (x64-le (cadr b) 4))
           (x64-op 1 nil '(#xf7) 0 a (x64-le (cadr b) 4))))
        (t nil)))

; The group of opcode #xf7 and the others with an opcode extension and a
; register or memory operand.
(defun x64-unary (w opcode extension d)
  (and (x64-rm-p d) (x64-op w nil opcode extension d nil)))

(defun x64-reg-rm (opcode r src)
  (and (x64-register-p r) (x64-rm-p src) (x64-op 1 nil opcode r src nil)))

(defun x64-imul3 (r src imm)
  (and (x64-register-p r) (x64-rm-p src) (x64-immediate32-p imm)
       (if (x64-signed-p (cadr imm) 8)
           (x64-op 1 nil '(#x6b) r src (x64-le (cadr imm) 1))
         (x64-op 1 nil '(#x69) r src (x64-le (cadr imm) 4)))))

; Shifts: shl 4, shr 5, sar 7. A shift by 1 takes the form without an
; immediate, as the system's assembler writes it; the flags are the same.
(defun x64-shift (extension d count)
  (cond ((not (x64-rm-p d)) nil)
        ((eq count :cl) (x64-op 1 nil '(#xd3) extension d nil))
        ((and (x64-immediate-p count) (<= 0 (cadr count)) (< (cadr count) 64))
         (if (equal (cadr count) 1)
             (x64-op 1 nil '(#xd1) extension d nil)
           (x64-op 1 nil '(#xc1) extension d (list (cadr count)))))
        (t nil)))

(defun x64-bt (a bit)
  (and (x64-rm-p a) (x64-immediate-p bit)
       (<= 0 (cadr bit)) (< (cadr bit) 64)
       (x64-op 1 nil '(#x0f #xba) 4 a (list (cadr bit)))))

(defun x64-set (condition r)
  (let ((c (x64-condition condition)))
    (and c (x64-register-p r)
         (append (x64-op 0 (x64-byte-register-p r) (list #x0f (+ #x90 c)) 0 r nil)
                 (x64-op 0 (x64-byte-register-p r) '(#x0f #xb6) r r nil)))))

(defun x64-cmov (condition r src)
  (let ((c (x64-condition condition)))
    (and c (x64-reg-rm (list #x0f (+ #x40 c)) r src))))

(defun x64-push-pop (opcode r)
  (and (x64-register-p r) (x64-short-op 0 opcode r nil)))

; The bytes of an item, a true list, that needs no label, or nil if the
; item is not one or is not valid.
(defun x64-encode (item)
  (let ((a (cadr item)) (b (caddr item)) (c (cadddr item)))
    (case (car item)
      (:mov (and (x64-fields-p item 2) (x64-mov a b)))
      (:movzx8 (and (x64-fields-p item 2) (x64-movzx8 a b)))
      (:movzx32 (and (x64-fields-p item 2) (x64-movzx32 a b)))
      (:st8 (and (x64-fields-p item 2) (x64-st8 a b)))
      (:lea (and (x64-fields-p item 2) (x64-register-p a) (x64-memory-p b)
                 (x64-op 1 nil '(#x8d) a b nil)))
      (:add (and (x64-fields-p item 2) (x64-arithmetic 0 a b)))
      (:or (and (x64-fields-p item 2) (x64-arithmetic 1 a b)))
      (:adc (and (x64-fields-p item 2) (x64-arithmetic 2 a b)))
      (:sbb (and (x64-fields-p item 2) (x64-arithmetic 3 a b)))
      (:and (and (x64-fields-p item 2) (x64-arithmetic 4 a b)))
      (:sub (and (x64-fields-p item 2) (x64-arithmetic 5 a b)))
      (:xor (and (x64-fields-p item 2) (x64-arithmetic 6 a b)))
      (:cmp (and (x64-fields-p item 2) (x64-arithmetic 7 a b)))
      (:test (and (x64-fields-p item 2) (x64-test a b)))
      (:not (and (x64-fields-p item 1) (x64-unary 1 '(#xf7) 2 a)))
      (:neg (and (x64-fields-p item 1) (x64-unary 1 '(#xf7) 3 a)))
      (:mul (and (x64-fields-p item 1) (x64-unary 1 '(#xf7) 4 a)))
      (:imul1 (and (x64-fields-p item 1) (x64-unary 1 '(#xf7) 5 a)))
      (:div (and (x64-fields-p item 1) (x64-unary 1 '(#xf7) 6 a)))
      (:idiv (and (x64-fields-p item 1) (x64-unary 1 '(#xf7) 7 a)))
      (:imul (and (x64-fields-p item 2) (x64-reg-rm '(#x0f #xaf) a b)))
      (:imul3 (and (x64-fields-p item 3) (x64-imul3 a b c)))
      (:cqo (and (x64-fields-p item 0) (list #x48 #x99)))
      (:shl (and (x64-fields-p item 2) (x64-shift 4 a b)))
      (:shr (and (x64-fields-p item 2) (x64-shift 5 a b)))
      (:sar (and (x64-fields-p item 2) (x64-shift 7 a b)))
      (:bsf (and (x64-fields-p item 2) (x64-reg-rm '(#x0f #xbc) a b)))
      (:bsr (and (x64-fields-p item 2) (x64-reg-rm '(#x0f #xbd) a b)))
      (:bt (and (x64-fields-p item 2) (x64-bt a b)))
      (:set (and (x64-fields-p item 2) (x64-set a b)))
      (:cmov (and (x64-fields-p item 3) (x64-cmov a b c)))
      (:jmp-r (and (x64-fields-p item 1) (x64-register-p a)
                   (x64-op 0 nil '(#xff) 4 a nil)))
      (:call-r (and (x64-fields-p item 1) (x64-register-p a)
                    (x64-op 0 nil '(#xff) 2 a nil)))
      (:ret (and (x64-fields-p item 0) (list #xc3)))
      (:syscall (and (x64-fields-p item 0) (list #x0f #x05)))
      (:push (and (x64-fields-p item 1) (x64-push-pop #x50 a)))
      (:pop (and (x64-fields-p item 1) (x64-push-pop #x58 a)))
      (otherwise nil))))

; == Layout ==

; The bytes BYTES as one integer, the first byte least significant.
(defun x64-pack (bytes)
  (if (atom bytes)
      0
    (+ (car bytes) (* 256 (x64-pack (cdr bytes))))))

; The item that the layout holds for ITEM, or nil if ITEM is not valid.
; An item with a fixed encoding becomes (:code SIZE . WORD), where WORD
; holds its SIZE bytes, the first least significant, as :quad holds its
; eight; (:align N) becomes (:pad BITS SIZE), where N is 2^BITS and SIZE
; is fixed by each round of the layout; an item that refers to a label is
; kept as it is, and a jump is kept in its short form. Labels are handled
; apart.
(defun x64-checked (item)
  (let ((a (and (true-listp item) (cadr item)))
        (b (and (true-listp item) (caddr item))))
    (case (and (true-listp item) (car item))
      (:jmp (and (x64-fields-p item 1) item))
      (:j (and (x64-fields-p item 2) (x64-condition a) item))
      (:call (and (x64-fields-p item 1) item))
      (:lea-label (and (x64-fields-p item 2) (x64-register-p a) item))
      (:quad (and (x64-fields-p item 1) (integerp a)
                  (<= (- (ash 1 63)) a) (< a (ash 1 64))
                  item))
      (:bytes (and (x64-fields-p item 1) (stringp a) item))
      (:align (let ((bits (case a
                            (1 0) (2 1) (4 2) (8 3) (16 4) (32 5) (64 6)
                            (128 7) (256 8) (512 9) (1024 10) (2048 11)
                            (4096 12) (otherwise nil))))
                (and (x64-fields-p item 1) bits (list :pad bits 0))))
      (:image (and (x64-fields-p item 2) (natp a) (true-listp b) item))
      (otherwise
       (let ((bytes (and (true-listp item) (x64-encode item))))
         (and bytes (list* :code (len bytes) (x64-pack bytes))))))))

(defun x64-label-item-p (item)
  (and (x64-fields-p item 1) (eq (car item) :label)))

; The items in order, each as the layout holds it, with every label checked
; to be defined once.
(defun x64-prepare (items seen acc)
  (if (atom items)
      (reverse-onto acc nil)
    (let ((item (car items)))
      (if (and (consp item) (eq (car item) :label))
          (let* ((key (cadr item))
                 (hash (label-hash key)))
            (cond ((not (x64-label-item-p item))
                   (compiler-error "Invalid x64 assembly item: ~x0." item))
                  ((table-get key hash 16 seen)
                   (compiler-error "Duplicate assembly label: ~x0." key))
                  (t (x64-prepare (cdr items) (table-put key t hash 16 seen)
                                  (cons item acc)))))
        (let ((checked (x64-checked item)))
          (if checked
              (x64-prepare (cdr items) seen (cons checked acc))
            (compiler-error "Invalid x64 assembly item: ~x0." item)))))))

(defun x64-size (item)
  (case (car item)
    (:code (cadr item))
    (:jmp 2)
    (:j 2)
    (:jmp-near 5)
    (:j-near 6)
    (:call 5)
    (:lea-label 7)
    (:quad 8)
    (:bytes (aligned-size (length (cadr item)) 2))
    (:pad (caddr item))
    (:image (cadr item))
    (otherwise 0)))

; One round: the place of every label, from the sizes the items have now,
; and the items reversed, each padding sized for its place.
(defun x64-layout (items pc labels reversed)
  (if (atom items)
      (mv pc labels reversed)
    (let ((item (car items)))
      (case (car item)
        (:label
         (let ((key (cadr item)))
           (x64-layout (cdr items) pc (table-put key pc (label-hash key) 16 labels)
                       (cons item reversed))))
        (:pad
         (let ((size (low-bits (- pc) (cadr item))))
           (x64-layout (cdr items) (+ pc size) labels
                       (cons (list :pad (cadr item) size) reversed))))
        (otherwise
         (x64-layout (cdr items) (+ pc (x64-size item)) labels
                     (cons item reversed)))))))

(defun x64-jump-target (item)
  (if (eq (car item) :jmp) (cadr item) (caddr item)))

(defun x64-near (item)
  (if (eq (car item) :jmp)
      (list :jmp-near (cadr item))
    (list :j-near (cadr item) (caddr item))))

; The items in order again, from the REVERSED items of a round that ends at
; END, with every short jump that does not reach its label made near, and
; whether any was.
(defun x64-widen (reversed end labels acc changed)
  (if (atom reversed)
      (mv changed acc)
    (let* ((item (car reversed))
           (pc (- end (x64-size item))))
      (if (and (or (eq (car item) :jmp) (eq (car item) :j))
               (not (x64-signed-p
                     (- (a64-offset (x64-jump-target item) labels) (+ pc 2))
                     8)))
          (x64-widen (cdr reversed) pc labels (cons (x64-near item) acc) t)
        (x64-widen (cdr reversed) pc labels (cons item acc) changed)))))

; Rounds of the layout until no jump changes. Each round but the last
; widens a jump, so FUEL, more than the number of items, is never used up;
; if it were, the writer would reject the jump that does not reach.
(defun x64-relax (items fuel)
  (declare (xargs :measure (nfix fuel)))
  (mv-let (end labels reversed)
    (x64-layout items 0 nil nil)
    (if (zp fuel)
        (mv end labels reversed)
      (mv-let (changed widened)
        (x64-widen reversed end labels nil nil)
        (if changed
            (x64-relax widened (- fuel 1))
          (mv end labels reversed))))))

; == Writing ==

(defun x64-prepend-zeroes (left acc)
  (declare (xargs :measure (nfix left)))
  (if (zp left)
      acc
    (x64-prepend-zeroes (- left 1) (cons (code-char 0) acc))))

(defun x64-prepend-bytes (bytes acc)
  (if (atom bytes)
      acc
    (cons (code-char (car bytes)) (x64-prepend-bytes (cdr bytes) acc))))

; The displacement from NEXT to LABEL, in N bytes.
(defun x64-displacement (label next n labels)
  (let ((delta (- (a64-offset label labels) next)))
    (if (x64-signed-p delta (* 8 n))
        (x64-le delta n)
      (compiler-error "Assembly label out of reach: ~x0." label))))

; The bytes OPCODE of the instruction at PC, then in N bytes the
; displacement of LABEL from the end of the instruction, consed onto ACC.
(defun x64-emit-relative (opcode label pc n labels acc)
  (x64-prepend-bytes
   (append opcode (x64-displacement label (+ pc (len opcode) n) n labels))
   acc))

; The bytes of an item of the layout at PC, consed onto ACC. A :code item
; ends in its word, so only the other items have a third element.
(defun x64-emit (item pc labels acc)
  (let ((a (cadr item)))
    (case (car item)
      (:code (prepend-word (cddr item) a acc))
      (:quad (prepend-word a 8 acc))
      (:pad (x64-prepend-zeroes (caddr item) acc))
      (:jmp (x64-emit-relative '(#xeb) a pc 1 labels acc))
      (:jmp-near (x64-emit-relative '(#xe9) a pc 4 labels acc))
      (:j (x64-emit-relative (list (+ #x70 (x64-condition a))) (caddr item) pc 1
                             labels acc))
      (:j-near (x64-emit-relative (list #x0f (+ #x80 (x64-condition a))) (caddr item)
                                  pc 4 labels acc))
      (:call (x64-emit-relative '(#xe8) a pc 4 labels acc))
      (:lea-label
       (x64-emit-relative (list (+ #x48 (* 4 (x64-high-bit a))) #x8d
                                (+ 5 (* 8 (low-bits a 3))))
                          (caddr item) pc 4 labels acc))
      (otherwise (compiler-error "Unknown assembly item: ~x0." item)))))

; The bytes of the REVERSED items of the layout that ends at END, as
; fragments in order, as a64.lisp writes them.
(defun x64-write-chunks (reversed end labels chars buffered chunks)
  (if (atom reversed)
      (image-flush chars chunks)
    (let* ((item (car reversed))
           (bytes (x64-size item))
           (pc (- end bytes)))
      (case (car item)
        (:label
         (x64-write-chunks (cdr reversed) pc labels chars buffered chunks))
        (:image
         (x64-write-chunks (cdr reversed) pc labels nil 0
                           (image-onto (caddr item) (image-flush chars chunks))))
        (:bytes
         (let* ((text (cadr item))
                (size (length text))
                (chunks (image-padding (- bytes size) (image-flush chars chunks))))
           (x64-write-chunks (cdr reversed) pc labels nil 0
                             (if (zp size) chunks (cons text chunks)))))
        (otherwise
         (let ((chars (x64-emit item pc labels chars))
               (buffered (+ bytes buffered)))
           (if (<= 512 buffered)
               (x64-write-chunks (cdr reversed) pc labels nil 0
                                 (image-flush chars chunks))
             (x64-write-chunks (cdr reversed) pc labels chars buffered chunks))))))))

(defun x64-write (reversed end labels acc)
  (x64-write-chunks reversed end labels nil 0 acc))

; == Entry points ==

; The fuel is counted with length, which compiled code computes in a loop:
; len, computed by its definition, takes a frame of the machine stack for
; each item, and a program of millions of items would exhaust it.
(defun x64-layout-items (items)
  (x64-relax (x64-prepare items nil nil) (+ 1 (length items))))

(defun x64-assemble-image (items entry)
  (mv-let (end labels reversed)
    (x64-layout-items items)
    (mv (cons end (x64-write reversed end labels nil)) (a64-offset entry labels))))

(defun x64-assemble (items entry)
  (mv-let (image location)
    (x64-assemble-image items entry)
    (mv (image-string (cdr image)) location)))

(defun x64-bytes (items)
  (mv-let (end labels reversed)
    (x64-layout-items items)
    (image-string (x64-write reversed end labels nil))))

; The tail of ITEMS that begins with the first item that the assembler
; rejects for itself, a label defined twice included, or nil when there is
; none. A label that no item defines is taken as defined, so that a part of
; a program can be checked alone.
(defun x64-rejected-item (items seen)
  (if (atom items)
      nil
    (let ((item (car items)))
      (if (and (consp item) (eq (car item) :label))
          (let* ((key (cadr item))
                 (hash (label-hash key)))
            (if (or (not (x64-label-item-p item)) (table-get key hash 16 seen))
                items
              (x64-rejected-item (cdr items) (table-put key t hash 16 seen))))
        (if (x64-checked item)
            (x64-rejected-item (cdr items) seen)
          items)))))
