(in-package "BOYMOO-COMPILER")

(include-book "emit")

(set-verify-guards-eagerness 0)

; P9 for x86-64: MIR with homes to the assembly items of x64.lisp, as
; emit.lisp does for aarch64, whose structure this book follows and whose
; helpers that do not depend on the target it uses. After P8 with the
; registers *REGA-X64* (rega.lisp), a home (:X . R) names the x86-64
; register R, numbered as the processor encodes them: 0 rax, 1 rcx, 2 rdx,
; 3 rbx, 4 rsp, 5 rbp, 6 rsi, 7 rdi, 8 to 15 r8 to r15. Items are consed
; in reverse order onto CODE.
;
; The machine state, as on aarch64 in other registers: r15 holds the base
; of the heap, r12 the next free address for objects with a header, r13
; its limit, lowered by allocating a cons, and r14 the next free word of
; the value stack. The limit of the value stack is the word at
; [r15 - 136], and the lowest value that rsp may take in the prologue of a
; compiled function the word at [r15 - 144]. The next cons address is the
; word at [r15 - 112].
;
; The conventions of compiled functions:
;
; - The first six arguments are in rax, rdi, rsi, rdx, r8 and r9, and the
;   rest on the value stack, as on aarch64 after the eighth: a call stores
;   them from r14 upward and raises r14 over them, and the callee's
;   parameters after the sixth are the words below its value-stack frame,
;   which it removes when it returns. The result is in rax. A call keeps
;   r12 to r15 and rsp, as the machine state, and may change every other
;   register and the flags.
; - The machine stack holds, at [rsp] on entry, the return address that
;   call pushed. A function with slots of the machine stack (P8's NSPILL)
;   lowers rsp by 8 for each, and slot K is at [rsp + 8K]; it raises rsp
;   again before it returns or jumps to a function in a tail call. Nothing
;   needs rsp aligned to 16.
; - A function that calls (a :call, a :rt, or a tail call with arguments
;   on the value stack) or has slots of the machine stack checks in its
;   prologue that rsp, lowered by its frame, stays at or above the word at
;   [r15 - 144], or calls rt:deep. As on aarch64, a function on no cycle
;   of the call graph whose chains of calls take at most
;   *EMIT-UNCHECKED-BYTES* leaves the check out (X64-EMIT-UNCHECKED); the
;   bytes of a function are its frame and the return address that the call
;   of it pushed.
; - A function with slots of the value stack, or arguments that it passes
;   on the value stack, checks that r14 can rise over them: it puts the
;   address required in r11 and, when that is above the word at
;   [r15 - 136], calls rt:ensure-stack, which raises the limit, changes
;   only r11 and the flags, and never collects.
; - r11 and r10 are the scratch registers of this pass, as x16 and x17 are
;   on aarch64; P8 never assigns them. A parallel move breaks a cycle with
;   r11.
; - A shift by a register needs its count in cl: when the count is not in
;   rcx, the shift saves rcx in r10, loads the count, shifts in r11 and
;   restores rcx, so that every register but the destination keeps its
;   value.
; - Instructions of three operands are written as x86-64's two: the first
;   operand is moved into the destination's register, or into r11 when
;   the destination is a slot or is the second operand, and the operation
;   then takes the second operand from its register or its slot. An
;   addition of two registers, and of a register and an immediate, is a
;   lea.
; - rt:entry keeps rbx and rbp on the machine stack around its call of
;   the entry function (X64-EMIT-ENTRY-ADAPTER).
;
; Flags. MIR keeps the conditions of aarch64, of the flags of the
; instruction that set them: :cmp, :cmpi and :cmni with an immediate above
; 0 are written as x86-64's cmp (:cmni A N as cmp A, -N), after which
; x86-64's carry flag is the borrow, the opposite of aarch64's carry, so
; that :hs, :lo, :hi and :ls become :ae, :b, :a and :be; :cmn is written
; as add, :tst as test, and :cmni A 0 as cmp A, 0, after each of which the
; carry flag is aarch64's, so that :hs is :b and :lo is :ae (:hi and :ls
; do not occur after them). The other conditions are the same after
; either (X64-EMIT-CONDITION). On aarch64 only the comparisons change the
; flags; on x86-64 most arithmetic changes them too, and MIR may keep the
; flags of a comparison across arithmetic until a later :csel, :cset or
; :bc reads them. When an instruction that changes the flags comes while
; they are still to be read, the condition that the next reader reads is
; saved first, as 1 or 0, in the word at [rsp - 8], below the machine
; stack in use, and each reader after it compares that word with 0 and
; reads :ne; a reader of another condition stops the compiler. No call
; comes between, and nothing else writes below rsp: the program installs
; no handler of signals. A subtraction of the values that the last :cmp
; compared needs no saving, since x86-64's sub sets the flags as its cmp
; did.
;
; The inline cons is the routine's own fast path, as on aarch64, with r13
; in place of x26, r12 of x27 and r15 of x28: when r13 - r12 leaves 16
; bytes, the next cons address and r13 go down by 16, and the two data,
; in rax and rdi or in their own registers, are stored there.

(defun x64-emit-items (items code)
  (reverse-onto items code))

; The registers that every routine of the runtime may change (the
; volatile set, with the flags): rax, rcx, rdx, rsi, rdi and r8 to r11.
(defconst *x64-emit-volatile-registers* '(0 1 2 6 7 8 9 10 11))

; The x86-64 table of the runtime's routines: what each routine of
; *QIR-ROUTINES* (qir.lisp) may change apart from its result, which is in
; rax. Every routine is taken to change the whole volatile set and the
; flags; one that allocates (QIR-ROUTINE-ALLOCATES-P) also changes r12,
; r13 and the limit of the value stack at [r15 - 136]. Every routine that
; returns keeps rbx, rbp, r14, r15 and rsp, so P8 (*REGA-X64*) keeps a
; register live across a call of a routine only in rbx or rbp. A label
; outside the table gives NIL, and a call of it stops the compiler.
(defun x64-emit-routine-changes (label)
  (cond ((not (qir-routine label)) nil)
        ((qir-routine-allocates-p label) (append *x64-emit-volatile-registers* '(12 13 :stack-limit)))
        (t *x64-emit-volatile-registers*)))

; A memory operand: slot K of the machine stack, a word of the value
; stack at r14 + OFF, and a word at r15 + OFF.
(defun x64-emit-slot (k)
  (list :m 4 (* 8 k)))

(defun x64-emit-vstack (off)
  (list :m 14 off))

(defun x64-emit-state (off)
  (list :m 15 off))

; A home as an operand: its register or its slot.
(defun x64-emit-place (h)
  (if (eq (car h) :x) (cdr h) (x64-emit-slot (cdr h))))

; Whether the word W, from 0 to 2^64 - 1, is a signed 32-bit immediate
; once sign-extended, and that immediate.
(defun x64-emit-simm32-p (w)
  (let ((u (isel-word w)))
    (or (< u 2147483648) (<= 18446744071562067968 u))))

(defun x64-emit-simm32 (w)
  (let ((u (isel-word w)))
    (if (< u 2147483648) u (- u 18446744073709551616))))

; The home H into the register R.
(defun x64-emit-into (r h code)
  (case (car h)
    (:x (if (equal (cdr h) r) code (cons (list :mov r (cdr h)) code)))
    (:m (cons (list :mov r (x64-emit-slot (cdr h))) code))
    (otherwise (cons (list :mov r (list :i (isel-word (cdr h)))) code))))

; The register R into the home H.
(defun x64-emit-from (h r code)
  (case (car h)
    (:x (if (equal (cdr h) r) code (cons (list :mov (cdr h) r) code)))
    (:m (cons (list :mov (x64-emit-slot (cdr h)) r) code))
    (otherwise code)))

; A source operand in a register: its own, or SCRATCH loaded from its
; slot or with its constant.
(defun x64-emit-src (h scratch code)
  (if (eq (car h) :x)
      (mv (cdr h) code)
    (mv scratch (x64-emit-into scratch h code))))

; The register in which an instruction computes the home H: its own, or
; r11 for a slot.
(defun x64-emit-dst (h)
  (if (eq (car h) :x) (cdr h) 11))

(defun x64-emit-store-dst (h code)
  (if (eq (car h) :m)
      (cons (list :mov (x64-emit-slot (cdr h)) 11) code)
    code))

; The home H := S, a home or a constant, by moves that keep the flags.
(defun x64-emit-move (h s code)
  (cond ((eq (car h) :x) (x64-emit-into (cdr h) s code))
        ((eq (car s) :x) (x64-emit-from h (cdr s) code))
        ((and (eq (car s) :k) (x64-emit-simm32-p (cdr s)))
         (cons (list :mov (x64-emit-slot (cdr h)) (list :i (x64-emit-simm32 (cdr s)))) code))
        ((equal h s) code)
        (t (x64-emit-from h 11 (x64-emit-into 11 s code)))))

; Parallel moves between registers, a list of (DEST . SOURCE), with r11
; to break a cycle.
(defun x64-emit-reg-moves (moves code fuel)
  (declare (xargs :measure (nfix fuel)))
  (let ((moves (emit-drop-self moves)))
    (cond ((atom moves) code)
          ((zp fuel) (compiler-error "Parallel move did not finish: ~x0." moves))
          (t
           (let ((free (abi-free-copy moves moves)))
             (if free
                 (x64-emit-reg-moves (abi-remove-copy free moves)
                                     (cons (list :mov (car free) (cdr free)) code) (- fuel 1))
               (let ((d (caar moves)))
                 (x64-emit-reg-moves (abi-replace-source d 11 moves)
                                     (cons (list :mov 11 d) code) (- fuel 1)))))))))

; The registers of the first six arguments and parameters.
(defconst *x64-emit-argument-registers* '(0 7 6 2 8 9))

(defun x64-emit-nthcdr6 (args)
  (nthcdr 6 args))

; The moves of operands ARGS into the argument registers REGS.
(defun x64-emit-arg-reg-moves (args regs acc)
  (cond ((or (atom args) (atom regs)) acc)
        ((and (eq (car (car args)) :x) (not (equal (cdr (car args)) (car regs))))
         (x64-emit-arg-reg-moves (cdr args) (cdr regs) (cons (cons (car regs) (cdr (car args))) acc)))
        (t (x64-emit-arg-reg-moves (cdr args) (cdr regs) acc))))

(defun x64-emit-arg-other-moves (args regs code)
  (cond ((or (atom args) (atom regs)) code)
        ((eq (car (car args)) :x) (x64-emit-arg-other-moves (cdr args) (cdr regs) code))
        (t (x64-emit-arg-other-moves (cdr args) (cdr regs)
                                     (x64-emit-into (car regs) (car args) code)))))

(defun x64-emit-arg-moves (args code)
  (let ((moves (x64-emit-arg-reg-moves args *x64-emit-argument-registers* nil)))
    (x64-emit-arg-other-moves args *x64-emit-argument-registers*
                              (x64-emit-reg-moves moves code (+ 2 (* 2 (len moves)))))))

; The arguments after the sixth, stored from r14 upward.
(defun x64-emit-stack-args (args j code)
  (if (atom args)
      code
    (x64-emit-stack-args (cdr args) (+ j 1)
                         (if (and (eq (car (car args)) :k) (x64-emit-simm32-p (cdr (car args))))
                             (cons (list :mov (x64-emit-vstack (* 8 j))
                                         (list :i (x64-emit-simm32 (cdr (car args)))))
                                   code)
                           (mv-let (r code)
                             (x64-emit-src (car args) 11 code)
                             (cons (list :mov (x64-emit-vstack (* 8 j)) r) code))))))

; r14 := r14 + N, by lea, which keeps the flags.
(defun x64-emit-raise-r14 (n code)
  (if (equal n 0)
      code
    (cons (list :lea 14 (x64-emit-vstack n)) code)))

; An operand in a register or in memory: the register of the home H, its
; slot, or SCRATCH loaded with its constant.
(defun x64-emit-operand (h scratch code)
  (case (car h)
    (:x (mv (cdr h) code))
    (:m (mv (x64-emit-slot (cdr h)) code))
    (otherwise (mv scratch (x64-emit-into scratch h code)))))

; Two operands A and B of one instruction, of which at most one may be in
; memory: A goes into r11 when both are slots.
(defun x64-emit-pair (a b code)
  (mv-let (ob code)
    (x64-emit-operand b 10 code)
    (if (and (consp ob) (not (eq (car a) :x)))
        (mv-let (ra code)
          (x64-emit-src a 11 code)
          (mv ra ob code))
      (mv-let (oa code)
        (x64-emit-operand a 11 code)
        (mv oa ob code)))))

; Whether an integer is a signed 32-bit displacement or immediate.
(defun x64-emit-signed32-p (n)
  (and (integerp n) (<= -2147483648 n) (< n 2147483648)))

; The conditions. FLAGS says what the flags hold: (:SUB) after a
; comparison written as cmp, (:ADD) after one written as add, test, or
; cmp with 0 for :cmni (see the header); (:BOOL . C) after the word at
; [rsp - 8], 1 exactly when the MIR condition C held, was compared with 0;
; (:SAVED . C) when the flags were changed after C was saved in that word;
; NIL when no comparison of the block set them.

(defun x64-emit-negate (c)
  (case c
    (:o :no) (:no :o) (:b :ae) (:ae :b) (:e :ne) (:ne :e) (:be :a) (:a :be)
    (:s :ns) (:ns :s) (:l :ge) (:ge :l) (:le :g) (:g :le) (otherwise c)))

; The x86-64 condition of the MIR condition C with the flags FLAGS.
(defun x64-emit-condition (c flags)
  (let ((kind (car flags)))
    (cond ((eq kind :bool)
           (if (equal c (cdr flags))
               :ne
             (compiler-error "A condition other than the one saved is read: ~x0." c)))
          ((not (member kind '(:sub :add)))
           (compiler-error "The flags are read with no comparison before: ~x0." c))
          (t
           (case c
             (:eq :e) (:ne :ne) (:mi :s) (:pl :ns) (:vs :o) (:vc :no)
             (:ge :ge) (:lt :l) (:gt :g) (:le :le)
             (:hs (if (eq kind :sub) :ae :b))
             (:lo (if (eq kind :sub) :b :ae))
             (:hi (if (eq kind :sub) :a
                    (compiler-error "No x86-64 condition is :hi after an addition: ~x0." c)))
             (:ls (if (eq kind :sub) :be
                    (compiler-error "No x86-64 condition is :ls after an addition: ~x0." c)))
             (otherwise (compiler-error "Unknown MIR condition: ~x0." c)))))))

; The word that keeps a saved condition.
(defun x64-emit-saved-word ()
  (list :m 4 -8))

; Whether the x86-64 code of a MIR instruction changes the flags, and
; whether the instruction reads or sets them.
(defun x64-emit-changes-flags-p (inst)
  (case (car inst)
    ((:mov :li :ld :ldb :vld :vst :cset :csel) nil)
    (:rri (not (member (cadr inst) '(:add :sub))))
    (:rrr (not (eq (cadr inst) :add-reg)))
    (otherwise t)))

(defun x64-emit-reads-flags-p (inst)
  (member (car inst) '(:cset :csel)))

(defun x64-emit-sets-flags-p (inst)
  (member (car inst) '(:cmp :cmn :cmpi :cmni :tst)))

; The values of homes within a block. KNOWN is a list of (H . W): the
; home H holds the word W, which :li put there. The value of a home is
; (:K . W) when it is known to hold W, else the home itself.
(defun x64-emit-value (h known)
  (let ((entry (assoc-equal h known)))
    (if entry (cons :k (cdr entry)) h)))

(defun x64-emit-forget (h known)
  (cond ((atom known) nil)
        ((equal (caar known) h) (x64-emit-forget h (cdr known)))
        (t (cons (car known) (x64-emit-forget h (cdr known))))))

(defun x64-emit-known-after (inst known)
  (cond ((member (car inst) '(:call :rt)) nil)
        ((eq (car inst) :li)
         (cons (cons (cadr inst) (isel-word (caddr inst))) (x64-emit-forget (cadr inst) known)))
        ((mir-dest inst) (x64-emit-forget (mir-dest inst) known))
        (t known)))

(defun x64-emit-known-after-all (insts known)
  (if (atom insts)
      known
    (x64-emit-known-after-all (cdr insts) (x64-emit-known-after (car insts) known))))

; The flags after an instruction writes the home D: a value of the
; comparison's operands that is the home D is no longer known.
(defun x64-emit-unknown (v d)
  (if (equal v d) nil v))

(defun x64-emit-flags-after-write (flags d)
  (if (and d (eq (car flags) :sub) (consp (cdr flags)))
      (list :sub (x64-emit-unknown (cadr flags) d) (x64-emit-unknown (caddr flags) d))
    flags))

; Whether INST is a subtraction of the values that the comparison of
; FLAGS compared, so that x86-64's sub sets the same flags as its cmp.
(defun x64-emit-same-subtraction-p (inst flags known)
  (and (eq (car inst) :rrr) (eq (cadr inst) :sub-reg) (eq (car flags) :sub)
       (consp (cdr flags)) (cadr flags) (caddr flags)
       (equal (x64-emit-value (cadddr inst) known) (cadr flags))
       (equal (x64-emit-value (car (cddddr inst)) known) (caddr flags))))

; The state of the flags after a comparison.
; After :cmp A B, the flags are (:SUB VA VB), VA and VB the values of A
; and B (X64-EMIT-VALUE), so that a subtraction of the same values later,
; whose sub sets the same flags, need not save them.
(defun x64-emit-setter-flags (inst known)
  (cond ((or (eq (car inst) :cmn) (eq (car inst) :tst)
             (and (eq (car inst) :cmni) (equal (caddr inst) 0)))
         (list :add))
        ((eq (car inst) :cmp)
         (list :sub (x64-emit-value (cadr inst) known) (x64-emit-value (caddr inst) known)))
        (t (list :sub))))

; For the instructions of a block in reverse, RINSTS, and LIVE, whether the
; flags are read after the last of them: whether the flags are read after
; each instruction, in order, before another comparison sets them.
(defun x64-emit-flag-lives (rinsts live acc)
  (if (atom rinsts)
      acc
    (let ((inst (car rinsts)))
      (x64-emit-flag-lives (cdr rinsts)
                           (cond ((x64-emit-reads-flags-p inst) t)
                                 ((x64-emit-sets-flags-p inst) nil)
                                 (t live))
                           (cons live acc)))))

; The MIR condition that the next reader of the flags reads, among INSTS
; and the terminator TERM.
(defun x64-emit-next-condition (insts term)
  (cond ((atom insts) (if (eq (car term) :bc) (cadr term) nil))
        ((eq (car (car insts)) :cset) (caddr (car insts)))
        ((eq (car (car insts)) :csel) (car (cddddr (car insts))))
        (t (x64-emit-next-condition (cdr insts) term))))

; The saving of the condition C before an instruction that changes the
; flags, and the comparison of the saved word with 0 before a reader.
(defun x64-emit-save-condition (c flags code)
  (x64-emit-items (list (list :set (x64-emit-condition c flags) 11)
                        (list :mov (x64-emit-saved-word) 11))
                  code))

(defun x64-emit-restore-condition (code)
  (cons (list :cmp (x64-emit-saved-word) '(:i 0)) code))

; Instructions of three operands.

(defun x64-emit-rrr-op (op)
  (case op
    (:add-reg :add) (:sub-reg :sub) (:mul :imul) (:and-reg :and) (:orr-reg :or)
    (:eor-reg :xor) (:lslv :shl) (:lsrv :shr) (:asrv :sar)
    (otherwise (compiler-error "Unknown MIR operation: ~x0." op))))

(defun x64-emit-commutative-p (op)
  (member op '(:add-reg :mul :and-reg :orr-reg :eor-reg)))

; D := A shifted by B, XOP one of :shl, :shr and :sar. The count must be
; in cl. When B is not rcx, rcx is saved in r10 and restored, unless D is
; rcx; the value shifts in r11, as A is read before rcx changes.
(defun x64-emit-shift-reg (xop d a b code)
  (if (equal b '(:x . 1))
      (let ((r (if (and (eq (car d) :x) (not (equal (cdr d) 1))) (cdr d) 11)))
        (x64-emit-from d r (cons (list xop r :cl) (x64-emit-into r a code))))
    (let* ((save (not (equal d '(:x . 1))))
           (code (x64-emit-into 11 a code))
           (code (if save (cons '(:mov 10 1) code) code))
           (code (x64-emit-into 1 b code))
           (code (cons (list xop 11 :cl) code))
           (code (if save (cons '(:mov 1 10) code) code)))
      (x64-emit-from d 11 code))))

; D := A OP B. An addition is a lea, which keeps the flags. Otherwise A
; is moved into the register of D, or of B when OP is commutative and D
; is B, or into r11 when D is a slot or is B; the operation takes B from
; its register or its slot.
(defun x64-emit-rrr (op d a b code)
  (cond ((eq op :add-reg)
         (mv-let (ra code)
           (x64-emit-src a 11 code)
           (mv-let (rb code)
             (x64-emit-src b 10 code)
             (x64-emit-store-dst d (cons (list :lea (x64-emit-dst d) (list :m ra rb 1 0)) code)))))
        ((member op '(:lslv :lsrv :asrv)) (x64-emit-shift-reg (x64-emit-rrr-op op) d a b code))
        (t
         (let* ((onto-b (and (eq (car d) :x) (equal d b) (not (equal d a))))
                (swap (and onto-b (x64-emit-commutative-p op)))
                (first (if swap b a))
                (second (if swap a b))
                (r (if (and (eq (car d) :x) (or (not onto-b) swap)) (cdr d) 11))
                (code (x64-emit-into r first code)))
           (mv-let (o code)
             (x64-emit-operand second 10 code)
             (x64-emit-from d r (cons (list (x64-emit-rrr-op op) r o) code)))))))

; D := A OP N, for the immediate forms of MIR.
(defun x64-emit-rri (op d a n code)
  (let ((r (x64-emit-dst d)))
    (case op
      ((:add :sub)
       (if (equal n 0)
           (x64-emit-move d a code)
         (mv-let (ra code)
           (x64-emit-src a 11 code)
           (x64-emit-store-dst d (cons (list :lea r (list :m ra (if (eq op :add) n (- n)))) code)))))
      ((:lsl :lsr :asr)
       (x64-emit-store-dst d (cons (list (case op (:lsl :shl) (:lsr :shr) (otherwise :sar))
                                         r (list :i n))
                                   (x64-emit-into r a code))))
      (:and-mask
       (x64-emit-store-dst
        d
        (cond ((zp n) (cons (list :mov r '(:i 0)) code))
              ((< n 32) (cons (list :and r (list :i (- (ash 1 n) 1))) (x64-emit-into r a code)))
              ((equal n 32)
               (mv-let (o code)
                 (x64-emit-operand a 10 code)
                 (cons (list :movzx32 r o) code)))
              ((< n 64)
               (x64-emit-items (list (list :shl r (list :i (- 64 n))) (list :shr r (list :i (- 64 n))))
                               (x64-emit-into r a code)))
              (t (x64-emit-into r a code)))))
      (otherwise (compiler-error "Unknown MIR operation: ~x0." op)))))

; The comparisons: the flags of A - B, A + B, and A and the mask of the
; low N bits.
(defun x64-emit-compare (inst code)
  (let ((a (cadr inst)))
    (case (car inst)
      (:cmp
       (mv-let (oa ob code)
         (x64-emit-pair a (caddr inst) code)
         (cons (list :cmp oa ob) code)))
      (:cmn
       (mv-let (ob code)
         (x64-emit-operand (caddr inst) 10 code)
         (cons (list :add 11 ob) (x64-emit-into 11 a code))))
      ((:cmpi :cmni)
       (mv-let (oa code)
         (x64-emit-operand a 11 code)
         (cons (list :cmp oa (list :i (if (eq (car inst) :cmpi) (caddr inst) (- (caddr inst)))))
               code)))
      (otherwise
       (let ((n (caddr inst)))
         (mv-let (oa code)
           (x64-emit-operand a 11 code)
           (if (< n 32)
               (cons (list :test oa (list :i (- (ash 1 n) 1))) code)
             (x64-emit-items (list (list :mov 10 (list :i (if (< n 64) (- (ash 1 n) 1) -1)))
                                   (list :test oa 10))
                             code))))))))

; D := A if C holds, else B. A or B may be the constant 0. A register
; that D already holds is not moved; the constant 0 is moved by mov,
; which keeps the flags.
(defun x64-emit-zero-p (h)
  (and (eq (car h) :k) (equal (isel-word (cdr h)) 0)))

(defun x64-emit-cmov (c r h code)
  (if (x64-emit-zero-p h)
      (x64-emit-items (list '(:mov 10 (:i 0)) (list :cmov c r 10)) code)
    (mv-let (o code)
      (x64-emit-operand h 10 code)
      (cons (list :cmov c r o) code))))

(defun x64-emit-csel (d a b c code)
  (let ((r (x64-emit-dst d)))
    (x64-emit-store-dst
     d
     (cond ((and (x64-emit-zero-p a) (x64-emit-zero-p b)) (cons (list :mov r '(:i 0)) code))
           ((and (eq (car d) :x) (equal d a)) (x64-emit-cmov (x64-emit-negate c) r b code))
           ((and (eq (car d) :x) (equal d b)) (x64-emit-cmov c r a code))
           (t (x64-emit-cmov c r a (x64-emit-into r b code)))))))

; A load of the word or byte at r15 + the register of A + N into D.
(defun x64-emit-load (byte d a n code)
  (mv-let (ra code)
    (x64-emit-src a 11 code)
    (let ((r (x64-emit-dst d))
          (op (if byte :movzx8 :mov)))
      (x64-emit-store-dst
       d
       (if (x64-emit-signed32-p n)
           (cons (list op r (list :m 15 ra 1 n)) code)
         (x64-emit-items (list (list :mov 10 (list :i n)) (list :lea 10 (list :m ra 10 1 0))
                               (list op r (list :m 15 10 1 0)))
                         code))))))

; The function's frame, as the emitter needs it: EMIT-CTX of emit.lisp,
; with FRAME the bytes of the machine frame (8 for each slot), CALLS when
; the function calls, and WRAP always NIL.
(defun x64-emit-stack-params (ctx)
  (let ((n (ectx-nparams ctx)))
    (if (< 6 n) (- n 6) 0)))

; The fast path of CONS, with its two data in rax and rdi, as the
; runtime's prim:COMMON-LISP::CONS has it: when r13 - r12 leaves 16
; bytes, the next cons address, kept at [r15 - 112], and r13 go down by
; 16, and the cons is written there; otherwise the routine is called, at
; SLOW. The datum is left in rax.
(defun x64-emit-cons-check (slow)
  (list '(:mov 11 13) '(:sub 11 12) '(:cmp 11 (:i 16)) (list :j :b slow)
        '(:mov 10 (:m 15 -112)) '(:sub 10 (:i 16)) '(:mov (:m 15 -112) 10) '(:sub 13 (:i 16))))

(defun x64-emit-cons-fast (slow done)
  (append (x64-emit-cons-check slow)
          (list '(:mov (:m 10 0) 0) '(:mov (:m 10 8) 7) '(:mov 0 10) '(:sub 0 15)
                (list :label done))))

; A cons whose two arguments are in registers writes them from there,
; and its result straight into its home; its slow path moves them into
; rax and rdi and moves the result from rax.
(defun x64-emit-cons-direct (inst slow done code)
  (let* ((args (caddr inst))
         (d (cadddr inst))
         (code (x64-emit-items (append (x64-emit-cons-check slow)
                                       (list (list :mov '(:m 10 0) (cdr (car args)))
                                             (list :mov '(:m 10 8) (cdr (cadr args)))))
                               code))
         (code (if d
                   (x64-emit-store-dst d (x64-emit-items (list (list :mov (x64-emit-dst d) 10)
                                                               (list :sub (x64-emit-dst d) 15))
                                                         code))
                 code)))
    (cons (list :label done) code)))

; One instruction, with the flags FLAGS.
(defun x64-emit-inst (inst ctx where flags code)
  (case (car inst)
    (:mov (x64-emit-move (cadr inst) (caddr inst) code))
    (:li (x64-emit-move (cadr inst) (cons :k (caddr inst)) code))
    (:rrr (x64-emit-rrr (cadr inst) (caddr inst) (cadddr inst) (car (cddddr inst)) code))
    (:rri (x64-emit-rri (cadr inst) (caddr inst) (cadddr inst) (car (cddddr inst)) code))
    ((:cmp :cmn :cmpi :cmni :tst) (x64-emit-compare inst code))
    (:cset
     (let ((d (cadr inst)))
       (x64-emit-store-dst d (cons (list :set (x64-emit-condition (caddr inst) flags) (x64-emit-dst d))
                                   code))))
    (:csel
     (x64-emit-csel (cadr inst) (caddr inst) (cadddr inst)
                    (x64-emit-condition (car (cddddr inst)) flags) code))
    ((:ld :ldb) (x64-emit-load (eq (car inst) :ldb) (cadr inst) (caddr inst) (cadddr inst) code))
    (:vld
     (let ((d (cadr inst)))
       (x64-emit-store-dst d (cons (list :mov (x64-emit-dst d)
                                         (x64-emit-vstack (emit-slot-address ctx (caddr inst))))
                                   code))))
    (:vst
     (mv-let (r code)
       (x64-emit-src (cadr inst) 11 code)
       (cons (list :mov (x64-emit-vstack (emit-slot-address ctx (caddr inst))) r) code)))
    (:call
     (let* ((args (caddr inst))
            (more (x64-emit-nthcdr6 args))
            (code (x64-emit-stack-args more 0 code))
            (code (x64-emit-raise-r14 (* 8 (len more)) code))
            (code (x64-emit-arg-moves args code))
            (code (cons (list :call (list :fn (cadr inst))) code)))
       (if (cadddr inst) (x64-emit-from (cadddr inst) 0 code) code)))
    (:rt
     (cond
      ((not (x64-emit-routine-changes (cadr inst)))
       (compiler-error "A routine outside the table of the runtime's routines: ~x0." (cadr inst)))
      ((and (emit-cons-p inst) (emit-cons-direct-p inst))
       (x64-emit-cons-direct inst (emit-cons-label ctx where :slow)
                             (emit-cons-label ctx where :done) code))
      (t
       (let* ((code (x64-emit-arg-moves (caddr inst) code))
              (code (if (emit-cons-p inst)
                        (x64-emit-items (x64-emit-cons-fast (emit-cons-label ctx where :slow)
                                                            (emit-cons-label ctx where :done))
                                        code)
                      (cons (list :call (cadr inst)) code))))
         (if (cadddr inst) (x64-emit-from (cadddr inst) 0 code) code)))))
    (otherwise (compiler-error "Unknown MIR instruction: ~x0." inst))))

; One instruction with the flags around it: the condition that is still
; to be read is saved before an instruction that changes the flags, and
; compared with 0 again before a reader. LIVE is whether the flags are
; read after INST; REST and TERM follow it; KNOWN gives the values of
; homes before it. Gives the state after it, and the code.
(defun x64-emit-flagged (inst rest term live ctx where flags known code)
  (let* ((kind (car flags))
         (same (x64-emit-same-subtraction-p inst flags known))
         (save (and live (x64-emit-changes-flags-p inst) (not (x64-emit-sets-flags-p inst))
                    (not same) (member kind '(:sub :add :bool))))
         (c (and save (x64-emit-next-condition rest term)))
         (code (if save (x64-emit-save-condition c flags code) code))
         (flags (if save (cons :saved c) flags))
         (restore (and (x64-emit-reads-flags-p inst) (eq (car flags) :saved)))
         (code (if restore (x64-emit-restore-condition code) code))
         (flags (if restore (cons :bool (cdr flags)) flags)))
    (cond ((and live (member (car inst) '(:call :rt)))
           (mv nil (compiler-error "The flags are read after a call: ~x0." inst)))
          ((x64-emit-sets-flags-p inst)
           (mv (x64-emit-setter-flags inst known) (x64-emit-inst inst ctx where flags code)))
          ((and (x64-emit-changes-flags-p inst) (not same) (not (eq (car flags) :saved)))
           (mv nil (x64-emit-inst inst ctx where flags code)))
          (t (mv (x64-emit-flags-after-write flags (mir-dest inst))
                 (x64-emit-inst inst ctx where flags code))))))

; A cons group: stores to the value stack, then a cons, then loads from
; it, as in emit.lisp. When no stored or loaded home is rax or rdi, which
; the cons's arguments and result use, and no loaded home is that of the
; cons's result, the stores and loads are made only on the slow path.
(defun x64-emit-cons-group (insts)
  (mv-let (stores rest)
    (emit-leading insts :vst nil)
    (if (and (consp rest) (emit-cons-p (car rest)))
        (mv-let (loads after)
          (emit-leading (cdr rest) :vld nil)
          (declare (ignore after))
          (let ((avoid (list (cons :x 0) (cons :x 7) (cadddr (car rest)))))
            (if (and (emit-homes-clear-p (emit-seconds stores) (list (cons :x 0) (cons :x 7)))
                     (emit-homes-clear-p (emit-seconds loads) avoid))
                (list stores (car rest) loads)
              nil)))
      nil)))

; The instructions of a block, with LIVES saying for each whether the
; flags are read after it, and TERM its terminator. Gives the state of
; the flags at the end, and the code. FUEL bounds the number of steps,
; each of which takes at least one instruction.
(defun x64-emit-insts-fuel (insts lives term ctx label i flags known code fuel)
  (declare (xargs :measure (nfix fuel)))
  (if (or (atom insts) (zp fuel))
      (mv flags code)
    (let ((group (x64-emit-cons-group insts)))
      (if group
          (let ((n (+ (len (car group)) 1 (len (caddr group)))))
            (mv-let (flags code)
              (x64-emit-flagged (cadr group) (nthcdr n insts) term
                                (car (nthcdr (len (car group)) lives))
                                ctx (cons label i) flags known code)
              (x64-emit-insts-fuel (nthcdr n insts) (nthcdr n lives) term ctx label (+ i n) flags
                                   (x64-emit-known-after-all (caddr group) nil) code (- fuel 1))))
        (mv-let (flags code)
          (x64-emit-flagged (car insts) (cdr insts) term (car lives) ctx (cons label i) flags known
                            code)
          (x64-emit-insts-fuel (cdr insts) (cdr lives) term ctx label (+ i 1) flags
                               (x64-emit-known-after (car insts) known) code (- fuel 1)))))))

(defun x64-emit-insts (insts term ctx label code)
  (x64-emit-insts-fuel insts (x64-emit-flag-lives (reverse-onto insts nil) (eq (car term) :bc) nil)
                       term ctx label 0 nil nil code (len insts)))

; Instructions that neither read nor change the flags, the stores and
; loads of a cons group on its slow path.
(defun x64-emit-plain-insts (insts ctx label i code)
  (if (atom insts)
      code
    (x64-emit-plain-insts (cdr insts) ctx label (+ i 1)
                          (x64-emit-inst (car insts) ctx (cons label i) nil code))))

; The slow paths of the conses of a block, after the code of the
; function: each makes the stores of its group, calls the routine, makes
; the loads and goes back.
(defun x64-emit-cons-slow-call (inst code)
  (cons '(:call "prim:COMMON-LISP::CONS")
        (if (emit-cons-direct-p inst) (x64-emit-arg-moves (caddr inst) code) code)))

(defun x64-emit-cons-slow-result (inst code)
  (if (and (emit-cons-direct-p inst) (cadddr inst))
      (x64-emit-from (cadddr inst) 0 code)
    code))

(defun x64-emit-cons-stubs-fuel (insts ctx label i code fuel)
  (declare (xargs :measure (nfix fuel)))
  (if (or (atom insts) (zp fuel))
      code
    (let ((group (x64-emit-cons-group insts)))
      (if group
          (let ((n (+ (len (car group)) 1 (len (caddr group))))
                (where (cons label i)))
            (x64-emit-cons-stubs-fuel
             (nthcdr n insts) ctx label (+ i n)
             (cons (list :jmp (emit-cons-label ctx where :done))
                   (x64-emit-cons-slow-result
                    (cadr group)
                    (x64-emit-plain-insts (caddr group) ctx label (+ i n)
                                          (x64-emit-cons-slow-call
                                           (cadr group)
                                           (x64-emit-plain-insts
                                            (car group) ctx label i
                                            (cons (list :label (emit-cons-label ctx where :slow))
                                                  code))))))
             (- fuel 1)))
        (x64-emit-cons-stubs-fuel
         (cdr insts) ctx label (+ i 1)
         (if (emit-cons-p (car insts))
             (cons (list :jmp (emit-cons-label ctx (cons label i) :done))
                   (x64-emit-cons-slow-result
                    (car insts)
                    (x64-emit-cons-slow-call
                     (car insts)
                     (cons (list :label (emit-cons-label ctx (cons label i) :slow)) code))))
           code)
         (- fuel 1))))))

(defun x64-emit-blocks-stubs (blocks ctx code)
  (if (atom blocks)
      code
    (x64-emit-blocks-stubs (cdr blocks) ctx
                           (x64-emit-cons-stubs-fuel (cadr (car blocks)) ctx (car (car blocks)) 0
                                                     code (len (cadr (car blocks)))))))

; The value-stack frame and the machine frame are removed: r14 goes down
; by DOWN, a negative number of bytes, and rsp up by the frame.
(defun x64-emit-leave (ctx down code)
  (let ((code (x64-emit-raise-r14 down code))
        (frame (ectx-frame ctx)))
    (if (zp frame)
        code
      (cons (list :lea 4 (list :m 4 frame)) code))))

; The arguments of a tail call after the sixth, from r14 upward, copied
; down to the place of the caller's own, OWN bytes below r14.
(defun x64-emit-down-args (m j own code)
  (declare (xargs :measure (nfix (- m j))))
  (if (or (not (natp j)) (not (natp m)) (<= m j))
      code
    (x64-emit-down-args m (+ j 1) own
                        (x64-emit-items (list (list :mov 11 (x64-emit-vstack (* 8 j)))
                                              (list :mov (x64-emit-vstack (+ own (* 8 j))) 11))
                                        code))))

; A conditional jump to L1 when the x86-64 condition C holds, else to L0,
; with NEXT the label of the next block.
(defun x64-emit-branch (c l1 l0 ctx next code)
  (cond ((equal l0 next) (cons (list :j c (emit-block-label ctx l1)) code))
        ((equal l1 next) (cons (list :j (x64-emit-negate c) (emit-block-label ctx l0)) code))
        (t (x64-emit-items (list (list :j c (emit-block-label ctx l1))
                                 (list :jmp (emit-block-label ctx l0)))
                           code))))

(defun x64-emit-term (term ctx next flags code)
  (let ((own (* -8 (+ (ectx-nslots ctx) (x64-emit-stack-params ctx)))))
    (case (car term)
      (:b (if (equal (cadr term) next)
              code
            (cons (list :jmp (emit-block-label ctx (cadr term))) code)))
      (:bc
       (let* ((saved (eq (car flags) :saved))
              (code (if saved (x64-emit-restore-condition code) code))
              (flags (if saved (cons :bool (cdr flags)) flags)))
         (x64-emit-branch (x64-emit-condition (cadr term) flags) (caddr term) (cadddr term)
                          ctx next code)))
      (:cbnz
       (let ((a (cadr term)))
         (x64-emit-branch :ne (caddr term) (cadddr term) ctx next
                          (if (eq (car a) :x)
                              (cons (list :test (cdr a) (cdr a)) code)
                            (mv-let (o code)
                              (x64-emit-operand a 11 code)
                              (cons (list :cmp o '(:i 0)) code))))))
      (:tbnz
       (mv-let (o code)
         (x64-emit-operand (cadr term) 11 code)
         (x64-emit-branch :b (cadddr term) (car (cddddr term)) ctx next
                          (cons (list :bt o (list :i (caddr term))) code))))
      (:ret
       (cons '(:ret) (x64-emit-leave ctx own (x64-emit-into 0 (cadr term) code))))
      (:tail
       (let* ((args (caddr term))
              (more (x64-emit-nthcdr6 args))
              (m (len more))
              (code (x64-emit-stack-args more 0 code))
              (code (x64-emit-arg-moves args code))
              (code (if (consp more) (x64-emit-down-args m 0 own code) code)))
         (cons (list :jmp (list :fn (cadr term)))
               (x64-emit-leave ctx (+ own (* 8 m)) code))))
      (:undef
       (cons '(:call "rt:undefined") (x64-emit-into 0 (cons :k (cadr term)) code)))
      (otherwise (compiler-error "Unknown MIR terminator: ~x0." term)))))

(defun x64-emit-blocks (blocks ctx code)
  (if (atom blocks)
      code
    (let ((b (car blocks)))
      (mv-let (flags code)
        (x64-emit-insts (cadr b) (caddr b) ctx (car b)
                        (cons (list :label (emit-block-label ctx (car b))) code))
        (x64-emit-blocks (cdr blocks) ctx
                         (x64-emit-term (caddr b) ctx (if (consp (cdr blocks)) (car (cadr blocks)) nil)
                                        flags code))))))

; The facts about a function's calls: whether it calls, and the most
; arguments it passes on the value stack.
(defun x64-emit-calls-insts (insts calls most)
  (if (atom insts)
      (mv calls most)
    (let ((inst (car insts)))
      (case (car inst)
        (:call (x64-emit-calls-insts (cdr insts) t
                                     (let ((m (len (x64-emit-nthcdr6 (caddr inst)))))
                                       (if (< most m) m most))))
        (:rt (x64-emit-calls-insts (cdr insts) t most))
        (otherwise (x64-emit-calls-insts (cdr insts) calls most))))))

(defun x64-emit-calls (blocks calls most)
  (if (atom blocks)
      (mv calls most)
    (mv-let (calls most)
      (x64-emit-calls-insts (cadr (car blocks)) calls most)
      (let* ((term (caddr (car blocks)))
             (m (if (eq (car term) :tail) (len (x64-emit-nthcdr6 (caddr term))) 0)))
        (x64-emit-calls (cdr blocks) (or calls (< 0 m)) (if (< most m) m most))))))

; The parameters move from the argument registers and from the value
; stack to their homes: first those whose home is a slot, then the
; parallel moves between registers, then those on the value stack.
(defun x64-emit-param-stores (homes regs code)
  (cond ((or (atom homes) (atom regs)) code)
        ((eq (car (car homes)) :m)
         (x64-emit-param-stores (cdr homes) (cdr regs)
                                (cons (list :mov (x64-emit-slot (cdr (car homes))) (car regs)) code)))
        (t (x64-emit-param-stores (cdr homes) (cdr regs) code))))

(defun x64-emit-param-reg-moves (homes regs acc)
  (cond ((or (atom homes) (atom regs)) acc)
        ((and (eq (car (car homes)) :x) (not (equal (cdr (car homes)) (car regs))))
         (x64-emit-param-reg-moves (cdr homes) (cdr regs)
                                   (cons (cons (cdr (car homes)) (car regs)) acc)))
        (t (x64-emit-param-reg-moves (cdr homes) (cdr regs) acc))))

(defun x64-emit-param-loads (homes off code)
  (if (atom homes)
      code
    (let ((h (car homes)))
      (x64-emit-param-loads (cdr homes) (+ off 8)
                            (x64-emit-store-dst h (cons (list :mov (x64-emit-dst h)
                                                              (x64-emit-vstack off))
                                                        code))))))

(defun x64-emit-params (homes ctx code)
  (let* ((code (x64-emit-param-stores homes *x64-emit-argument-registers* code))
         (moves (x64-emit-param-reg-moves homes *x64-emit-argument-registers* nil))
         (code (x64-emit-reg-moves moves code (+ 2 (* 2 (len moves))))))
    (x64-emit-param-loads (x64-emit-nthcdr6 homes)
                          (* -8 (+ (ectx-nslots ctx) (x64-emit-stack-params ctx)))
                          code)))

; Whether the prologue checks rsp: when the function calls or has slots
; of the machine stack, unless it need not check (X64-EMIT-UNCHECKED).
(defun x64-emit-checks-p (ctx)
  (and (ectx-check ctx) (or (ectx-calls ctx) (< 0 (ectx-frame ctx)))))

; The slow paths of the prologue, after the function's code: the call of
; rt:deep, which does not return, and that of rt:ensure-stack.
(defun x64-emit-prologue-stubs (ctx most code)
  (let* ((name (ectx-name ctx))
         (code (if (x64-emit-checks-p ctx)
                   (x64-emit-items (list (list :label (list :blk name :deep)) '(:call "rt:deep")) code)
                 code)))
    (if (zp (+ (ectx-nslots ctx) most))
        code
      (x64-emit-items (list (list :label (list :blk name :grow)) '(:call "rt:ensure-stack")
                            (list :jmp (list :blk name :grown)))
                      code))))

(defun x64-emit-prologue (ctx most code)
  (let* ((name (ectx-name ctx))
         (frame (ectx-frame ctx))
         (nslots (ectx-nslots ctx))
         (deep (list :blk name :deep))
         (code (cond ((not (x64-emit-checks-p ctx))
                      (if (zp frame) code (cons (list :lea 4 (list :m 4 (- frame))) code)))
                     ((zp frame)
                      (x64-emit-items (list (list :cmp 4 (x64-emit-state -144)) (list :j :b deep))
                                      code))
                     (t (x64-emit-items (list (list :lea 11 (list :m 4 (- frame)))
                                              (list :cmp 11 (x64-emit-state -144)) (list :j :b deep)
                                              '(:mov 4 11))
                                        code))))
         (code (if (zp (+ nslots most))
                   code
                 (x64-emit-items (list (list :lea 11 (x64-emit-vstack (* 8 (+ nslots most))))
                                       (list :cmp 11 (x64-emit-state -136))
                                       (list :j :a (list :blk name :grow))
                                       (list :label (list :blk name :grown)))
                                 code))))
    (x64-emit-raise-r14 (* 8 nslots) code)))

; The frame of a function: (MV CALLS MOST FRAME). CALLS when it calls,
; MOST the most arguments it passes on the value stack, FRAME the bytes
; of its machine frame.
(defun x64-emit-frame-of (blocks nspill)
  (mv-let (calls most)
    (x64-emit-calls blocks nil 0)
    (mv calls most (* 8 (nfix nspill)))))

; UNCHECKED is the table of the functions whose prologue need not check
; rsp (X64-EMIT-UNCHECKED, below).
(defun x64-emit-function (mfn unchecked code)
  (let* ((name (cadr mfn))
         (homes (caddr mfn))
         (nslots (cadddr mfn))
         (blocks (emit-mfn-blocks mfn))
         (nspill (cadr (cddddr mfn))))
    (mv-let (calls most frame)
      (x64-emit-frame-of blocks nspill)
      (let ((ctx (emit-ctx name nslots (len homes) frame calls nil
                           (not (index-get name unchecked)))))
        (if (< 32768 frame)
            (compiler-error "A machine frame is too large: ~x0." name)
          (x64-emit-prologue-stubs
           ctx most
           (x64-emit-blocks-stubs
            blocks ctx
            (x64-emit-blocks blocks ctx
                             (x64-emit-params homes ctx
                                              (x64-emit-prologue
                                               ctx most
                                               (cons (list :label (list :fn name))
                                                     (if (rega-rt-qir-p name)
                                                         (cons (list :label name) code)
                                                       code))))))))))))

; The checks of the machine stack, as emit.lisp makes them (EMIT-UNCHECKED)
; with the bytes that each function takes on the machine stack on x86-64:
; its frame and the return address that the call of it pushed.
(defun x64-emit-graph (mfns graph)
  (if (atom mfns)
      graph
    (let* ((mfn (car mfns))
           (blocks (emit-mfn-blocks mfn)))
      (mv-let (calls most frame)
        (x64-emit-frame-of blocks (cadr (cddddr mfn)))
        (declare (ignore calls most))
        (x64-emit-graph (cdr mfns)
                        (index-set (cadr mfn) (cons (+ 8 frame) (emit-callees blocks nil)) graph))))))

(defun x64-emit-unchecked (mfns)
  (let* ((graph (x64-emit-graph mfns nil))
         (fuel (* 4 (+ 1 (len mfns) (emit-edge-count mfns 0))))
         (marks (emit-cycles-all mfns graph nil nil fuel)))
    (emit-unchecked-names mfns graph marks nil fuel nil)))

(defun x64-emit-functions (mfns unchecked code)
  (if (atom mfns)
      code
    (x64-emit-functions (cdr mfns) unchecked (x64-emit-function (car mfns) unchecked code))))

(defun x64-emit-program (mfns code)
  (x64-emit-functions mfns (x64-emit-unchecked mfns) code))

; The adapter rt:entry, by which rt:start calls the entry function: it
; keeps rbx and rbp on the machine stack, takes the argument that
; rt:start pushed on the value stack into rax and removes it, calls the
; entry function, and returns its result in rax.
(defun x64-emit-entry-adapter (entry code)
  (x64-emit-items (list '(:label "rt:entry") '(:push 3) '(:push 5) '(:lea 14 (:m 14 -8))
                        '(:mov 0 (:m 14 0)) (list :call (list :fn entry)) '(:pop 5) '(:pop 3)
                        '(:ret))
                  code))
