# The first two routines complete deferred rows for equality and
# arithmetic in RV64I with Zmmul. They implement these cases of the
# runtime procedure slow in vm/runtime/execute.gamma. The rest
# goes to spill, which lies just before this in the interface of
# vm/rv64/emit.gamma and hands the row in A7 to slow.
# The other entries construct a pair or take a field above 4 GiB.
#
# S1 holds the arena base, S2 the frame, S3 the heap cursor, S5 the
# peak, S6 the threshold, S7 the stack address less the quota, S8 the
# end of the heap and S10 the constants. T3 holds 2 and GP holds 6,
# the tags of ordinary and near pairs respectively. T5 holds the bound
# for low pairs from offset 104. Compiled Gamma code changes no
# register but RA, SP, T0, S0, A0, A1 and A7. The routines preserve
# SP, GP, TP, T3, T5 and every S register except that arithmetic can
# change S3 and S5, and construction changes S3 and S6. A row holds at 8 its
# operation, at 16 the destination, at 24 and 32 the operands, at 56 its
# function, whose word at 16 is the width of the frame, and at 64 the
# address of the next row's code.
        .set spill, equals - 32

# Equality of A0 and A1, each a box or a pair, for two integers: compare
# the headers, then the limbs. It allocates nothing, so that neither the
# peak nor the threshold need be looked at.
equals:
        or t0, a0, a1
        andi t0, t0, 2
        bnez t0, spill            # a pair
        add t1, a0, s1
        add t2, a1, s1
        ld t0, (t1)
        addi a1, t0, -14          # 14 or, for a negative number, 22
        andi a1, a1, 247
        bnez a1, spill
        add t4, a7, s1            # the row
        li a0, 0
        srli t0, t0, 5            # 8 * the length, without the low byte
        add t0, t0, t1            # the last limb
1:      ld a1, (t1)
        ld a2, (t2)
        bne a1, a2, 2f
        addi t1, t1, 8
        addi t2, t2, 8
        bgeu t0, t1, 1b
        li a0, 8
2:      beqz zero, store

# The operand whose index lies at the offset AT of the row: a register, or
# for a negative index a constant.
        .macro OPERAND to, at
        ld t0, \at(t4)
        mv t1, s2
        bgez t0, 1f
        not t0, t0
        mv t1, s10
1:      slli t0, t0, 3
        add t0, t0, t1
        ld \to, (t0)
        .endm

operate:
        andi t0, a7, 1            # an odd row only asks for collection
        bnez t0, spill
        add t4, a7, s1            # the row
        ld a2, 8(t4)              # the operation
        sltiu t0, a2, 9           # up to 8, less
        beqz t0, spill
        ld t0, 56(t4)             # the sample of the peak
        add t0, t0, s1
        ld t0, 16(t0)
        slli t0, t0, 3
        add t0, t0, s2
        add t0, t0, s3
        sub t0, t0, s7
        sub t0, t0, s6
        bgeu s5, t0, 2f
        mv s5, t0
2:      OPERAND a1, 24            # x
        OPERAND a0, 32            # y
        addi t0, a2, -2           # a tagged zero for 2, negate, and
        andi t0, t0, -3           # 4, inverse
        bnez t0, 3f
        li a0, 1
3:

# Integers of one or two limbs, in the common cases, need no call. What
# fails here goes on to call with A0 to A2 and T4 unchanged.
#
# A number is held as three words in two's complement, the third its
# sign: A in A3, A4, A5 for X, and B in A6, A7, T6 for Y.
        mv t0, a0
        jal t2, number
        mv a6, a3
        mv a7, a4
        mv t6, a5
        mv t0, a1
        jal t2, number
        addi t0, a2, -1
        beqz t0, sum
        addi t0, t0, -1
        beqz t0, minus
        addi t0, t0, -1
        beqz t0, product
        addi t0, t0, -3
        beqz t0, shift
        bltz t0, call             # the reciprocal and the complex number
        addi t0, t0, -1
        beqz t0, exclusive

        slt a0, a5, t6            # less
        bne a5, t6, 1f
        sltu a0, a4, a7
        bne a4, a7, 1f
        sltu a0, a3, a6
1:      slli a0, a0, 3
        j store

minus:  not a3, a3                # Y is 0
        not a4, a4
        not a5, a5
        li t0, 1
sum:    add a3, a3, t0            # T0 is a carry
        sltu t0, a3, t0
        add a3, a3, a6
        sltu t1, a3, a6
        add t0, t0, t1
        add a4, a4, t0
        sltu t0, a4, t0
        add a4, a4, a7
        sltu t1, a4, a7
        add t0, t0, t1
        add a5, a5, t6
        add a5, a5, t0
        j pack

product:
        or t0, a4, a5             # one limb each, neither negative
        or t0, t0, a7
        or t0, t0, t6
        bnez t0, call
        mulhu a4, a3, a6
        mul a3, a3, a6
        j pack

exclusive:
        xor a3, a3, a6
        xor a4, a4, a7
        xor a5, a5, t6

# The value of the three words A.
pack:
        srai t0, a5, 63
signed:                           # its sign is T0
        bne a5, t0, call
        xor a3, a3, t0
        xor a4, a4, t0
        srli t1, a3, 62
        or t1, t1, a4
        bnez t1, 1f
        xor a3, a3, t0            # a small integer
        slli a0, a3, 1
        addi a0, a0, 1
        j store
1:      sub a3, a3, t0            # the magnitude
        seqz t1, a3
        and t1, t1, t0
        add a4, a4, t1
        or t1, a3, a4             # 2^128 has three limbs
        beqz t1, call
        andi t1, t0, 8
        addi t1, t1, 270          # the header for one limb
        addi t2, s3, 16
        beqz a4, 2f
        addi t1, t1, 256
        addi t2, t2, 8
2:      bgeu t2, s8, call         # a word more is written
        add t0, s3, s1
        sd t1, (t0)
        sd a3, 8(t0)
        sd a4, 16(t0)
        mv a0, s3
        mv s3, t2
        j store

# Shift by a small count from -127 to 64. The words 0, A3, A4, A5, A5 in
# a row, from the lowest, are shifted right by 64 less the count.
shift:
        andi t1, a0, 1
        beqz t1, call
        li t1, 64
        sub t1, t1, a6
        sltiu t2, t1, 192
        beqz t2, call
        mv t0, a5
        li a6, 0
1:      addi t2, t1, -64
        bltz t2, 2f
        mv t1, t2
        mv a6, a3
        mv a3, a4
        mv a4, a5
        j 1b
2:      not t2, t1
        slli a5, a5, 1
        sll a5, a5, t2
        srl a7, a4, t1
        or a5, a5, a7
        slli a4, a4, 1
        sll a4, a4, t2
        srl a7, a3, t1
        or a4, a4, a7
        slli a3, a3, 1
        sll a3, a3, t2
        srl a7, a6, t1
        or a3, a3, a7
        j signed

# The number for the value T0, in A.
number:
        andi t1, t0, 7
        beqz t1, 1f
        andi t1, t0, 1
        beqz t1, call
        srai a3, t0, 1
        srai a5, t0, 63
        mv a4, a5
        jr t2
1:      sltiu t1, t0, 9
        bnez t1, call
        add t0, t0, s1
        ld t1, (t0)
        ld a3, 8(t0)
        addi t1, t1, -270         # 0, or 8 for a negative number, and
        slli a5, t1, 60           # 256 more for two limbs
        srai a5, a5, 63
        andi a4, t1, 256
        beqz a4, 2f
        ld a4, 16(t0)
2:      andi t1, t1, -265
        bnez t1, call
        beqz a5, 3f
        neg a3, a3
        not a4, a4
        seqz t1, a3
        add a4, a4, t1
3:      jr t2

# Arithmetic(op, x, y): the last argument in A0, the others on the stack
# in slots of 16 bytes, which have room for the row and the link.
call:
        addi sp, sp, -32
        sd t4, 24(sp)
        sd a2, 16(sp)
        sd ra, 8(sp)
        sd a1, (sp)
        sd s3, 32(s1)
        .word 0                   # jal arithmetic
        ld s3, 32(s1)
        ld ra, 8(sp)
        ld t4, 24(sp)
        addi sp, sp, 32
store:
        ld t0, 16(t4)
        slli t0, t0, 3
        add t0, t0, s2
        sd a0, (t0)
        bltu s3, s6, 1f
        sub a7, t4, s1            # at the threshold the odd row requests
        addi a7, a7, 1            # collection
        beqz zero, spill
1:      ld t0, 64(t4)
        jr t0

# T1 points to the reserved word of the pair and S3 is already past
# it. The call for a wide pair precedes that for a high one, so return
# four bytes beyond the link for wide. S11 points to operate.
widen:  addi t0, t0, -4
wide:   addi s3, s3, 16
        bgeu s8, s3, 1f
exhausted:
        jalr zero, -132(s11)      # The exit is 16 bytes before spill.
1:      li a2, 54
        sw a2, (t1)
        sw a2, 4(t1)
        sd a0, 8(t1)
        sd a1, 16(t1)
        addi a0, s3, -22
        addi s6, s6, 8
        jalr zero, 4(t0)

# A low value fits as it is. For a high reference R and the tagged
# address P of this pair, P - R + 513 must fit in 30 bits.
# A2 is P + 513, which is S3 + 511. The original operands stay in
# A0 and A1 until both fields are known to fit.
        .macro HALF to, value
        mv \to, \value
        bltu \value, t5, 1f
        andi t2, \value, 1
        bnez t2, widen
        sub \to, a2, \value
        srli t2, \to, 30
        bnez t2, widen
        slli \to, \to, 2
1:
        .endm
high:   bltu s8, s3, exhausted
        addi a2, s3, 511
        HALF a3, a0
        HALF a4, a1
        sw a3, (t1)
        sw a4, 4(t1)
        addi a0, s3, -2
        addi s6, s6, -8
        jr t0

# A0 is a near pair. T1 points at the projection of an ordinary
# pair. Return past the branch and NIL.
head:   add t0, s1, a0
        lwu t0, -6(t0)
        j decode
tail:   add t0, s1, a0
        lwu t0, -2(t0)
decode: andi t2, t0, 7
        xori t2, t2, 4
        bnez t2, plain
        srli t2, t0, 11
        beqz t2, plain
        srli t0, t0, 2
        sub a0, a0, t0
        addi a0, a0, 513
        jalr zero, 28(t1)
plain:  mv a0, t0
        jalr zero, 28(t1)

# In NTH the final projection also handles the first near pair
# of the list. A positive index resumes the loop at the decrement,
# two instructions before the eleven of that projection.
nth:    slti t2, a1, 2
        bnez t2, head
        addi t1, t1, -52
        j tail
