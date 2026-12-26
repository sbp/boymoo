# This implements compact of vm/runtime/base.gamma in RV64I with Zmmul.
# S1 addresses the arena. The caller passes endframe in A0. RA, SP and
# every S register are kept. The global free is at S1 + 32.
#
# A1 addresses the marks, one bit per word. A2 counts live bytes. A3
# and A4 hold the bounds of the occupied heap. A7 visits an object at
# S2, moved to offset A6 at S3. S4 counts the charge. The marks
# for an object cover the words it will still need, and only within
# the block of 512 bytes where it starts.
#
# T5 holds the low bits 110 of a header. S5 holds the line at which
# pairs of one word become near. In the second pass A2 addresses
# the goals, one per block. The goal gives the destination
# of the first live object starting in the block, in words from the
# first destination for its group of 1024 blocks. S6 addresses these
# bases. S7 holds the last block given a goal.
        .text
        .equ heap, 0x40000000
        .equ work, 0x30000000
        .equ goals, 0x17f00000
        .equ bases, 0x18000000
        .equ small, 0x400000000
        .equ framesize, 0x28000000
        .equ linebits, 32

# T0 is the block of X and T2 the index of its bit modulo 64.
        .macro BLOCK x
        sub t0, \x, a3
        srli t0, t0, 9
        srli t2, \x, 3
        .endm

# Mark the first word of the object that the value T1 refers to.
        .macro MARK
        bltu t1, a3, 9f
        andi t0, t1, 1
        bnez t0, 9f
        bgeu t1, a4, 9f
        BLOCK t1
        slli t0, t0, 3
        add t0, t0, a1
        ld t3, (t0)
        li t4, 1
        sll t4, t4, t2
        or t3, t3, t4
        sd t3, (t0)
9:
        .endm

compact:
        addi sp, sp, -96
        sd ra, (sp)
        sd s2, 8(sp)
        sd s3, 16(sp)
        sd s4, 24(sp)
        sd s5, 32(sp)
        sd s6, 40(sp)
        sd s7, 48(sp)
        sd s8, 56(sp)
        sd s9, 64(sp)
        sd s10, 72(sp)
        sd s11, 80(sp)
        li a3, heap
        ld a4, 32(s1)
        ld a7, 72(s1)             # A7 starts at the foot of the stack.
        sub t1, a4, a3
        li t0, small
        li a1, work
        bltu t1, t0, 1f
        li a1, framesize + bases
        add a1, a7, a1            # All three tables follow the frames.
1:      add a1, s1, a1
        addi t1, t1, 511
        srli t1, t1, 9
        slli t1, t1, 3
        add t1, a1, t1
        mv t0, a1
1:      sd zero, (t0)             # Clear the marks.
        addi t0, t0, 8
        bltu t0, t1, 1b
1:      add s2, s1, a7
        ld t1, (s2)
        MARK
        addi a7, a7, 8
        bltu a7, a0, 1b
        li t5, 6
        li s5, 1 << linebits
        li s4, 0
        li a2, 0
        mv a7, a4

# Go down to the next marked object.
down:   bleu a7, a3, below
        addi a7, a7, -8
        BLOCK a7
        slli t0, t0, 3
        add t0, t0, a1
        ld t1, (t0)
        not t2, t2
        sll t1, t1, t2
        bnez t1, 1f
        andi a7, a7, -512
        j down
1:      bltz t1, 2f
        slli t1, t1, 1
        addi a7, a7, -8
        j 1b
2:      add s2, s1, a7
        lwu t1, (s2)
        andi t2, t1, 7
        beq t2, t5, boxed
        addi a2, a2, 8            # The pair takes one word.
        addi s4, s4, 16
        bgeu a7, s5, high
        MARK
        lwu t1, 4(s2)
        MARK
        j down

high:   jal decode
        MARK
        lwu t1, 4(s2)
        jal decode
        MARK
        j down

boxed:  andi t2, t1, 255
        li t3, 30
        bltu t2, t3, plain
        li t3, 54
        li t6, 24
        bne t2, t3, 1f
        jal pairsize              # A wide pair is charged 16 either way.
        sub s4, s4, t6
        addi s4, s4, 16
1:      ld t1, 8(s2)
        MARK
        ld t1, 16(s2)
        MARK
        mv t1, t6
        j extent
plain:  ld t1, (s2)
        jal width

# Mark from this object to the end of the object or of its block.
extent: add a2, a2, t1
        add s4, s4, t1
        add t1, a7, t1
        BLOCK a7
        li t3, -1
        sll t3, t3, t2
        ori t2, a7, 511
        bltu t2, t1, 1f
        srli t1, t1, 3
        li t2, 1
        sll t2, t2, t1
        addi t2, t2, -1
        and t3, t3, t2
1:      slli t0, t0, 3
        add t0, a1, t0
        ld t1, (t0)
        or t1, t1, t3
        sd t1, (t0)
        j down

below:  add a2, a2, a3
        beq a2, a4, ready         # Nothing died and no pair shrank.
        li a2, goals
        sub a2, a1, a2
        li s6, bases
        sub s6, a1, s6
        li s7, -1
        li s11, 0x0101010101010101
        li s8, 85
        mul s8, s8, s11
        li s9, 51
        mul s9, s9, s11
        li s10, 15
        mul s10, s10, s11
        mv a7, a3
        mv a6, a3

# Go up to the next marked object. A5 holds the remaining marks
# of this block. Only the first live object needs to set a goal.
up:     bgeu a7, a4, frames
        BLOCK a7
        slli t1, t0, 3
        add t1, a1, t1
        ld a5, (t1)
        srl a5, a5, t2
        beqz a5, skip
        beq t0, s7, next
        xor t1, t0, s7
        srli t1, t1, 10
        mv s7, t0
        srli t2, t0, 10
        slli t2, t2, 3
        add t2, s6, t2
        beqz t1, 1f
        sd a6, (t2)               # Set the base of this group.
1:      ld t2, (t2)
        sub t1, a6, t2
        srli t1, t1, 3
        slli t0, t0, 1
        add t0, a2, t0
        sh t1, (t0)
next:   andi t1, a5, 1
        bnez t1, 1f
        beqz a5, skip
        srli a5, a5, 1
        addi a7, a7, 8
        j next
skip:   ori a7, a7, 511
        addi a7, a7, 1
        j up
1:      add s2, s1, a7
        add s3, s1, a6
        lwu t1, (s2)
        andi t2, t1, 7
        beq t2, t5, movebox
        bgeu a7, s5, movehigh
        jal settle                # Both fields are plain values.
        sw t1, (s3)
        lwu t1, 4(s2)
        jal settle
        sw t1, 4(s3)
advance:
        addi a6, a6, 8
        srli a5, a5, 1
        beqz a5, skip
        addi a7, a7, 8
        j next

movehigh:
        jal distance
        sw t1, (s3)
        lwu t1, 4(s2)
        jal distance
        sw t1, 4(s3)
        j advance

movebox:
        ld t1, (s2)
        andi t2, t1, 255
        li t3, 30
        bltu t2, t3, 2f
        li t3, 54
        bne t2, t3, 1f
        jal pairsize
        addi t6, t6, -8
        beqz t6, shrink
1:      sd t1, (s3)               # Both fields occupy whole words.
        ld t1, 8(s2)
        jal settle
        sd t1, 8(s3)
        ld t1, 16(s2)
        jal settle
        sd t1, 16(s3)
        addi a7, a7, 24
        addi a6, a6, 24
        j up
2:      jal width                 # Bytes and limbs move as they are.
        add a7, a7, t1
        add a6, a6, t1
        beq s2, s3, up
3:      ld t2, (s2)
        sd t2, (s3)
        addi s2, s2, 8
        addi s3, s3, 8
        addi t1, t1, -8
        bnez t1, 3b
        j up

# The two old fields become halves in the word of the old header
# or below it, so neither store can hit an unread field.
shrink: ld t1, 8(s2)
        jal rewrite
        sw t1, (s3)
        ld t1, 16(s2)
        jal rewrite
        sw t1, 4(s3)
        addi a7, a7, 24
        addi a6, a6, 8
        j up

# T6 is the size to give a wide pair. Use the same old positions in
# both passes and keep the header in T1. Below the line a single
# comparison decides whether both fields fit.
pairsize:
        li t6, 24
        bgeu a7, s5, near
        ld t2, 8(s2)
        ld t3, 16(s2)
        or t2, t2, t3
        bgeu t2, s5, 2f
        li t6, 8
2:      ret

# A field above the line must be even and close enough.
near:   addi t4, a7, 519
        addi t0, s2, 16
3:      ld t3, (t0)
        bltu t3, s5, 1f
        andi t2, t3, 1
        bnez t2, 2b
        sub t2, t4, t3
        srli t2, t2, 30
        bnez t2, 2b
1:      addi t0, t0, -8
        bne t0, s2, 3b
        li t6, 8
        ret

frames: ld a7, 72(s1)
1:      add s2, s1, a7
        ld t1, (s2)
        jal settle
        sd t1, (s2)
        addi a7, a7, 8
        bltu a7, a0, 1b
        sd a6, 32(s1)
ready:  mv a0, s4
        ld ra, (sp)
        ld s2, 8(sp)
        ld s3, 16(sp)
        ld s4, 24(sp)
        ld s5, 32(sp)
        ld s6, 40(sp)
        ld s7, 48(sp)
        ld s8, 56(sp)
        ld s9, 64(sp)
        ld s10, 72(sp)
        ld s11, 80(sp)
        addi sp, sp, 96
        ret

# Replace the header in T1 by the size of its string or integer in bytes.
width:  andi t2, t1, 255
        srli t1, t1, 8
        li t0, 6
        bne t2, t0, 1f
        addi t1, t1, 7
        srli t1, t1, 3
1:      slli t1, t1, 3
        addi t1, t1, 8
        ret

# Decode a half of a high pair. A distance has low bits 100 like
# a character but is larger than every character. The reference
# is the tagged address A7 + 6, plus 513, less the half divided by 4.
decode: andi t2, t1, 7
        xori t2, t2, 4
        bnez t2, 1f
        srli t2, t1, 11
        beqz t2, 1f
        srli t1, t1, 2
        sub t1, a7, t1
        addi t1, t1, 519
1:      ret

# Only references can require a distance in the new half. The
# distance between two surviving objects cannot increase.
rewrite:
        mv t6, ra
        j encode
distance:
        mv t6, ra
        jal decode
encode: jal settle
        bltu t1, s5, 1f
        sub t1, a6, t1
        addi t1, t1, 519
        slli t1, t1, 2
1:      jr t6

# Take the offset in the block with its tag. Subtract eight bytes
# for each missing mark before this object. If a block is dense
# up to the object, the offset is already right. Add the goal and
# the base of its group to obtain the settled reference.
settle: bltu t1, a3, 2f
        andi t0, t1, 1
        bnez t0, 2f
        bgeu t1, a4, 2f
        BLOCK t1
        slli t3, t0, 3
        add t3, a1, t3
        ld t3, (t3)
        not t2, t2
        not t3, t3
        sll t3, t3, t2
        andi t1, t1, 511
        bnez t3, holes
1:      slli t3, t0, 1
        add t3, a2, t3
        lhu t3, (t3)
        srli t0, t0, 10
        slli t0, t0, 3
        add t0, s6, t0
        ld t0, (t0)
        slli t3, t3, 3
        add t1, t1, t3
        add t1, t1, t0
        bgeu t1, s5, 3f
        andi t1, t1, -5           # A pair moved below the line has tag 2.
2:      ret
3:      andi t2, t1, 7            # A wide pair here might have shrunk.
        xori t2, t2, 2
        bnez t2, 2b
        add t2, s1, t1
        lbu t2, -2(t2)            # Its new word is already there.
        xori t2, t2, 54
        beqz t2, 2b
        ori t1, t1, 4
        ret

# Count gaps in pairs of bits, then groups of four and eight.
# Multiplying by the repeated byte 01 sums the eight bytes.
holes:  srli t2, t3, 1
        and t2, t2, s8
        sub t3, t3, t2
        srli t2, t3, 2
        and t2, t2, s9
        and t3, t3, s9
        add t3, t3, t2
        srli t2, t3, 4
        add t3, t3, t2
        and t3, t3, s10
        mul t3, t3, s11
        srli t2, t3, 56
        slli t2, t2, 3
        sub t1, t1, t2
        j 1b
