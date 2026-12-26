// The procedure compact of vm/runtime/base.gamma, with the same results,
// in A64. X28 addresses the arena, and all other addresses are offsets in
// it. The caller passes endframe in X0. Only X0 to X17, X30 and the flags
// change.
//
//   X0 endframe   X1 the marks   X2 the goals   X3 heap   X4 free
//   X5 the bases   X6 the bytes that live, then the place of an object
//   X7 the object that is visited   X8 a slot, or the object in memory
//   X10 a value   X14 the charge   X15 the marks still to visit in a block
//   X16 one, then a return address   X17 the return address
//   X19 the number of the last 512 KiB with a base   X20 that base
//   X21 the number of the block
//
// The global free is at X28 + 32 and the foot of the stack at X28 + 72. A
// block is 512 bytes of the heap, 64 words with one word of marks. An object
// has marks for all its words in the block in which it starts, and none
// beyond. A wide pair whose fields halves can hold becomes a pair of one word,
// and only its first word has a mark. The goal of a block is the place of the first object that starts
// in it, in words from the base of its 1024 blocks: the place of the first
// object that starts in those. The marks lie at WORK if the occupied heap has
// less than 16 GiB, and behind the frames if not. The two other tables lie at
// fixed distances below them. X1, X2 and X5 take the number of a block or of
// 512 KiB counted from the offset 0 of the arena.
//
// A half of a near pair whose low bits are 100 and which is at least 2048 is
// a distance: 4 times the reference to the pair less the reference that it
// stands for, plus 2052.
        .text
        .equ heap, 0x40000000
        .equ work, 0x30000000
        .equ behind, 0x40000000   // from the end of the heap
        .equ marks, (heap >> 9) << 3
        .equ goals, 0x17f00000 + ((heap >> 9) << 1) - marks
        .equ bases, 0x18000000 + ((heap >> 19) << 3) - marks

        .macro CONSTANT x, n
        movz \x, #(\n) & 0xffff
        movk \x, #((\n) >> 16) & 0xffff, lsl #16
        .endm

compact:
        mov x17, x30
        stp x19, x20, [sp, #-32]!
        str x21, [sp, #16]
        mov x14, #0
        mov x6, #0
        mov x16, #1
        CONSTANT x3, heap
        ldr x4, [x28, #32]
        CONSTANT x1, work
        sub x9, x4, x3
        lsr x9, x9, #34
        cbz x9, 1f
        ldr x9, [x28, #72]
        CONSTANT x1, behind
        add x1, x9, x1
1:      add x1, x28, x1
        CONSTANT x9, marks
        sub x1, x1, x9
        lsr x9, x3, #9            // clear the marks
        sub x10, x4, #1
        lsr x10, x10, #9
1:      str xzr, [x1, x9, lsl #3]
        add x9, x9, #1
        cmp x9, x10
        b.ls 1b
        ldr x8, [x28, #72]
1:      ldr x10, [x28, x8]
        bl keep
        add x8, x8, #8
        cmp x8, x0
        b.lo 1b
        mov x7, x4

// Go down to the next marked object. What lies above it is done.
down:   cmp x7, x3
        b.ls below
        sub x7, x7, #8
        lsr x11, x7, #9
        ldr x10, [x1, x11, lsl #3]
        lsr x12, x7, #3
        mvn x12, x12              // 63 less the number of the bit
        lsl x10, x10, x12
        cbnz x10, 1f
        and x7, x7, #-512
        b down
1:      clz x10, x10
        sub x7, x7, x10, lsl #3
        add x8, x28, x7
        ldr x12, [x8]
        and x11, x12, #7
        cmp x11, #6
        b.eq boxed
        add x6, x6, #8            // a pair in one word
        add x14, x14, #16
        mov w10, w12
        bl keephalf
        ldr w10, [x8, #4]
        bl keephalf
        b down
boxed:  bl width
        add x14, x14, x10
        cmp x11, #54
        b.eq 2f
1:      add x6, x6, x10
        add x15, x10, x7          // the end of the object
        cmp x11, #30
        b.lo extent
        ldr x10, [x8, #8]
        bl keep
        ldr x10, [x8, #16]
        bl keep
        b extent
2:      sub x14, x14, #8          // a wide pair
        bl shrinks
        mov x10, #24
        cbnz x9, 1b
        add x6, x6, #8            // one word from now on
        ldr x10, [x8, #8]
        bl keep
        ldr x10, [x8, #16]
        bl keep
        b down

// Mark the other words of the object, up to its end or that of the block.
extent: lsr x11, x7, #9
        ldr x9, [x1, x11, lsl #3]
        mov x13, #-1
        lsr x10, x7, #3
        lsl x12, x13, x10
        lsr x10, x15, #3
        lsl x13, x13, x10
        bic x13, x12, x13
        cmp x11, x15, lsr #9
        csel x12, x13, x12, eq
        orr x9, x9, x12
        str x9, [x1, x11, lsl #3]
        b down

below:  sub x10, x4, x3
        cmp x6, x10
        b.eq ready                // nothing died

// Close the gaps from the bottom up, one block after the other.
        CONSTANT x2, goals
        sub x2, x1, x2
        CONSTANT x5, bases
        sub x5, x1, x5
        mov x6, x3
        mov x19, #-1
        lsr x21, x3, #9
        sub x4, x4, #1
        lsr x4, x4, #9
up:     ldr x15, [x1, x21, lsl #3]
        cbz x15, 3f
        lsr x9, x21, #10
        cmp x9, x19
        b.eq 1f
        mov x19, x9               // the first survivor in these 512 KiB
        mov x20, x6
        str x6, [x5, x9, lsl #3]
1:      sub x10, x6, x20
        lsr x10, x10, #3
        strh w10, [x2, x21, lsl #1]
2:      neg x9, x15
        and x9, x9, x15           // the lowest mark
        clz x10, x9
        eor x10, x10, #63
        add x7, x10, x21, lsl #6
        lsl x7, x7, #3
        add x8, x28, x7
        ldr w10, [x8]
        and x11, x10, #7
        cmp x11, #6
        b.eq box
        eor x15, x15, x9
        bl half                   // a pair in one word
        str w10, [x28, x6]
        ldr w10, [x8, #4]
        bl half
        add x9, x28, x6
        str w10, [x9, #4]
        add x6, x6, #8
        cbnz x15, 2b
3:      add x21, x21, #1
        cmp x21, x4
        b.ls up
        b frames
box:    ldr x12, [x8]
        bl width
        ubfx x9, x7, #3, #6       // the marks behind the object
        add x9, x9, x10, lsr #3
        mov x13, #-1
        lsl x13, x13, x9
        and x15, x15, x13
        cmp x9, #64
        csel x15, x15, xzr, lo
        cmp x11, #30
        b.lo 5f
        cmp x11, #54
        b.eq 7f
6:      str x12, [x28, x6]        // two fields in words
        ldr x10, [x8, #8]
        bl settle
        add x6, x6, #8
        str x10, [x28, x6]
        ldr x10, [x8, #16]
        bl settle
        add x6, x6, #8
        str x10, [x28, x6]
        add x6, x6, #8
4:      cbnz x15, 2b
        b 3b
7:      bl shrinks
        cbnz x9, 6b
        ldr x10, [x8, #8]         // a wide pair that takes one word now
        bl narrow
        str w10, [x28, x6]
        ldr x10, [x8, #16]
        bl narrow
        add x9, x28, x6
        str w10, [x9, #4]
        add x6, x6, #8
        b 4b
5:      add x9, x8, x10           // bytes and limbs move as they are
        add x11, x28, x6
        add x6, x6, x10
        cmp x11, x8
        b.eq 4b
6:      ldr x12, [x8], #8
        str x12, [x11], #8
        cmp x8, x9
        b.lo 6b
        b 4b

frames: str x6, [x28, #32]
        ldr x8, [x28, #72]
1:      ldr x10, [x28, x8]
        bl settle
        str x10, [x28, x8]
        add x8, x8, #8
        cmp x8, x0
        b.lo 1b
ready:  mov x0, x14
        ldr x21, [sp, #16]
        ldp x19, x20, [sp], #32
        ret x17

// The bytes of an object with the header X12 that is no pair in one word,
// in X10, and the low byte of the header in X11.
width:  and x11, x12, #255
        mov x10, #24
        cmp x11, #30
        b.hs 2f
        lsr x10, x12, #8
        cmp x11, #6
        b.ne 1f
        add x10, x10, #7
        lsr x10, x10, #3
1:      lsl x10, x10, #3
        add x10, x10, #8
2:      ret

// Mark the first word of the object that a half X10 of the pair at X7 or a
// value X10 refers to, if it refers to one.
keephalf:
        tbz x10, #2, keep
        tbnz x10, #0, 1f
        cmp x10, #2048
        b.lo 1f
        sub x10, x7, x10, lsr #2
        add x10, x10, #519
keep:   tbnz x10, #0, 1f
        cmp x10, x3
        b.lo 1f
        lsr x11, x10, #9
        lsr x13, x10, #3
        ldr x9, [x1, x11, lsl #3]
        lsl x13, x16, x13
        orr x9, x9, x13
        str x9, [x1, x11, lsl #3]
1:      ret

// The new form of a half X10 of the pair at X7, which goes to X6.
half:   tbz x10, #2, settle
        tbnz x10, #0, 1f
        cmp x10, #2048
        b.lo 1f
        sub x10, x7, x10, lsr #2
        add x10, x10, #519
narrow: mov x16, x30              // the same for a value X10
        bl settle
        lsr x9, x10, #32
        cbz x9, 2f
        sub x10, x6, x10
        add x10, x10, #519
        lsl x10, x10, #2
2:      ret x16

// If the value X10 refers to an object, give it the new place: the goal of
// its block and its place in the block, less the words before it that are dead.
// The new place and form of a pair tell its tag: 110 for one word above the
// line and otherwise 010.
settle: tbnz x10, #0, 1f
        cmp x10, x3
        b.lo 1f
        lsr x11, x10, #9
        ldr x9, [x1, x11, lsl #3]
        mvn x13, x10, lsr #3
        mvn x9, x9
        lsl x9, x9, x13           // the words up to its own that are dead
        and x10, x10, #511
        cbnz x9, 3f
2:      ldrh w9, [x2, x11, lsl #1]
        lsr x11, x11, #10
        add x10, x10, x9, lsl #3
        ldr x9, [x5, x11, lsl #3]
        add x10, x10, x9
        cmp x11, #(1 << 13)
        b.hs 4f                   // it was above the line
1:      ret
3:      and x12, x9, #0xaaaaaaaaaaaaaaaa
        sub x9, x9, x12, lsr #1
        and x12, x9, #0xcccccccccccccccc
        and x9, x9, #0x3333333333333333
        add x9, x9, x12, lsr #2
        add x9, x9, x9, lsr #4
        and x9, x9, #0x0f0f0f0f0f0f0f0f
        mov x12, #0x0101010101010101
        mul x12, x9, x12
        lsr x12, x12, #56
        sub x10, x10, x12, lsl #3
        b 2b
4:      tbz x10, #1, 1b
        and x10, x10, #~4
        lsr x9, x10, #32
        cbz x9, 1b
        sub x9, x10, #2           // the pair has moved already
        ldrb w9, [x28, x9]
        cmp x9, #54
        b.eq 1b
        add x10, x10, #4
        ret

// X9 is zero if halves can hold both fields of the wide pair at X7, which is
// at X8 in memory. X10 changes too.
shrinks:
        ldr x10, [x8, #8]
        lsr x9, x10, #32
        cbz x9, 1f
        tbnz x10, #0, 2f
        add x9, x7, #519
        sub x9, x9, x10
        lsr x9, x9, #30
        cbnz x9, 2f
1:      ldr x10, [x8, #16]
        lsr x9, x10, #32
        cbz x9, 2f
        tbnz x10, #0, 2f
        add x9, x7, #519
        sub x9, x9, x10
        lsr x9, x9, #30
2:      ret
