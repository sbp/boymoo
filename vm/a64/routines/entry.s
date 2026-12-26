// The way from generated code to the runtime procedure arithmetic of
// vm/runtime/numbers.gamma and back, the equality of two integers and the
// making of a wide pair, in A64. The emitter writes this into every
// program, before the code named spilling, which saves the registers and
// hands the row in X0 to the runtime. It fills in the address of arithmetic.
//
// Registers of generated code: X28 is the arena base, X27 the branch
// vector, X26 the registers of the program, X25 the heap cursor, X23 the
// peak, X22 the threshold, X21 the stack base less the quota, X20 the end
// of the heap or 2^32, whichever is lower. A row changes X25 and X23 and a wide pair X25 and X22 as their
// results demand. X15, X19 to X21, X24 and X26 to X28 are kept. X0 to X12
// and X16 are scratch here, X14 holds the address of a row of arithmetic,
// and X30 is the way back from an equality or a wide pair. The runtime
// procedure arithmetic changes only X0 to X9, X29 and X30, and puts X29
// back. Globals at X28 and an offset: free 32, constants 168.
// A row: op 8, destination 16, operands 24 and 32, function 56, and the
// place of the next row in the vector 64. A function: register count 16.
        .text

// Whether X0 and X1, two boxes or pairs, are the same integer: X2 is one or
// zero. If X0 is no integer the runtime decides. X5 is the row.
comparing:
        orr x3, x0, x1
        tbnz x3, #1, 2f           // a pair
        add x3, x28, x0
        add x4, x28, x1
        ldr x6, [x3], #8
        ldr x7, [x4], #8
        and x2, x6, #255
        cmp x2, #14
        ccmp x2, #22, #4, ne
        b.ne 2f
        cmp x6, x7                // sign and count of limbs
        b.ne 1f
        lsr x6, x6, #8
0:      ldr x7, [x3], #8
        ldr x8, [x4], #8
        cmp x7, x8
        b.ne 1f
        subs x6, x6, #1
        b.ne 0b
1:      cset x2, eq
        ret
2:      mov x0, x5
        b spilling

// Make a pair of X0 and X1, one of which does not fit a half. The reference to
// it is in X0. A wide pair takes 24 bytes and is charged 16, so the threshold
// rises by 8. Without room for it leave the program for the host limit, by the
// return address in X15.
wide:
        add x2, x25, #24
        cmp x2, x20
        b.hi high
1:      add x3, x28, x25
        mov x4, #54               // in both halves of the first word
        orr x4, x4, x4, lsl #32
        stp x4, x0, [x3]
        str x1, [x3, #16]
        add x0, x25, #2
        mov x25, x2
        add x22, x22, #8
        ret

// Here the heap ends, or the pair lies above the line or across it. A near
// pair needs a half for each field: the field as it is, or for a reference to
// an object above the line 4 times the reference to this pair, with the tag 6,
// less the field, plus 2052. Below the line there is no such reference.
high:   lsr x6, x0, #32
        cbnz x6, 3f
        add x3, x25, #519
        tbnz x1, #0, 5f
        sub x6, x3, x1
        lsr x7, x6, #30
        cbnz x7, 5f
        orr x5, x0, x6, lsl #34
2:      ldr x12, [x28, #72]       // the end of the heap
        str x5, [x28, x25]        // there, the foot of the stack is of no use now
        add x0, x25, #6
        add x25, x25, #8
        cmp x25, x12
        b.hi 6f
        sub x22, x22, #8
        ret
3:      tbnz x0, #0, 5f           // the first field is no half
        add x3, x25, #519
        sub x5, x3, x0
        lsl x5, x5, #2
        lsr x6, x5, #32
        cbnz x6, 5f
        lsr x6, x1, #32
        cbz x6, 4f
        tbnz x1, #0, 5f
        sub x6, x3, x1
        lsr x7, x6, #30
        cbnz x7, 5f
        orr x5, x5, x6, lsl #34
        b 2b
4:      orr x5, x5, x1, lsl #32
        b 2b
5:      ldr x12, [x28, #72]
        cmp x2, x12
        b.ls 1b
6:      mov x0, #1
        ret x15

// The same if both fields fit and the cursor is at X20.
above:  orr x5, x0, x1, lsl #32
        b 2b

// The car or the cdr of the near pair X0, in X0.
headhigh:
        add x3, x28, x0
        ldur w2, [x3, #-6]
half:   tbnz x2, #0, 1f           // an integer
        tbz x2, #2, 1f            // a reference to an object below the line
        lsr x3, x2, #11
        cbz x3, 1f                // a character
        sub x0, x0, x2, lsr #2
        add x0, x0, #513
        ret
1:      mov x0, x2
        ret
tailhigh:
        add x3, x28, x0
        ldur w2, [x3, #-2]
        subs w3, w2, #2052
        b.lo 1b
        tst w3, #7
        b.ne 1b
        sub x0, x0, x3, lsr #2
        ret

// The element with the small index X0 of the list X1, in X0. X2 holds the low
// three bits of X1.
nthhigh:
        cmp x2, #6
        b.ne 3f
        add x3, x28, x1
        cmp x0, #1
        b.le 2f
        sub x0, x0, #2
        ldur w2, [x3, #-2]
        tbnz x2, #0, 1f
        tbz x2, #2, 1f
        lsr x3, x2, #11
        cbz x3, 1f
        sub x1, x1, x2, lsr #2
        add x1, x1, #513
        and x2, x1, #7
        b nthhigh
1:      mov x1, x2
        and x2, x1, #7
        b nthhigh
2:      ldur w2, [x3, #-6]
        mov x0, x1
        b half
3:      cmp x2, #2                // a pair below the line or a wide one
        b.ne 7f
        add x3, x28, x1
        cmp x0, #1
        b.le 5f
        sub x0, x0, #2
        ldur w1, [x3, #2]
        cmp x1, #54
        b.ne 4f
        ldur x1, [x3, #14]
4:      and x2, x1, #7
        b nthhigh
5:      ldur w0, [x3, #-2]
        cmp x0, #54
        b.ne 6f
        ldur x0, [x3, #6]
6:      ret
7:      mov x0, #0
        ret

// The row in X0 has an operation of arithmetic on two values that need the
// runtime. Do what the procedure slow of vm/runtime/execute.gamma does for
// it, without saving the registers. If a collection is due, defer it as
// after a pair, with the row plus one.
//
// The most common cases of small operands are done here: sums, negations,
// exclusive ors and comparisons of integers of at most two limbs, products
// of two integers of one limb that are not negative, and shifts by -127 to
// 64 bits, if the result has at most two limbs and there is room for them
// below the ceiling. An integer is held in three words in two's
// complement, of which the last is its sign. All else goes to arithmetic
// with X in X1, Y in X10 and the operation in X2 as they came.
computing:
        add x14, x28, x0
        ldr x2, [x14, #56]        // sample the peak
        add x2, x28, x2
        ldr x2, [x2, #16]
        add x2, x26, x2, lsl #3
        sub x2, x2, x21
        sub x2, x2, x22
        add x2, x2, x25
        cmp x2, x23
        csel x23, x2, x23, hi
        str x25, [x28, #32]
        ldr x3, [x28, #168]
        add x3, x28, x3
        ldp x1, x0, [x14, #24]    // an operand: a register or, below zero,
        cmp x1, #0                // the constant with the number -i - 1
        csinv x4, x1, x1, ge
        csel x5, x26, x3, ge
        ldr x1, [x5, x4, lsl #3]
        cmp x0, #0
        csinv x4, x0, x0, ge
        csel x5, x26, x3, ge
        ldr x0, [x5, x4, lsl #3]
        ldr x2, [x14, #8]
        cmp x2, #2                // a negation has a zero for Y
        csinc x0, x0, xzr, ne
        mov x10, x0
        mov x0, x1
        bl load
        cbnz x11, gamma
        mov x3, x6                // x: X3, X4, X5
        mov x4, x7
        mov x5, x8
        mov x0, x10
        bl load                   // y: X6, X7, X8
        cbnz x11, gamma
        cmp x2, #6
        b.eq shift
        b.hi 1f
        cmp x2, #2
        b.hi product
        b.eq 2f
        adds x6, x6, x3
        adcs x7, x7, x4
        adc x8, x8, x5
        b pack
2:      subs x6, x6, x3           // y is zero
        sbcs x7, x7, x4
        sbc x8, x8, x5
        b pack
1:      cmp x2, #8
        b.eq less
        eor x6, x6, x3
        eor x7, x7, x4
        eor x8, x8, x5

// The value of the number X6, X7, X8.
pack:
        asr x9, x6, #63
        cmp x9, x6, asr #62
        ccmp x9, x7, #0, eq
        ccmp x9, x8, #0, eq
        b.ne 1f
        mov x0, #1                // a small integer
        add x0, x0, x6, lsl #1
        b done
1:      asr x9, x8, #63
        bl flip                   // the magnitude
        add x11, x25, #24         // a word more than one limb needs
        cmp x11, x20
        ccmp x8, #0, #0, ls
        b.ne 4f
3:
        add x12, x28, x25
        stp x6, x7, [x12, #8]
        mov x0, x25
        mov x3, #526              // two limbs, 14 or, if negative, 22
        sub x3, x3, x9, lsl #3
        cbnz x7, 2f
        sub x3, x3, #256
        sub x11, x11, #8
2:      str x3, [x12]
        str x11, [x28, #32]
        b done
4:      cbnz x8, gamma            // or X20 is the line and there is room
        ldr x12, [x28, #72]
        cmp x11, x12
        b.hi gamma
        b 3b

less:
        cmp x3, x6
        sbcs xzr, x4, x7
        sbcs xzr, x5, x8
        cset x0, lt
        lsl x0, x0, #3
        b done

product:
        orr x4, x4, x5
        orr x7, x7, x8
        orr x4, x4, x7
        cbnz x4, gamma
        umulh x7, x3, x6
        mul x6, x3, x6
        b pack

// The words 0, X3, X4, X5, X5 shifted right by 64 less the count.
shift:
        tbz x10, #0, gamma
        mov x9, #64
        sub x9, x9, x6
        cmp x9, #191
        b.hi gamma
        stp xzr, x3, [sp, #-48]!
        stp x4, x5, [sp, #16]
        str x5, [sp, #32]
        lsr x11, x9, #6
        add x11, sp, x11, lsl #3
        ldp x6, x7, [x11]
        ldr x8, [x11, #16]
        add sp, sp, #48
        eor x11, x8, x5           // the high limb loses more than its sign
        tbnz x11, #63, gamma
        mvn x11, x9
        lsl x3, x7, #1
        lsl x3, x3, x11
        lsr x6, x6, x9
        orr x6, x6, x3
        lsl x3, x8, #1
        lsl x3, x3, x11
        lsr x7, x7, x9
        orr x7, x7, x3
        asr x8, x8, x9
        b pack

// The integer X0 in X6, X7, X8. X11 is zero if it is one, and has at most
// two limbs.
load:
        asr x6, x0, #1
        asr x7, x0, #63
        asr x8, x0, #63
        mov x11, #0
        tbnz x0, #0, 1f
        mov x11, #1
        tst x0, #7
        ccmp x0, #8, #4, eq
        b.le 1f
        add x9, x0, x28
        ldp x6, x7, [x9, #8]
        ldr x8, [x9]
        sbfx x9, x8, #4, #1       // the sign, if the low byte is 14 or 22
        add x8, x8, x9, lsl #3
        subs x8, x8, #270
        csel x7, xzr, x7, eq      // one limb
        and x11, x8, #-257
        mov x8, #0

// Change the sign of X6, X7, X8 if X9 is -1.
flip:
        eor x6, x6, x9
        eor x7, x7, x9
        eor x8, x8, x9
        subs x6, x6, x9
        sbcs x7, x7, x9
        sbc x8, x8, x9
1:      ret

gamma:
        mov x0, x10
        str x1, [sp, #-32]!
        str x2, [sp, #16]
        .inst 0x94000000          // bl arithmetic
        add sp, sp, #32
done:
        ldr x2, [x14, #16]
        str x0, [x26, x2, lsl #3]
        ldr x25, [x28, #32]
        ldr x16, [x14, #64]
        add x16, x27, x16
        sub x0, x14, x28
        add x0, x0, #1
        cmp x25, x22
        b.hs spilling
        br x16
spilling:
