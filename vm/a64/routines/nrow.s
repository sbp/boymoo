// The runtime procedure nrow of vm/runtime/numbers.gamma, the loop over
// the limbs of integers, in A64 with the variables in registers and the
// product of two limbs in two registers. Same results and same order of
// writes as the Gamma text. Gamma convention: the last argument in X0,
// earlier ones pushed by the caller, each in 16 bytes (the first at the
// highest address), result in X0, X28 the arena base. The routine changes
// X0 to X9 and no other register.
        .text
nrow:
        mov w9, w0                // n
        ldr x0, [sp]              // c
        ldr x4, [sp, #16]         // m
        ldr x3, [sp, #32]         // d
        ldr w2, [sp, #48]         // y
        ldr w1, [sp, #64]         // x
        ldr w5, [sp, #80]         // p
        add x2, x2, x28
        add x1, x1, x28
        add x5, x5, x28

// The loop: P in X5, X in X1, Y in X2, D in X3, M in X4, C in X0, N in
// X9. It leaves the last carry in X0 and the three addresses behind the
// last limbs, and changes X6 to X9.
row:
        cbz x9, 2f
1:      ldr x6, [x2], #8
        ldr x7, [x1], #8
        mul x8, x6, x3
        umulh x6, x6, x3
        eor x7, x7, x4
        adds x8, x8, x7
        cinc x6, x6, hs
        adds x8, x8, x0
        cinc x0, x6, hs
        eor x8, x8, x4
        str x8, [x5], #8
        subs x9, x9, #1
        b.ne 1b
2:      ret
