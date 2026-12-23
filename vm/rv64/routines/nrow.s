# The runtime procedure nrow of vm/runtime/numbers.gamma, the loop over
# the limbs of integers, in RV64I with Zmmul. Its variables are in
# registers and MULHU gives the high half of the product of two limbs.
# Same results and same order of writes as the Gamma text. Gamma
# convention: the last argument in A0, earlier ones on the stack in slots
# of 16 bytes (the last of them at SP), result in A0, S1 the arena base.
# RA, SP and every S register are kept.
        .globl nrow_fast
nrow_fast:
        ld a1, 80(sp)             # p
        ld a2, 64(sp)             # x
        ld a3, 48(sp)             # y
        ld a4, 32(sp)             # d
        ld a5, 16(sp)             # m
        ld a6, (sp)               # c
        add a1, a1, s1
        add a2, a2, s1
        add a3, a3, s1

# The loop: P, X and Y are the addresses A1 to A3, D in A4, M in A5, C in
# A6, N in A0. It leaves A1 to A3 behind the last limbs and the last
# carry in A0 and A6, and changes A7 and T0 to T2 besides.
row:
        slli a0, a0, 3
        add a7, a1, a0            # the end of P
        beq a1, a7, 2f
1:      ld t0, (a3)
        ld t1, (a2)
        mulhu t2, t0, a4
        mul t0, t0, a4
        xor t1, t1, a5
        add t0, t0, t1
        sltu t1, t0, t1
        add t2, t2, t1
        add t0, t0, a6
        sltu a6, t0, a6
        add a6, a6, t2
        xor t0, t0, a5
        sd t0, (a1)
        addi a2, a2, 8
        addi a3, a3, 8
        addi a1, a1, 8
        bne a1, a7, 1b
2:      mv a0, a6
        ret
