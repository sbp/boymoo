/* Each case receives the registers and condition flags in its snapshot. */
.text
.p2align 2

/* The wrapper captures X0 through X7, SP, X30 and NZCV. */
.globl _a64_native_capture
_a64_native_capture:
  stp x19, x20, [sp, #-32]!
  str x30, [sp, #16]
  mov x19, x1
  mov x20, sp
  mov x9, x0
  ldr x10, [x19, #64]
  mov sp, x10
  ldr x10, [x19, #80]
  lsl x10, x10, #28
  msr nzcv, x10
  ldp x0, x1, [x19]
  ldp x2, x3, [x19, #16]
  ldp x4, x5, [x19, #32]
  ldp x6, x7, [x19, #48]
  blr x9

.globl _a64_native_return
_a64_native_return:
  stp x0, x1, [x19]
  stp x2, x3, [x19, #16]
  stp x4, x5, [x19, #32]
  stp x6, x7, [x19, #48]
  mov x10, sp
  stp x10, x30, [x19, #64]
  mrs x10, nzcv
  lsr x10, x10, #28
  str x10, [x19, #80]
  mov sp, x20
  ldr x30, [sp, #16]
  ldp x19, x20, [sp], #32
  ret

/* Each case exposes its bounds so the harness can read its exact words. */
.macro a64_case name
  .globl _a64_native_\name
_a64_native_\name:
.endm

/* The end label excludes the following case. */
.macro a64_end name
  ret
  .globl _a64_native_\name\()_end
_a64_native_\name\()_end:
.endm

a64_case wide_moves
  movz x0, #0x19, lsl #48
  movk x0, #0x4567, lsl #16
  movn x1, #0x4040, lsl #32
  mov x2, x0
a64_end wide_moves

a64_case add_flags
  adds x0, x1, #1
  add x4, x0, #1, lsl #12
  sub x6, x4, #1
a64_end add_flags

a64_case sub_flags
  subs x0, x2, #1
a64_end sub_flags

a64_case compare
  cmp xzr, x0
a64_end compare

a64_case compare_immediate
  cmp x5, #1
a64_end compare_immediate

a64_case compare_negative
  cmn x5, #1
a64_end compare_negative

a64_case shifted_arithmetic
  add x0, x6, x4, lsl #3
  sub x6, x0, x7, lsl #1
  adds x1, x1, x4
a64_end shifted_arithmetic

a64_case subtract_register_flags
  neg x0, x4
  subs x1, x0, x5
a64_end subtract_register_flags

a64_case logical
  and x0, x6, x7
  orr x1, x6, x7
  eor x2, x6, x7
  mvn x4, x7
a64_end logical

a64_case logical_flags
  ands x0, x5, x2
a64_end logical_flags

a64_case test_register
  tst x6, xzr
a64_end test_register

a64_case test_immediate
  and x0, x6, #0xff00ff00ff00ff00
  tst x0, #0xf000000000000000
a64_end test_immediate

a64_case fixed_shifts
  lsl x0, x6, #13
  lsr x1, x7, #31
  asr x2, x7, #63
  clz x4, xzr
  clz x5, x6
a64_end fixed_shifts

a64_case variable_shifts
  lslv x0, x6, x4
  lsrv x1, x7, x5
  asrv x2, x7, x4
a64_end variable_shifts

a64_case multiply
  mul x0, x6, x7
  smulh x1, x6, x7
  msub x2, x6, x7, x4
a64_end multiply

a64_case division
  sdiv x0, x2, x5
  udiv x1, x5, x4
  sdiv x4, x2, xzr
  udiv x5, x2, xzr
  sdiv x7, x2, x7
a64_end division

a64_case select
  csel x0, x6, x7, hs
  cset x1, lo
a64_end select

a64_case word_memory
  str x5, [x3, #16]
  ldr x0, [x3, #16]
  str x6, [x3, x4]
  ldr x1, [x3, x4]
  add x2, x3, #32
  stur x7, [x2, #-4]
  ldur x4, [x2, #-4]
a64_end word_memory

a64_case byte_memory
  strb w6, [x3, #5]
  ldrb w0, [x3, #5]
  strb w7, [x3, x4]
  ldrb w1, [x3, x4]
  ldurb w2, [x3, #7]
a64_end byte_memory

a64_case pair_memory
  stp x6, x7, [x3, #16]
  ldp x0, x1, [x3, #16]
  stp x4, x5, [sp, #-16]!
  ldp x4, x5, [sp], #16
  mov x2, sp
a64_end pair_memory

a64_case single_writeback
  str x6, [sp, #-16]!
  ldr x0, [sp], #16
  str w7, [x3, x4, lsl #2]
  ldr w1, [x3, x4, lsl #2]
  mov sp, x3
a64_end single_writeback

a64_case branch
  movz x1, #2
1:
  sub x1, x1, #1
  cbnz x1, 1b
  cbz x1, 2f
  movz x0, #1
2:
  tbnz x2, #63, 3f
  movz x0, #2
3:
  tbz x4, #5, 4f
  movz x0, #3
4:
  b 5f
  movz x0, #4
5:
  b.lo 6f
  movz x0, #5
6:
a64_end branch

a64_case branch_link
  mov x7, x30
  bl 1f
  adr x4, 2f
  blr x4
  br x7
1:
  movz x0, #1
  ret
2:
  movz x1, #2
a64_end branch_link

.p2align 12
a64_case seed_forms
  adrp x0, _a64_native_return@PAGE
  movz w1, #0x10, lsl #16
  ldrb w2, [x3], #1
  ccmp x5, x6, #2, lo
a64_end seed_forms

a64_case seed_arithmetic
  madd w1, w1, w5, w7
  lsr w2, w7, w4
  sbc w4, w4, wzr
  cinc w4, w4, lo
  ccmp w4, #8, #9, hs
a64_end seed_arithmetic
