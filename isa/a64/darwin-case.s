/* Exercise the Darwin system-call ABI in a standalone Mach-O executable. */
.text
.p2align 2
.globl _start
_start:
  /* A zero-length anonymous mapping returns zero with carry clear. */
  mov x0, #0
  mov x1, #0
  mov x2, #3
  mov x3, #0x1002
  mov x4, #-1
  mov x5, #0
  mov x16, #197
  movk x16, #0x8000, lsl #48
  cmp x0, x0
  svc #0x80
  b.cs Lfailure
  b.ne Lfailure
  cbnz x0, Lfailure

  /* An ordinary mapping rounds 32769 bytes up to three 16 KiB pages. */
  mov x1, #0x8000
  add x1, x1, #1
  svc #0x80
  b.cs Lfailure
  cbz x0, Lfailure
  cbnz x1, Lfailure
  mov x6, x0
  mov x7, #77
  str x7, [x6]
  mov x8, #0x8000
  str x7, [x6, x8]

  /* An unaligned fixed mapping reports EINVAL and preserves zero. */
  add x0, x6, #1
  mov x1, #1
  mov x3, #0x1012
  cmp x0, x0
  svc #0x80
  b.cc Lfailure
  b.ne Lfailure
  cmp x0, #22
  b.ne Lfailure
  cbnz x1, Lfailure

  /* A fixed mapping replaces the first page with zero-filled pages. */
  mov x0, x6
  mov x1, #1
  svc #0x80
  b.cs Lfailure
  cmp x0, x6
  b.ne Lfailure
  ldr x0, [x6]
  cbnz x0, Lfailure
  ldr x0, [x6, x8]
  cmp x0, x7
  b.ne Lfailure

  /* Read into the mapping and send the returned bytes to both streams. */
  mov x0, #0
  mov x1, x6
  mov x2, #16
  mov x16, #3
  svc #0x80
  b.cs Lfailure
  cbnz x1, Lfailure
  cmp x0, #4
  b.ne Lfailure
  mov x2, x0
  mov x0, #1
  mov x1, x6
  mov x16, #4
  svc #0x80
  b.cs Lfailure
  cmp x0, x2
  b.ne Lfailure
  mov x0, #2
  mov x1, x6
  svc #0x80
  b.cs Lfailure
  cmp x0, x2
  b.ne Lfailure

  /* Unmapping requires an aligned address and a nonzero length. */
  add x0, x6, #1
  mov x1, #1
  mov x16, #73
  svc #0x80
  b.cc Lfailure
  cmp x0, #22
  b.ne Lfailure
  mov x0, x6
  mov x1, #0
  svc #0x80
  b.cc Lfailure
  cmp x0, #22
  b.ne Lfailure
  mov x0, x6
  mov x1, #0x8000
  add x1, x1, #1
  svc #0x80
  b.cs Lfailure
  mov x0, x6
  mov x1, #0x8000
  add x1, x1, #1
  svc #0x80
  b.cs Lfailure

  /* An invalid descriptor returns EBADF; an unmapped buffer gives EFAULT. */
  mov x0, #-1
  mov x1, x6
  mov x2, #1
  mov x16, #4
  svc #0x80
  b.cc Lfailure
  cmp x0, #9
  b.ne Lfailure
  cbnz x1, Lfailure
  mov x0, #1
  mov x1, x6
  svc #0x80
  b.cc Lfailure
  cmp x0, #14
  b.ne Lfailure
  cbnz x1, Lfailure

  /* The process exit status retains the low byte of X0. */
  mov x0, #0x12a
  mov x16, #1
  svc #0x80

Lfailure:
  mov x0, #99
  mov x16, #1
  svc #0x80
