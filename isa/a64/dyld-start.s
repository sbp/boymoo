.text
.p2align 2

// Save the entry registers on the initial stack before changing them.
Lentry:
  sub sp, sp, #352
  stp x0, x1, [sp, #0]
  stp x2, x3, [sp, #16]
  stp x4, x5, [sp, #32]
  stp x6, x7, [sp, #48]
  stp x8, x9, [sp, #64]
  stp x10, x11, [sp, #80]
  stp x12, x13, [sp, #96]
  stp x14, x15, [sp, #112]
  stp x16, x17, [sp, #128]
  stp x18, x19, [sp, #144]
  stp x20, x21, [sp, #160]
  stp x22, x23, [sp, #176]
  stp x24, x25, [sp, #192]
  stp x26, x27, [sp, #208]
  stp x28, x29, [sp, #224]
  add x9, sp, #352
  stp x30, x9, [sp, #240]

  // Recover the entry PC and read NZCV without changing the flags.
  adr x9, Lentry
  cset x10, mi
  cset x11, eq
  cset x12, hs
  cset x13, vs
  lsl x10, x10, #3
  orr x10, x10, x11, lsl #2
  orr x10, x10, x12, lsl #1
  orr x10, x10, x13
  stp x9, x10, [sp, #256]

  // Read the Mach-O magic at the start of the text mapping.
  sub x9, x9, #1, lsl #12
  ldr w10, [x9]
  stp x9, x10, [sp, #320]

  // Save the startup vector entries and prefixes of their strings.
  stp xzr, xzr, [sp, #272]
  stp xzr, xzr, [sp, #288]
  stp xzr, xzr, [sp, #304]
  stp xzr, xzr, [sp, #336]
  cbz x1, Lenvironment
  ldp x9, x10, [x1]
  stp x9, x10, [sp, #272]
  cbz x9, Lenvironment
  ldr x10, [x9]
  str x10, [sp, #336]
Lenvironment:
  cbz x2, Lapple
  ldr x9, [x2]
  str x9, [sp, #288]
Lapple:
  cbz x3, Loutput
  ldp x9, x10, [x3]
  str x9, [sp, #296]
  str x10, [sp, #344]
  cbz x9, Loutput
  ldp x10, x11, [x9]
  stp x10, x11, [sp, #304]

  // Write the captured words and exit through the Darwin syscall interface.
Loutput:
  mov x0, #1
  mov x1, sp
  mov x2, #352
  mov x16, #4
  svc #0x80
  mov x0, #0
  mov x16, #1
  svc #0x80
