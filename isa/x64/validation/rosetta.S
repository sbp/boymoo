/* The probe enters each instruction with the supplied user registers and flags. */
.text
.globl _x64_probe
_x64_probe:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  pushq %r14
  pushq %r15
  pushfq
  movq %rsp, _x64_host_stack(%rip)

  pushq _x64_before+128(%rip)
  popfq
  pushfq
  popq _x64_before+128(%rip)

  movq _x64_before(%rip), %rax
  movq _x64_before+8(%rip), %rcx
  movq _x64_before+16(%rip), %rdx
  movq _x64_before+24(%rip), %rbx
  movq _x64_before+32(%rip), %rsp
  movq _x64_before+40(%rip), %rbp
  movq _x64_before+48(%rip), %rsi
  movq _x64_before+56(%rip), %rdi
  movq _x64_before+64(%rip), %r8
  movq _x64_before+72(%rip), %r9
  movq _x64_before+80(%rip), %r10
  movq _x64_before+88(%rip), %r11
  movq _x64_before+96(%rip), %r12
  movq _x64_before+104(%rip), %r13
  movq _x64_before+112(%rip), %r14
  movq _x64_before+120(%rip), %r15
  jmpq *_x64_probe_address(%rip)

/* Each exit records its address before the common code reads the result. */
.macro x64_capture address
  movq %rax, _x64_after(%rip)
  leaq \address(%rip), %rax
  movq %rax, _x64_after+136(%rip)
  jmp Lx64_capture
.endm

Lx64_capture:
  movq %rcx, _x64_after+8(%rip)
  movq %rdx, _x64_after+16(%rip)
  movq %rbx, _x64_after+24(%rip)
  movq %rsp, _x64_after+32(%rip)
  movq %rbp, _x64_after+40(%rip)
  movq %rsi, _x64_after+48(%rip)
  movq %rdi, _x64_after+56(%rip)
  movq %r8, _x64_after+64(%rip)
  movq %r9, _x64_after+72(%rip)
  movq %r10, _x64_after+80(%rip)
  movq %r11, _x64_after+88(%rip)
  movq %r12, _x64_after+96(%rip)
  movq %r13, _x64_after+104(%rip)
  movq %r14, _x64_after+112(%rip)
  movq %r15, _x64_after+120(%rip)

  movq _x64_host_stack(%rip), %rsp
  pushfq
  popq _x64_after+128(%rip)
  popfq
  popq %r15
  popq %r14
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq

/* The start and end symbols delimit exactly the bytes of one instruction. */
#define X64_START(name) .globl _x64_##name##_start; _x64_##name##_start:
#define X64_END(name) .globl _x64_##name##_end; _x64_##name##_end:
#define X64_TARGET(name) \
  .globl _x64_##name##_target; _x64_##name##_target:; Lx64_##name##_target:
#define X64_CASE(name, mask, setup, ...) \
  X64_START(name) __VA_ARGS__; X64_END(name) x64_capture _x64_##name##_end
#define X64_BRANCH(name, mask, setup, ...) \
  X64_CASE(name, mask, setup, __VA_ARGS__); \
  X64_TARGET(name) x64_capture _x64_##name##_target
#define X64_SHORT_BRANCH(name, mask, setup, ...) \
  X64_START(name) __VA_ARGS__; \
  Lx64_##name##_end:; x64_capture Lx64_##name##_end; \
  Lx64_##name##_target:; x64_capture Lx64_##name##_target; \
  .globl _x64_##name##_end; .set _x64_##name##_end, Lx64_##name##_end; \
  .globl _x64_##name##_target; .set _x64_##name##_target, Lx64_##name##_target
#define X64_FAR_BRANCH(name, mask, setup, ...) \
  X64_CASE(name, mask, setup, __VA_ARGS__); .space 128, 0x90; \
  X64_TARGET(name) x64_capture _x64_##name##_target
#define X64_FAULT(name, reason, signal, setup, ...) \
  X64_CASE(name, 0, setup, __VA_ARGS__)

#include "rosetta-cases.h"
