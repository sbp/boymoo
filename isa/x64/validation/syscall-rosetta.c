#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>

/* A raw Darwin getpid gives a continuation whose address can be measured. */
static int observe_syscall(uint64_t flags, uint64_t expected_pid) {
  uint64_t call = UINT64_C(0x2000014);
  uint64_t before, after, continuation, rcx, r11;

  __asm__ volatile(
      "pushq %[flags]\n\t"
      "popfq\n\t"
      "pushfq\n\t"
      "popq %[before]\n\t"
      "leaq 1f(%%rip), %[continuation]\n\t"
      "movabsq $0x1122334455667788, %%rcx\n\t"
      "movabsq $0x8877665544332211, %%r11\n\t"
      "syscall\n\t"
      "1:\n\t"
      "movq %%rcx, %[rcx]\n\t"
      "movq %%r11, %[r11]\n\t"
      "pushfq\n\t"
      "popq %[after]"
      : "+a"(call), [before] "=&r"(before), [after] "=&r"(after),
        [continuation] "=&r"(continuation), [rcx] "=&r"(rcx), [r11] "=&r"(r11)
      : [flags] "r"(flags)
      : "rcx", "rdx", "r11", "cc", "memory");

  uint64_t saved_flags = before & ~UINT64_C(0x10000);
  int pid_ok = call == expected_pid && (after & 1) == 0;
  printf("getpid %s, continuation %#" PRIx64 ", RCX %#" PRIx64
         ", RFLAGS before %#" PRIx64 ", R11 %#" PRIx64
         ", RFLAGS after %#" PRIx64 "\n",
         pid_ok ? "matched" : "differed", continuation, rcx, before, r11, after);
  return pid_ok && rcx == continuation && r11 == saved_flags;
}

/* Test two distinct flag words, including both incoming carry values. */
int main(void) {
  uint64_t pid = (uint64_t)getpid();
  int first = observe_syscall(UINT64_C(0x202), pid);
  int second = observe_syscall(UINT64_C(0xad7), pid);
  return first && second ? 0 : 1;
}
