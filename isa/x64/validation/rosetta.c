#define _DARWIN_C_SOURCE

#include <inttypes.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* These offsets are used by the assembly entry and capture routines. */
struct snapshot {
  uint64_t registers[16];
  uint64_t flags;
  uint64_t pc;
};

_Static_assert(offsetof(struct snapshot, flags) == 128, "flags offset");
_Static_assert(offsetof(struct snapshot, pc) == 136, "PC offset");

struct snapshot x64_before;
struct snapshot x64_after;
uint64_t x64_host_stack;
const unsigned char *x64_probe_address;
_Alignas(16) unsigned char x64_scratch[128];

extern void x64_probe(void);

#define X64_DECLARE(name, label) extern const unsigned char x64_##name##_##label[];
#define X64_CASE(name, mask, setup, ...) X64_DECLARE(name, start) X64_DECLARE(name, end)
#define X64_BRANCH(name, mask, setup, ...) X64_CASE(name, mask, setup) X64_DECLARE(name, target)
#define X64_SHORT_BRANCH X64_BRANCH
#define X64_FAR_BRANCH X64_BRANCH
#define X64_FAULT(name, reason, signal, setup, ...) X64_CASE(name, 0, setup)
#include "rosetta-cases.h"
#undef X64_FAULT
#undef X64_FAR_BRANCH
#undef X64_SHORT_BRANCH
#undef X64_BRANCH
#undef X64_CASE
#undef X64_DECLARE

/* These masks select the architectural status and direction flags. */
enum {
  C = 1, P = 4, A = 16, Z = 64, S = 128, D = 1024, O = 2048,
  ALL = C | P | A | Z | S | D | O,
  LOGICAL = C | P | Z | S | D | O,
  PRODUCT = C | O | D,
  SHIFT_ONE = LOGICAL,
  SHIFT_MANY = LOGICAL & ~O,
  SCAN = Z | D,
  BIT_TEST = C | Z | D
};

/* Most probes share an input; these cases vary registers or flags. */
enum setup {
  ordinary, overflow, divide_unsigned, divide_signed, count_masked_zero,
  branch_register, return_to_target, pop_pointer, direction_down, count_zero,
  displacement_32, overlapping_copy, zero_r9, divide_overflow,
  divide_word_unsigned, divide_word_signed, divide_byte_unsigned, divide_byte_signed
};

struct sample {
  const char *name;
  const unsigned char *start;
  const unsigned char *end;
  const unsigned char *target;
  unsigned flag_mask;
  enum setup setup;
  int signal;
  const char *stop;
};

static const struct sample samples[] = {
#define X64_CASE(name, mask, setup, ...) \
  { #name, x64_##name##_start, x64_##name##_end, NULL, mask, setup, 0, NULL },
#define X64_BRANCH(name, mask, setup, ...) \
  { #name, x64_##name##_start, x64_##name##_end, x64_##name##_target, mask, setup, 0, NULL },
#define X64_SHORT_BRANCH X64_BRANCH
#define X64_FAR_BRANCH X64_BRANCH
#define X64_FAULT(name, reason, signal, setup, ...) \
  { #name, x64_##name##_start, x64_##name##_end, NULL, 0, setup, signal, reason },
#include "rosetta-cases.h"
#undef X64_FAULT
#undef X64_FAR_BRANCH
#undef X64_SHORT_BRANCH
#undef X64_BRANCH
#undef X64_CASE
};

/* The test stack and all other data operands lie within the scratch bytes. */
static void prepare(const struct sample *sample) {
  const uint64_t initial[16] = {
    0x8350123489abcdef, 3, 0x8877665544332211, 0xfedcba9876543210,
    (uintptr_t)(x64_scratch + 96), (uintptr_t)(x64_scratch + 48),
    (uintptr_t)(x64_scratch + 8), (uintptr_t)(x64_scratch + 32),
    0x0102030405060708, 0x782f4b37899e00c7, 2, 0x0f1e2d3c4b5a6978,
    (uintptr_t)(x64_scratch + 64), (uintptr_t)(x64_scratch + 16),
    0x36274859a0b1c2d3, 0x4c8e202122232425
  };
  memcpy(x64_before.registers, initial, sizeof(initial));
  x64_before.flags = 0x202 | C | P | A | O;
  x64_before.pc = (uintptr_t)sample->start;
  x64_probe_address = sample->start;
  for (size_t i = 0; i < sizeof(x64_scratch); ++i)
    x64_scratch[i] = (unsigned char)(i * 17 + 19);

  switch (sample->setup) {
  case ordinary:
    break;
  case overflow:
    x64_before.registers[0] = INT64_MAX;
    break;
  case divide_unsigned:
    x64_before.registers[2] = 1;
    x64_before.registers[9] = 7;
    break;
  case divide_signed:
    x64_before.registers[0] = (uint64_t)-100;
    x64_before.registers[2] = UINT64_MAX;
    x64_before.registers[9] = 9;
    break;
  case divide_word_unsigned:
    x64_before.registers[0] = UINT64_C(0x8350123489ab3039);
    x64_before.registers[2] = UINT64_C(0x8877665544330001);
    x64_before.registers[9] = 7;
    break;
  case divide_word_signed:
    x64_before.registers[0] = UINT64_C(0x8350123489abfed4);
    x64_before.registers[2] = UINT64_C(0x887766554433ffff);
    x64_before.registers[9] = 7;
    break;
  case divide_byte_unsigned:
    x64_before.registers[0] = UINT64_C(0x8350123489ab03e8);
    x64_before.registers[9] = 7;
    break;
  case divide_byte_signed:
    x64_before.registers[0] = UINT64_C(0x8350123489abff9c);
    x64_before.registers[9] = 7;
    break;
  case count_masked_zero:
    x64_before.registers[1] = 64;
    break;
  case branch_register:
    x64_before.registers[10] = (uintptr_t)sample->target;
    break;
  case return_to_target: {
    uint64_t address = (uintptr_t)sample->target;
    memcpy(x64_scratch + 96, &address, sizeof(address));
    break;
  }
  case pop_pointer: {
    uint64_t address = (uintptr_t)(x64_scratch + 80);
    memcpy(x64_scratch + 96, &address, sizeof(address));
    break;
  }
  case direction_down:
    x64_before.flags |= D;
    break;
  case count_zero:
    x64_before.registers[1] = 0;
    break;
  case displacement_32:
    x64_before.registers[10] = (uintptr_t)x64_scratch - 128;
    break;
  case overlapping_copy:
    x64_before.registers[1] = 9;
    x64_before.registers[7] = x64_before.registers[6] + 1;
    break;
  case zero_r9:
    x64_before.registers[9] = 0;
    break;
  case divide_overflow:
    x64_before.registers[0] = UINT64_C(1) << 63;
    x64_before.registers[2] = UINT64_MAX;
    x64_before.registers[9] = UINT64_MAX;
    break;
  }
}

/* Report an instruction exception from the child's alternate signal stack. */
static void report_signal(int signal) {
  _exit(128 + signal);
}

/* Check the actual signal before recording an exception observation. */
static int execute_sample(const struct sample *sample) {
  if (sample->signal == 0) {
    x64_probe();
    return 0;
  }

  pid_t child = fork();
  if (child == 0) {
    static unsigned char signal_stack[65536];
    stack_t stack = { .ss_sp = signal_stack, .ss_size = sizeof(signal_stack) };
    struct sigaction action = { .sa_handler = report_signal, .sa_flags = SA_ONSTACK };
    if (sigaltstack(&stack, NULL) != 0 ||
        sigemptyset(&action.sa_mask) != 0 ||
        sigaction(sample->signal, &action, NULL) != 0)
      _exit(2);
    x64_probe();
    _exit(0);
  }

  int status;
  if (child < 0 || waitpid(child, &status, 0) < 0) {
    perror(sample->name);
    return 1;
  }
  if (!WIFEXITED(status) || WEXITSTATUS(status) != 128 + sample->signal) {
    fprintf(stderr, "%s: expected signal %d, child status %#x\n",
            sample->name, sample->signal, status);
    return 1;
  }
  return 0;
}

/* Write a list of byte values for the ACL2 comparison. */
static void print_bytes(const unsigned char *bytes, size_t n) {
  putchar('(');
  for (size_t i = 0; i < n; ++i)
    printf("%s%u", i ? " " : "", (unsigned)bytes[i]);
  putchar(')');
}

/* Write all sixteen general registers in encoding order. */
static void print_registers(const uint64_t *registers) {
  putchar('(');
  for (size_t i = 0; i < 16; ++i)
    printf("%s%" PRIu64, i ? " " : "", registers[i]);
  putchar(')');
}

/* Write the initial state and observed outcome of one instruction. */
static int emit_sample(const struct sample *sample) {
  size_t length = (uintptr_t)sample->end - (uintptr_t)sample->start;
  if (length == 0 || length > 15) {
    fprintf(stderr, "%s has an invalid instruction length\n", sample->name);
    return 1;
  }

  prepare(sample);
  unsigned char before[sizeof(x64_scratch)];
  memcpy(before, x64_scratch, sizeof(before));
  if (execute_sample(sample) != 0)
    return 1;

  printf("    (\"%s\"\n     (%" PRIu64 " ", sample->name, x64_before.pc);
  print_bytes(sample->start, length);
  printf("\n      ");
  print_registers(x64_before.registers);
  printf("\n      %" PRIu64 " %" PRIuPTR "\n      ",
         x64_before.flags, (uintptr_t)x64_scratch);
  print_bytes(before, sizeof(before));
  if (sample->stop != NULL) {
    printf(")\n     %s\n     0)\n", sample->stop);
    return 0;
  }
  printf(")\n     (%" PRIu64 "\n      ", x64_after.pc);
  print_registers(x64_after.registers);
  printf("\n      %" PRIu64 "\n      ", x64_after.flags);
  print_bytes(x64_scratch, sizeof(x64_scratch));
  printf(")\n     %u)\n", sample->flag_mask);
  return 0;
}

/* The output book holds one ACL2 constant with all observations. */
int main(void) {
  puts("(in-package \"BOYMOO-ISA\")\n\n(defconst *x64-rosetta-samples*\n  '(");
  for (size_t i = 0; i < sizeof(samples) / sizeof(samples[0]); ++i)
    if (emit_sample(&samples[i]) != 0)
      return 1;
  puts("    ))");
  return ferror(stdout) != 0;
}
