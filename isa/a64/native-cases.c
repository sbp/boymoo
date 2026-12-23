#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct a64_snapshot {
  uint64_t registers[8];
  uint64_t sp;
  uint64_t lr;
  uint64_t nzcv;
  _Alignas(16) uint64_t memory[8];
};

_Static_assert(offsetof(struct a64_snapshot, sp) == 64, "SP offset");
_Static_assert(offsetof(struct a64_snapshot, lr) == 72, "LR offset");
_Static_assert(offsetof(struct a64_snapshot, nzcv) == 80, "NZCV offset");
_Static_assert(offsetof(struct a64_snapshot, memory) == 96, "memory offset");

extern const unsigned char a64_native_return[];
extern void a64_native_capture(const unsigned char *, struct a64_snapshot *);

#define A64_CASES(case) \
  case(wide_moves) \
  case(add_flags) \
  case(sub_flags) \
  case(compare) \
  case(compare_immediate) \
  case(compare_negative) \
  case(shifted_arithmetic) \
  case(subtract_register_flags) \
  case(logical) \
  case(logical_flags) \
  case(test_register) \
  case(test_immediate) \
  case(fixed_shifts) \
  case(variable_shifts) \
  case(multiply) \
  case(division) \
  case(select) \
  case(word_memory) \
  case(byte_memory) \
  case(pair_memory) \
  case(single_writeback) \
  case(branch) \
  case(branch_link) \
  case(seed_forms) \
  case(seed_arithmetic)

#define A64_DECLARE(name) \
  extern const unsigned char a64_native_##name[], a64_native_##name##_end[];
A64_CASES(A64_DECLARE)

struct a64_case {
  const char *name;
  const unsigned char *start;
  const unsigned char *end;
};

#define A64_ENTRY(name) { #name, a64_native_##name, a64_native_##name##_end },
static const struct a64_case cases[] = { A64_CASES(A64_ENTRY) };

/* Print a snapshot as (registers SP LR NZCV memory). */
static void print_snapshot(const struct a64_snapshot *snapshot) {
  printf("((");
  for (size_t i = 0; i < 8; i++)
    printf("%s#x%016" PRIx64, i ? " " : "", snapshot->registers[i]);
  printf(") #x%016" PRIx64 " #x%016" PRIx64 " #x%" PRIx64 " (",
         snapshot->sp, snapshot->lr, snapshot->nzcv);
  for (size_t i = 0; i < 8; i++)
    printf("%s#x%016" PRIx64, i ? " " : "", snapshot->memory[i]);
  printf("))");
}

/* Run one snippet and print its words and both snapshots as ACL2 data. */
static void print_case(const struct a64_case *test, uint64_t nzcv) {
  struct a64_snapshot snapshot = {
    .registers = {0, INT64_MAX, UINT64_C(0x8000000000000000), 0, 9, UINT64_MAX,
                  UINT64_C(0x0123456789abcdef), UINT64_C(0xfedcba9876543210)},
    .nzcv = nzcv,
    .memory = {UINT64_C(0x8070605040302010), UINT64_C(0x1122334455667788),
               UINT64_C(0x0001020304050607), UINT64_C(0x1020304050607080),
               UINT64_C(0x1122334455667788), UINT64_C(0x99aabbccddeeff00),
               UINT64_C(0x8877665544332211), UINT64_C(0xffeeddccbbaa9988)}
  };
  uintptr_t start = (uintptr_t)test->start;
  uintptr_t end = (uintptr_t)test->end;
  uintptr_t finish = (uintptr_t)a64_native_return;
  uintptr_t memory = (uintptr_t)snapshot.memory;
  snapshot.registers[3] = memory;
  snapshot.sp = memory + 6 * sizeof(uint64_t);
  snapshot.lr = finish;

  printf("(:%s #x%" PRIxPTR " #x%" PRIxPTR " #x%" PRIxPTR " (",
         test->name, start, finish, memory);
  for (uintptr_t pc = start; pc < end; pc += sizeof(uint32_t)) {
    uint32_t word;
    memcpy(&word, (const void *)pc, sizeof(word));
    printf("%s#x%08" PRIx32, pc == start ? "" : " ", word);
  }
  printf(") ");
  print_snapshot(&snapshot);
  a64_native_capture(test->start, &snapshot);
  putchar(' ');
  print_snapshot(&snapshot);
  puts(")");
}

/* Each snippet runs once with carry clear and once with carry set. */
int main(void) {
  puts("(");
  for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
    print_case(&cases[i], 0x9);
    print_case(&cases[i], 0x6);
  }
  puts(")");
  return ferror(stdout) != 0;
}
