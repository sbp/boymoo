/* The existing probe supplies the register trampoline and scratch memory. */
#define main x64_baseline_probe_main
#include "rosetta.c"
#undef main

#include <setjmp.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/ucontext.h>

enum depth_kind {
  ordinary_flags, logic, product, scan, bit_test, carry_input,
  shift_left, shift_right, shift_arithmetic,
  rotate_left, rotate_right, rotate_carry_left, rotate_carry_right,
  divide_u, divide_s, fault_read, fault_write, partial_copy
};

enum depth_profile {
  values, pairs, count_cl, count_immediate, divide_pairs,
  condition_flags, stack_data, string_count
};

/* The low three bits select the observation, with a readable byte count above. */
enum depth_interpretation {
  compare_step, compare_rotation, read_from_zero, write_to_read_only, cross_source_edge
};

struct depth_case {
  struct sample probe;
  enum depth_kind kind;
  unsigned width;
  enum depth_profile profile;
  unsigned arg;
};

#define DECLARE(name, label) extern const unsigned char x64_##name##_##label[];
#define X64_DEPTH(name, kind, width, profile, arg, setup, ...) \
  DECLARE(name, start) DECLARE(name, end)
#define X64_DEPTH_BRANCH(name, kind, width, profile, arg, setup, ...) \
  X64_DEPTH(name, kind, width, profile, arg, setup) DECLARE(name, target)
#define X64_DEPTH_SHORT X64_DEPTH_BRANCH
#include "depth-cases.h"
#undef X64_DEPTH_SHORT
#undef X64_DEPTH_BRANCH
#undef X64_DEPTH
#undef DECLARE

static const struct depth_case depth_cases[] = {
#define X64_DEPTH(name, kind, width, profile, arg, setup, ...) \
  { {#name, x64_##name##_start, x64_##name##_end, NULL, 0, setup, 0, NULL}, \
    kind, width, profile, arg },
#define X64_DEPTH_BRANCH(name, kind, width, profile, arg, setup, ...) \
  { {#name, x64_##name##_start, x64_##name##_end, x64_##name##_target, 0, setup, 0, NULL}, \
    kind, width, profile, arg },
#define X64_DEPTH_SHORT X64_DEPTH_BRANCH
#include "depth-cases.h"
#undef X64_DEPTH_SHORT
#undef X64_DEPTH_BRANCH
#undef X64_DEPTH
};

struct depth_record {
  char name[64];
  uint64_t length;
  unsigned char code[16];
  uint64_t flag_mask;
  uint64_t register_mask;
  uint64_t scratch;
  uint64_t signal;
  uint64_t interpretation;
  struct snapshot before;
  struct snapshot after;
  unsigned char before_memory[128];
  unsigned char after_memory[128];
};

_Static_assert(sizeof(struct depth_record) == 672, "record bytes");
_Static_assert(offsetof(struct depth_record, before) == 128, "input registers");
_Static_assert(offsetof(struct depth_record, before_memory) == 416, "input memory");

static const uint64_t word_edges[] = {
  0, 1, 2, UINT64_MAX - 1, UINT64_MAX,
  (UINT64_C(1) << 31) - 1, UINT64_C(1) << 31, (UINT64_C(1) << 31) + 1,
  (UINT64_C(1) << 32) - 1, UINT64_C(1) << 32, (UINT64_C(1) << 32) + 1,
  (UINT64_C(1) << 63) - 1, UINT64_C(1) << 63, (UINT64_C(1) << 63) + 1,
  127, 128, 129, 255, 256, 257,
  32767, 32768, 32769, 65535, 65536, 65537
};
static const uint64_t count_edges[] = {
  0, 1, 2, 7, 8, 9, 10, 15, 16, 17, 18, 31, 32, 33, 63, 64, 65, 127, 128, 255, 257,
  UINT64_MAX
};
static const unsigned string_counts[] = {0, 1, 2, 7, 8, 15, 16, 31, 32, 63, 64};
static uint64_t seed = UINT64_C(0x83a4b1c2d3f09e57);
static const uint64_t all_flags = UINT64_C(0x3f7fd7);

static uint64_t next_word(void) {
  seed ^= seed >> 12;
  seed ^= seed << 25;
  seed ^= seed >> 27;
  return seed * UINT64_C(0x2545f4914f6cdd1d);
}

static sigjmp_buf probe_return;
static volatile sig_atomic_t signal_received;
static volatile struct snapshot fault_snapshot;
static unsigned char *read_only_page;
static size_t page_size;

/* The macOS signal frame supplies the faulting instruction's state. */
static void depth_signal(int signal, siginfo_t *info, void *machine_context) {
  (void)info;
  const ucontext_t *context = machine_context;
  const _STRUCT_X86_THREAD_STATE64 *thread = &context->uc_mcontext->__ss;
  fault_snapshot.registers[0] = thread->__rax;
  fault_snapshot.registers[1] = thread->__rcx;
  fault_snapshot.registers[2] = thread->__rdx;
  fault_snapshot.registers[3] = thread->__rbx;
  fault_snapshot.registers[4] = thread->__rsp;
  fault_snapshot.registers[5] = thread->__rbp;
  fault_snapshot.registers[6] = thread->__rsi;
  fault_snapshot.registers[7] = thread->__rdi;
  fault_snapshot.registers[8] = thread->__r8;
  fault_snapshot.registers[9] = thread->__r9;
  fault_snapshot.registers[10] = thread->__r10;
  fault_snapshot.registers[11] = thread->__r11;
  fault_snapshot.registers[12] = thread->__r12;
  fault_snapshot.registers[13] = thread->__r13;
  fault_snapshot.registers[14] = thread->__r14;
  fault_snapshot.registers[15] = thread->__r15;
  fault_snapshot.flags = thread->__rflags;
  fault_snapshot.pc = thread->__rip;
  signal_received = signal;
  siglongjmp(probe_return, 1);
}

static int install_signal_handlers(void) {
  static unsigned char stack_bytes[65536];
  stack_t stack = { .ss_sp = stack_bytes, .ss_size = sizeof(stack_bytes) };
  struct sigaction action = {
    .sa_sigaction = depth_signal, .sa_flags = SA_ONSTACK | SA_SIGINFO
  };
  const int signals[] = {SIGFPE, SIGSEGV, SIGBUS, SIGILL};
  if (sigaltstack(&stack, NULL) != 0 || sigemptyset(&action.sa_mask) != 0)
    return 1;
  for (size_t i = 0; i < sizeof(signals) / sizeof(signals[0]); ++i) {
    if (sigaction(signals[i], &action, NULL) != 0)
      return 1;
  }
  return 0;
}

static int enter_probe(void) {
  signal_received = 0;
  if (sigsetjmp(probe_return, 1) == 0)
    x64_probe();
  return signal_received;
}

/* The readable page has an inaccessible neighbor in either direction. */
static int install_guarded_page(void) {
  long size = sysconf(_SC_PAGESIZE);
  if (size <= 0)
    return 1;
  page_size = (size_t)size;
  unsigned char *pages = mmap(NULL, 3 * page_size, PROT_NONE,
                              MAP_PRIVATE | MAP_ANON, -1, 0);
  if (pages == MAP_FAILED)
    return 1;
  read_only_page = pages + page_size;
  return mprotect(read_only_page, page_size, PROT_READ) != 0;
}

static uint64_t word_mask(unsigned width) {
  return width == 64 ? UINT64_MAX : (UINT64_C(1) << width) - 1;
}

static int rotates(enum depth_kind kind) {
  return kind >= rotate_left && kind <= rotate_carry_right;
}

static unsigned masked_count(const struct depth_case *test, uint64_t count) {
  return (unsigned)count & (test->width == 64 ? 63U : 31U);
}

/* Select every defined flag, including flags preserved by the instruction. */
static uint64_t defined_flags(const struct depth_case *test, uint64_t count) {
  unsigned masked = masked_count(test, count);
  switch (test->kind) {
  case logic: return all_flags & ~(uint64_t)A;
  case product: return all_flags & ~(uint64_t)(P | A | Z | S);
  case scan: return all_flags & ~(uint64_t)(C | P | A | S | O);
  case bit_test: return all_flags & ~(uint64_t)(P | A | S | O);
  case divide_u:
  case divide_s: return all_flags & ~(uint64_t)(C | P | A | Z | S | O);
  case shift_left:
  case shift_right:
  case shift_arithmetic:
    if (masked == 0)
      return all_flags;
    return all_flags & ~(uint64_t)(A | (masked == 1 ? 0 : O) |
      (test->kind != shift_arithmetic && masked >= test->width ? C : 0));
  default: return all_flags;
  }
}

/* Compare a rotation against its bit-at-a-time operation and flag rules. */
static int check_rotation(const struct depth_case *test, const struct depth_record *record,
                          uint64_t count) {
  const unsigned width = test->width;
  const uint64_t mask = word_mask(width);
  const unsigned masked = masked_count(test, count);
  const int through = test->kind == rotate_carry_left || test->kind == rotate_carry_right;
  const int left = test->kind == rotate_left || test->kind == rotate_carry_left;
  const unsigned places = masked % (width + (unsigned)through);
  uint64_t value = record->before.registers[0] & mask;
  unsigned carry = (unsigned)(record->before.flags & C);
  for (unsigned i = 0; i < places; ++i) {
    unsigned out;
    if (left) {
      out = (unsigned)(value >> (width - 1));
      value = ((value << 1) & mask) | (through ? carry : out);
    } else {
      out = (unsigned)(value & 1);
      value = (value >> 1) | ((uint64_t)(through ? carry : out) << (width - 1));
    }
    carry = out;
  }

  uint64_t expected_flags = record->before.flags;
  uint64_t defined = all_flags;
  if ((through && places != 0) || (!through && masked != 0)) {
    if (!through)
      carry = (unsigned)(left ? value & 1 : value >> (width - 1));
    expected_flags = (expected_flags & ~(uint64_t)C) | carry;
    if (masked == 1) {
      unsigned sign = (unsigned)(value >> (width - 1));
      unsigned other = left ? carry : (unsigned)((value >> (width - 2)) & 1);
      expected_flags = (expected_flags & ~(uint64_t)O) | ((sign ^ other) ? O : 0);
    } else {
      defined &= ~(uint64_t)O;
    }
  }
  if (masked != 1 && (!through || masked != 0))
    defined &= ~(uint64_t)O;
  uint64_t expected_register = value;
  if (width < 32)
    expected_register |= record->before.registers[0] & ~mask;
  int mismatch = record->signal != 0 ||
    record->after.registers[0] != expected_register ||
    ((record->after.flags ^ expected_flags) & defined) != 0 ||
    record->after.pc != (uintptr_t)test->probe.end ||
    memcmp(record->before.registers + 1, record->after.registers + 1, 15 * sizeof(uint64_t)) != 0 ||
    memcmp(record->before_memory, record->after_memory, sizeof(record->before_memory)) != 0;
  if (mismatch) {
    fprintf(stderr, "%s count=%" PRIu64 " signal=%" PRIu64
            " rax-in=%016" PRIx64 " rax-expected=%016" PRIx64 " rax-rosetta=%016" PRIx64
            " flags-in=%" PRIx64 " flags-mask=%" PRIx64 " flags-expected=%" PRIx64
            " flags-rosetta=%" PRIx64 "\n",
            record->name, count, record->signal, record->before.registers[0],
            expected_register, record->after.registers[0], record->before.flags, defined,
            expected_flags & defined, record->after.flags & defined);
  }
  return mismatch;
}

static unsigned trials(const struct depth_case *test) {
  const unsigned words = sizeof(word_edges) / sizeof(word_edges[0]);
  const unsigned counts = sizeof(count_edges) / sizeof(count_edges[0]);
  const unsigned paired_carries = test->kind == carry_input ? 2 : 1;
  if (test->kind == fault_write)
    return test->profile == count_cl ? counts : 1;
  switch (test->profile) {
  case pairs:
  case divide_pairs: return words * words * paired_carries + 32;
  case count_cl: return words * counts + 32;
  case condition_flags: return 64;
  case string_count: return 2 * sizeof(string_counts) / sizeof(string_counts[0]);
  default: return words * paired_carries + 24;
  }
}

static uint64_t initialise(const struct depth_case *test, unsigned trial, uint64_t *right) {
  prepare(&test->probe);
  const unsigned words = sizeof(word_edges) / sizeof(word_edges[0]);
  const unsigned counts = sizeof(count_edges) / sizeof(count_edges[0]);
  uint64_t a = next_word();
  uint64_t b = next_word();
  uint64_t flags = next_word();
  unsigned input_trial = test->kind == carry_input ? trial / 2 : trial;
  if (test->profile == pairs || test->profile == divide_pairs) {
    if (input_trial < words * words) {
      a = word_edges[input_trial / words];
      b = word_edges[input_trial % words];
    }
  } else if (test->profile == count_cl) {
    if (trial < words * counts) {
      a = word_edges[trial / counts];
      b = count_edges[trial % counts];
    }
  } else if (input_trial < words) {
    a = word_edges[input_trial];
    b = word_edges[(input_trial + 5) % words];
  }

  x64_before.registers[0] = a;
  x64_before.registers[1] = b;
  x64_before.registers[2] = next_word();
  x64_before.registers[3] = a ^ b;
  x64_before.registers[8] = next_word();
  x64_before.registers[9] = b;
  if (test->probe.setup != branch_register)
    x64_before.registers[10] = a;
  x64_before.registers[11] = next_word();
  x64_before.registers[14] = next_word();
  x64_before.registers[15] = next_word();
  memcpy(x64_scratch + 16, &a, sizeof(a));
  if (test->profile != count_cl && test->profile != count_immediate)
    memcpy(x64_scratch + 16, &b, sizeof(b));

  x64_before.flags = 0x202 | (flags & (C | P | A | Z | S | D | O));
  if (test->kind == carry_input)
    x64_before.flags = (x64_before.flags & ~(uint64_t)C) | (trial & 1);
  if (test->profile == condition_flags) {
    const unsigned flag_list[] = {C, P, Z, S, O, D};
    x64_before.flags = 0x202 | (flags & A);
    for (unsigned i = 0; i < sizeof(flag_list) / sizeof(flag_list[0]); ++i)
      if ((trial >> i) & 1)
        x64_before.flags |= flag_list[i];
  }
  if (test->profile == divide_pairs) {
    int negative = test->kind == divide_s && ((a >> (test->width - 1)) & 1);
    int vary_high = trial >= words * words && (trial & 1);
    if (test->width == 8) {
      if (!vary_high)
        x64_before.registers[0] = (a & ~UINT64_C(0xff00)) | (negative ? 0xff00 : 0);
    } else {
      x64_before.registers[2] = vary_high ? next_word() : negative ? UINT64_MAX : 0;
    }
  }
  if (test->profile == stack_data)
    memcpy(x64_scratch + 96, &a, sizeof(a));
  if (test->profile == string_count) {
    unsigned count = string_counts[trial / 2];
    unsigned backwards = trial & 1;
    unsigned src = test->arg ? (backwards ? 96 : 8) : (backwards ? 63 : 0);
    unsigned dst = test->arg ? (backwards ? 95 : 9) : (backwards ? 127 : 64);
    x64_before.registers[1] = count;
    x64_before.registers[6] = (uintptr_t)(x64_scratch + src);
    x64_before.registers[7] = (uintptr_t)(x64_scratch + dst);
    x64_before.flags = (x64_before.flags & ~(uint64_t)D) | (backwards ? D : 0);
    if (test->kind == partial_copy) {
      x64_before.registers[1] = count + 3;
      x64_before.registers[6] = (uintptr_t)(backwards
        ? read_only_page - 1 + count : read_only_page + page_size - count);
    }
  }
  if (test->kind == fault_read)
    x64_before.registers[13] = 0;
  if (test->kind == fault_write)
    x64_before.registers[13] = (uintptr_t)read_only_page;
  *right = b;
  return test->profile == count_immediate ? test->arg : b;
}

int main(void) {
  if (install_signal_handlers()) {
    perror("installing signal handlers");
    return 1;
  }
  if (install_guarded_page()) {
    perror("mapping a guarded read-only page");
    return 1;
  }
  unsigned records = 0, rotations = 0, rotation_differences = 0;
  for (size_t i = 0; i < sizeof(depth_cases) / sizeof(depth_cases[0]); ++i) {
    const struct depth_case *test = &depth_cases[i];
    size_t length = (uintptr_t)test->probe.end - (uintptr_t)test->probe.start;
    if (length == 0 || length > 15) {
      fprintf(stderr, "%s invalid instruction length %zu\n", test->probe.name, length);
      return 1;
    }
    for (unsigned trial = 0; trial < trials(test); ++trial) {
      struct depth_record record = {0};
      uint64_t right;
      uint64_t count = initialise(test, trial, &right);
      snprintf(record.name, sizeof(record.name), "%s.%u", test->probe.name, trial);
      record.length = length;
      memcpy(record.code, test->probe.start, length);
      record.register_mask = test->kind == scan && (right & word_mask(test->width)) == 0
        ? 0xfffe : 0xffff;
      record.scratch = (uintptr_t)x64_scratch;
      if (rotates(test->kind))
        record.interpretation = compare_rotation;
      else if (test->kind == fault_read)
        record.interpretation = read_from_zero;
      else if (test->kind == fault_write)
        record.interpretation = write_to_read_only;
      else if (test->kind == partial_copy)
        record.interpretation = cross_source_edge + 8 * string_counts[trial / 2];
      memcpy(record.before_memory, x64_scratch, sizeof(record.before_memory));
      record.signal = (unsigned)enter_probe();
      record.before = x64_before;
      record.after = record.signal == 0 ? x64_after : fault_snapshot;
      /* The fault handler's saved resume flag is outside the instruction state. */
      record.flag_mask = record.signal == 0 ? defined_flags(test, count)
        : all_flags & ~(UINT64_C(1) << 16);
      memcpy(record.after_memory, x64_scratch, sizeof(record.after_memory));
      if (rotates(test->kind)) {
        ++rotations;
        rotation_differences += (unsigned)check_rotation(test, &record, count);
      }
      if (fwrite(&record, sizeof(record), 1, stdout) != 1)
        return 1;
      ++records;
    }
  }
  fprintf(stderr, "%u total observations, %u rotations, %u rotation differences\n",
          records, rotations, rotation_differences);
  return fflush(stdout) != 0;
}
