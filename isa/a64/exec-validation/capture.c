#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct snapshot {
  uint64_t registers[8];
  uint64_t sp;
  uint64_t lr;
  uint64_t nzcv;
  _Alignas(16) uint64_t memory[8];
};

_Static_assert(offsetof(struct snapshot, sp) == 64, "SP offset");
_Static_assert(offsetof(struct snapshot, lr) == 72, "LR offset");
_Static_assert(offsetof(struct snapshot, nzcv) == 80, "NZCV offset");
_Static_assert(offsetof(struct snapshot, memory) == 96, "Memory offset");

extern void a64_native_capture(const unsigned char *, struct snapshot *);
extern const unsigned char a64_native_return[];

enum input_plan { SAMPLE, PAIR, SHIFT, FLAGS, MEMORY };
struct audit_snippet {
  const unsigned char *start;
  const unsigned char *end;
  enum input_plan plan;
};

#include "depth-cases.h"

static const uint64_t edges[] = {
  0, 1, 2, UINT64_MAX, UINT64_MAX - 1,
  (UINT64_C(1) << 31) - 1, UINT64_C(1) << 31, (UINT64_C(1) << 31) + 1,
  (UINT64_C(1) << 32) - 1, UINT64_C(1) << 32, (UINT64_C(1) << 32) + 1,
  (UINT64_C(1) << 63) - 1, UINT64_C(1) << 63, (UINT64_C(1) << 63) + 1,
  UINT64_C(0x0123456789abcdef), UINT64_C(0xfedcba9876543210),
};

static const uint64_t shifts[] = {
  0, 1, 31, 32, 33, 63, 64, 65, 95, 96, 127, 128,
  UINT64_MAX, UINT64_C(1) << 32, UINT64_C(1) << 63,
};

enum { EDGE_COUNT = sizeof edges / sizeof edges[0],
       SHIFT_COUNT = sizeof shifts / sizeof shifts[0], RANDOM_COUNT = 24 };

/* Xorshift64 supplies deterministic register and memory words. */
static uint64_t next_word(uint64_t *state) {
  uint64_t value = *state;
  value ^= value << 13;
  value ^= value >> 7;
  value ^= value << 17;
  *state = value;
  return value;
}

static uint64_t platform_register(void) {
  uint64_t value;
  __asm__ volatile("mov %0, x18" : "=r" (value));
  return value;
}

static void put_u64(uint64_t value) {
  fwrite(&value, sizeof value, 1, stdout);
}

static void put_snapshot(const struct snapshot *snapshot) {
  fwrite(snapshot->registers, sizeof(uint64_t), 8, stdout);
  put_u64(snapshot->sp);
  put_u64(snapshot->lr);
  put_u64(snapshot->nzcv);
  fwrite(snapshot->memory, sizeof(uint64_t), 8, stdout);
}

static unsigned edge_trials(enum input_plan plan) {
  if (plan == PAIR)
    return 2 * EDGE_COUNT * EDGE_COUNT;
  if (plan == SHIFT)
    return EDGE_COUNT * SHIFT_COUNT;
  return EDGE_COUNT;
}

static void set_inputs(struct snapshot *snapshot, enum input_plan plan,
                       unsigned trial, uint64_t *random_state) {
  for (unsigned i = 0; i < 8; ++i) {
    snapshot->registers[i] = next_word(random_state);
    snapshot->memory[i] = next_word(random_state);
  }
  snapshot->nzcv = next_word(random_state) & 15;
  if (trial >= edge_trials(plan))
    return;
  snapshot->nzcv = trial & 15;
  for (unsigned i = 0; i < 8; ++i)
    snapshot->memory[i] = edges[(trial + i * 3) % EDGE_COUNT];
  if (plan == PAIR) {
    snapshot->registers[1] = edges[(trial / (2 * EDGE_COUNT)) % EDGE_COUNT];
    snapshot->registers[2] = edges[(trial / 2) % EDGE_COUNT];
    snapshot->nzcv = (snapshot->nzcv & 13) | ((trial & 1) << 1);
  } else if (plan == SHIFT) {
    snapshot->registers[1] = edges[trial / SHIFT_COUNT];
    snapshot->registers[2] = shifts[trial % SHIFT_COUNT];
  } else {
    snapshot->registers[1] = edges[trial];
    snapshot->registers[2] = edges[(trial + 5) % EDGE_COUNT];
  }
  snapshot->registers[4] = edges[(trial + 7) % EDGE_COUNT];
  snapshot->registers[6] = edges[(trial + 11) % EDGE_COUNT];
  snapshot->registers[7] = edges[(trial + 13) % EDGE_COUNT];
}

static int capture(unsigned id, unsigned trial, uint64_t *random_state) {
  const struct audit_snippet *snippet = &snippets[id];
  uintptr_t start = (uintptr_t)snippet->start;
  uintptr_t end = (uintptr_t)snippet->end;
  unsigned bytes = (unsigned)(end - start);
  struct snapshot live;
  set_inputs(&live, snippet->plan, trial, random_state);
  live.registers[3] = (uintptr_t)live.memory;
  live.sp = (uintptr_t)(live.memory + 6);
  live.lr = (uintptr_t)a64_native_return;
  struct snapshot initial = live;
  uint64_t x18 = platform_register();
  a64_native_capture(snippet->start, &live);
  if (platform_register() != x18) {
    fprintf(stderr, "The native snippet changed x18 in case %u, trial %u.\n", id, trial);
    return 1;
  }
  uint32_t header[] = {id, trial, bytes / 4, 0};
  fwrite(header, sizeof(uint32_t), 4, stdout);
  put_u64(start);
  put_u64(initial.lr);
  put_u64((uintptr_t)live.memory);
  put_u64(x18);
  fwrite(snippet->start, 1, bytes, stdout);
  put_snapshot(&initial);
  put_snapshot(&live);
  return 0;
}

int main(void) {
  uint64_t state = UINT64_C(0x6d0f27bd782ea483);
  for (unsigned i = 0; i < sizeof snippets / sizeof snippets[0]; ++i) {
    unsigned count = edge_trials(snippets[i].plan) + RANDOM_COUNT;
    for (unsigned trial = 0; trial < count; ++trial)
      if (capture(i, trial, &state))
        return 1;
  }
  return ferror(stdout) != 0;
}
