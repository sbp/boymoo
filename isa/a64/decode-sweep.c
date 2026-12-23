#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FIELD(bit, width) (((UINT32_C(1) << (width)) - 1) << (bit))
#define RD FIELD(0, 5)
#define RN FIELD(5, 5)
#define RM FIELD(16, 5)
#define SF FIELD(31, 1)
#define OPC FIELD(29, 2)
#define SIZE FIELD(30, 2)
#define V FIELD(26, 1)
#define AMOUNT FIELD(10, 6)

/* The unrestricted part of the corpus has one million words. */
enum { random_count = 1000000 };

/* Each family supplies its opcode, variable fields and trials per selector. */
struct encoding {
  const char *name;
  uint32_t opcode;
  uint32_t selectors;
  uint32_t operands;
  unsigned samples;
};

/* The selectors enumerate operation, width, shift and addressing choices.
 * Fixed or reserved selector values are included with the allocated values.
 * Operands not selected for enumeration come from the stated seed. */
static const struct encoding encodings[] = {
  {"address", 0x10000000, SF, FIELD(29, 2) | FIELD(0, 24), 12},
  {"add/sub immediate", 0x11000000, SF | OPC | FIELD(22, 1), FIELD(0, 22), 12},
  {"logical immediate", 0x12000000, SF | OPC | FIELD(10, 13), RN | RD, 1},
  {"move wide", 0x12800000, SF | OPC | FIELD(21, 2), FIELD(0, 21), 12},
  {"bitfield", 0x13000000, SF | OPC | FIELD(10, 13), RN | RD, 1},
  {"logical shifted register", 0x0a000000, SF | OPC | FIELD(21, 3) | AMOUNT, RM | RN | RD, 4},
  {"add/sub register", 0x0b000000, SF | OPC | FIELD(21, 3) | AMOUNT, RM | RN | RD, 4},
  {"add/sub with carry", 0x1a000000, SF | OPC | AMOUNT, RM | RN | RD, 4},
  {"conditional comparison", 0x1a400000, SF | OPC | AMOUNT | FIELD(4, 1), RM | RN | FIELD(0, 4), 4},
  {"conditional selection", 0x1a800000, SF | OPC | AMOUNT, RM | RN | RD, 4},
  {"two-source data processing", 0x1ac00000, SF | FIELD(29, 1) | AMOUNT, RM | RN | RD, 6},
  {"one-source data processing", 0x5ac00000, SF | FIELD(29, 1) | RM | AMOUNT, RN | RD, 1},
  {"three-source data processing", 0x1b000000, SF | OPC | FIELD(21, 3) | AMOUNT, RM | RN | RD, 4},
  {"unsigned-offset transfer", 0x39000000, SIZE | V | FIELD(22, 2), FIELD(0, 22), 10},
  {"signed-offset transfer", 0x38000000, SIZE | V | FIELD(22, 2) | FIELD(10, 2), FIELD(12, 9) | RN | RD, 10},
  {"register-offset transfer", 0x38200000, SIZE | V | FIELD(22, 2) | AMOUNT, RM | RN | RD, 5},
  {"pair transfer", 0x28000000, SIZE | V | FIELD(22, 3), FIELD(0, 22), 12},
  {"immediate branch", 0x14000000, SF, FIELD(0, 26), 24},
  {"conditional branch", 0x54000000, FIELD(0, 5), FIELD(5, 19), 8},
  {"compare and branch", 0x34000000, SF | FIELD(24, 1), FIELD(0, 24), 24},
  {"test bit and branch", 0x36000000, SF | FIELD(19, 6), FIELD(0, 19), 8},
  {"register branch", 0xd61f0000, FIELD(21, 4) | FIELD(0, 5), RN, 5},
  {"exception generation", 0xd4000000, FIELD(21, 3) | FIELD(0, 5), FIELD(5, 16), 8},
  {"hint", 0xd503201f, FIELD(5, 7), 0, 1},
  {"permanently undefined", 0, 0, FIELD(0, 16), 64},
};

/* Both streams begin with the same published seed. */
static const uint64_t seed = UINT64_C(0x684f0d913baa275c);

/* SplitMix64 selects the reproducible operand and unrestricted word streams. */
static uint32_t next_word(uint64_t *state) {
  uint64_t value = (*state += UINT64_C(0x9e3779b97f4a7c15));
  value = (value ^ (value >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  value = (value ^ (value >> 27)) * UINT64_C(0x94d049bb133111eb);
  return (uint32_t)(value ^ (value >> 31));
}

/* A malformed input or failed operation makes the check fail. */
static void die(const char *message) {
  fprintf(stderr, "%s\n", message);
  exit(2);
}

/* Open a work file and report its name if opening fails. */
static FILE *open_file(const char *path, const char *mode) {
  FILE *file = fopen(path, mode);
  if (file == NULL) {
    perror(path);
    exit(2);
  }
  return file;
}

/* Closing a work file also checks for buffered write errors. */
static void close_file(FILE *file) {
  if (fclose(file) != 0) die("Could not close a sweep file.");
}

/* Write the requested low bytes, least significant first. */
static void write_le(FILE *file, uint64_t value, unsigned bytes) {
  for (unsigned i = 0; i < bytes; ++i) {
    if (fputc((int)(value & 255), file) == EOF) die("Could not write a sweep record.");
    value >>= 8;
  }
}

/* Read an unsigned little-endian value from a complete record. */
static uint64_t read_le(FILE *file, unsigned bytes) {
  uint64_t value = 0;
  for (unsigned i = 0; i < bytes; ++i) {
    int byte = fgetc(file);
    if (byte == EOF) die("A sweep record ended unexpectedly.");
    value |= (uint64_t)byte << (8 * i);
  }
  return value;
}

/* Write the unrestricted stream followed by every family's selector trials. */
static void generate(const char *path) {
  FILE *words = open_file(path, "wb");
  uint64_t state = seed;
  for (unsigned n = 0; n < random_count; ++n) write_le(words, next_word(&state), 4);
  printf("seed=%016" PRIx64 "\n%u\tunrestricted words\n", seed, random_count);

  state = seed;
  for (size_t i = 0; i < sizeof encodings / sizeof encodings[0]; ++i) {
    const struct encoding *family = &encodings[i];
    uint32_t mask = family->selectors;
    if ((family->opcode & (mask | family->operands)) != 0 ||
        (mask & family->operands) != 0) die("A family has overlapping fields.");
    uint32_t selector = 0;
    unsigned count = 0;
    do {
      for (unsigned n = 0; n < family->samples; ++n) {
        uint32_t payload = next_word(&state) & family->operands;
        write_le(words, family->opcode | selector | payload, 4);
        ++count;
      }
      selector = (selector - mask) & mask;
    } while (selector != 0);
    printf("%u\t%s\n", count, family->name);
  }
  close_file(words);
}

/* An operand is a keyword or an integer with explicit signedness. */
struct operand {
  const char *keyword;
  uint64_t number;
  bool negative;
};

/* A normalized instruction has a tag and up to six operands. */
struct instruction {
  const char *tag;
  unsigned count;
  struct operand args[6];
  const char *refusal_rule;
};

/* The printed register gives its width, number and stack pointer role. */
struct register_name {
  unsigned width;
  unsigned number;
  bool stack;
};

/* Keep the original line alongside the parsed instruction and operands. */
struct disassembly {
  uint64_t pc;
  uint32_t word;
  char line[512];
  char mnemonic[24];
  char tokens[512];
  const char *args[10];
  unsigned count;
  const char *mode;
};

/* Represent a nonnegative integer operand. */
static struct operand number(uint64_t value) {
  return (struct operand){.number = value};
}

/* Subtract an address from the printed target to recover its displacement. */
static struct operand difference(uint64_t target, uint64_t pc) {
  uint64_t delta = target - pc;
  return (struct operand){.number = delta, .negative = (delta >> 63) != 0};
}

/* Represent an instruction operand written as a keyword. */
static struct operand keyword(const char *name) {
  return (struct operand){.keyword = name};
}

/* Collect the normalized operands in the order expected by the model. */
static struct instruction instruction(const char *tag, unsigned count,
                                      const struct operand args[]) {
  struct instruction result = {.tag = tag, .count = count};
  if (count != 0) memcpy(result.args, args, count * sizeof args[0]);
  return result;
}

/* The operand arguments determine the arity of the instruction. */
#define INSTRUCTION(tag, ...) instruction( \
  tag, sizeof((struct operand[]){__VA_ARGS__}) / sizeof(struct operand), \
  (struct operand[]){__VA_ARGS__})

/* An absent tag represents an instruction outside the modelled families. */
static struct instruction outside(void) {
  return (struct instruction){0};
}

/* Test a complete disassembly token. */
static bool is(const char *text, const char *expected) {
  return strcmp(text, expected) == 0;
}

/* Test a mnemonic prefix shared by several spellings. */
static bool begins(const char *text, const char *prefix) {
  return strncmp(text, prefix, strlen(prefix)) == 0;
}

/* Find the next nonblank character in a line. */
static const char *skip_spaces(const char *text) {
  while (isspace((unsigned char)*text)) ++text;
  return text;
}

/* An unexpected operand format leaves the source word in the diagnostic. */
static void bad_operands(const struct disassembly *row) {
  fprintf(stderr, "Unexpected LLVM operands for word %08" PRIx32 ": %s",
          row->word, row->line);
  exit(2);
}

/* Read an LLVM instruction line and retain addressing punctuation as a mode. */
static bool parse_disassembly(char *line, struct disassembly *row) {
  const char *start = skip_spaces(line);
  char *end;
  if (!isxdigit((unsigned char)*start)) return false;
  uint64_t pc = strtoull(start, &end, 16);
  if (*end != ':') return false;
  start = skip_spaces(end + 1);
  unsigned long word = strtoul(start, &end, 16);
  if (end - start != 8 || !isspace((unsigned char)*end)) return false;
  row->pc = pc;
  row->word = (uint32_t)word;
  strcpy(row->line, line);

  start = skip_spaces(end);
  size_t mnemonic_length = strcspn(start, " \t\r\n");
  if (mnemonic_length >= sizeof row->mnemonic) die("An LLVM mnemonic is too long.");
  memcpy(row->mnemonic, start, mnemonic_length);
  row->mnemonic[mnemonic_length] = '\0';
  start = skip_spaces(start + mnemonic_length);
  strcpy(row->tokens, start);

  row->mode = NULL;
  char *close = strchr(row->tokens, ']');
  if (close != NULL) {
    const char *after = skip_spaces(close + 1);
    row->mode = *after == '!' ? "PRE" : *after == ',' ? "POST" : "OFFSET";
  }
  row->tokens[strcspn(row->tokens, ";<")] = '\0';
  row->count = 0;
  char *rest;
  for (char *part = strtok_r(row->tokens, " \t,[]!\r\n", &rest);
       part != NULL && row->count < sizeof row->args / sizeof row->args[0];
       part = strtok_r(NULL, " \t,[]!\r\n", &rest)) {
    row->args[row->count++] = part;
  }
  return true;
}

/* An omitted operand has an empty spelling. */
static const char *arg(const struct disassembly *row, unsigned i) {
  return i < row->count ? row->args[i] : "";
}

/* Identify an integer register and its width, including architectural aliases. */
static struct register_name parse_register(const char *text) {
  if (is(text, "sp")) return (struct register_name){64, 31, true};
  if (is(text, "wsp")) return (struct register_name){32, 31, true};
  if (is(text, "fp")) return (struct register_name){64, 29, false};
  if (is(text, "lr")) return (struct register_name){64, 30, false};
  unsigned width = text[0] == 'x' ? 64 : text[0] == 'w' ? 32 : 0;
  if (width != 0) {
    if (is(text + 1, "zr")) return (struct register_name){width, 31, false};
    char *end;
    unsigned long reg = strtoul(text + 1, &end, 10);
    if (end != text + 1 && *end == '\0' && reg < 32)
      return (struct register_name){width, (unsigned)reg, false};
  }
  return (struct register_name){0};
}

/* Require a printed integer register at the selected operand position. */
static struct register_name reg(const struct disassembly *row, unsigned i) {
  struct register_name found = parse_register(arg(row, i));
  if (found.width == 0) bad_operands(row);
  return found;
}

/* Read a numeric operand with an optional immediate marker and sign. */
static struct operand immediate(const struct disassembly *row, unsigned i) {
  const char *start = arg(row, i);
  if (*start == '#') ++start;
  char *end;
  errno = 0;
  uint64_t value = strtoull(start, &end, 0);
  if (end == start || *end != '\0' || errno != 0) bad_operands(row);
  return (struct operand){.number = value, .negative = *start == '-' && value != 0};
}

/* Map every printed condition and its aliases to the encoded value. */
static unsigned condition(const struct disassembly *row, const char *text) {
  static const char *const names[] = {
    "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc",
    "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"
  };
  if (is(text, "cs")) return 2;
  if (is(text, "cc")) return 3;
  for (unsigned code = 0; code < sizeof names / sizeof names[0]; ++code)
    if (is(text, names[code])) return code;
  bad_operands(row);
  return 0;
}

/* Map a printed shift to the model's keyword. */
static const char *shift_kind(const char *text) {
  if (is(text, "lsl")) return "LSL";
  if (is(text, "lsr")) return "LSR";
  if (is(text, "asr")) return "ASR";
  if (is(text, "ror")) return "ROR";
  return NULL;
}

/* An omitted shift uses the logical left shift form. */
static const char *optional_shift(const struct disassembly *row, unsigned i) {
  if (i == row->count) return "LSL";
  const char *kind = shift_kind(arg(row, i));
  if (kind == NULL || row->count != i + 2) bad_operands(row);
  return kind;
}

/* An omitted shift has a count of zero. */
static struct operand optional_amount(const struct disassembly *row, unsigned i) {
  return i == row->count ? number(0) : immediate(row, i + 1);
}

/* MOV immediate prints the full value. The raw operation distinguishes
 * the ORR, MOVZ and MOVN aliases, which can print the same full value. */
static struct instruction move_immediate(const struct disassembly *row,
                                         struct register_name rd) {
  uint64_t value = immediate(row, 1).number;
  uint64_t width_mask = rd.width == 32 ? UINT32_MAX : UINT64_MAX;
  unsigned encoding = (row->word >> 23) & 63;
  value &= width_mask;
  if (encoding == 0x24)
    return INSTRUCTION("ORR-IMM", number(rd.width), number(rd.number),
                       number(31), number(value));
  if (encoding != 0x25) bad_operands(row);
  bool invert = (row->word & FIELD(30, 1)) == 0;
  unsigned shift = ((row->word >> 21) & 3) * 16;
  uint64_t base_value = invert ? value ^ width_mask : value;
  if ((base_value & ~(UINT64_C(65535) << shift)) != 0) bad_operands(row);
  return INSTRUCTION(invert ? "MOVN" : "MOVZ", number(rd.width),
                     number(rd.number), number(base_value >> shift), number(shift));
}

/* The operands of MOV distinguish immediate, stack and general-register forms. */
static struct instruction move(const struct disassembly *row) {
  struct register_name rd = parse_register(arg(row, 0));
  if (rd.width == 0) return outside();
  if (arg(row, 1)[0] == '#') return move_immediate(row, rd);
  struct register_name rn = parse_register(arg(row, 1));
  if (rn.width == 0 || row->count != 2 || rd.width != rn.width) return outside();
  if (rd.stack || rn.stack)
    return INSTRUCTION("ADD-IMM", number(rd.width), number(rd.number),
                       number(rn.number), number(0));
  return INSTRUCTION("ORR-REG", number(rd.width), number(rd.number), number(31),
                     number(rn.number), keyword("LSL"), number(0));
}

/* The spelling of sign-extending register arithmetic can also use LSL.
 * Such encodings have their own register-extension semantics. */
static struct instruction add_sub(const struct disassembly *row) {
  static const char *const imm_tags[] = {"ADD-IMM", "ADDS-IMM", "SUB-IMM", "SUBS-IMM"};
  static const char *const reg_tags[] = {"ADD-REG", "ADDS-REG", "SUB-REG", "SUBS-REG"};
  const char *op = row->mnemonic;
  bool compare = is(op, "cmp") || is(op, "cmn");
  bool negate = is(op, "neg") || is(op, "negs");
  bool subtract = begins(op, "sub") || is(op, "cmp") || negate;
  bool flags = is(op, "adds") || is(op, "subs") || is(op, "negs") || compare;
  unsigned opcode = 2 * subtract + flags;
  struct register_name first = parse_register(arg(row, 0));
  if (first.width == 0) return outside();
  unsigned rd = compare ? 31 : first.number;
  unsigned rn = negate ? 31 : reg(row, compare ? 0 : 1).number;
  unsigned other = compare || negate ? 1 : 2;
  if (arg(row, other)[0] == '#') {
    unsigned shift = (unsigned)optional_amount(row, other + 1).number;
    if (shift != 0 && shift != 12) bad_operands(row);
    uint64_t value = immediate(row, other).number << shift;
    return INSTRUCTION(imm_tags[opcode], number(first.width), number(rd),
                       number(rn), number(value));
  }
  if ((row->word & FIELD(21, 1)) != 0) return outside();
  return INSTRUCTION(reg_tags[opcode], number(first.width), number(rd),
                     number(rn), number(reg(row, other).number),
                     keyword(optional_shift(row, other + 1)),
                     optional_amount(row, other + 1));
}

/* Logical aliases restore implicit zero-register operands. */
static struct instruction logical(const struct disassembly *row) {
  const char *op = row->mnemonic;
  bool test = is(op, "tst");
  bool complement = is(op, "mvn");
  const char *reg_tag =
    is(op, "and") ? "AND-REG" : is(op, "orr") ? "ORR-REG" :
    is(op, "eor") ? "EOR-REG" : is(op, "bic") ? "BIC" :
    is(op, "orn") || complement ? "ORN" : is(op, "eon") ? "EON" :
    is(op, "bics") ? "BICS" : "ANDS-REG";
  const char *imm_tag = is(op, "and") ? "AND-IMM" : is(op, "orr") ? "ORR-IMM" :
                        is(op, "eor") ? "EOR-IMM" : "ANDS-IMM";
  struct register_name first = parse_register(arg(row, 0));
  if (first.width == 0) return outside();
  unsigned rd = test ? 31 : first.number;
  unsigned rn = complement ? 31 : reg(row, test ? 0 : 1).number;
  unsigned source = test || complement ? 1 : 2;
  if (arg(row, source)[0] == '#') {
    uint64_t mask = immediate(row, source).number;
    if (first.width == 32) mask &= UINT32_MAX;
    return INSTRUCTION(imm_tag, number(first.width), number(rd), number(rn), number(mask));
  }
  return INSTRUCTION(reg_tag, number(first.width), number(rd), number(rn),
                     number(reg(row, source).number),
                     keyword(optional_shift(row, source + 1)),
                     optional_amount(row, source + 1));
}

/* Negation with carry is subtraction with carry from the zero register. */
static struct instruction carry(const struct disassembly *row) {
  const char *op = row->mnemonic;
  struct register_name rd = reg(row, 0);
  bool negate = is(op, "ngc") || is(op, "ngcs");
  const char *tag = is(op, "adc") ? "ADC" : is(op, "adcs") ? "ADCS" :
                    is(op, "sbc") || is(op, "ngc") ? "SBC" : "SBCS";
  return INSTRUCTION(tag, number(rd.width), number(rd.number),
                     number(negate ? 31 : reg(row, 1).number),
                     number(reg(row, negate ? 1 : 2).number));
}

/* The third operand distinguishes an immediate shift from a variable shift. */
static struct instruction shift_instruction(const struct disassembly *row,
                                            const char *kind) {
  struct register_name rd = reg(row, 0);
  struct operand rn = number(reg(row, 1).number);
  if (arg(row, 2)[0] == '#') {
    if (is(kind, "ROR")) return outside();
    struct operand amount = immediate(row, 2);
    if (is(kind, "LSL") && amount.number == 0) kind = "LSR";
    return INSTRUCTION("SHIFT-IMM", number(rd.width), number(rd.number), rn,
                       keyword(kind), amount);
  }
  return INSTRUCTION("SHIFT-VAR", number(rd.width), number(rd.number), rn,
                     number(reg(row, 2).number), keyword(kind));
}

/* Report the underlying bitfield operands of the aliases. An extract
 * counts up from its low bit. An insert wraps at the operand width. */
static struct instruction bitfield(const struct disassembly *row) {
  const char *op = row->mnemonic;
  struct register_name rd = reg(row, 0);
  bool clear = is(op, "bfc");
  struct operand rn = number(clear ? 31 : reg(row, 1).number);
  const char *tag = op[0] == 's' ? "SBFM" : op[0] == 'u' ? "UBFM" : "BFM";
  uint64_t rotation = 0, stop;
  if (is(op, "sbfm") || is(op, "ubfm") || is(op, "bfm")) {
    rotation = immediate(row, 2).number;
    stop = immediate(row, 3).number;
  } else if (begins(op, "sxt") || begins(op, "uxt")) {
    stop = op[3] == 'b' ? 7 : op[3] == 'h' ? 15 : 31;
  } else {
    unsigned low_index = clear ? 1 : 2;
    uint64_t low = immediate(row, low_index).number;
    uint64_t length = immediate(row, low_index + 1).number;
    if (is(op, "bfi") || clear || is(op, "sbfiz") || is(op, "ubfiz")) {
      rotation = (rd.width - low) & (rd.width - 1);
      stop = length - 1;
    } else {
      rotation = low;
      stop = low + length - 1;
    }
  }
  if (!is(tag, "BFM") && stop == rd.width - 1) {
    const char *kind = is(tag, "SBFM") ? "ASR" : "LSR";
    return INSTRUCTION("SHIFT-IMM", number(rd.width), number(rd.number), rn,
                       keyword(kind), number(rotation));
  }
  if (is(tag, "UBFM") && rotation == stop + 1)
    return INSTRUCTION("SHIFT-IMM", number(rd.width), number(rd.number), rn,
                       keyword("LSL"), number(rd.width - rotation));
  return INSTRUCTION(tag, number(rd.width), number(rd.number), rn,
                     number(rotation), number(stop));
}

/* Conditional select aliases restore their operands and invert the condition. */
static struct instruction select_register(const struct disassembly *row) {
  const char *op = row->mnemonic;
  struct register_name rd = reg(row, 0);
  bool only_condition = is(op, "cset") || is(op, "csetm");
  bool duplicate_source = is(op, "cinc") || is(op, "cinv") || is(op, "cneg");
  const char *tag = is(op, "csel") ? "CSEL" :
                    is(op, "csneg") || is(op, "cneg") ? "CSNEG" :
                    is(op, "csinv") || is(op, "cinv") || is(op, "csetm") ? "CSINV" : "CSINC";
  unsigned rn = only_condition ? 31 : reg(row, 1).number;
  unsigned rm = only_condition || duplicate_source ? rn : reg(row, 2).number;
  unsigned cond = condition(row, arg(row, only_condition ? 1 : duplicate_source ? 2 : 3));
  if (only_condition || duplicate_source) cond ^= 1;
  return INSTRUCTION(tag, number(rd.width), number(rd.number),
                     number(rn), number(rm), number(cond));
}

/* Preserve the comparison operand, condition and fallback condition flags. */
static struct instruction conditional_compare(const struct disassembly *row) {
  bool subtract = is(row->mnemonic, "ccmp");
  bool imm = arg(row, 1)[0] == '#';
  struct register_name rn = reg(row, 0);
  const char *tag = subtract ? (imm ? "CCMP-IMM" : "CCMP-REG") :
                               (imm ? "CCMN-IMM" : "CCMN-REG");
  struct operand operand = imm ? immediate(row, 1) : number(reg(row, 1).number);
  return INSTRUCTION(tag, number(rn.width), number(rn.number), operand,
                     number(condition(row, arg(row, 3))), immediate(row, 2));
}

/* A full-width offset without an extension uses the unsigned form. */
static const char *memory_extension(const struct disassembly *row, unsigned i) {
  const char *extension = arg(row, i);
  if (i == row->count || is(extension, "lsl") || is(extension, "uxtx")) return "UXTX";
  if (is(extension, "sxtx")) return "SXTX";
  if (is(extension, "uxtw")) return "UXTW";
  if (is(extension, "sxtw")) return "SXTW";
  bad_operands(row);
  return NULL;
}

/* Keep the Arm rule that excludes a printed instruction from the profile. */
static struct instruction profile_refusal(const struct disassembly *row, const char *rule) {
  struct instruction result = INSTRUCTION("NOT-MODELLED", number(row->word));
  result.refusal_rule = rule;
  return result;
}

/* Normalize supported transfer widths and offsets after checking overlaps. */
static struct instruction memory_instruction(const struct disassembly *row,
                                             bool load, bool pair) {
  struct register_name rt = parse_register(arg(row, 0));
  if (rt.width == 0 || row->mode == NULL) return outside();
  unsigned base_index = pair ? 2 : 1;
  unsigned size = rt.width / 8;
  unsigned last = (unsigned)strlen(row->mnemonic) - 1;
  if (row->mnemonic[last] == 'b') size = 1;
  if (row->mnemonic[last] == 'h') size = 2;
  struct register_name rn = reg(row, base_index);
  struct operand base = number(rn.number);
  unsigned offset_index = base_index + 1;
  const char *mode = row->mode;
  bool writeback = !is(mode, "OFFSET");
  if (pair) {
    unsigned rt2 = reg(row, 1).number;
    if (load && rt.number == rt2)
      return profile_refusal(row, "LDP (immediate), LDPOVERLAP");
    if (writeback && !rn.stack && (rn.number == rt.number || rn.number == rt2))
      return profile_refusal(row, load ? "LDP (immediate), WBOVERLAPLD" :
                                         "STP (immediate), WBOVERLAPST");
    struct operand offset = offset_index == row->count ? number(0) : immediate(row, offset_index);
    return INSTRUCTION(load ? "LDP" : "STP", number(size), number(rt.number),
                       number(rt2), base, keyword(mode), offset);
  }
  if (writeback && !rn.stack && rn.number == rt.number)
    return profile_refusal(row, load ? "LDR (immediate), WBOVERLAPLD" :
                                       "STR (immediate), WBOVERLAPST");
  struct register_name index = parse_register(arg(row, offset_index));
  if (index.width != 0) {
    unsigned extension_index = offset_index + 1;
    const char *extend = memory_extension(row, extension_index);
    struct operand amount = extension_index + 1 < row->count ?
      immediate(row, extension_index + 1) : number(0);
    return INSTRUCTION(load ? "LOAD-REG" : "STORE-REG", number(size),
                       number(rt.number), base, number(index.number),
                       keyword(extend), amount);
  }
  struct operand offset = offset_index == row->count ? number(0) : immediate(row, offset_index);
  return INSTRUCTION(load ? "LOAD" : "STORE", number(size), number(rt.number),
                     base, keyword(mode), offset);
}

/* LLVM prints a resolved target for relative branches and ADRP. */
static struct operand branch_target(const struct disassembly *row, unsigned i) {
  struct operand target = immediate(row, i);
  return arg(row, i)[0] == '#' ? target : difference(target.number, row->pc);
}

/* Convert one LLVM spelling to the matching model form or a refusal. */
static struct instruction reference_instruction(const struct disassembly *row) {
  const char *op = row->mnemonic;
  if (is(op, "mov")) return move(row);
  if (is(op, "movz") || is(op, "movn") || is(op, "movk")) {
    struct register_name rd = reg(row, 0);
    return INSTRUCTION(is(op, "movz") ? "MOVZ" : is(op, "movn") ? "MOVN" : "MOVK",
                       number(rd.width), number(rd.number), immediate(row, 1),
                       optional_amount(row, 2));
  }
  if (is(op, "add") || is(op, "adds") || is(op, "sub") || is(op, "subs") ||
      is(op, "cmp") || is(op, "cmn") || is(op, "neg") || is(op, "negs"))
    return add_sub(row);
  if (is(op, "and") || is(op, "orr") || is(op, "eor") || is(op, "ands") ||
      is(op, "bic") || is(op, "orn") || is(op, "eon") || is(op, "bics") ||
      is(op, "mvn") || is(op, "tst")) return logical(row);
  if (is(op, "adc") || is(op, "adcs") || is(op, "sbc") || is(op, "sbcs") ||
      is(op, "ngc") || is(op, "ngcs")) return carry(row);
  const char *kind = shift_kind(op);
  if (kind == NULL) {
    if (is(op, "lslv")) kind = "LSL";
    if (is(op, "lsrv")) kind = "LSR";
    if (is(op, "asrv")) kind = "ASR";
    if (is(op, "rorv")) kind = "ROR";
  }
  if (kind != NULL) {
    if (parse_register(arg(row, 0)).width == 0) return outside();
    return shift_instruction(row, kind);
  }
  if (is(op, "sbfm") || is(op, "ubfm") || is(op, "bfm") ||
      is(op, "bfi") || is(op, "bfxil") || is(op, "bfc") ||
      is(op, "sbfiz") || is(op, "sbfx") || is(op, "ubfiz") || is(op, "ubfx") ||
      is(op, "sxtb") || is(op, "sxth") || is(op, "sxtw") ||
      is(op, "uxtb") || is(op, "uxth") || is(op, "uxtw")) {
    if (parse_register(arg(row, 0)).width == 0) return outside();
    return bitfield(row);
  }
  if (is(op, "clz")) {
    struct register_name rd = parse_register(arg(row, 0));
    if (rd.width == 0) return outside();
    return INSTRUCTION("CLZ", number(rd.width), number(rd.number),
                       number(reg(row, 1).number));
  }
  if (is(op, "madd") || is(op, "msub") || is(op, "mul") || is(op, "mneg")) {
    struct register_name rd = parse_register(arg(row, 0));
    if (rd.width == 0) return outside();
    return INSTRUCTION(is(op, "msub") || is(op, "mneg") ? "MSUB" : "MADD",
                       number(rd.width), number(rd.number), number(reg(row, 1).number),
                       number(reg(row, 2).number), number(row->count == 3 ? 31 : reg(row, 3).number));
  }
  if (is(op, "sdiv") || is(op, "udiv") || is(op, "smulh") || is(op, "umulh")) {
    struct register_name rd = parse_register(arg(row, 0));
    if (rd.width == 0) return outside();
    struct operand rn = number(reg(row, 1).number), rm = number(reg(row, 2).number);
    if (is(op, "smulh") || is(op, "umulh")) {
      /* LLVM drops Ra when it prints a multiply-high instruction.
       * Arm prescribes ones in this field for the covered encodings. */
      if (((row->word >> 10) & 31) != 31)
        return profile_refusal(row, is(op, "smulh") ?
                               "SMULH encoding, Ra should be all ones" :
                               "UMULH encoding, Ra should be all ones");
      return INSTRUCTION(is(op, "smulh") ? "SMULH" : "UMULH", number(rd.number), rn, rm);
    }
    return INSTRUCTION(is(op, "sdiv") ? "SDIV" : "UDIV", number(rd.width),
                       number(rd.number), rn, rm);
  }
  if (is(op, "csel") || is(op, "csinc") || is(op, "csinv") || is(op, "csneg") ||
      is(op, "cset") || is(op, "csetm") || is(op, "cinc") || is(op, "cinv") ||
      is(op, "cneg")) return select_register(row);
  if (is(op, "ccmp") || is(op, "ccmn")) return conditional_compare(row);
  if (is(op, "ldp") || is(op, "stp")) return memory_instruction(row, op[0] == 'l', true);
  if (is(op, "ldr") || is(op, "ldrb") || is(op, "ldrh") ||
      is(op, "str") || is(op, "strb") || is(op, "strh") ||
      is(op, "ldur") || is(op, "ldurb") || is(op, "ldurh") ||
      is(op, "stur") || is(op, "sturb") || is(op, "sturh"))
    return memory_instruction(row, op[0] == 'l', false);
  if (is(op, "adr")) {
    struct register_name rd = parse_register(arg(row, 0));
    if (rd.width == 0) return outside();
    return INSTRUCTION("ADR", number(rd.number), branch_target(row, 1));
  }
  if (is(op, "adrp"))
    return INSTRUCTION("ADRP", number(reg(row, 0).number),
                       difference(immediate(row, 1).number, row->pc & ~UINT64_C(4095)));
  if (is(op, "b") || is(op, "bl"))
    return INSTRUCTION(is(op, "b") ? "B" : "BL", branch_target(row, 0));
  if (begins(op, "b."))
    return INSTRUCTION("B-COND", number(condition(row, op + 2)), branch_target(row, 0));
  if (is(op, "cbz") || is(op, "cbnz")) {
    struct register_name rt = reg(row, 0);
    return INSTRUCTION(is(op, "cbz") ? "CBZ" : "CBNZ", number(rt.width),
                       number(rt.number), branch_target(row, 1));
  }
  if (is(op, "tbz") || is(op, "tbnz"))
    return INSTRUCTION(is(op, "tbz") ? "TBZ" : "TBNZ", number(reg(row, 0).number),
                       immediate(row, 1), branch_target(row, 2));
  if (is(op, "br") || is(op, "blr") || is(op, "ret"))
    return INSTRUCTION(is(op, "br") ? "BR" : is(op, "blr") ? "BLR" : "RET",
                       number(row->count == 0 ? 30 : reg(row, 0).number));
  if (is(op, "svc")) return INSTRUCTION("SVC", immediate(row, 0));
  if (is(op, "nop") || (is(op, "hint") && immediate(row, 0).number == 0))
    return instruction("NOP", 0, NULL);
  if (is(op, "udf")) return INSTRUCTION("UNDEFINED", number(row->word));
  return outside();
}

/* A form is a counted uppercase tag followed by counted operands. Each
 * operand is either an integer in eight bytes or a counted keyword. */
static unsigned form_size(const struct instruction *form) {
  unsigned size = (unsigned)strlen(form->tag) + 2;
  for (unsigned i = 0; i < form->count; ++i) {
    const char *name = form->args[i].keyword;
    size += name == NULL ? 9 : (unsigned)strlen(name) + 2;
  }
  return size;
}

/* Prefix a keyword name with its byte count. */
static void write_name(FILE *file, const char *name) {
  unsigned length = (unsigned)strlen(name);
  write_le(file, length, 1);
  if (fwrite(name, 1, length, file) != length) die("Could not write a sweep name.");
}

/* Write a tag and each operand with its type. */
static void write_form(FILE *file, const struct instruction *form) {
  write_name(file, form->tag);
  write_le(file, form->count, 1);
  for (unsigned i = 0; i < form->count; ++i) {
    const struct operand *arg = &form->args[i];
    if (arg->keyword != NULL) {
      write_le(file, 2, 1);
      write_name(file, arg->keyword);
    } else {
      write_le(file, arg->negative, 1);
      write_le(file, arg->number, 8);
    }
  }
}

/* Read the next instruction, skipping the disassembler's section headings. */
static bool next_disassembly(FILE *disassembly, struct disassembly *row) {
  char line[512];
  while (fgets(line, sizeof line, disassembly) != NULL) {
    if (strchr(line, '\n') == NULL) die("An LLVM disassembly line is too long.");
    if (parse_disassembly(line, row)) return true;
  }
  if (ferror(disassembly)) die("Could not read the disassembly.");
  return false;
}

/* Preserve the LLVM spelling in one report column. */
static void write_disassembly(FILE *file, const struct disassembly *row) {
  const char *word = skip_spaces(strchr(row->line, ':') + 1);
  for (const char *text = skip_spaces(word + 8); *text != '\0'; ++text)
    fputc(*text == '\t' ? ' ' : *text, file);
}

/* Check the word stream and write the comparison input and profile report. */
static void normalize(const char *words_path, const char *dump_path,
                      const char *reference_path, const char *refusals_path) {
  FILE *words = open_file(words_path, "rb");
  FILE *dump = open_file(dump_path, "r");
  FILE *reference = open_file(reference_path, "wb");
  FILE *refusals = open_file(refusals_path, "w");
  unsigned rows = 0, modelled = 0, undefined = 0, profile_refusals = 0;
  fprintf(refusals, "case\tword\tArm Architecture Reference Manual rule"
                    "\tArm profile result\tLLVM disassembly\n");
  struct disassembly row;
  while (next_disassembly(dump, &row)) {
    if (row.pc != (uint64_t)4 * rows || row.word != read_le(words, 4))
      die("The disassembly does not cover the supplied words in order.");
    struct instruction form = reference_instruction(&row);
    unsigned size = form.tag == NULL ? 0 : form_size(&form);
    write_le(reference, 4 + size, 1);
    write_le(reference, row.word, 4);
    if (form.tag != NULL) write_form(reference, &form);
    if (form.refusal_rule != NULL) {
      fprintf(refusals, "%u\t%08" PRIx32 "\t%s\t:not-modelled\t",
              rows, row.word, form.refusal_rule);
      write_disassembly(refusals, &row);
      ++profile_refusals;
    } else if (form.tag != NULL) {
      if (is(form.tag, "UNDEFINED")) ++undefined;
      else ++modelled;
    }
    ++rows;
  }
  if (fgetc(words) != EOF || ferror(words)) die("The disassembly omitted supplied words.");
  close_file(refusals);
  close_file(reference);
  close_file(dump);
  close_file(words);
  printf("%u words, %u modelled LLVM results, %u UDF results, "
         "%u Arm profile refusals with an LLVM spelling.\n",
         rows, modelled, undefined, profile_refusals);
}

/* Display a counted keyword name in ACL2's source notation. */
static void print_name(FILE *file) {
  unsigned size = (unsigned)read_le(file, 1);
  for (unsigned i = 0; i < size; ++i)
    putchar(tolower((unsigned char)read_le(file, 1)));
}

/* Display the tag and typed operands returned by the compiled decoder. */
static void print_form(FILE *file) {
  printf("(:");
  print_name(file);
  unsigned count = (unsigned)read_le(file, 1);
  for (unsigned i = 0; i < count; ++i) {
    unsigned kind = (unsigned)read_le(file, 1);
    if (kind == 2) {
      printf(" :");
      print_name(file);
    } else {
      uint64_t value = read_le(file, 8);
      if (kind == 0) printf(" %" PRIu64, value);
      else if (kind == 1) printf(" -%" PRIu64, UINT64_C(0) - value);
      else die("The compiled decoder returned an invalid operand kind.");
    }
  }
  putchar(')');
}

/* Match the reported differences to LLVM's lines and check the final count. */
static void report(const char *dump_path, const char *difference_path) {
  FILE *dump = open_file(dump_path, "r");
  FILE *differences = open_file(difference_path, "rb");
  if (read_le(differences, 1) != 0) die("The compiled decoder did not finish the sweep.");
  uint64_t rows = read_le(differences, 4);
  unsigned disagreements = 0;
  uint64_t next_index = 0;
  struct disassembly row;
  for (int byte = fgetc(differences); byte != EOF; byte = fgetc(differences)) {
    uint64_t index = (unsigned)byte | (read_le(differences, 3) << 8);
    if (index < next_index || index >= rows) die("An invalid case number was returned.");
    while (next_index <= index) {
      if (!next_disassembly(dump, &row)) die("A reported word has no disassembly.");
      ++next_index;
    }
    printf("%" PRIu64 "\t%08" PRIx32 "\t", index, row.word);
    print_form(differences);
    putchar('\t');
    write_disassembly(stdout, &row);
    ++disagreements;
  }
  if (ferror(differences)) die("Could not read the decoder comparison.");
  while (next_disassembly(dump, &row)) ++next_index;
  if (next_index != rows) die("The compiled decoder checked the wrong number of words.");
  close_file(differences);
  close_file(dump);
  fprintf(stderr, "%" PRIu64 " words compared, %u unaccounted disagreements.\n",
          rows, disagreements);
  if (disagreements != 0) exit(1);
}

/* Dispatch the three phases of the decoder comparison. */
int main(int argc, char *argv[]) {
  if (argc == 3 && is(argv[1], "generate")) {
    generate(argv[2]);
    return 0;
  }
  if (argc == 6 && is(argv[1], "normalize")) {
    normalize(argv[2], argv[3], argv[4], argv[5]);
    return 0;
  }
  if (argc == 4 && is(argv[1], "report")) {
    report(argv[2], argv[3]);
    return 0;
  }
  die("Use generate WORDS, normalize WORDS DUMP REFERENCE REFUSALS, or report DUMP RESULTS.");
  return 2;
}
