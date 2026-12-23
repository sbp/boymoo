#include <ctype.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define OPERATIONS(X) \
  X(MOV, "mov") X(MOVZX, "movzx") X(LEA, "lea") X(ADD, "add") X(OR, "or") \
  X(ADC, "adc") X(SBB, "sbb") X(AND, "and") X(SUB, "sub") X(XOR, "xor") \
  X(CMP, "cmp") X(TEST, "test") X(NOT, "not") X(NEG, "neg") X(INC, "inc") \
  X(DEC, "dec") X(MUL, "mul") X(IMUL1, "imul1") X(DIV, "div") \
  X(IDIV, "idiv") X(IMUL, "imul") X(IMUL3, "imul3") X(CQO, "cqo") \
  X(SHL, "shl") X(SHR, "shr") X(SAR, "sar") X(BSF, "bsf") X(BSR, "bsr") \
  X(BT, "bt") X(SETCC, "setcc") X(CMOV, "cmov") X(JCC, "j") \
  X(JMP, "jmp") X(CALL, "call") X(JMP_R, "jmp-r") X(CALL_R, "call-r") \
  X(RET, "ret") X(SYSCALL, "syscall") X(PUSH, "push") X(POP, "pop") \
  X(XCHG, "xchg") X(LEAVE, "leave") X(NOP, "nop") X(CLD, "cld") \
  X(LODSB, "lodsb") X(REP_MOVSB, "rep-movsb")

/* The indices in this table match the case stream defined in corpus.lisp. */
enum operation {
  OP_UNKNOWN,
#define ENUM(name, text) OP_##name,
  OPERATIONS(ENUM)
#undef ENUM
  OP_COUNT
};

static const char *const operations[] = {
  "unknown",
#define NAME(name, text) text,
  OPERATIONS(NAME)
#undef NAME
};

enum { REGISTER = 1, HIGH_BYTE, MEMORY, IMMEDIATE, CL };
enum { RIP = 16, ABSENT = 17 };
enum { SLOT = 32, INPUT = 15, BATCH = 262144 };

struct operand {
  unsigned kind, width, base, index, scale;
  uint64_t value;
};

struct instruction {
  unsigned operation, width, extra, count;
  struct operand operands[3];
};

static const char *const registers[4][16] = {
  {"al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil",
   "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"},
  {"ax", "cx", "dx", "bx", "sp", "bp", "si", "di",
   "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w"},
  {"eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi",
   "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"},
  {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
   "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"}
};

/* This function removes surrounding assembly whitespace. */
static char *trim(char *text) {
  while (isspace((unsigned char)*text))
    ++text;
  char *end = text + strlen(text);
  while (text < end && isspace((unsigned char)end[-1]))
    *--end = 0;
  return text;
}

/* This function reads an integer, preserving its low 64 bits. */
static bool number(const char *text, uint64_t *value) {
  char *end;
  if (!*text || (!isdigit((unsigned char)*text) && *text != '-' && *text != '+'))
    return false;
  errno = 0;
  *value = strtoull(text, &end, 0);
  return end != text && !*end && errno != ERANGE;
}

/* This function reads a register printed by LLVM's Intel syntax printer. */
static bool register_name(const char *text, struct operand *operand) {
  static const char *const high[] = {"ah", "ch", "dh", "bh"};
  if (!strcmp(text, "rip")) {
    *operand = (struct operand){.kind = REGISTER, .width = 64, .base = RIP};
    return true;
  }
  if (!strcmp(text, "riz") || !strcmp(text, "eiz")) {
    *operand = (struct operand){.kind = REGISTER, .base = ABSENT};
    return true;
  }
  for (unsigned n = 0; n < 4; ++n) {
    if (!strcmp(text, high[n])) {
      *operand = (struct operand){.kind = HIGH_BYTE, .width = 8, .base = n};
      return true;
    }
  }
  for (unsigned w = 0; w < 4; ++w)
    for (unsigned n = 0; n < 16; ++n)
      if (!strcmp(text, registers[w][n])) {
        *operand = (struct operand){.kind = REGISTER, .width = 8U << w, .base = n};
        return true;
      }
  return false;
}

/* This function reads one unscaled register, scaled register or displacement. */
static bool address_term(char *term, unsigned sign, struct operand *operand) {
  struct operand reg;
  char *star = strchr(term, '*');
  uint64_t magnitude;
  if (star) {
    *star = 0;
    char *left = trim(term), *right = trim(star + 1);
    if (!(number(left, &magnitude) && register_name(right, &reg)) &&
        !(register_name(left, &reg) && number(right, &magnitude)))
      return false;
    if (sign || (magnitude != 1 && magnitude != 2 && magnitude != 4 && magnitude != 8))
      return false;
    operand->index = reg.base;
    operand->scale = (unsigned)magnitude;
    return true;
  }
  if (register_name(term, &reg)) {
    if (sign || reg.kind != REGISTER)
      return false;
    if (reg.base == ABSENT)
      return true;
    if (operand->base == ABSENT)
      operand->base = reg.base;
    else
      operand->index = reg.base;
    return true;
  }
  if (!number(term, &magnitude))
    return false;
  operand->value += sign ? UINT64_C(0) - magnitude : magnitude;
  return true;
}

/* This function reads a memory address and the printer's operand size. */
static bool memory_name(char *text, struct operand *operand) {
  char *start = strchr(text, '[');
  char *end = start ? strchr(start, ']') : NULL;
  if (!end || *trim(end + 1))
    return false;
  unsigned width = !strncmp(text, "byte ptr ", 9) ? 8 :
                   !strncmp(text, "word ptr ", 9) ? 16 :
                   !strncmp(text, "dword ptr ", 10) ? 32 :
                   !strncmp(text, "qword ptr ", 10) ? 64 : 0;
  *operand = (struct operand){.kind = MEMORY, .width = width, .base = ABSENT,
                              .index = ABSENT, .scale = 1};
  *end = 0;
  char *term = trim(start + 1);
  unsigned sign = *term == '-';
  if (*term == '-' || *term == '+')
    ++term;
  while (*term) {
    char *separator = strpbrk(term, "+-");
    unsigned next_sign = separator && *separator == '-';
    if (separator)
      *separator = 0;
    if (!address_term(trim(term), sign, operand))
      return false;
    if (!separator)
      return true;
    term = separator + 1;
    sign = next_sign;
  }
  return false;
}

/* This function reads one printed explicit operand. */
static bool operand_name(char *text, struct operand *operand) {
  text = trim(text);
  if (strchr(text, '['))
    return memory_name(text, operand);
  if (register_name(text, operand))
    return true;
  uint64_t value;
  if (!number(text, &value))
    return false;
  *operand = (struct operand){.kind = IMMEDIATE, .value = value};
  return true;
}

/* This function accepts the condition mnemonics and their architectural aliases. */
static int condition_name(const char *text) {
  static const char *const names[16][4] = {
    {"o"}, {"no"}, {"b", "c", "nae"}, {"ae", "nb", "nc"},
    {"e", "z"}, {"ne", "nz"}, {"be", "na"}, {"a", "nbe"},
    {"s"}, {"ns"}, {"p", "pe"}, {"np", "po"},
    {"l", "nge"}, {"ge", "nl"}, {"le", "ng"}, {"g", "nle"}
  };
  for (unsigned i = 0; i < 16; ++i)
    for (unsigned j = 0; names[i][j]; ++j)
      if (!strcmp(text, names[i][j]))
        return (int)i;
  return -1;
}

/* This function reads a mnemonic and recovers an optional condition code. */
static unsigned instruction_name(const char *name, unsigned *extra) {
  if (!strcmp(name, "movabs"))
    return OP_MOV;
  if (!strcmp(name, "sal"))
    return OP_SHL;
  const char *condition = NULL;
  unsigned operation = OP_UNKNOWN;
  if (!strncmp(name, "set", 3)) {
    condition = name + 3;
    operation = OP_SETCC;
  } else if (!strncmp(name, "cmov", 4)) {
    condition = name + 4;
    operation = OP_CMOV;
  } else if (name[0] == 'j' && strcmp(name, "jmp")) {
    condition = name + 1;
    operation = OP_JCC;
  }
  if (condition) {
    int code = condition_name(condition);
    if (code < 0)
      return OP_UNKNOWN;
    *extra = (unsigned)code;
    return operation;
  }
  for (unsigned i = 1; i < OP_COUNT; ++i)
    if (!strcmp(name, operations[i]))
      return i;
  return OP_UNKNOWN;
}

/* This function normalizes LLVM's instruction text to the comparison syntax. */
static bool reference_instruction(const char *printed, struct instruction *result) {
  char text[256];
  size_t length = strlen(printed);
  if (length >= sizeof(text))
    return false;
  memcpy(text, printed, length + 1);
  char *name = trim(text);
  char *args = strpbrk(name, " \t");
  if (args) {
    *args++ = 0;
    args = trim(args);
  }
  *result = (struct instruction){0};
  if (!strcmp(name, "rep")) {
    if (!args || strncmp(args, "movsb", 5) || (args[5] && !isspace((unsigned char)args[5])))
      return false;
    result->operation = OP_REP_MOVSB;
    return true;
  }
  result->operation = instruction_name(name, &result->extra);
  switch (result->operation) {
  case OP_UNKNOWN:
    return false;
  case OP_NOP: case OP_LODSB:
    return true;
  default:
    break;
  }
  while (args && *args) {
    char *comma = strchr(args, ',');
    if (comma)
      *comma = 0;
    if (result->count == 3 || !operand_name(args, &result->operands[result->count++]))
      return false;
    args = comma ? comma + 1 : NULL;
  }

  struct operand *a = result->operands;
  result->width = a[0].width;
  switch (result->operation) {
  case OP_MOVZX:
    result->extra = a[1].width;
    break;
  case OP_SETCC:
    result->width = 8;
    break;
  case OP_SHL: case OP_SHR: case OP_SAR:
    if (result->count == 1) {
      a[1] = (struct operand){.kind = IMMEDIATE, .value = 1};
      result->count = 2;
    } else if (a[1].kind == REGISTER && a[1].base == 1 && a[1].width == 8)
      a[1].kind = CL;
    break;
  case OP_IMUL:
    if (result->count == 1)
      result->operation = OP_IMUL1;
    else if (result->count == 3)
      result->operation = OP_IMUL3;
    else if (a[1].kind == IMMEDIATE) {
      a[2] = a[1];
      a[1] = a[0];
      result->count = 3;
      result->operation = OP_IMUL3;
    }
    break;
  case OP_JMP: case OP_CALL:
    if (a[0].kind == REGISTER)
      result->operation = result->operation == OP_JMP ? OP_JMP_R : OP_CALL_R;
    /* A direct displacement and a near register target have the same size. */
    result->width = 64;
    break;
  case OP_PUSH: case OP_POP: case OP_JCC:
    result->width = 64;
    break;
  default:
    break;
  }
  return true;
}

/* This cursor checks the model's binary output before using a field. */
struct result_cursor {
  const uint8_t *next, *end;
};

/* This function reports a failed I/O or stream invariant. */
static void fail(const char *message) {
  fprintf(stderr, "%s\n", message);
  exit(2);
}

/* This function consumes one result byte. */
static unsigned result_byte(struct result_cursor *cursor) {
  if (cursor->next == cursor->end)
    fail("The model comparison stream ends inside a case.");
  return *cursor->next++;
}

/* This function consumes an unsigned little-endian value from a result. */
static uint64_t result_word(struct result_cursor *cursor, unsigned size) {
  uint64_t value = 0;
  for (unsigned i = 0; i < size; ++i)
    value |= (uint64_t)result_byte(cursor) << (8 * i);
  return value;
}

/* This function reads the model's explicit operands in the comparison format. */
static struct instruction model_instruction(struct result_cursor *cursor) {
  struct instruction decoded = {0};
  decoded.operation = result_byte(cursor);
  decoded.width = result_byte(cursor);
  decoded.extra = result_byte(cursor);
  decoded.count = result_byte(cursor);
  if (decoded.count > 3)
    fail("The model returned more than three explicit operands.");
  for (unsigned i = 0; i < decoded.count; ++i) {
    struct operand *a = &decoded.operands[i];
    a->kind = result_byte(cursor);
    switch (a->kind) {
    case REGISTER: case HIGH_BYTE:
      a->base = result_byte(cursor);
      break;
    case MEMORY:
      a->base = result_byte(cursor);
      a->index = result_byte(cursor);
      a->scale = result_byte(cursor);
      a->value = result_word(cursor, 4);
      if (a->value & UINT64_C(0x80000000))
        a->value |= UINT64_C(0xffffffff00000000);
      break;
    case IMMEDIATE:
      a->value = result_word(cursor, 8);
      break;
    case CL:
      break;
    default:
      fail("The model returned an unknown operand kind.");
    }
  }
  return decoded;
}

/* This function ignores the dummy index and the spelling of a unit scale. */
static void normalize_address(struct operand *operand) {
  if (operand->index == ABSENT)
    operand->scale = 1;
  else if (operand->base == ABSENT && operand->scale == 1) {
    operand->base = operand->index;
    operand->index = ABSENT;
  }
}

/* This function compares operand values at the instruction's effective width. */
static bool same_operand(struct operand left, struct operand right, unsigned width) {
  if (left.kind != right.kind)
    return false;
  switch (left.kind) {
  case REGISTER: case HIGH_BYTE:
    return left.base == right.base;
  case MEMORY:
    normalize_address(&left);
    normalize_address(&right);
    return left.base == right.base && left.index == right.index &&
           left.scale == right.scale && left.value == right.value;
  case IMMEDIATE: {
    uint64_t mask = width >= 64 || !width ? UINT64_MAX : (UINT64_C(1) << width) - 1;
    return (left.value & mask) == (right.value & mask);
  }
  case CL:
    return true;
  default:
    return false;
  }
}

/* This function permits either operand order for register exchanges and TEST. */
static bool same_instruction(const struct instruction *left,
                             const struct instruction *right) {
  if (left->operation != right->operation || left->width != right->width ||
      left->extra != right->extra || left->count != right->count)
    return false;
  unsigned width = left->width;
  if (left->operation == OP_SHL || left->operation == OP_SHR ||
      left->operation == OP_SAR || left->operation == OP_BT)
    width = 8;
  if ((left->operation == OP_XCHG || left->operation == OP_TEST) && left->count == 2 &&
      same_operand(left->operands[0], right->operands[1], width) &&
      same_operand(left->operands[1], right->operands[0], width))
    return true;
  for (unsigned i = 0; i < left->count; ++i)
    if (!same_operand(left->operands[i], right->operands[i], width))
      return false;
  return true;
}

/* This table states which encoding forms are in the documented integer subset. */
enum {
  LISTED = 1, MODRM = 2, WITH_REPEAT = 4, WITHOUT_WORD = 8,
  REX_W = 16, WIDE_DESTINATION = 32, REGISTER_STACK = 64, ALWAYS_REFUSED = 128
};

struct encoding {
  unsigned flags;
  uint8_t register_extensions, memory_extensions;
};

static struct encoding encodings[2][256];

/* This function records a consecutive set of encoding forms. */
static void forms(unsigned map, unsigned first, unsigned last,
                  unsigned flags, unsigned reg, unsigned mem) {
  for (unsigned op = first; op <= last; ++op)
    encodings[map][op] = (struct encoding){flags | LISTED, reg, mem};
}

/* This function lists the opcodes and the allowed ModRM extension fields. */
static void encoding_table(void) {
  for (unsigned base = 0; base < 64; base += 8) {
    forms(0, base, base + 3, MODRM, 255, 255);
    forms(0, base + 4, base + 5, 0, 0, 0);
  }
  forms(0, 0x50, 0x5f, WITHOUT_WORD, 0, 0);
  forms(0, 0x68, 0x68, WITHOUT_WORD, 0, 0);
  forms(0, 0x69, 0x69, MODRM, 255, 255);
  forms(0, 0x6a, 0x6a, WITHOUT_WORD, 0, 0);
  forms(0, 0x6b, 0x6b, MODRM, 255, 255);
  forms(0, 0x70, 0x7f, WITHOUT_WORD, 0, 0);
  forms(0, 0x80, 0x81, MODRM, 255, 255);
  forms(0, 0x83, 0x85, MODRM, 255, 255);
  forms(0, 0x86, 0x87, MODRM, 255, 0);
  forms(0, 0x88, 0x8b, MODRM, 255, 255);
  forms(0, 0x8d, 0x8d, MODRM, 0, 255);
  forms(0, 0x8f, 0x8f, MODRM | WITHOUT_WORD, 1, 0);
  forms(0, 0x90, 0x97, 0, 0, 0);
  forms(0, 0x99, 0x99, WITHOUT_WORD | REX_W, 0, 0);
  forms(0, 0xa4, 0xa4, WITH_REPEAT, 0, 0);
  forms(0, 0xa8, 0xa9, 0, 0, 0);
  forms(0, 0xac, 0xac, WITHOUT_WORD, 0, 0);
  forms(0, 0xb0, 0xbf, 0, 0, 0);
  forms(0, 0xc0, 0xc1, MODRM, 0xb0, 0xb0);
  forms(0, 0xc3, 0xc3, WITHOUT_WORD, 0, 0);
  forms(0, 0xc6, 0xc7, MODRM, 1, 1);
  forms(0, 0xc9, 0xc9, WITHOUT_WORD, 0, 0);
  forms(0, 0xd0, 0xd3, MODRM, 0xb0, 0xb0);
  forms(0, 0xe8, 0xe9, WITHOUT_WORD, 0, 0);
  forms(0, 0xeb, 0xeb, WITHOUT_WORD, 0, 0);
  forms(0, 0xf6, 0xf7, MODRM, 0xfd, 0xfd);
  forms(0, 0xfc, 0xfc, WITHOUT_WORD, 0, 0);
  forms(0, 0xfe, 0xfe, MODRM, 3, 3);
  forms(0, 0xff, 0xff, MODRM | REGISTER_STACK, 0x57, 3);

  forms(1, 0x05, 0x05, WITHOUT_WORD, 0, 0);
  forms(1, 0x0b, 0x0b, ALWAYS_REFUSED, 0, 0);
  forms(1, 0x1f, 0x1f, MODRM, 1, 1);
  forms(1, 0x40, 0x4f, MODRM, 255, 255);
  forms(1, 0x80, 0x8f, WITHOUT_WORD, 0, 0);
  forms(1, 0x90, 0x9f, MODRM, 255, 255);
  forms(1, 0xaf, 0xaf, MODRM, 255, 255);
  forms(1, 0xb6, 0xb6, MODRM, 255, 255);
  forms(1, 0xb7, 0xb7, MODRM | WIDE_DESTINATION, 255, 255);
  forms(1, 0xba, 0xba, MODRM, 16, 16);
  forms(1, 0xbc, 0xbd, MODRM, 255, 255);
}

/* This function checks whether the first encoded form is in scope. */
static bool in_scope(const uint8_t *bytes) {
  unsigned i = 0, rex = 0, bank = 0;
  bool word = bytes[i] == 0x66;
  bool repeat = bytes[i] == 0xf3;
  if (word || repeat)
    ++i;
  if ((bytes[i] & 0xf0) == 0x40)
    rex = bytes[i++];
  if (bytes[i] == 0x0f) {
    ++i;
    bank = 1;
  }
  const struct encoding *form = &encodings[bank][bytes[i++]];
  unsigned flags = form->flags;
  if (!(flags & LISTED) || (flags & ALWAYS_REFUSED))
    return false;
  if (repeat != !!(flags & WITH_REPEAT))
    return false;
  if (word && (flags & WITHOUT_WORD))
    return false;
  if ((flags & REX_W) && !(rex & 8))
    return false;
  if (word && !(rex & 8) && (flags & WIDE_DESTINATION))
    return false;
  if (!(flags & MODRM))
    return true;
  unsigned mask = bytes[i] >= 0xc0 ? form->register_extensions : form->memory_extensions;
  if (word && (flags & REGISTER_STACK))
    mask &= 3;
  return (mask >> (bytes[i] >> 3 & 7)) & 1;
}

/* The dynamic library supplies the LLVM instruction decoder and Intel printer. */
struct disassembler {
  void *library, *context;
  size_t (*instruction)(void *, uint8_t *, uint64_t, uint64_t, char *, size_t);
  void (*dispose)(void *);
};

/* This function opens the LLVM disassembler for long mode. */
static struct disassembler open_disassembler(const char *path) {
  struct disassembler llvm = {0};
  llvm.library = dlopen(path, RTLD_LOCAL | RTLD_NOW);
  if (!llvm.library)
    fail(dlerror());
  void (*init)(void) = dlsym(llvm.library, "lto_initialize_disassembler");
  const char *(*version)(void) = dlsym(llvm.library, "lto_get_version");
  void *(*create)(const char *, void *, int, void *, void *) =
    dlsym(llvm.library, "LLVMCreateDisasm");
  int (*option)(void *, uint64_t) = dlsym(llvm.library, "LLVMSetDisasmOptions");
  llvm.instruction = dlsym(llvm.library, "LLVMDisasmInstruction");
  llvm.dispose = dlsym(llvm.library, "LLVMDisasmDispose");
  if (!init || !version || !create || !option || !llvm.instruction || !llvm.dispose)
    fail("The selected LLVM library does not export its disassembler.");
  init();
  printf("%s\n", version());
  llvm.context = create("x86_64-apple-darwin", NULL, 0, NULL, NULL);
  /* Option four selects the Intel assembly-printer variant. */
  if (!llvm.context || !option(llvm.context, 4))
    fail("LLVM did not start its Intel-syntax x86-64 disassembler.");
  return llvm;
}

/* This function writes the referent form of an operand for a disagreement. */
static void print_operand(FILE *out, const struct operand *operand) {
  switch (operand->kind) {
  case REGISTER: fprintf(out, " r%u", operand->base); break;
  case HIGH_BYTE: fprintf(out, " hi8(%u)", operand->base); break;
  case MEMORY:
    fprintf(out, " m(%u,%u,%u,0x%" PRIx64 ")", operand->base, operand->index,
            operand->scale, operand->value);
    break;
  case IMMEDIATE: fprintf(out, " i(0x%" PRIx64 ")", operand->value); break;
  case CL: fputs(" cl", out); break;
  default: fputs(" ?", out); break;
  }
}

/* This function writes the canonical model result in an audit row. */
static void print_instruction(FILE *out, const struct instruction *decoded) {
  unsigned op = decoded->operation < OP_COUNT ? decoded->operation : OP_UNKNOWN;
  fprintf(out, "%s/%u/%u", operations[op], decoded->width, decoded->extra);
  for (unsigned i = 0; i < decoded->count; ++i)
    print_operand(out, &decoded->operands[i]);
}

/* This function keeps the assembly display within one column. */
static void print_assembly(FILE *out, const char *text) {
  bool whitespace = false;
  while (*text) {
    if (isspace((unsigned char)*text))
      whitespace = true;
    else {
      if (whitespace)
        fputc(' ', out);
      fputc(*text, out);
      whitespace = false;
    }
    ++text;
  }
}

/* Each batch is small enough for the simulator to process as one string. */
struct corpus {
  const char *model;
  char input[4096], output[4096];
  FILE *disagreements, *samples, *sample_bytes;
  uint8_t (*cases)[SLOT];
  uint64_t *ids;
  struct disassembler llvm;
  uint64_t rng, proposed, checked, inside, outside, llvm_refused, failures, sampled;
  unsigned batch, thin;
};

/* This function constructs a path to a file created in the build directory. */
static void join_path(char *result, size_t capacity, const char *directory, const char *file) {
  int n = snprintf(result, capacity, "%s/%s", directory, file);
  if (n < 0 || (size_t)n >= capacity)
    fail("The corpus build path is too long.");
}

/* This function writes one model batch and runs the compiled decoder. */
static void run_model(const struct corpus *test) {
  FILE *in = fopen(test->input, "wb");
  if (!in || fwrite(test->cases, SLOT, test->batch, in) != test->batch || fclose(in))
    fail("Cannot write the next decoder batch.");
  pid_t child = fork();
  if (child < 0)
    fail("Cannot start the compiled decoder.");
  if (child == 0) {
    int in_fd = open(test->input, O_RDONLY);
    int out_fd = open(test->output, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (in_fd < 0 || out_fd < 0 || dup2(in_fd, STDIN_FILENO) < 0 ||
        dup2(out_fd, STDOUT_FILENO) < 0)
      _exit(125);
    close(in_fd);
    close(out_fd);
    execl(test->model, test->model, (char *)NULL);
    _exit(126);
  }
  int status;
  if (waitpid(child, &status, 0) != child || !WIFEXITED(status) || WEXITSTATUS(status))
    fail("The compiled decoder failed on its current batch.");
}

/* This function reads all comparison records produced by one decoder batch. */
static struct result_cursor read_results(const char *path, uint8_t **allocation) {
  FILE *file = fopen(path, "rb");
  if (!file || fseek(file, 0, SEEK_END))
    fail("Cannot open the decoder's result stream.");
  long length = ftell(file);
  if (length < 0 || fseek(file, 0, SEEK_SET))
    fail("Cannot measure the decoder's result stream.");
  *allocation = malloc((size_t)length + 1);
  if (!*allocation || fread(*allocation, 1, (size_t)length, file) != (size_t)length ||
      fclose(file))
    fail("Cannot read the decoder's result stream.");
  return (struct result_cursor){*allocation, *allocation + length};
}

/* This function records the bytes and both answers at a disagreeing offset. */
static void disagreement(struct corpus *test, uint64_t id, const uint8_t *bytes,
                         const char *reason, unsigned status, unsigned size,
                         const struct instruction *decoded, size_t length, const char *assembly) {
  FILE *out = test->disagreements;
  fprintf(out, "%" PRIu64 "\t0x%" PRIx64 "\t", id, id * SLOT);
  for (unsigned i = 0; i < INPUT; ++i)
    fprintf(out, "%02x", bytes[i]);
  fprintf(out, "\t%s\t%u\t%u\t", reason, status, size);
  if (status == 0)
    print_instruction(out, decoded);
  fprintf(out, "\t%zu\t", length);
  print_assembly(out, assembly);
  fputc('\n', out);
  ++test->failures;
}

/* This function compares one case with LLVM and enforces the scope table. */
static void compare(struct corpus *test, uint64_t id, uint8_t *bytes,
                    struct result_cursor *cursor) {
  unsigned status = result_byte(cursor);
  unsigned size = result_byte(cursor);
  struct instruction decoded = {0};
  if (!status)
    decoded = model_instruction(cursor);
  char assembly[256] = "";
  size_t length = test->llvm.instruction(test->llvm.context, bytes, INPUT, id * SLOT,
                                        assembly, sizeof(assembly));
  if (!length)
    ++test->llvm_refused;
  bool expected = in_scope(bytes);
  if (expected)
    ++test->inside;
  else
    ++test->outside;
  const char *failure = NULL;
  if ((!status && (!size || size > INPUT)) || (status && size) || status > 4)
    failure = "result-format";
  else if (!expected && !status)
    failure = "accepted-outside-subset";
  else if (expected && status)
    failure = "refused-inside-subset";
  else if (expected && !length)
    failure = "llvm-refused";
  else if (expected && size != length)
    failure = "length";
  else if (expected) {
    struct instruction reference;
    if (!reference_instruction(assembly, &reference))
      failure = "unrecognized-printer-syntax";
    else if (!same_instruction(&decoded, &reference))
      failure = "operands-or-operation";
  }
  if (failure)
    disagreement(test, id, bytes, failure, status, size, &decoded, length, assembly);

  /* Regularly spaced witnesses also exercise the objdump front end. */
  if (id % 1103 == 0) {
    if (fwrite(bytes, SLOT, 1, test->sample_bytes) != 1)
      fail("Cannot write the objdump sample.");
    fprintf(test->samples, "%" PRIu64 "\t%" PRIu64 "\t%zu\t",
            test->sampled++ * SLOT, id, length);
    print_assembly(test->samples, assembly);
    fputc('\n', test->samples);
  }
}

/* This function checks one batch and discards its transient storage. */
static void flush_batch(struct corpus *test) {
  if (!test->batch)
    return;
  run_model(test);
  uint8_t *allocation;
  struct result_cursor cursor = read_results(test->output, &allocation);
  for (unsigned i = 0; i < test->batch; ++i)
    compare(test, test->ids[i], test->cases[i], &cursor);
  if (cursor.next != cursor.end)
    fail("The model returned extra comparison records.");
  free(allocation);
  test->checked += test->batch;
  test->batch = 0;
}

/* This function is xorshift64* with a fixed nonzero seed. */
static uint64_t next_random(struct corpus *test) {
  uint64_t x = test->rng;
  x ^= x >> 12;
  x ^= x << 25;
  x ^= x >> 27;
  test->rng = x;
  return x * UINT64_C(2685821657736338717);
}

/* This function appends one candidate before a run of one-byte NOPs. */
static void add_case(struct corpus *test, const uint8_t *prefix, unsigned count) {
  uint64_t lo = next_random(test), hi = next_random(test);
  uint64_t id = test->proposed++;
  if (id % test->thin)
    return;
  if (test->batch == BATCH)
    flush_batch(test);
  uint8_t *raw = test->cases[test->batch];
  test->ids[test->batch++] = id;
  for (unsigned i = 0; i < 8; ++i)
    raw[i] = (uint8_t)(lo >> (8 * i));
  for (unsigned i = 8; i < INPUT; ++i)
    raw[i] = (uint8_t)(hi >> (8 * (i - 8)));
  if (count)
    memcpy(raw, prefix, count);
  memset(raw + INPUT, 0x90, SLOT - INPUT);
}

/* This function tests every ModRM byte and every SIB byte when present. */
static void opcode_cases(struct corpus *test, unsigned map, unsigned opcode,
                         unsigned left, unsigned right) {
  uint8_t raw[8];
  unsigned n = 0;
  if (left)
    raw[n++] = (uint8_t)left;
  if (right)
    raw[n++] = (uint8_t)right;
  if (map)
    raw[n++] = 0x0f;
  raw[n++] = (uint8_t)opcode;
  if (!(encodings[map][opcode].flags & MODRM)) {
    add_case(test, raw, n);
    return;
  }
  for (unsigned modrm = 0; modrm < 256; ++modrm) {
    raw[n] = (uint8_t)modrm;
    if (modrm < 0xc0 && (modrm & 7) == 4) {
      for (unsigned sib = 0; sib < 256; ++sib) {
        raw[n + 1] = (uint8_t)sib;
        add_case(test, raw, n + 2);
      }
    } else
      add_case(test, raw, n + 1);
  }
}

/* This function checks a reversed prefix order with and without a SIB. */
static void reversed_prefix_cases(struct corpus *test, unsigned map, unsigned opcode) {
  for (unsigned rex = 0x40; rex <= 0x4f; ++rex) {
    uint8_t raw[6] = {(uint8_t)rex, 0x66};
    unsigned n = 2;
    if (map)
      raw[n++] = 0x0f;
    raw[n++] = (uint8_t)opcode;
    if (encodings[map][opcode].flags & MODRM) {
      raw[n] = 0xc0;
      add_case(test, raw, n + 1);
      raw[n] = 0x84;
      raw[n + 1] = 0x25;
      add_case(test, raw, n + 2);
    } else
      add_case(test, raw, n);
  }
}

/* This function generates the opcode and prefix cross product, then random bytes. */
static void generate(struct corpus *test) {
  static const uint8_t legacy[] = {0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65, 0x67, 0xf0, 0xf2, 0xf3};
  for (unsigned map = 0; map < 2; ++map)
    for (unsigned opcode = 0; opcode < 256; ++opcode) {
      if (!(encodings[map][opcode].flags & LISTED))
        continue;
      opcode_cases(test, map, opcode, 0, 0);
      opcode_cases(test, map, opcode, 0x66, 0);
      for (unsigned rex = 0x40; rex <= 0x4f; ++rex) {
        opcode_cases(test, map, opcode, rex, 0);
        opcode_cases(test, map, opcode, 0x66, rex);
        if (encodings[map][opcode].flags & WITH_REPEAT)
          opcode_cases(test, map, opcode, 0xf3, rex);
      }
      for (unsigned i = 0; i < sizeof(legacy); ++i)
        opcode_cases(test, map, opcode, legacy[i], 0);
      reversed_prefix_cases(test, map, opcode);
    }

  uint8_t prefix[INPUT];
  memset(prefix, 0x48, sizeof(prefix));
  add_case(test, prefix, sizeof(prefix));
  prefix[0] = 0x66;
  add_case(test, prefix, sizeof(prefix));
  prefix[0] = 0xf3;
  add_case(test, prefix, sizeof(prefix));
  printf("Systematic cases %" PRIu64 "\n", test->proposed);
  for (unsigned i = 0; i < 1000000; ++i)
    add_case(test, NULL, 0);
}

/* These fields describe the objdump line at one sampled boundary. */
struct objdump_line {
  uint64_t address;
  unsigned length;
  char assembly[256];
};

/* This function finds the next aligned instruction in the objdump stream. */
static bool objdump_next(struct objdump_line *result) {
  char line[1024];
  while (fgets(line, sizeof(line), stdin)) {
    char *first = trim(line), *end;
    uint64_t address = strtoull(first, &end, 16);
    if (end == first || *end != ':' || address % SLOT)
      continue;
    unsigned length = 0;
    char *text = trim(end + 1);
    while (isxdigit((unsigned char)text[0]) && isxdigit((unsigned char)text[1]) &&
           isspace((unsigned char)text[2])) {
      ++length;
      text = trim(text + 2);
    }
    char *comment = strchr(text, '#');
    if (comment)
      *comment = 0;
    text = trim(text);
    if (length && strlen(text) < sizeof(result->assembly)) {
      result->address = address;
      result->length = length;
      strcpy(result->assembly, text);
      return true;
    }
  }
  return false;
}

/* This function checks presentation equality up to spacing. */
static bool same_text(const char *left, const char *right) {
  for (;;) {
    while (isspace((unsigned char)*left))
      ++left;
    while (isspace((unsigned char)*right))
      ++right;
    if (*left != *right)
      return false;
    if (!*left)
      return true;
    ++left;
    ++right;
  }
}

/* This function separates a final numeric branch target from its mnemonic. */
static bool last_number(char *text, uint64_t *out) {
  char *number_start = text + strlen(text);
  while (number_start > text && !isspace((unsigned char)number_start[-1]))
    --number_start;
  if (number_start == text || !number(number_start, out))
    return false;
  *number_start = 0;
  return true;
}

/* This function reconciles objdump's absolute branch label with a displacement. */
static bool same_objdump(char *expected, unsigned size, struct objdump_line observed) {
  if (!size)
    return same_text(observed.assembly, "<unknown>");
  if (size != observed.length)
    return false;
  if (same_text(expected, observed.assembly))
    return true;
  char *label = strchr(observed.assembly, '<');
  if (!label)
    return false;
  *label = 0;
  uint64_t absolute, relative;
  char *text = trim(observed.assembly);
  return last_number(text, &absolute) && last_number(expected, &relative) &&
         same_text(expected, text) &&
         absolute - (observed.address + observed.length) == relative;
}

/* This entry checks the standalone objdump against sampled library results. */
static int compare_objdump(const char *directory) {
  char samples[4096], failures[4096];
  join_path(samples, sizeof(samples), directory, "llvm-samples.tsv");
  join_path(failures, sizeof(failures), directory, "objdump-disagreements.tsv");
  FILE *sample = fopen(samples, "r"), *errors = fopen(failures, "w");
  if (!sample || !errors)
    fail("Cannot open the objdump witness files.");
  fputs("sample_offset\tcase\tlibrary_length\tlibrary\tobjdump_length\tobjdump\n", errors);
  char expected[512], copy[512];
  if (!fgets(expected, sizeof(expected), sample))
    fail("The objdump witness list has no header.");
  uint64_t checked = 0, differences = 0;
  struct objdump_line first;
  bool have = objdump_next(&first);
  while (fgets(expected, sizeof(expected), sample)) {
    uint64_t offset, id;
    unsigned size;
    int text_offset;
    if (sscanf(expected, "%" SCNu64 "\t%" SCNu64 "\t%u\t%n",
               &offset, &id, &size, &text_offset) != 3)
      fail("Malformed objdump witness record.");
    char *text = trim(expected + text_offset);
    strcpy(copy, text);
    while (have && first.address < offset)
      have = objdump_next(&first);
    bool found = have && first.address == offset;
    if (!found || !same_objdump(copy, size, first)) {
      fprintf(errors, "%" PRIu64 "\t%" PRIu64 "\t%u\t%s\t%u\t",
              offset, id, size, text, found ? first.length : 0);
      print_assembly(errors, found ? first.assembly : "missing boundary");
      fputc('\n', errors);
      ++differences;
    }
    if (found)
      have = objdump_next(&first);
    ++checked;
  }
  if (fclose(sample) || fclose(errors))
    fail("Cannot close the objdump witness files.");
  printf("Standalone objdump compared %" PRIu64 " witnesses with %" PRIu64 " differences\n",
         checked, differences);
  return differences != 0;
}

/* This entry runs the comparison and leaves a complete disagreement table. */
int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "--objdump"))
    return compare_objdump(argv[2]);
  if (argc != 4 && argc != 5)
    fail("Usage: corpus MODEL BUILD-DIRECTORY LIBLTO [SAMPLE-INTERVAL]");
  struct corpus test = {.model = argv[1], .rng = UINT64_C(0x531dc567af998123), .thin = 1};
  if (argc == 5) {
    uint64_t thin;
    if (!number(argv[4], &thin) || !thin || thin > UINT32_MAX)
      fail("The sample interval must be a positive integer.");
    test.thin = (unsigned)thin;
  }
  char log[4096], samples[4096], sample_bytes[4096];
  join_path(test.input, sizeof(test.input), argv[2], "cases.bin");
  join_path(test.output, sizeof(test.output), argv[2], "model.bin");
  join_path(log, sizeof(log), argv[2], "disagreements.tsv");
  join_path(samples, sizeof(samples), argv[2], "llvm-samples.tsv");
  join_path(sample_bytes, sizeof(sample_bytes), argv[2], "sample-cases.bin");
  test.disagreements = fopen(log, "w");
  test.samples = fopen(samples, "w");
  test.sample_bytes = fopen(sample_bytes, "wb");
  test.cases = malloc(BATCH * sizeof(*test.cases));
  test.ids = malloc(BATCH * sizeof(*test.ids));
  if (!test.disagreements || !test.samples || !test.sample_bytes || !test.cases || !test.ids)
    fail("Cannot allocate the comparison or open its reports.");
  fputs("case\tbyte_offset\tinput\treason\tstatus\tmodel_length\tmodel\tllvm_length\tllvm\n",
        test.disagreements);
  fputs("sample_offset\tcase\tlength\tllvm\n", test.samples);

  test.llvm = open_disassembler(argv[3]);
  encoding_table();
  generate(&test);
  flush_batch(&test);
  if (fclose(test.disagreements) || fclose(test.samples) || fclose(test.sample_bytes))
    fail("Cannot close the comparison reports.");
  test.llvm.dispose(test.llvm.context);
  dlclose(test.llvm.library);
  free(test.cases);
  free(test.ids);
  printf("Proposed %" PRIu64 ", checked %" PRIu64 ", inside subset %" PRIu64
         ", outside subset %" PRIu64 "\n", test.proposed, test.checked, test.inside, test.outside);
  printf("LLVM undecodable %" PRIu64 ", disagreements %" PRIu64 ", objdump witnesses %" PRIu64
         "\n", test.llvm_refused, test.failures, test.sampled);
  return test.failures != 0;
}
