# Compare the compiled RV64 decoder with GNU objdump over a fixed corpus.

set -eu

LC_ALL=C
export LC_ALL
build=build/isa/rv64
mkdir -p "$build"
work=$(mktemp -d "$build/decode-systematic.XXXXXX")

python3 - "$work" <<'PY'
from collections import Counter
from itertools import islice, product
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import time

work = Path(sys.argv[1])
started = time.monotonic()
deadline = started + 270
seed = 0x52563634
matrix_size = 128 * 8 * 128
random_size = 1_000_000
batch_size = 32_768
canonical_words = (0x00000073, 0x00100073, 0x0FF0000F, 0x8330000F)
mnemonics = """
lui auipc jal jalr beq bne blt bge bltu bgeu
lb lh lw ld lbu lhu lwu sb sh sw sd
addi slti sltiu xori ori andi addiw slli srli srai slliw srliw sraiw
add sub sll slt sltu xor srl sra or and addw subw sllw srlw sraw
mul mulh mulhsu mulhu mulw fence ecall ebreak
""".split()
branches = set("beq bne blt bge bltu bgeu".split())
loads = set("lb lh lw ld lbu lhu lwu".split())
stores = set("sb sh sw sd".split())
short_forms = {"lui", "auipc", "jal"}
no_operands = {"ecall", "ebreak"}
register = re.compile(r"x([0-9]+)")
address = re.compile(r"([^()]+)\((x[0-9]+)\)")
line_address = re.compile(rb"[0-9a-fA-F]+:")
fence_bits = {"i": 8, "o": 4, "r": 2, "w": 1}
record = struct.Struct("<BBBi")


def run(command, **options):
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        raise TimeoutError("Decoder comparison exceeded its time budget")
    return subprocess.run(command, check=True, timeout=remaining, **options)


def corpus():
    rng = random.Random(seed)
    for opcode, function3, function7 in product(range(128), range(8), range(128)):
        operands = rng.getrandbits(32) & 0x01FF8F80
        yield operands | opcode | (function3 << 12) | (function7 << 25)
    # Ensure coverage of the system instructions and both FENCE forms.
    yield from canonical_words
    for _ in range(random_size):
        yield rng.getrandbits(32)


def parcel_length(parcel):
    if parcel & 3 != 3:
        return 2
    if parcel & 31 != 31:
        return 4
    if parcel & 63 == 31:
        return 6
    if parcel & 127 == 63:
        return 8
    extension = (parcel >> 12) & 7
    return 2 if extension == 7 else 10 + 2 * extension


def pack_for_disassembly(words):
    # Keep each original four-byte word intact. Pad any longer instruction
    # that starts in it so objdump reaches the next original word.
    stream = bytearray()
    locations = []
    for word in words:
        locations.append(len(stream))
        stream.extend(struct.pack("<I", word))
        first = parcel_length(word)
        span = 2 + parcel_length(word >> 16) if first == 2 else first
        stream.extend(bytes(span - 4))
    return stream, locations


def reg(text):
    value = register.fullmatch(text)
    if value is None or not 0 <= int(value[1]) < 32:
        raise ValueError(f"Unexpected register {text}")
    return int(value[1])


def number(text):
    return reg(text) if text.startswith("x") else int(text, 0)


def mask(text):
    return 0 if text == "unknown" else sum(fence_bits[name] for name in text)


def disassembled(pc, mnemonic, text):
    if mnemonic == "fence.tso":
        return ("fence", 8, 3, 3)
    if mnemonic not in mnemonics:
        return None
    args = text.split(",") if text else []
    if mnemonic in branches or mnemonic == "jal":
        destination = int(args[-1], 16)
        displacement = (destination - pc + (1 << 63)) % (1 << 64) - (1 << 63)
        return (mnemonic, *(reg(arg) for arg in args[:-1]), displacement)
    if mnemonic in loads | stores | {"jalr"}:
        location = address.fullmatch(args[1])
        if location is None:
            raise ValueError(f"Unexpected memory operand {args[1]}")
        base, data, displacement = reg(location[2]), reg(args[0]), int(location[1], 0)
        return (mnemonic, base, data, displacement) if mnemonic in stores \
            else (mnemonic, data, base, displacement)
    if mnemonic in {"lui", "auipc"}:
        immediate = ((int(args[1], 0) << 12) + (1 << 31)) % (1 << 32) - (1 << 31)
        return (mnemonic, reg(args[0]), immediate)
    if mnemonic == "fence":
        return (mnemonic, 0, *(mask(arg) for arg in args))
    return (mnemonic, *(number(arg) for arg in args))


def model_result(data, index):
    code, first, second, last = record.unpack_from(data, index * record.size)
    if code in (0, 254):
        return None, (":unsupported" if code == 0 else ":undefined",)
    if code == 253:
        return (":truncated",), (":truncated",)
    if not 1 <= code <= len(mnemonics):
        return (":invalid-result", code), (":invalid-result", code)
    name = mnemonics[code - 1]
    if name in no_operands:
        result = (name,)
    elif name in short_forms:
        result = (name, first, last)
    else:
        result = (name, first, second, last)
    return result, result


def manual_ruling(word, mnemonic, actual):
    if mnemonic == ".insn" and word & 0x707F == 0x0F:
        mode = (word >> 28) & 15
        predecessor = (word >> 24) & 15
        successor = (word >> 20) & 15
        if actual == ("fence", mode, predecessor, successor):
            reasons = []
            if word & 0x000F8F80:
                reasons.append("Base implementations ignore rd and rs1")
            if mode and (mode, predecessor, successor) != (8, 3, 3):
                reasons.append("Base implementations treat reserved configurations as normal FENCE")
            if reasons:
                return "model", "RV32I Memory Ordering Instructions. " + ". ".join(reasons) + "."
    return ("unresolved", "Review against the unprivileged architecture manual.")


harness = '''(in-package "BOYMOO-ISA")

(defun rv64-sweep-code (mnemonic)
  (case mnemonic
@CASES@
    (otherwise 255)))

(defun rv64-sweep-record (code first second last reversed)
  (cons (code-char (bits-field 24 8 last))
    (cons (code-char (bits-field 16 8 last))
      (cons (code-char (bits-field 8 8 last))
        (cons (code-char (bits-u 8 last))
          (cons (code-char second)
            (cons (code-char first)
              (cons (code-char code) reversed))))))))

(defun rv64-sweep-result (instruction reversed)
  (cond
    ((equal instruction '(:unsupported)) (rv64-sweep-record 0 0 0 0 reversed))
    ((equal instruction '(:truncated)) (rv64-sweep-record 253 0 0 0 reversed))
    ((equal instruction '(:undefined)) (rv64-sweep-record 254 0 0 0 reversed))
    ((rv64-instruction-p instruction)
     (rv64-sweep-record
       (rv64-sweep-code (car instruction))
       (nfix (cadr instruction))
       (if (cdddr instruction) (caddr instruction) 0)
       (ifix (if (cdddr instruction) (cadddr instruction) (caddr instruction)))
       reversed))
    (t (rv64-sweep-record 255 0 0 0 reversed))))

(defun rv64-sweep-loop (input offset size reversed)
  (if (< offset size)
      (let* ((a (char-code (char input offset)))
             (b (char-code (char input (+ 1 offset))))
             (c (char-code (char input (+ 2 offset))))
             (d (char-code (char input (+ 3 offset))))
             (word (+ a (* 256 b) (* 65536 c) (* 16777216 d)))
             (instruction (rv64-decode-word word))
             (octet-instruction (rv64-decode (list a b c d))))
        (rv64-sweep-loop input (+ 4 offset) size
          (if (equal instruction octet-instruction)
              (rv64-sweep-result instruction reversed)
            (rv64-sweep-record 255 0 0 0 reversed))))
    (coerce (revappend reversed nil) 'string)))

(defun rv64-sweep-main (input)
  (rv64-sweep-loop input 0 (length input) nil))
'''
source = work / "sweep.lisp"
source.write_text(harness.replace("@CASES@", "\n".join(
    f"    (:{mnemonic} {index + 1})" for index, mnemonic in enumerate(mnemonics))))
decoder = work / "decoder"
run(["sh", "isa/native.sh", "-h", "64", "-e", "BOYMOO-ISA::RV64-SWEEP-MAIN",
     "-o", decoder, "isa/package.lsp", "isa/bits/bits.lisp", "isa/rv64/decode.lisp", source])
blob = work / "corpus.bin"
assembly = work / "corpus.s"
object_file = work / "corpus.o"
assembly.write_text(f'.text\n.option norvc\n.incbin "{blob}"\n')
counts = Counter()
seen_mnemonics = Counter()
word_source = corpus()
total = 0
difference_path = work / "disagreements.tsv"

with difference_path.open("w") as differences:
    differences.write("case\tword\tGNU\tdecoder\tmanual_support\tmanual_section\n")
    while words := list(islice(word_source, batch_size)):
        model = run([decoder], input=struct.pack(f"<{len(words)}I", *words),
                    capture_output=True)
        if len(model.stdout) != len(words) * record.size or model.stderr:
            raise ValueError("Unexpected response from the compiled decoder")
        data, locations = pack_for_disassembly(words)
        blob.write_bytes(data)
        run(["riscv32-none-elf-as", "-march=rv64i_zmmul", "-mabi=lp64",
             "-o", object_file, assembly])
        gnu = run(["riscv32-none-elf-objdump", "-D", "-j", ".text",
                   "--disassemble-zeroes", "-M", "no-aliases,numeric", object_file],
                  capture_output=True)
        if gnu.stderr:
            raise ValueError(gnu.stderr.decode("ascii"))
        index = 0
        for line in gnu.stdout.splitlines():
            fields = line.split(b"\t")
            if len(fields) < 3 or not line_address.fullmatch(fields[0].strip()):
                continue
            pc = int(fields[0].strip()[:-1], 16)
            if index == len(words) or pc < locations[index]:
                continue
            if pc != locations[index]:
                raise ValueError(f"Objdump missed case {total + index} at {locations[index]:#x}")
            mnemonic = fields[2].strip().decode("ascii")
            text = fields[3].split()[0].decode("ascii") if len(fields) > 3 and fields[3].split() else ""
            expected = disassembled(pc, mnemonic, text)
            actual, printable = model_result(model.stdout, index)
            if expected is not None:
                seen_mnemonics[mnemonic] += 1
            if expected == actual:
                counts["match"] += 1
            else:
                side, reason = manual_ruling(words[index], mnemonic, actual)
                counts[side] += 1
                position = total + index
                if position < matrix_size:
                    group = "fields"
                elif position < matrix_size + len(canonical_words):
                    group = "canonical"
                else:
                    group = "random"
                gnu_text = " ".join(field.strip().decode("ascii") for field in fields[2:])
                differences.write(
                    f"{group}/{position}\t{words[index]:08x}\t{gnu_text}\t"
                    f"{printable!s}\t{side}\t{reason}\n")
            index += 1
        if index != len(words):
            raise ValueError(f"Objdump disassembled {index} of {len(words)} case starts")
        total += index

assert total == matrix_size + len(canonical_words) + random_size
missing = set(mnemonics) | {"fence.tso"}
missing.difference_update(seen_mnemonics)
print(f"Seed {seed:#x}. Compared {matrix_size} field combinations, "
      f"{len(canonical_words)} canonical words, and {random_size} random words.")
print(f"GNU recognized {sum(seen_mnemonics.values())} modeled instructions "
      f"across {len(seen_mnemonics)} mnemonics.")
print(f"Exact agreements {counts['match']}. Manual supports the model in {counts['model']} disagreements.")
print(f"Unresolved disagreements {counts['unresolved']}. Elapsed {time.monotonic() - started:.2f} seconds.")
print(f"Disagreements written to {difference_path}")
if missing:
    print("GNU mnemonics missing from the results: " + ", ".join(sorted(missing)))
if counts["unresolved"] or missing:
    sys.exit(1)
PY
