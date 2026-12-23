# Compare RV64 execution with the Kestrel semantics and architectural fixtures.

set -eu

if [ "$#" -ne 2 ]
then
  printf 'Usage: sh isa/rv64/validate-execution-reference.sh KESTREL-RISCV CERTIFIED-BOOKS\n' >&2
  exit 2
fi

build=build/isa/rv64
acl2=${ACL2:-acl2}
mkdir -p "$build"
work=$(mktemp -d "$build/execution-reference.XXXXXX")

python3 - "$work" "$1" "$2" <<'PY'
from pathlib import Path
import random
import sys

work = Path(sys.argv[1]).resolve()
reference = Path(sys.argv[2]).resolve(strict=True)
certified = Path(sys.argv[3]).resolve(strict=True)
seed = 0x5245463634
rng = random.Random(seed)
modulus = 2**64
samples = 24
memory_size = 64
branches = "beq bne blt bge bltu bgeu".split()
loads = {"lb": 1, "lh": 2, "lw": 4, "ld": 8, "lbu": 1, "lhu": 2, "lwu": 4}
stores = {"sb": 1, "sh": 2, "sw": 4, "sd": 8}
immediates = "addi slti sltiu xori ori andi addiw".split()
shifts = "slli srli srai slliw srliw sraiw".split()
registers = """
add sub sll slt sltu xor srl sra or and addw subw sllw srlw sraw
mul mulh mulhsu mulhu mulw
""".split()
mnemonics = (["lui", "auipc", "jal", "jalr"] + branches + list(loads) + list(stores)
             + immediates + shifts + registers)
edges = [0, 1, modulus - 1, 2**63, 2**63 - 1, 2**32, 2**32 - 1, 2**31, 2**31 - 1]
immediate_edges = [-2048, -1, 0, 1, 2047]


def lisp(value):
    if value is None:
        return "nil"
    if isinstance(value, (list, tuple)):
        return "(" + " ".join(lisp(item) for item in value) + ")"
    return str(value)


def lisp_string(value):
    return '"' + str(value).replace("\\", "\\\\").replace('"', '\\"') + '"'


def octets():
    return [rng.randrange(256) for _ in range(memory_size)]


def register_file():
    return [0] + [rng.getrandbits(64) for _ in range(31)]


def signed(value, width):
    unsigned = value % (2**width)
    return unsigned - 2**width if unsigned >= 2**(width - 1) else unsigned


def manual_view(op, operands, pc, regs, data):
    # The RV64I LW and SUBW results sign-extend bit 31. Zmmul exposes
    # the high half of the product with the specified operand signedness.
    if op not in {"lw", "subw", "mulh", "mulhsu", "mulhu"}:
        return None
    rd, first, second = operands
    if op == "lw":
        start = (regs[first] + second) % modulus
        result = int.from_bytes(data[start:start + 4], "little", signed=True)
    elif op == "subw":
        result = signed(regs[first] - regs[second], 32)
    else:
        x = regs[first] if op == "mulhu" else signed(regs[first], 64)
        y = signed(regs[second], 64) if op == "mulh" else regs[second]
        result = (x * y) // modulus
    after = regs.copy()
    if rd:
        after[rd] = result % modulus
    return (None, (pc + 4) % modulus, after[1:], data)


def reference_case(op, index):
    regs = register_file()
    data = octets()
    pc = (0, modulus - 4, 4 * rng.getrandbits(62))[min(index, 2)]
    rs1, rs2, rd = rng.sample(range(1, 32), 3)
    if index < len(edges):
        regs[rs1], regs[rs2] = edges[index], edges[-1 - index]
    if index % 8 == 0:
        rd = 0
    elif index % 8 == 1:
        rd = rs1
    elif index % 8 == 2:
        rd = rs2
    elif index % 8 == 3:
        rs1 = 0
    elif index % 8 == 4:
        rs2 = 0
    elif index % 8 == 5:
        rs2 = rs1
    immediate = (immediate_edges[index] if index < len(immediate_edges)
                 else rng.randrange(-2048, 2048))
    if op in loads or op in stores:
        size = loads.get(op, stores.get(op))
        target = size * rng.randrange(memory_size // size)
        if rs1 == 0:
            immediate = target
        else:
            regs[rs1] = (target - immediate) % modulus
        if not index % 2:
            data[target + size - 1] = 0x80 + rng.randrange(128)
        operands = (rd, rs1, immediate) if op in loads else (rs1, rs2, immediate)
        encoded = (*operands[:2], immediate % 4096)
    elif op in branches:
        if index % 4 == 0:
            rs2 = rs1
        displacement = rng.randrange(-4096, 4096, 2)
        operands = (rs1, rs2, displacement)
        encoded = (rs1, rs2, (displacement // 2) % 4096)
    elif op == "jal":
        displacement = rng.randrange(-1048576, 1048576, 2)
        operands = (rd, displacement)
        encoded = (rd, (displacement // 2) % (2**20))
    elif op == "jalr":
        operands = (rd, rs1, immediate)
        encoded = (rd, rs1, immediate % 4096)
    elif op in ("lui", "auipc"):
        immediate = rng.randrange(-2**19, 2**19) * 4096
        operands = (rd, immediate)
        encoded = (rd, (immediate // 4096) % (2**20))
    elif op in shifts:
        width = 32 if op.endswith("w") else 64
        amount = (0, width - 1, width // 2, rng.randrange(width))[min(index, 3)]
        operands = encoded = (rd, rs1, amount)
    elif op in immediates:
        operands = (rd, rs1, immediate)
        encoded = (rd, rs1, immediate % 4096)
    else:
        operands = encoded = (rd, rs1, rs2)
    return ((":" + op, *operands), encoded, pc, regs[1:], data,
            manual_view(op, operands, pc, regs, data))


def local_cases():
    for index in range(8):
        regs, data = register_file(), octets()
        pc = 128 + 4 * index
        if index == 0:
            word, mnemonic = 0x8330000F, ":fence"
        else:
            word, mnemonic = 0x0F + ((rng.getrandbits(32) & 0xFFFF8F80)), ":fence"
        yield (mnemonic, word, pc, regs[1:], data, [],
               (None, pc + 4, regs[1:], data, [], [], [], None))
        yield (":ebreak", 0x00100073, pc, regs[1:], data, [],
               (":breakpoint", pc, regs[1:], data, [], [], [], None))
        exiting = regs.copy()
        exiting[17] = 93 if index % 2 == 0 else 94
        yield (":ecall", 0x00000073, pc, exiting[1:], data, [],
               (":exit", pc, exiting[1:], data, [], [], [], exiting[10] % 256))
        reading = regs.copy()
        reading[17], reading[10], reading[11], reading[12] = 63, 0, 16, 3
        input_bytes = octets()[:5]
        after_registers = reading.copy()
        after_registers[10] = 3
        after_data = data.copy()
        after_data[16:19] = input_bytes[:3]
        yield (":ecall", 0x00000073, pc, reading[1:], data, input_bytes,
               (None, pc + 4, after_registers[1:], after_data, input_bytes[3:], [], [], None))

    # The execution environment traps on the misaligned data operations.
    for opcode, instruction, stop in (
        (0x00102003, ":lw", ":load-address-misaligned"),
        (0x001020A3, ":sw", ":store-address-misaligned"),
    ):
        regs, data = register_file(), octets()
        yield (instruction, opcode, 128, regs[1:], data, [],
               (stop, 128, regs[1:], data, [], [], [], None))


dispatch = []
for mnemonic in mnemonics:
    ref = mnemonic + "64" if mnemonic in {"slli", "srli", "srai"} else mnemonic
    operands = "a b" if mnemonic in {"lui", "auipc", "jal"} else "a b c"
    if mnemonic in {"auipc", "jal", "jalr", *branches}:
        operands += " pc"
    dispatch.append(f"      (:{mnemonic} (riscv::exec-{ref} {operands} stat feat))")

test_source = '''(in-package "BOYMOO-ISA")

(defun rv64-reference-dispatch (instruction operands pc stat feat)
  (declare (xargs :mode :program))
  (let ((a (first operands)) (b (second operands)) (c (third operands)))
    (case (car instruction)
@DISPATCH@)))

(defun rv64-test-data (data)
  (mem-write-bytes 0 data (mem-map 0 (len data) 3 (mem-empty))))

(defun rv64-reference-view (stat)
  (list (if (riscv::stat->error stat) :instruction-address-misaligned nil)
        (riscv::stat->pc stat)
        (riscv::stat->xregs stat)
        (riscv::stat->memory stat)))

(defun rv64-reference-test (test feat)
  (declare (xargs :mode :program))
  (let* ((instruction (first test))
         (operands (second test))
         (pc (third test))
         (regs (fourth test))
         (data (fifth test))
         (manual (sixth test))
         (tail '(17 239 151 41 59 63 199 137))
         (state (rv64-fields pc regs (rv64-test-data data) :environment))
         (reference (riscv::make-stat :xregs regs :pc pc :memory data :error nil))
         (extended (riscv::make-stat :xregs regs :pc pc
                     :memory (append data tail) :error nil))
         (wanted (rv64-reference-view
                   (rv64-reference-dispatch instruction operands pc reference feat)))
         (other (rv64-reference-view
                   (rv64-reference-dispatch instruction operands pc extended feat))))
    (mv-let (stop after) (rv64-execute instruction state)
      (let ((actual (list stop (rv64-pc after) (rv64-regs after)
                          (mem-read-bytes 0 (len data) (rv64-mem after)))))
        (let* ((valid (and (equal other
                                  (list (first wanted) (second wanted) (third wanted)
                                        (append (fourth wanted) tail)))
                           (equal (rv64-mem after) (rv64-test-data (fourth actual)))
                           (eq (rv64-env after) :environment)
                           (or (not manual) (equal actual manual))))
               (verdict (cond ((and valid (equal actual wanted)) :match)
                              ((and valid manual) :manual)
                              (t :unchecked))))
          (if (eq verdict :match)
              verdict
            (prog2$ (cw "~%RV64 reference disagreement ~x0~%"
                        (list verdict test :model actual :reference wanted :extended other))
                    verdict)))))))

(defun rv64-local-test (test)
  (declare (xargs :mode :program))
  (let* ((word (second test))
         (pc (third test))
         (regs (fourth test))
         (data (fifth test))
         (memory (mem-write pc 4 word (mem-map pc 4 4 (rv64-test-data data))))
         (state (rv64-fields pc regs memory (linux-env-init (sixth test))))
         (wanted (seventh test)))
    (mv-let (stop after) (rv64-step state)
      (let* ((env (rv64-env after))
             (actual (list stop (rv64-pc after) (rv64-regs after)
                           (mem-read-bytes 0 (len data) (rv64-mem after))
                           (linux-env-stdin env) (linux-env-stdout env)
                           (linux-env-stderr env) (linux-env-exit-status env))))
        (or (and (equal actual wanted)
                 (equal (rv64-mem after)
                        (mem-write pc 4 word
                          (mem-map pc 4 4 (rv64-test-data (fourth wanted))))))
            (prog2$ (cw "~%RV64 architectural disagreement ~x0~%" (list test actual))
                    nil))))))

(defun rv64-reference-test-count (tests feat checked unchecked)
  (declare (xargs :mode :program))
  (if (consp tests)
      (let ((verdict (rv64-reference-test (car tests) feat)))
        (rv64-reference-test-count
          (cdr tests) feat
          (+ checked (if (eq verdict :manual) 1 0))
          (+ unchecked (if (eq verdict :unchecked) 1 0))))
    (mv checked unchecked)))

(defun rv64-local-test-count (tests)
  (declare (xargs :mode :program))
  (if (consp tests)
      (+ (if (rv64-local-test (car tests)) 0 1)
         (rv64-local-test-count (cdr tests)))
    0))
'''.replace("@DISPATCH@", "\n".join(dispatch))

comparison_cases = [reference_case(op, index) for op in mnemonics for index in range(samples)]
supplement = list(local_cases())
with (work / "cases.lsp").open("w") as stream:
    stream.write(test_source)
    for name, cases in (("reference", comparison_cases), ("local", supplement)):
        stream.write(f"\n(defconst *rv64-{name}-tests* '\n (\n")
        for test in cases:
            stream.write("  " + lisp(test) + "\n")
        stream.write(" ))\n")
    stream.write('''
(value-triple
 (let* ((feat (riscv::make-feat :base (riscv::feat-base-rv64i)
                              :endian (riscv::feat-endian-little) :m t))
        (local-errors (rv64-local-test-count *rv64-local-tests*)))
   (mv-let (ruled reference-errors)
     (rv64-reference-test-count *rv64-reference-tests* feat 0 0)
     (list (if (equal (+ reference-errors local-errors) 0)
               :rv64-reference-ok :rv64-reference-failed)
           (len *rv64-reference-tests*) (len *rv64-local-tests*)
           ruled reference-errors local-errors))))
''')

# Use the generic logical semantics with finite memory prefixes.
# Every data access fits the prefix. The two reference runs check that
# padding after the prefix does not affect the measured transition.
(work / "run.in").write_text(
    '(set-cbd ' + lisp_string(str(certified) + "/") + ')\n'
    '(ld "package.lsp" :ld-error-action :error)\n'
    '(include-book "rv64/step")\n'
    '(include-book "centaur/fty/portcullis" :dir :system :load-compiled-file nil)\n'
    '(set-cbd ' + lisp_string(str(reference) + "/") + ')\n'
    '(ld "package.lsp" :ld-error-action :error)\n'
    '(progn (include-book "specification/semantics" :uncertified-okp t :load-compiled-file nil)\n'
    '       (value-triple :rv64-kestrel-loaded))\n'
    '(set-cbd ' + lisp_string(str(work) + "/") + ')\n'
    '(set-guard-checking :none)\n'
    '(ld "cases.lsp" :ld-error-action :error)\n'
    '(good-bye)\n'
)
print(f"Seed {seed:#x}. Kestrel forms {len(mnemonics)}. Fixtures and log at {sys.argv[1]}.")
PY

(cd "$work" && sh -c "$acl2" < run.in) > "$work/check.log" 2>&1
# An uncertified FTY dependency can print a failed optional rule probe.
# Require successful inclusion and a completed, successful comparison.
if ! grep -Eq '(^|[[:space:]]):RV64-KESTREL-LOADED$' "$work/check.log" \
  || ! grep -Eq '^[[:space:]]*\(:RV64-REFERENCE-OK [0-9]+ [0-9]+ [0-9]+ 0 0\)$' "$work/check.log"
then
  tail -24 "$work/check.log" >&2
  exit 1
fi
grep '(:RV64-REFERENCE-OK ' "$work/check.log"
