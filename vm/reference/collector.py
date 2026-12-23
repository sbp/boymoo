"""Compare frame roots and object accounting with the compiled logical model."""

from pathlib import Path
import re
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES  # noqa: E402


src = Path("vm/reference")
out = Path("build/vm/collector")
out.mkdir(parents=True, exist_ok=True)
model, sample, program = (out / n for n in ("model.lisp", "sample.lisp", "test.native"))


def definitions():
    """Import the logical functions under fresh names alongside the executable."""
    yield '(in-package "ACL2")\n(program)'
    for name in ("account/heap", "reference/queue", "reference/priority", "reference/drain",
                 "reference/direct", "reference/roots"):
        text = Path(f"vm/{name}.statements").read_text()
        # KD-COUPLE is an induction scheme with an unused argument.
        for part in re.split(r"\n(?=\(def|;)", text):
            if part.startswith("(defun ") and not part.startswith("(defun KD-COUPLE "):
                yield part.rstrip().replace("KD-", "KZ-")


model.write_text("\n".join(definitions()) + "\n")

# The width and reference list at each identity are independent of
# the executable. Allocation crosses the immediate-integer boundary.
end = 2**62 - 64
records = {}
slots = {}
expressions = []


def allocate(size, *edges):
    global end
    end += size
    records[end] = size, edges
    return end


def bind(name, form, address=0):
    slots[name] = address
    expressions.append(f"({name} {form})")


for i, size in enumerate((0, 1, 7, 8, 9, 16, 17, 8)):
    text = "x" * size
    bind(f"s{i}", f'(kd-string "{text}" {end})', allocate(8 + 8 * ((size + 7) // 8)))
for i, n in enumerate((-(2**62), 2**62 - 1, -(2**62) - 1, 2**62, 2**64, -(2**128))):
    form = f"(kd-number {n} {end})"
    width = 8 + 8*((abs(n).bit_length() + 63)//64)
    bind(f"big{i}", form, 0 if -(2**62) <= n < 2**62 else allocate(width))

# Each equal rational part has its own two dynamic integer components.
before = end
fraction = f"(/ {2**128} {2**63 + 1})"
n1, d1 = allocate(32), allocate(16)
real = allocate(24, n1, d1)
n2, d2 = allocate(32), allocate(16)
imag = allocate(24, n2, d2)
bind("whole", f"(kd-number (complex {fraction} {fraction}) {before})",
     allocate(24, real, imag))
for side, flag, address, num, den in (("left", "t", real, n1, d1),
                                      ("right", "nil", imag, n2, d2)):
    bind(side, f"(kd-part whole {flag})", address)
    bind(side + "n", f"(kd-field {side} t)", num)
    bind(side + "d", f"(kd-field {side} nil)", den)
for i, key in enumerate(("s3", "s7")):
    bind(f"sym{i}", f'(kd-symbol {end+24} "P" {key})', allocate(24, slots[key]))
for i, (a, b) in enumerate((("whole", "sym0"), ("sym1", "whole"), ("pair0", "pair0"),
                             ("pair2", "pair1"), ("pair3", "pair2"))):
    bind(f"pair{i}", f"(list* {end+16} {a} {b})", allocate(16, slots[a], slots[b]))
bind("literal", '(list* 0 "static" 19)')
bind("home", '(kd-symbol 0 "P" "module")')
bind("letter", "(code-char 255)")
bind("truth", "t")
bind("empty", "nil")


def lisp_list(numbers):
    return "(" + " ".join(map(str, numbers)) + ")"


heap = "\n".join(lisp_list((k, size, *edges)) for k, (size, edges) in reversed(records.items()))
sample.write_text('(in-package "ACL2")\n(program)\n(defun kz-main (s)\n  (let* ('
                  + "\n".join(expressions) + ")\n    (kz-check s (list " + " ".join(slots)
                  + ") '" + lisp_list(slots.values()) + " '(" + heap + "))))\n")

sources = [Path(f"vm/{p}.lisp") for p in ("machine/read", "reference/values", "reference/heap")]
sources += [model, src / "tests" / "collector.lisp", sample]
sp.run(["sh", "bootstrap/light-to-native.sh", "-e", "ACL2::KZ-MAIN", "-o",
        program, *(p for p in sources)], check=True,
       timeout=120)


def patterns():
    """Exercise all subsets of ten roots and each possible frame mask in isolation."""
    focus = ("leftn", "rightd", "left", "right", "whole", "sym0", "sym1", "pair0", "pair2", "pair3")
    for subset in range(1 << len(focus)):
        masks = {key: 1 << (i % 4) for i, key in enumerate(focus) if subset & (1 << i)}
        yield bytes(masks.get(key, 0) for key in slots)
    for i in range(len(slots)):
        for mask in range(1, 16):
            row = bytearray(len(slots))
            row[i] = mask
            yield row
    for mask in range(1, 16):
        yield bytes([mask]) * len(slots)


def live_charge(row):
    seen = set()
    todo = [key for key, mask in zip(slots.values(), row) if mask and key]
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(records[key][1])
    return sum(records[key][0] for key in seen)


data = bytearray()
totals = set()
for i, row in enumerate(patterns(), 1):
    charge = live_charge(row)
    data.extend(row)
    data.extend(charge.to_bytes(2, "little"))
    totals.add(charge)
reply = sp.check_output([program], input=data, timeout=60)
if reply != b"ok":
    raise SystemExit(f"Collector mismatch at input byte {reply!r}")
print(f"{i} frame selections, {len(records)} dynamic objects, {len(totals)} live byte totals")

module = out / "test.vm"
module.write_bytes(sp.check_output(["sh", "vm/compile.sh", "ACL2::KZ-MAIN", *sources],
                                   timeout=120))
counts = []
for name, script in MACHINES:
    p = sp.run(["sh", script, module], input=data, capture_output=True, timeout=90)
    if p.returncode or p.stdout != b"ok" or not p.stderr.startswith(name.encode() + b" "):
        raise SystemExit(f"{name} returned {p.returncode}, {p.stdout!r}, {p.stderr!r}")
    print(p.stderr.decode().strip())
    counts.append(p.stderr.split()[1:])
if any(one != counts[0] for one in counts):
    raise SystemExit("Resource counts disagree on the collector test")
if len(MACHINES) == 1:
    print("One machine ran, so no counts were compared.")
