"""Measure the live set of one graph under all subsets of eight roots."""

from itertools import product
from pathlib import Path
from subprocess import run
import argparse
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINE  # noqa: E402

out = Path("build/vm/resource")
out.mkdir(parents=True, exist_ok=True)
module = out / "graph.vm"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--reference", action="store_true", help="run only the ACL2 reference VM")
machines = [("reference", "vm/reference/run.sh")]
options = parser.parse_args()
if MACHINE == "x64" and not options.reference:
    machines.append(("fast", "vm/execute.sh"))
limit = 8388608

# Registers 1 to 8 hold possible roots. The two strings have identical
# bytes and so do the two symbol names. The complex number has equal
# real and imaginary parts. All three pairs use separate allocations.
constants = [
    "nil", "t", "str -", f"int {limit-8}", "char 48", "sym 50 58",
    f"int {2**64}", f"int {2**62+1}", "frac 6 7",
    *(f"int {i}" for i in range(8)),
]
code = [
    "subseq 1 0 -10 -1", "intern 2 1 -6", "intern 3 0 -6",
    "complex 4 -9 -9", "realpart 5 4", "denominator 6 5",
    "cons 7 2 4", "cons 8 7 7",
]
for i in range(8):
    code.extend([f"char 9 0 {-10-i}", "equal 9 9 -5",
                 f"brnil 9 {len(code)+4}", f"mov {i+1} -1"])
# One padded allocation forces collection, overwriting the input slot.
# Grow the frame without allocating to expose the size of the live set.
code.extend(["subseq 0 -3 -10 -4", "symbolname 9 3", "tail 1 9"])
module.write_text("\n".join([
    f"kestrel 1 {len(constants)} 1 2", *constants, "pkg 50 0 0",
    f"fn 1 10 {len(code)}", *code, "fn 1 48 1", "ret 0", "",
]))

# For each root give the entire set of allocation identities reachable
# from it. Taking the union directly avoids simulating either collector.
charge = dict(input=16, copy=16, left=24, right=24, outer=24,
              real=24, rn=24, rd=16, imag=24, imn=24, imd=16,
              pair=16, shared=16)
real = {"real", "rn", "rd"}
number = real | {"outer", "imag", "imn", "imd"}
pair = number | {"pair", "left", "copy"}
roots = [{"copy"}, {"left", "copy"}, {"right", "input"},
         number, real, {"rd"}, pair, pair | {"shared"}]
assert sum(charge.values()) < 8 * (48-10)
totals = set()
for bits in product((0, 1), repeat=8):
    data = bytes(48 + bit for bit in bits)
    live = set().union(*(s for s, bit in zip(roots, bits) if bit))
    retained = sum(charge[name] for name in live)
    totals.add(retained)
    peak = 16 + 8*48 + limit + retained
    steps = 8 + 3*8 + bits.count(0) + 4
    result = data if bits[2] else b"NIL"
    for machine, script in machines:
        p = run(["sh", script, module], input=data, capture_output=True, timeout=30)
        counts = f"{machine} instructions {steps} peak-bytes {peak}\n".encode()
        if (p.returncode, p.stdout, p.stderr) != (0, result, counts):
            raise SystemExit(f"{data!r} gave {p.returncode}, {p.stdout!r}, {p.stderr!r}. "
                             f"Expected 0, {result!r}, {counts!r}.")
print("256 subsets,", len(totals), "live byte counts from", min(totals), "to", max(totals))
