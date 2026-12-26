"""Check packed arithmetic results, allocation charges and guest execution.

Run from the repository root with the machines built. Pass --words
to test the Gamma arithmetic procedures alone. Pass --wide to select
the larger operands.
"""

import argparse
from fractions import Fraction
from pathlib import Path
from random import Random
import subprocess
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINE, MACHINES  # noqa: E402

source = Path("vm")
out = Path("build/vm/numbers")
ops = "unused add neg mul recip complex ash xor lt distance".split()


def parts(value):
    """The two fields of a canonical complex number or fraction."""
    if isinstance(value, tuple):
        return 38, *value
    if isinstance(value, Fraction) and value.denominator != 1:
        return 30, value.numerator, value.denominator


def coordinates(value):
    if value is None:
        return 0, 0
    return value if isinstance(value, tuple) else (value, 0)


def rational(value):
    return value if isinstance(value, (Fraction, int)) else 0


def integer(value):
    x = rational(value)
    return int(x) if x.denominator == 1 else 0


def result(op, x, y):
    a, b = coordinates(x)
    c, d = coordinates(y)
    if op == 1:
        real, imag = a + c, b + d
    elif op == 2:
        real, imag = -a, -b
    elif op == 3:
        real, imag = a*c - b*d, a*d + b*c
    elif op == 4:
        norm = a*a + b*b
        if not norm:
            return 0
        real, imag = Fraction(a, norm), Fraction(-b, norm)
    elif op == 5:
        real, imag = rational(x), rational(y)
    elif op == 6:
        shift = integer(y)
        return integer(x) << shift if shift >= 0 else integer(x) >> -shift
    elif op == 7:
        return integer(x) ^ integer(y)
    elif op == 8:
        return (a, b) < (c, d)
    else:
        return max(0, integer(a - c)) if b == d else 0
    return (real, imag) if imag else real


def examples():
    random = Random(72)

    def fraction():
        n = random.getrandbits(random.randrange(1, 159)) * random.choice([-1, 1])
        return Fraction(n, random.randrange(1, 1 << random.randrange(1, 80)))

    def number():
        a, b = fraction(), fraction()
        return (a, b) if b and random.randint(0, 1) else a

    powers = (31, 32, 61, 62, 63, 64, 127, 128, 255, 256)
    values = [0, -1, 1, None] + [sign * (2**k + offset) for k in powers
                                 for offset in (-1, 0, 1) for sign in (-1, 1)]
    for x in values:
        for op in (1, 2, 3, 4, 5, 7, 8, 9):
            yield op, x, 0 if op in (2, 4) else random.choice(values)
        for k in (-2**80, -257, -65, -63, -32, -1, 0, 1, 7, 31, 32, 64, 135):
            yield 6, x, k
    for _ in range(120):
        x, y = number(), number()
        for op in (1, 2, 3, 4, 5, 7, 8, 9):
            yield op, x, 0 if op in (2, 4) else y
        a, b = coordinates(x)
        yield 9, (a + 5, b) if b else a + 5, x
    for k in (511, 1024, 2048, 4096):
        x = (1 << k) - 1
        for op in (1, 2, 3, 5, 7, 8):
            yield op, x, 0 if op == 2 else -x
        yield 6, -x, -k
        yield 6, x, k


def wide():
    """Exercise many limbs, cancellation, shifts by the width and exact division."""
    random = Random(892)

    def fraction(k):
        x = random.getrandbits(k) * random.choice([-1, 1])
        return Fraction(x, random.randrange(1, 2**k))

    for k in (64, 96, 128, 255, 256, 257, 511, 512, 513, 1024, 2048, 4096):
        for _ in range(10):
            x = random.getrandbits(k) * random.choice([-1, 1])
            y = (2**k + random.randint(-16, 16)) * random.choice([-1, 1])
            for op in (1, 2, 3, 5, 7, 8):
                yield op, x, 0 if op == 2 else y
            for shift in (-k-1, -k, -k+1, 0, k-1, k, k+1, -2**62):
                yield 6, x, shift
            yield 6, 0, 2**256
            yield 4, x, 0
    for k in (61, 62, 63, 64, 96, 127, 128, 129, 256, 512):
        x, y = fraction(k), fraction(k)
        for op in (1, 2, 3, 4, 5, 8, 9):
            yield op, x, 0 if op in (2, 4) else y
            if k <= 128:
                yield op, (x, y), 0 if op in (2, 4) else (y, x)
        yield 9, x + 4096, x
        yield 1, x, -x
        yield 3, x, Fraction(1, x)


def word(value):
    return (value % (1 << 64)).to_bytes(8, "little")


def encode(value):
    if value is None:
        return bytes([46])
    if parts(value):
        tag, a, b = parts(value)
        return bytes([tag]) + encode(a) + encode(b)
    return b"I" + str(int(value)).encode() + b"\n"


def packed(value):
    """Expected representation and charge of a freshly constructed value."""
    if isinstance(value, bool) or value is None:
        return b"\0" + word(8 if value else 0), 0
    if parts(value):
        tag, a, b = parts(value)
        left, m = packed(a)
        right, n = packed(b)
        return bytes([tag]) + left + right, 24 + m + n
    x = int(value)
    if -2**62 <= x < 2**62:
        return b"\0" + word(2*x + 1), 0
    n = (x.bit_length() + 63) // 64
    tag = 14 if x >= 0 else 22
    return bytes([tag]) + word(n) + abs(x).to_bytes(8*n, "little"), 8 + 8*n


def direct(cases):
    subprocess.run(["sh", "-ec", ". vm/native/tools.sh; need_tools"], check=True)
    tools = Path("build/vm/tools") / MACHINE
    code = (tools / "gamma").read_bytes() + f"\0{MACHINE}\n".encode()
    for path in ("runtime/globals.gamma", "runtime/gate.gamma", "runtime/base.gamma",
                 "runtime/numbers.gamma", "machine/numbers-test.gamma"):
        code += (source / path).read_bytes()
    target = out / "test"
    with target.open("wb") as executable:
        subprocess.run([tools / "alpha"], input=code, stdout=executable,
                       timeout=20, check=True)
    target.chmod(0o700)
    stream = b"".join(bytes([op]) + encode(x) + encode(y)
                      for op, x, y, _ in cases) + b"\0"
    process = subprocess.run([target], input=stream, stdout=subprocess.PIPE, timeout=30)
    pos = 0
    for op, x, y, value in cases:
        answer, charge = (word(value), 0) if op == 9 else packed(value)
        expected = packed(x)[0] + packed(y)[0] + word(charge) + answer
        if process.stdout[pos:pos + len(expected)] != expected:
            raise SystemExit(f"Gamma mismatch for {ops[op]} on {x} and {y}")
        pos += len(expected)
    if process.returncode or len(process.stdout) != pos:
        raise SystemExit(f"Unexpected arithmetic test status or output at byte {pos}")
    print(len(cases), "packed arithmetic cases passed")


def module(cases):
    constants = ["nil", "t"]
    code = []
    peak = 40 + 264

    def pool(value):
        if isinstance(value, bool) or value is None:
            return 1 if value else 0
        if parts(value):
            tag, a, b = parts(value)
            kind = "frac" if tag == 30 else "complex"
            row = f"{kind} {pool(a)} {pool(b)}"
        else:
            row = f"int {int(value)}"
        constants.append(row)
        return len(constants) - 1

    for i, (op, x, y, answer) in enumerate(cases):
        a, b = -1 - pool(x), -1 - pool(y)
        if i & 1:
            code.append(f"mov 1 {a}")
            a = 1
        if i & 2:
            code.append(f"mov 2 {b}")
            b = 2
        if op == 9:
            code.extend([f"subseq 1 0 {b} {a}", "length 1 1"])
            peak += 8 + 8 * ((answer + 7) // 8)
        else:
            args = str(a) if op in (2, 4) else f"{a} {b}"
            code.append(f"{ops[op]} 1 {args}")
            peak += packed(answer)[1]
        code.extend([f"equal 1 1 {-1-pool(answer)}", "brnil 1 FAIL"])
    code.extend(["ret 0", "trap"])
    text = "\n".join([f"kestrel 1 {len(constants)} 0 1", *constants,
                      f"fn 1 3 {len(code)}", *code, ""])
    if peak >= 8388608:
        raise SystemExit("The additive test prediction requires a smaller batch.")
    return text.replace("FAIL", str(len(code) - 1)), len(code) - 1, peak


def guest(cases):
    # A NIL end in SUBSEQ means length. Limit the size of padding strings.
    cases = [row for row in cases if row[0] != 9 or row[1] is not None and row[3] < 8192]
    data = bytes(range(256))
    path = out / "arithmetic.vm"
    for i in range(0, len(cases), 96):
        text, steps, peak = module(cases[i:i+96])
        path.write_text(text, encoding="ascii")
        for machine, script in MACHINES:
            p = subprocess.run(["sh", script, path],
                               input=data, capture_output=True, timeout=30)
            counts = f"{machine} instructions {steps} peak-bytes {peak}\n".encode()
            if (p.returncode, p.stdout, p.stderr) != (0, data, counts):
                raise SystemExit(f"{machine} mismatch in batch at {i}, status {p.returncode}, "
                                 f"counts {p.stderr!r}, expected {counts!r}")
    print(len(cases), "guest operations passed on", *(name for name, _ in MACHINES))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--words", action="store_true", help="test only the Gamma procedures")
    parser.add_argument("--wide", action="store_true", help="select the larger cases")
    options = parser.parse_args()
    out.mkdir(parents=True, exist_ok=True)
    cases = []
    for op, x, y in (wide() if options.wide else examples()):
        answer = result(op, x, y)
        if op != 9 or answer < 2**32:
            cases.append((op, x, y, answer))
    direct(cases)
    if not options.words:
        guest(cases)
