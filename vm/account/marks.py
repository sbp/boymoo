"""Check the first machine instructions at every translated row."""
from pathlib import Path
from struct import unpack_from
import subprocess
import sys

sys.path.insert(0, "vm/tools")
from programs import programs  # noqa: E402

out = Path("build/vm")
diagnostic = out / "account/marks"
names = b"""add neg mul recip complex ash xor lt cons car cdr consp equal zp
integerp numberp rationalp complexp numerator denominator realpart imagpart
characterp charcode codechar stringp symbolp symbolname symbolpackage imports
witness badatom intern length char nth subseq coerce join append stringlt mov brnil jmp ret trap call tail""".split()
opcode = {name: n for n, name in enumerate(names, 1)}
cuts = set(b"symbolpackage imports witness badatom intern brnil jmp ret trap call tail".split())
small = bytes.fromhex("49 83 c5")
large = bytes.fromhex("49 81 c5")
overflow = bytes.fromhex("0f 80")


def spans(body):
    starts = {0, len(body)}
    for index, row in enumerate(body):
        if row[0] in cuts:
            starts.add(index + 1)
        if row[0] in (b"jmp", b"brnil"):
            starts.add(int(row[-1]))
    positions = sorted(starts)
    return {start: end-start for start, end in zip(positions, positions[1:])}


def check(module, label):
    def require(test, reason):
        if not test:
            raise SystemExit(f"{label} at row {index}, {reason}")

    index = 0
    data = subprocess.run([diagnostic], input=module, capture_output=True,
                          check=True, timeout=90).stdout
    lines = iter(module.splitlines())
    magic, version, constants, packages, functions = next(lines).split()
    require((magic, version) == (b"kestrel", b"1"), "unrecognized header")
    for _ in range(int(constants) + int(packages)):
        next(lines)
    exit_offset, = unpack_from("<Q", data)
    blocks = 0
    longest = 0
    for _ in range(int(functions)):
        _, _, _, count = next(lines).split()
        body = [next(lines).split() for _ in range(int(count))]
        costs = spans(body)
        for pos, row in enumerate(body):
            packed, address, code = unpack_from("<II16s", data, 8 + 24*index)
            cost = costs.get(pos, 0)
            require(packed & 255 == opcode[row[0]], "wrong opcode")
            require(packed >> 8 == cost, "wrong span")
            if cost:
                blocks += 1
                longest = max(cost, longest)
                # ADD R13, imm8 or imm32, followed by JO rel32.
                width = 1 if cost < 128 else 4
                prefix = small if width == 1 else large
                wanted = prefix + cost.to_bytes(width, "little", signed=True) + overflow
                require(code.startswith(wanted), "wrong instruction charge or overflow test")
                delta, = unpack_from("<i", code, len(wanted))
                require(address + len(wanted) + 4 + delta == exit_offset,
                        "overflow branch misses the host exit")
            else:
                require(not code.startswith((small, large)), "extra instruction charge")
            index += 1
    require(next(lines, None) is None and len(data) == 8 + 24*index, "extra records")
    return index, blocks, longest


def group(paths):
    rows = blocks = longest = 0
    for path in paths:
        total, starts, size = check(path.read_bytes(), path)
        rows += total
        blocks += starts
        longest = max(longest, size)
    print(f"{len(paths)} modules, {rows} rows, {blocks} blocks, longest span {longest}")


def boundaries():
    # The first block ends with a forward jump, the second has a
    # backward jump and the third has a jump to itself.
    for n in (1, 2, 126, 127, 128, 129, 255, 256, 1024):
        body = ["mov 0 0"] * (n-1) + [f"jmp {n+1}", "jmp 0", f"jmp {n+1}"]
        text = f"kestrel 1 2 0 1\nnil\nt\nfn 1 1 {len(body)}\n" + "\n".join(body) + "\n"
        check(text.encode(), f"span {n}")
    print("Nine boundary cases passed.")


if __name__ == "__main__":
    boundaries()
    group(programs(".vm"))
    if sys.argv[1:]:
        group([Path(name) for name in sys.argv[1:]])
