"""Run the definitions of the account books beside the real collector.

Random modules build small graphs of every kind of object. The diagnostic
collects at nearly every allocation and writes the frames and the heap before
and after. The compiled definitions and the driver get what was there
before. The driver shares the recursive result of KAK-RISE across its
three uses and checks separately that slots are distinct. The predicted
registers, survivors, places and references must match what the collector
left.
"""

from pathlib import Path
from random import Random
from struct import Struct
import subprocess as sp
import sys

sys.path.insert(0, "vm/resource")
from definitions import definitions  # noqa: E402

half, word, header = Struct("<I"), Struct("<Q"), Struct("<8Q")
bottom, room = 0x40000000, 48
out = Path("build/vm/account/places")
books = ("account/sample", "account/heap", "account/closure", "resource/threshold", "resource/rename",
         "account/cursor", "account/sparse", "account/quota", "account/address", "account/pairs",
         "account/tables")

CONSTANTS = ["nil", "t", "sym 434f4d4d4f4e2d4c495350 4c495354", "sym 434f4d4d4f4e2d4c495350 535452494e47",
             "int 0", "int 1", "int 3", "int -1", "int 2147483647", "int 2147483648", "int 4611686018427387903",
             "int 1180591620717411303425", "int -36893488147419103232", "str -", "str 616263646566676869",
             "char 65", "cons 5 14", "frac 5 6"]
OPERATIONS = [("cons", 2)] * 12 + [("car", 1), ("cdr", 1)] * 2 + [
    ("subseq", 3), ("add", 2), ("add", 2), ("neg", 1), ("recip", 1), ("complex", 2), ("append", 2),
    ("coerce list", 1), ("coerce string", 1), ("intern", 2), ("numerator", 1), ("denominator", 1), ("symbolname", 1)]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def module(rng):
    """Two functions of random operations. The first suspends itself in the middle."""
    def body(registers, count, call):
        def source():
            return rng.randrange(registers) if rng.random() < 0.75 else -1 - rng.randrange(len(CONSTANTS))
        rows = []
        for i in range(count):
            if call and i == count // 2:
                rows.append(f"call {rng.randrange(registers)} 1 {source()} {source()}")
            op, arity = rng.choice(OPERATIONS)
            d, args = rng.randrange(registers), [source() for _ in range(arity)]
            if op == "coerce list":
                op, args = "coerce", [rng.choice([-14, -15, *args]), -3]
            elif op == "coerce string":
                op, args = "coerce", args + [-4]
            elif op == "subseq":
                args[1:] = [rng.choice([-1, -5, -6, -7]), rng.choice([-1, -6, -7])]
            elif op == "intern":
                args[1] = -4
            rows.append(" ".join([op, str(d), *map(str, args)]))
        return rows
    main = body(8, 100, True) + ["ret -15"]
    other = body(12, 150, False) + [f"ret {rng.randrange(12)}"]
    lines = [f"kestrel 1 {len(CONSTANTS)} 1 2", *CONSTANTS, "pkg 434f4d4d4f4e2d4c495350 0 0",
             f"fn 1 8 {len(main)}", *main, f"fn 2 12 {len(other)}", *other]
    return ("\n".join(lines) + "\n").encode()


def snapshots(data):
    """The frames and the heap before and after each collection. The program's answer follows."""
    i = 0
    while True:
        require(i + header.size <= len(data) or data[i:i + 8] == bytes(8), "The diagnostic stopped early")
        size, = word.unpack_from(data, i)
        if size == 0:
            require(data[i + 8:] == b"abcdefghi", "Wrong answer")
            return
        head = header.unpack_from(data, i)
        stack = data[i + header.size:i + header.size + size]
        heap = data[i + header.size + size:i + header.size + size + head[2]]
        i += header.size + size + head[2]
        yield head, stack, heap


def decode(heap):
    """Address, first word, width, charge, and places and sizes of the fields of each object."""
    at = 0
    while at < len(heap):
        first, = word.unpack_from(heap, at)
        kind, n = first & 255, first >> 8
        if kind & 7 != 6:
            width, charge, fields = 8, 16, [(at, half), (at + 4, half)]
        elif first == 0x3600000036:
            width, charge, fields = 24, 16, [(at + 8, word), (at + 16, word)]
        else:
            width = 24 if kind >= 30 else 8 + 8 * ((n + 7) // 8) if kind == 6 else 8 + 8 * n
            charge, fields = width, [(at + 8, word), (at + 16, word)] if kind >= 30 else []
        yield at, first, width, charge, fields
        at += width
    require(at == len(heap), "An object crosses the end of the heap")


def question(head, stack, heap):
    """The lines that describe a collection to the model, and its slots."""
    top = bottom + len(heap)

    def target(data, at, field):
        x, = field.unpack_from(data, at)
        return x & ~7 if not x & 5 and bottom <= x < top else None

    objects = list(decode(heap))
    roots = [(0xd0000000 + i, target(stack, i, word)) for i in range(0, len(stack), 8)]
    visits = [r for r in roots if r[1] is not None]
    fields = {bottom + at: [(bottom + p, target(heap, p, size)) for p, size in f] for at, _, _, _, f in objects}
    fields = {at: [f for f in fs if f[1] is not None] for at, fs in fields.items()}
    live = {r[1] for r in visits}
    rows = []
    for at, first, width, charge, _ in reversed(objects):
        rows.append([bottom + at, charge] + [t for _, t in fields[bottom + at]])
        if bottom + at in live:
            visits += fields[bottom + at]
            live |= {t for _, t in fields[bottom + at]}
    packed = [bottom + at for at, first, _, _, _ in objects if first & 7 != 6]
    wide = [bottom + at for at, first, _, _, _ in objects if first == 0x3600000036]
    visits.reverse()
    lines = [[bottom, top, signed(head[5]), head[4]], [t for _, t in roots if t is not None], packed, wide,
             [len(rows), len(visits)], *rows, *map(list, visits)]
    return lines, visits, [o for o in objects if bottom + o[0] in live]


def signed(x):
    return x - 2**64 if x >> 63 else x


def compare(answer, before, after, visits, live):
    """The words of the model against the heap after the collection."""
    fields = answer.split()
    require(fields[0] == "T", "FREE, THRESHOLD and QUOTA are not those of the heap")
    require(fields[1] == "T", "A slot occurs twice")
    free, used, *values = map(int, fields[2:])
    head, stack, heap = after
    require(free == bottom + len(heap), "The model ends the heap elsewhere")
    require(used == head[4] - signed(head[5]) + free, "The model charges the survivors otherwise")
    require(head[4] == max(room, used + room), "Wrong quota")
    new, place = bytearray(), {}
    for at, _, width, _, _ in live:
        place[bottom + at] = bottom + len(new)
        new += before[2][at:at + width]
    frames = bytearray(before[1])
    for (slot, _), value in zip(visits, values, strict=True):
        if slot >= 0xd0000000:
            word.pack_into(frames, slot - 0xd0000000, value)
        else:
            # Find the live object that holds the slot.
            at, width = next((o[0], o[2]) for o in live if o[0] <= slot - bottom < o[0] + o[2])
            size = half if width == 8 else word
            size.pack_into(new, place[bottom + at] - bottom + slot - bottom - at, value)
    require(bytes(new) == heap, "The heap differs from the model")
    require(bytes(frames) == stack, "The frames differ from the model")


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    driver = Path("vm/account/places.lisp").read_text()
    model = out / "model.lisp"
    program = driver[driver.index("(program)") + len("(program)"):]
    model.write_text("\n".join(definitions(books, driver)) + "\n" + program)
    sp.run(["sh", "bootstrap/light-to-native.sh", "-e", "ACL2::KP-MAIN", "-o", out / "model",
            "vm/machine/read.lisp", model], check=True, timeout=120)
    # The bytes of strings can look like references into the heap.
    data = b"".join(word.pack(bottom + i) for i in (0, 2, 16, 18, 40, 66, 128))
    collections = objects = kept = slots = wide = 0
    for seed in range(count):
        text = module(Random(seed))
        run = sp.run([out / "machine"], input=text + data, capture_output=True, timeout=30)
        require(run.returncode == 0, f"Seed {seed}: the diagnostic stopped with status {run.returncode}")
        states = list(snapshots(run.stdout))
        # The input alone makes a collection due.
        require(states, f"Seed {seed}: no collection")
        pairs = list(zip(states[::2], states[1::2], strict=True))
        questions = [question(*before) for before, _ in pairs]
        asked = "".join(" ".join(map(str, line)) + "\n" for lines, _, _ in questions for line in lines)
        answers = sp.run([out / "model"], input=asked.encode(), capture_output=True, timeout=60)
        require(answers.returncode == 0, f"The model stopped: {answers.stderr[-300:]!r}")
        for answer, (before, after), (lines, visits, live) in zip(
                answers.stdout.decode().splitlines(), pairs, questions, strict=True):
            try:
                compare(answer, before, after, visits, live)
            except SystemExit as fault:
                raise SystemExit(f"Seed {seed}: {fault}") from None
            collections, objects, kept = collections + 1, objects + lines[4][0], kept + len(live)
            slots, wide = slots + len(visits), wide + len(lines[3])
    print(f"{count} modules, {collections} collections, {objects} objects, {kept} kept,"
          f" {slots} references, {wide} wide pairs")


if __name__ == "__main__":
    main()
