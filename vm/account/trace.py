"""Check the stack, heap and charges around every collection in the diagnostic."""

from pathlib import Path
from struct import Struct
from subprocess import PIPE, run
from tempfile import TemporaryFile
from typing import NamedTuple


half = Struct("<I")
word = Struct("<Q")
header = Struct("<8Q")
first = 0x40000000
limit = 0xd0000000
floor = 8 * 1024**2
directory = Path("build/vm/account")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(stream, n):
    data = stream.read(n)
    require(len(data) == n, "Incomplete snapshot")
    return data


class Snapshot(NamedTuple):
    stack_size: int
    base: int
    size: int
    ceiling: int
    quota: int
    threshold: int
    peak: int
    instructions: int
    stack: bytes
    heap: bytes

    @property
    def charge(self):
        return self.quota - self.threshold + self.base + self.size


def snapshot(stream, size):
    h = header.unpack(size + read(stream, header.size - len(size)))
    require(24 <= h[0] <= 4096 and h[0] % 8 == 0, "Unexpected test stack width")
    require((h[1], h[3]) == (first, limit), "Unexpected heap bounds")
    require(h[2] <= 64 * 1024**2, "Unexpected test heap size")
    return Snapshot(*h, read(stream, h[0]), read(stream, h[2]))


def decode(heap):
    """Record each object's tag, width and offsets of value fields."""
    objects = {}
    i = 0
    while i < len(heap):
        h, = word.unpack_from(heap, i)
        tag = h & 255
        n = h >> 8
        if tag & 7 != 6:
            tag, width, fields = 2, 8, (0, 4)
        elif h == 0x3600000036:
            width, fields = 24, (8, 16)
        elif tag == 6:
            width, fields = 8 + 8*((n+7)//8), ()
        elif tag in (14, 22):
            width, fields = 8*(n+1), ()
            require(n and word.unpack_from(heap, i+8*n)[0], "Noncanonical integer")
        else:
            require(tag in (30, 38, 46) and n == 2, "Unexpected box header")
            width, fields = 24, (8, 16)
        objects[i] = tag, width, fields
        i += width
    require(i == len(heap), "Object crosses the allocation cursor")
    return objects


def verify(before, after):
    require(before.charge >= before.quota, "Collection before threshold")
    require(after.instructions == before.instructions, "Collection charged instructions")
    require(after.peak == max(before.peak, before.charge + before.stack_size),
            "Wrong pre-collection sample")
    objects = decode(before.heap)
    total = sum(16 if tag in (2, 54) else width for tag, width, _ in objects.values())
    require(total == before.charge, "Wrong charge for allocated objects")

    def reference(data, i, field):
        pointer, = field.unpack_from(data, i)
        if pointer & 5 or pointer < first:
            return None
        start = (pointer & ~7) - first
        require(start in objects, "Pointer does not address an object")
        require(bool(pointer & 2) == (objects[start][0] in (2, 54)), "Wrong tag on reference")
        return start

    # Start with every stack word. Visit children in any order, retaining
    # their original offsets until all reachable objects are known.
    roots = range(0, before.stack_size, 8)
    pending = [reference(before.stack, i, word) for i in roots]
    live = set()
    while pending:
        start = pending.pop()
        if start is None or start in live:
            continue
        live.add(start)
        tag, _, fields = objects[start]
        for delta in fields:
            child = reference(before.heap, start + delta, half if tag == 2 else word)
            require(child is None or child < start, "Reference does not point down")
            pending.append(child)

    # In allocation order each child already has its final address.
    new = bytearray()
    moved = {}
    charge = 0
    for start, (tag, width, fields) in objects.items():
        if start not in live:
            continue
        pos = len(new)
        pair = tag in (2, 54)
        moved[start] = first + pos + (2 if pair else 0)
        charge += 16 if pair else width
        new.extend(before.heap[start:start+width])
        field = half if tag == 2 else word
        for delta in fields:
            child = reference(before.heap, start + delta, field)
            if child is not None:
                field.pack_into(new, pos + delta, moved[child])
    stack = bytearray(before.stack)
    for i in roots:
        child = reference(before.stack, i, word)
        if child is not None:
            word.pack_into(stack, i, moved[child])

    require(stack == after.stack, "Stack references differ")
    require(new == after.heap, "Compacted bytes, fields or allocation cursor differ")
    require(after.charge == charge, "Wrong charge for live objects")
    require(after.quota == max(floor, 2 * charge), "Wrong quota")
    print(f"{before.size} -> {after.size} bytes, {len(live)} of {len(objects)} objects")
    return {objects[start][0] for start in live}


def projections(state):
    # The first two stack words hold the control information.
    x, y, pair = Struct("<3Q").unpack_from(state.stack, 16+4*8)
    a, b = x-state.base, y-state.base
    require(a != b, "Equal denominators share an address")
    require(state.heap[a:a+24] == state.heap[b:b+24] ==
            Struct("<3Q").pack(2*256+14, 3, 1), "Wrong denominator representation")
    require(pair & 7 == 2 and half.unpack_from(state.heap, pair-state.base+2)[0] == x,
            "Register and cons must share the same denominator")


def exercise(name, module, data, charges, steps, peak):
    frame = module + data
    with TemporaryFile(dir=directory) as stream:
        result = run([directory / "trace"], input=frame, stdout=stream, timeout=30, check=True,
                     stderr=PIPE)
        expected = f"fast instructions {steps} peak-bytes {peak}\n".encode()
        require(result.stderr == expected, "Wrong diagnostic counts")
        stream.seek(0)
        tags = set()
        print(name)
        for occupied, live in charges:
            before = snapshot(stream, read(stream, 8))
            after = snapshot(stream, read(stream, 8))
            require((before.charge, after.charge) == (occupied, live), "Wrong heap charges")
            if name == "mixed":
                # The callee's return address has a low byte that also
                # identifies a symbol header in a heap object.
                require(before.stack[88] == 46, "Expected the symbol header byte on stack")
            if name == "parts":
                projections(before)
                projections(after)
            tags.update(verify(before, after))
        require(read(stream, 8) == bytes(8), "Extra collection")
        require(stream.read() == data, "Wrong result from diagnostic")
    for machine, executable in ((b"fast", "fast"), (b"reference", "reference.light")):
        result2 = run([Path("build/vm") / executable], input=frame, timeout=30,
                      capture_output=True, check=True)
        if machine == b"fast":
            require(result2.stdout == data and result2.stderr == result.stderr,
                    "Production and diagnostic results differ")
        else:
            status, _, value = result2.stdout.partition(b"\n")
            require(value == data and status == f"0 {steps} {peak}".encode(),
                    "Reference and diagnostic results differ")
    return tags


mixed = Path("vm/account/trace.vm").read_bytes()
twice = Path("vm/account/twice.vm").read_bytes()
entry = b"kestrel 1 2 0 1\nnil\nt\nfn 1 1 1\nret 0\n"
# The mixed case uses two nine-register frames. Two wide integers,
# a fraction and a complex number cost 48, 48 and 96 bytes. Each
# loop pass adds three conses. Only two and the final duplicate live.
n = 1024
initial = 8 + n + 48 + 48 + 96 + 24 + 32
occupied = initial + 3*n*16 + floor
live = initial + (2*n+1)*16 + floor
high = live + 2*floor
# Integer limbs and string bytes can look like references. Include both
# limbs of the constant, tagged references and the wide pair header.
# The second limb points inside the integer just after the input string.
payload = b"".join(word.pack(p) for p in (first, first+1040, first+2, first+10, 0x3600000036))
data = payload + (bytes(range(256))*4)[len(payload):]
seen = exercise("mixed", mixed, data, [(occupied, live), (high, live)],
                17+6*n, high+2*88)
require(seen == {2, 6, 14, 22, 30, 38, 46, 54}, f"Missing object types, saw {sorted(seen)}")
exercise("twice", twice, (bytes(range(256))*32768)[:-24],
         [(floor, floor), (2*floor, floor)], 4, 2*floor+32)
exercise("entry", entry, bytes(floor-8), [(floor, floor)], 1, floor+24)

# The complex value holds two separately allocated equal fractions.
# Only their two denominators and one numerator remain, along with
# the input and the cons that shares one denominator with register 4.
parts = Path("vm/account/parts.vm").read_bytes()
exercise("parts", parts, b"p", [(floor, 104), (floor+104, floor+104)], 24, floor+184)
