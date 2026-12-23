"""Check the stack and both spaces around every collection in the diagnostic."""

from pathlib import Path
from struct import Struct
from subprocess import PIPE, run
from tempfile import TemporaryFile
from typing import NamedTuple


word = Struct("<Q")
header = Struct("<8Q")
first = 0x40000000
second = 0x88000000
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
    other: int
    ceiling: int
    charge: int
    threshold: int
    peak: int
    instructions: int
    stack: bytes
    heap: bytes


def snapshot(stream, size):
    h = header.unpack(size + read(stream, header.size - len(size)))
    require(24 <= h[0] <= 4096 and h[0] % 8 == 0, "Unexpected test stack width")
    require({h[1], h[2]} == {first, second}, "Unexpected space bases")
    require(h[3] == h[1] + second - first, "Wrong allocation bound")
    require(h[4] <= 64 * 1024**2, "Unexpected test heap size")
    return Snapshot(*h, read(stream, h[0]), read(stream, h[4]))


def decode(heap):
    """Record each object's tag, width and offsets of value fields."""
    objects = {}
    i = 0
    while i < len(heap):
        h, = word.unpack_from(heap, i)
        tag = h & 255
        n = h >> 8
        if tag & 7 != 6:
            tag, width, fields = 2, 16, (0, 8)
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


def verify(before, after, source):
    require(before.charge >= before.threshold, "Collection before threshold")
    require(after.base == before.other, "Spaces were not exchanged")
    require(after.instructions == before.instructions, "Collection charged instructions")
    require(after.peak == max(before.peak, before.charge + before.stack_size),
            "Wrong pre-collection sample")
    objects = decode(before.heap)
    stack = bytearray(before.stack)
    old = bytearray(before.heap)
    new = bytearray()
    moved = {}
    queue = []
    tags = set()

    def visit(data, i):
        pointer, = word.unpack_from(data, i)
        if pointer & 5 or pointer < first:
            return
        start = (pointer & ~7) - before.base
        require(start in objects, "Pointer does not address an object")
        tag, width, fields = objects[start]
        require(bool(pointer & 2) == (tag == 2), "Wrong tag on reference")
        if start not in moved:
            tags.add(tag)
            target = after.base + len(new)
            moved[start] = target
            queue.append((len(new), fields))
            new.extend(before.heap[start:start+width])
            word.pack_into(old, start, (target << 8) | 254)
        word.pack_into(data, i, moved[start] | (pointer & 2))

    for pos in range(0, len(stack), 8):
        visit(stack, pos)
    # Appending to the list visits the copied objects in discovery order.
    for pos, fields in queue:
        for delta in fields:
            visit(new, pos + delta)

    require(stack == after.stack, "Stack references differ")
    require(old == source, "Forwarding headers or source bytes differ")
    require(new == after.heap, "Copied bytes, fields or allocation cursor differ")
    require(after.threshold == max(floor, 2 * len(new)), "Wrong threshold")
    print(f"{before.charge} -> {len(new)} bytes, {len(moved)} of {len(objects)} objects")
    return tags


def projections(state):
    # The first two stack words hold the control information.
    x, y, pair = Struct("<3Q").unpack_from(state.stack, 16+4*8)
    a, b = x-state.base, y-state.base
    require(a != b, "Equal denominators share an address")
    require(state.heap[a:a+24] == state.heap[b:b+24] ==
            Struct("<3Q").pack(2*256+14, 3, 1), "Wrong denominator representation")
    require(pair & 7 == 2 and word.unpack_from(state.heap, pair-state.base+6)[0] == x,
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
                # identifies a box header in a heap object.
                require(before.stack[88] in (6, 14, 22), "Expected a header byte on stack")
            if name == "parts":
                projections(before)
                projections(after)
            tags.update(verify(before, after, read(stream, before.charge)))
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
# Neither packed integer limbs nor string bytes are roots. Use both
# heap bases as the two limbs of the wide integer and embed them in
# the string, together with a cons tag and a forwarding marker.
payload = b"".join(word.pack(p) for p in (first, second, first+2, second+2, 254))
data = payload + (bytes(range(256))*4)[len(payload):]
seen = exercise("mixed", mixed, data, [(occupied, live), (high, live)],
                17+6*n, high+2*88)
require(seen == {2, 6, 14, 22, 30, 38, 46}, f"Missing object types, saw {sorted(seen)}")
exercise("twice", twice, (bytes(range(256))*32768)[:-24],
         [(floor, floor), (2*floor, floor)], 4, 2*floor+32)
exercise("entry", entry, bytes(floor-8), [(floor, floor)], 1, floor+24)

# The complex value holds two separately allocated equal fractions.
# Only their two denominators and one numerator remain, along with
# the input and the cons that shares one denominator with register 4.
parts = Path("vm/account/parts.vm").read_bytes()
exercise("parts", parts, b"p", [(floor, 104), (floor+104, floor+104)], 24, floor+184)
