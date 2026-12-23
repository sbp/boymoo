"""Compare each generated counter update with the reversal calculation."""

from pathlib import Path
from struct import Struct
from subprocess import PIPE, run
from tempfile import TemporaryFile


out = Path("build/vm/account")
module = Path("vm/resource/reverse.vm").read_bytes()
row = Struct("<6Q")
floor = 8 * 1024**2
entry = 0xd0000000 + 16
loop = entry + 40


def expected(n):
    width = 8 + 8*((n+7)//8)
    heap = width
    peak = 0
    ticks = 0
    threshold = floor

    def position(pc, charge, frame=loop):
        nonlocal ticks
        ticks += charge
        function = 0 if frame == entry else 40
        return (function << 16 | pc, ticks, peak, frame, heap, threshold)

    def allocate(count, stack):
        nonlocal heap, peak, threshold
        heap += count
        if heap >= threshold:
            # The caller and loop roots retain every allocated object.
            peak = max(peak, stack + heap)
            threshold = 2*heap

    yield position(0, 2, entry)
    peak = 40 + heap
    allocate(16*n, 40)
    yield position(1, 0, entry)
    for _ in range(n):
        yield position(0, 2)
        yield position(1, 0)
        yield position(2, 4)
        yield position(3, 0)
        yield position(4, 0)
        allocate(16, 88)
        yield position(5, 0)
    yield position(0, 2)
    yield position(1, 0)
    yield position(6, 2)
    peak = 88 + heap
    allocate(width, 88)
    yield position(7, 0)
    peak = 88 + heap
    yield position(2, 1, entry)


def records(stream, n):
    while n:
        count = min(n, 16384)
        data = stream.read(row.size * count)
        if len(data) != row.size * count:
            raise SystemExit("Incomplete instruction trace")
        yield from row.iter_unpack(data)
        n -= count


def check(n):
    data = (bytes(range(256))*((n+255)//256))[:n]
    frame = module + data
    steps = 7 + 6*n
    peak = 104 + 32*n + 16*((n+7)//8)
    counts = f"fast instructions {steps} peak-bytes {peak}\n".encode()
    with TemporaryFile(dir=out) as stream:
        result = run([out / "steps"], input=frame, stdout=stream, stderr=PIPE,
                     timeout=45, check=True)
        stream.seek(0)
        for i, (actual, want) in enumerate(zip(records(stream, steps), expected(n), strict=True)):
            if actual != want:
                raise SystemExit(f"Length {n} instruction {i} gave {actual}, expected {want}")
        if stream.read() != data[::-1] or result.stderr != counts:
            raise SystemExit(f"Wrong diagnostic result at length {n}")
    result = run(["build/vm/fast"], input=frame, capture_output=True, timeout=45, check=True)
    if result.stdout != data[::-1] or result.stderr != counts:
        raise SystemExit(f"Wrong fixed machine result at length {n}")
    return steps


sizes = [*range(18), 255, 256, 257, 262144]
total = sum(check(n) for n in sizes)
print(f"Verified {total} instructions on {len(sizes)} lengths")
