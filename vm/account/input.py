"""Check the combined module and input limit on the installed fast machine."""

from subprocess import run


# Return the last byte. The other input bytes are zero, so a truncated
# input cannot produce the right result. The input survives collection
# at entry when it occupies at least eight MiB.
module = b"""kestrel 1 3 0 1
nil
t
int -1
fn 1 2 4
length 1 0
add 1 1 -3
subseq 0 0 1 -1
ret 0
"""
capacity = 126 * 1024**2


def check(size):
    frame = bytearray(size)
    frame[:len(module)] = module
    frame[-1] = 255
    p = run(["build/vm/fast"], input=frame, capture_output=True, timeout=30)
    if size < capacity:
        # The guest charges the two-register frame and both strings.
        n = size - len(module)
        peak = 32 + 8 + 8*((n+7)//8) + 16
        expected = 0, b"\xff", f"fast instructions 4 peak-bytes {peak}\n".encode()
    else:
        expected = 3, b"", b""
    if (p.returncode, p.stdout, p.stderr) != expected:
        raise SystemExit(f"Unexpected result at {size} bytes, status {p.returncode}")
    print(size, "status", p.returncode, p.stderr.decode().strip())


for size in (capacity-1, capacity, capacity+1):
    check(size)
