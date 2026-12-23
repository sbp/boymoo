# Time the compiled bit operations at a fixed result width.

set -eu

build=build/isa/rv64
mkdir -p "$build"
work=$(mktemp -d "$build/bits-benchmark.XXXXXX")

cat > "$work/benchmark.lisp" <<'LISP'
(in-package "BOYMOO-ISA")

; Select one operation and reduce its result to an octet for the checksum.
(defun bits-benchmark-octet (operation x y bytes)
  (bits-u 8
    (case operation
      (0 (bits-u 64 x))
      (1 (bits-s 64 x))
      (2 (bits-field 17 32 x))
      (3 (bits-bit 31 x))
      (4 (bits-and 64 x y))
      (5 (bits-or 64 x y))
      (6 (bits-xor 64 x y))
      (7 (bits-not 64 x))
      (8 (bits-shl 64 x 5))
      (9 (bits-lshr 64 x 5))
      (10 (bits-ashr 64 x 5))
      (11 (bits-le-value bytes))
      (12 (car (bits-le-bytes 8 x)))
      (13 (bits-le-value-loop bytes 1 0))
      (14 (car (bits-le-bytes-loop 8 x nil)))
      (otherwise 0))))

; Alternate between the two precomputed inputs.
(defun bits-benchmark-loop (count operation x y left right checksum)
  (if (zp count)
      checksum
    (bits-benchmark-loop (1- count) operation y x right left
                         (logxor checksum (bits-benchmark-octet operation x y left)))))

; Read the operation number, width index and choice of high-bit pattern.
(defun bits-benchmark-main (input)
  (let* ((operation (char-code (char input 0)))
         (width (case (char-code (char input 1))
                  (0 64)
                  (1 128)
                  (2 512)
                  (otherwise 4096)))
         (high (cond ((equal width 64) 0)
                     ((equal (char-code (char input 2)) 0) (ash 1 (1- width)))
                     (t (- (ash 1 width) (ash 1 64)))))
         (x (+ high #x800000123456789a))
         (y (- (+ high #x80000078de1245f6)))
         (checksum (bits-benchmark-loop 25001 operation x y
                    (list x 17 9 77 15 16 31 51)
                    (list y 21 4 93 31 28 17 11)
                    0)))
    (coerce (list (code-char checksum)) 'string)))
LISP

sh isa/native.sh -h 64 -e BOYMOO-ISA::BITS-BENCHMARK-MAIN \
  -o "$work/benchmark" isa/package.lsp isa/bits/bits.lisp "$work/benchmark.lisp"

python3 - "$work/benchmark" <<'PY'
import statistics
import subprocess
import sys
import time

executable = sys.argv[1]
operations = [
    "u", "s", "field", "bit", "and", "or", "xor", "not", "shl",
    "lshr", "ashr", "le-value", "le-bytes", "le-value-loop", "le-bytes-loop",
]
started = time.perf_counter()
print("Median elapsed nanoseconds per call including loop and process overhead")
print("Operation", *(f"{width} sparse/dense" for width in (64, 128, 512, 4096)),
      sep="\t")
for operation, name in enumerate(operations):
    row = []
    checksums = set()
    for width in range(4):
        times = []
        for pattern in range(2):
            samples = []
            for _ in range(3):
                before = time.perf_counter()
                remaining = 50 - (before - started)
                if remaining <= 0:
                    raise TimeoutError("Bit benchmark exceeded 50 seconds")
                result = subprocess.run(
                    [executable], input=bytes((operation, width, pattern)),
                    capture_output=True, check=True, timeout=remaining,
                )
                elapsed = time.perf_counter() - before
                if len(result.stdout) != 1 or result.stderr:
                    raise ValueError("Unexpected bit benchmark response")
                checksums.add(result.stdout)
                samples.append(elapsed * 1_000_000_000 / 25_001)
            times.append(round(statistics.median(samples)))
        row.append("/".join(map(str, times)))
    # The checksum depends only on low bits shared across widths.
    if len(checksums) != 1:
        raise ValueError(f"Inconsistent low bits for bits-{name}")
    print(f"bits-{name}", *row, sep="\t")
print(f"Elapsed {time.perf_counter() - started:.2f} seconds")
PY
