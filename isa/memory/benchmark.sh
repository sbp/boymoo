#!/bin/sh
# Run from the root of the repository. Time compiled point reads and writes at several index depths.

set -eu

build=build/isa/rv64
mkdir -p "$build"
work=$(mktemp -d "$build/memory-benchmark.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

python3 - "$work/benchmark" <<'PY'
import resource
import statistics
import subprocess
import sys
import time

executable = sys.argv[1]
deadline = time.perf_counter() + 55
iterations = 262_145


def run(command, payload=None, checksum=None):
    remaining = deadline - time.perf_counter()
    if remaining <= 0:
        raise TimeoutError("Memory benchmark exceeded 55 seconds")
    start = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
    result = subprocess.run(
        command, input=payload, capture_output=True, check=True, timeout=remaining
    )
    elapsed = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime - start
    if checksum is not None and (result.stdout != bytes((checksum,)) or result.stderr):
        raise ValueError("Unexpected memory benchmark checksum or diagnostic")
    return elapsed * 1_000_000_000


run([
    "sh", "isa/native.sh", "-h", "192", "-e",
    "BOYMOO-ISA::MEM-BENCHMARK-MAIN", "-o", executable,
    "isa/package.lsp", "isa/memory/memory.lisp", "isa/memory/benchmark.lisp",
])

print("Median user CPU nanoseconds per operation after subtracting setup")
print("Layout\tMapped bytes\tPath depth\tRead\tWrite")
for scattered, layout, depths in [
    (0, "One block", (0, 8, 16, 24, 32)),
    (1, "Isolated bytes", (0, 4, 8, 12, 16)),
]:
    for depth in depths:
        row = []
        for write in (0, 1):
            samples = []
            for _ in range(5):
                setup = run(
                    [executable], bytes((scattered, depth, write, 0)),
                    85 if write else 0,
                )
                measured = run([executable], bytes((scattered, depth, write, 1)), 85)
                samples.append((measured - setup) / iterations)
            row.append(round(statistics.median(samples), 1))
        print(layout, 1 << depth, depth, *row, sep="\t")
print(f"Elapsed {55 - (deadline - time.perf_counter()):.2f} seconds")
PY
