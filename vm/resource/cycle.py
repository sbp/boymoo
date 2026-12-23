"""Check the cyclic allocation example from the repository root."""

from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES, for_host  # noqa: E402


src = Path("vm/resource")
out = Path("build/vm/cycle")
out.mkdir(parents=True, exist_ok=True)
module = src / "cycle.vm"
source = (src / "cycle.statements").read_text()


def trace(block):
    body = source.split("(defun KCC-" + block + " NIL", 1)[1]
    code = body.split("(QUOTE (", 1)[1].split(")))", 1)[0] + ")"
    return [" ".join(x.lower().split()) for x in re.findall(r"\(([^()]*)\)", code)]


step, end = trace("STEP"), trace("END")
if step[:2] != end[:2]:
    raise SystemExit("Inconsistent branch prefix in cycle proof")
rows = ["kestrel 1 5 0 2", "nil", "t", "int -1", "int 0", "int 8388600",
        "fn 1 2 2", *trace("ENTRY"), "fn 2 4 6", *end, *step[2:]]
if rows != module.read_text().splitlines():
    raise SystemExit("The quoted instructions differ from the module")

native = out / "cycle.native"
target = for_host(b"\n(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)\n")
program = (src / "cycle.core").read_bytes()
native.write_bytes(subprocess.check_output(["build/compiler/compiler-2"],
                                           input=program + target, timeout=60))
native.chmod(0o700)
size = 8388608
for n in (0, 1, 2, 3, 4, 5, 6, 9, 17):
    data = bytes((255 - i * 17) % 256 for i in range(n))
    b = 8 + 8 * ((n + 7) // 8)
    peak = 48 + (4 * size if n >= 5 else b + min(3, n) * size)
    steps = 5 + 5 * n
    answer = data.ljust(size - 8, b"\0") if n else b""
    result = subprocess.run([native], input=data, capture_output=True, timeout=60)
    if result.returncode or result.stdout != answer:
        raise SystemExit(f"Native execution failed for {n} bytes")
    for machine, command in MACHINES:
        result = subprocess.run(["sh", command, module], input=data,
                                capture_output=True, timeout=60)
        report = f"{machine} instructions {steps} peak-bytes {peak}\n".encode()
        if result.returncode or result.stdout != answer or result.stderr != report:
            raise SystemExit(f"{machine} on {n} bytes, status {result.returncode}, "
                             f"output matches {result.stdout == answer}, "
                             f"reported {result.stderr!r}, expected {report!r}")
    print(n, steps, peak)
