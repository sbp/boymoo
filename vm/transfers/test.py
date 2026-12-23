"""Run the call graph definitions from the repository root after the graph proof."""

from pathlib import Path
import re
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES  # noqa: E402


out = Path("build/vm/transfers")
model, native, module = (out / f"model.{ext}" for ext in ("lisp", "native", "vm"))
driver = Path("vm/transfers/graph.lisp")


def definitions():
    """Select the function definitions reached from the test driver."""
    text = (out / "graph.statements").read_text()
    events = {}
    for event in re.split(r"\n(?=\(def|\(in-package|;)", text):
        if event.startswith("(defun "):
            events[event.split()[1]] = event.rstrip()

    def calls(body):
        return set(re.findall(r"\(([A-Z0-9-]+)", body.upper())) & events.keys()

    needed = set()
    todo = calls(driver.read_text())
    while todo:
        key = todo.pop()
        needed.add(key)
        todo.update(calls(events[key]) - needed)
    return [event for name, event in events.items() if name in needed]


events = definitions()
print(len(events), "model definitions", flush=True)
model.write_text('(in-package "ACL2")\n(program)\n' + "\n".join(events) + "\n")
sources = [Path("vm/machine/read.lisp"), model, driver]
sp.run(["sh", "bootstrap/light-to-native.sh", "-e", "ACL2::KTX-TEST", "-o",
        native, *(book for book in sources)],
       check=True, timeout=120)
module.write_bytes(sp.check_output(["sh", "vm/compile.sh", "ACL2::KTX-TEST", *sources],
                                   timeout=120))

for n in (0, 1, 2, 3, 5, 8, 13, 21, 34):
    data = bytes(range(n))
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    expected = f"{a} {1 - n % 2} {n % 2}".encode()
    got = sp.check_output([native], input=data, timeout=90)
    if got != expected:
        raise SystemExit(f"Native result {got!r} differs from {expected!r} at {n}.")
    counts = []
    for name, script in MACHINES:
        result = sp.run(["sh", script, module], input=data, capture_output=True, timeout=90)
        if result.returncode or result.stdout != expected or not result.stderr.startswith(name.encode() + b" "):
            raise SystemExit(f"{name} differs at {n}, report {result.stderr!r}")
        counts.append(result.stderr.split()[1:])
    if any(one != counts[0] for one in counts):
        raise SystemExit(f"Resource reports differ at {n}.")
    print(n, got.decode(), *[field.decode() for field in counts[0]], flush=True)
