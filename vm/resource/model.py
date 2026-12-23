"""Compile the worked cost models and check their reports from the repository root."""

from pathlib import Path
import re
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES  # noqa: E402


out = Path("build/vm/replay")
out.mkdir(parents=True, exist_ok=True)
model, native, module = (out / f"model.{ext}" for ext in ("lisp", "native", "vm"))
books = ("resource/reverse", "account/sample", "account/heap", "account/closure",
         "resource/threshold", "resource/live", "resource/bridge", "resource/run",
         "resource/pad", "resource/rows", "resource/cross", "resource/rename",
         "resource/sweep", "resource/history", "resource/sites", "resource/length",
         "resource/cycle")


def definitions():
    """Copy the executable definitions, omitting theorem events."""
    yield '(in-package "ACL2")\n(program)'
    events = {}
    for name in books:
        text = Path(f"vm/{name}.statements").read_text()
        for event in re.split(r"\n(?=\(def|;)", text):
            if event.startswith("(defun "):
                events[event.split()[1]] = event.rstrip()

    def calls(body):
        return set(re.findall(r"\(([A-Z0-9-]+)", body.upper())) & events.keys()

    needed = set()
    todo = calls(driver)
    while todo:
        key = todo.pop()
        needed.add(key)
        todo.update(calls(events[key]) - needed)
    for key in events:
        if key in needed:
            yield events[key]


driver = r"""
(defun km-print-flags (flags)
  (if (endp flags) nil
    (cons (if (car flags) #\1 #\0) (km-print-flags (cdr flags)))))

(defun km-model (s)
  (let* ((x (k-chars s))
         (b (k-storage s))
         (reversal (kk-report s))
         (cycle (kcc-program x b))
         (flags (kcc-flags x (kx-gc (kx-start b)))))
    (if (and (equal (cdr reversal) (ky-program s))
             (equal (car reversal) (coerce (kn-reverse x) 'string))
             (equal flags (kcc-alternate x t)))
        (concatenate 'string
                     (km-decimal (cadr reversal)) " " (km-decimal (cddr reversal)) " "
                     (km-decimal (car cycle)) " " (km-decimal (cdr cycle)) " "
                     (coerce (km-print-flags flags) 'string) " " (car reversal))
      "inconsistent model")))
"""
model.write_text("\n".join(definitions()) + "\n" + driver)
sources = [Path("vm/machine/read.lisp"), model]
sp.run(["sh", "bootstrap/light-to-native.sh", "-e", "ACL2::KM-MODEL", "-o",
        native, *(book for book in sources)],
       check=True, timeout=120)
module.write_bytes(sp.check_output(["sh", "vm/compile.sh", "ACL2::KM-MODEL", *sources],
                                   timeout=120))

for n in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 128, 256):
    data = bytes((205 * i + n) % 256 for i in range(n))
    charge = 8 + 8 * ((n + 7) // 8)
    peak = 48 + (33554432 if n >= 5 else charge + min(3, n) * 8388608)
    flags = (b"10" * ((n + 1) // 2))[:n]
    expected = (f"{7 + 6*n} {88 + 2*charge + 32*n} {5 + 5*n} {peak} ".encode()
                + flags + b" " + data[::-1])
    if sp.check_output([native], input=data, timeout=60) != expected:
        raise SystemExit(f"Native model differs at length {n}")
    counts = []
    for name, script in MACHINES:
        result = sp.run(["sh", script, module], input=data, capture_output=True, timeout=60)
        if result.returncode or result.stdout != expected or not result.stderr.startswith(name.encode() + b" "):
            raise SystemExit(f"{name} model differs at length {n}, report {result.stderr!r}")
        counts.append(result.stderr.split()[1:])
    if any(one != counts[0] for one in counts):
        raise SystemExit(f"The executions of the model disagree on resources at length {n}")
    print(n, *[field.decode() for field in counts[0]], flush=True)
