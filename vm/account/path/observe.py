"""Check the model's address list and prepaid charges in both compiled machines.

Run from the repository root, after the path check and the paired diagnostics.
"""

from pathlib import Path
from struct import Struct
from subprocess import run
import re

from vm.account.marks import opcode


vm = Path("build/vm")
out = vm / "account/path"
paired = vm / "account/paired"
module = (vm / "reference-ladder/ladder.vm").read_bytes()
driver = Path("vm/account/path/observe.lisp")


def code():
    """Give the block model each row's label, opcode and jump target."""
    rows = iter(module.splitlines())
    _, _, constants, packages, _ = next(rows).split()
    for _ in range(int(constants) + int(packages)):
        next(rows)
    for count in (5, 17):
        _, _, _, length = next(rows).split()
        if int(length) != count:
            raise SystemExit("Unexpected function length")
        body = []
        for pc in range(count):
            op, *args = next(rows).split()
            dest = f" {int(args[-1])}" if op in (b"brnil", b"jmp") else ""
            body.append(f"({pc} {opcode[op]}{dest})")
        yield body
    if next(rows, None) is not None:
        raise SystemExit("Unexpected trailing code")


def build():
    """Compile the definitions reached by the observer from the checked book."""
    events = {}
    text = (out / "check.statements").read_text()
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
    source = ['(in-package "ACL2")', "(program)"]
    source.extend(event for name, event in events.items() if name in needed)
    entry, body = code()
    for name, rows in [("entry", entry), ("function", body), ("prefix", body[:14])]:
        source.append(f"(defun kzp-{name} () '({' '.join(rows)}))")
    model = out / "observe.lisp"
    model.write_text("\n".join(source) + "\n")
    binary = out / "observe"
    sources = [Path("vm/machine/read.lisp"), model, driver]
    run(["sh", "bootstrap/light-to-native.sh", "-e", "ACL2::KZP-OBSERVE",
         "-o", binary, *(src for src in sources)],
        check=True, timeout=120)
    print(len(needed), "definitions from the checked book")
    return binary


def compare(binary, data):
    def require(test, reason):
        if not test:
            raise SystemExit(f"{data!r} at step {index + 1}, {reason}")

    index = 0
    predicted = run([binary], input=data, capture_output=True, check=True, timeout=10)
    fields = predicted.stdout.split()
    require(len(fields) >= 2, "missing model output")
    answer, n, *pairs = fields
    require(answer in (b"x", b"y"), "invalid model result")
    steps = 7 + int(n)
    require(len(pairs) == 2*steps, "wrong predicted trace length")
    fast = run([paired / "fast"], input=module+data, capture_output=True, check=True, timeout=10)
    light = run([paired / "light"], input=module+data, capture_output=True, check=True, timeout=10)
    a, b = Struct("<6Q"), Struct("<5I")
    require(fast.stdout[a.size*steps:] == answer, "wrong fast answer")
    require(fast.stderr == f"fast instructions {steps} peak-bytes 88\n".encode(),
            "wrong fast counters")
    require(light.stdout[b.size*steps:] == f"0 {steps} 88\n".encode()+answer,
            "wrong reference answer or counters")
    # A two-byte string occupies sixteen bytes. Tail entry replaces
    # a three-register frame with a seven-register frame at the same base.
    for index in range(steps):
        pc, charge = map(int, pairs[2*index:2*index+2])
        fn = int(index >= 5)
        stack = 72 if fn else 40
        packed, ticks, saved, base, heap, limit = a.unpack_from(fast.stdout, a.size*index)
        row = b.unpack_from(light.stdout, b.size*index)
        require(row == (fn*65536 + pc, stack, 16, 8388608, stack+16), "reference record")
        require(packed == fn*40*65536 + pc and ticks == charge, "fast address or charge")
        require((base, heap, limit) == (0xd0000010, 16, 8388608), "fast stack, heap or limit")
        require(max(saved, stack+heap) == stack+16, "fast peak")
        if index == steps-3:
            require(pc == 13 and ticks == steps-1, "expected the next branch to be prepaid")
    report = " ".join(f"{p.decode()}/{t.decode()}" for p, t in zip(pairs[::2], pairs[1::2]))
    print(data.decode(), answer.decode(), "prefix", n.decode(), "PC/charge", report)
    return steps


native = build()
total = sum(compare(native, data) for data in (b"00", b"01", b"10", b"11"))
print(total, "matching instruction entries")
