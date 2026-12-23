"""Check byte and instruction predictions on standalone executables from the repository root."""

import argparse
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, "vm/tools")
from host import RUNNERS, executable, for_host  # noqa: E402

src = Path("vm/resource")
out = Path("build/vm/resource")
out.mkdir(parents=True, exist_ok=True)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--native", action="store_true",
                    help="compile reverse.core with compiler-2 and compare bytes")
machine = parser.add_mutually_exclusive_group()
machine.add_argument("--reference", action="store_true", help="run only the ACL2 reference VM")
machine.add_argument("--target", choices=tuple(RUNNERS), help="run only one target")
parser.add_argument("--modules", action="store_true", help="compare only proof data and module rows")
options = parser.parse_args()


def reverse_image():
    """Match the proof's quoted blocks to the instruction lines."""
    text = (src / "reverse.statements").read_text()

    machine = (src / "rows.statements").read_text()

    def rows(book, name):
        block = book.split("(defun " + name + " NIL", 1)[1]
        block = block.split("(QUOTE (", 1)[1].split(")))", 1)[0] + ")"
        return [" ".join(x.lower().split()) for x in re.findall(r"\(([^()]*)\)", block)]

    step = rows(text, "K-STEP-CODE")
    exit_path = rows(text, "K-EXIT-CODE")
    tape = rows(machine, "KF-TAPE")
    pool = machine.split("(defun KF-POOL NIL", 1)[1].split("(QUOTE (", 1)[1].split(")", 1)[0]
    if pool.split() != ["NIL", "T", "LIST", "STRING"]:
        raise SystemExit("The reversal constants differ from the expected pool.")
    if step[:2] != exit_path[:2] or tape != step + exit_path[2:]:
        raise SystemExit("The two paths disagree with the complete reversal tape.")
    pkg = b"COMMON-LISP".hex()
    return [
        "kestrel 1 4 0 2", "nil", "t", "sym " + pkg + " " + b"LIST".hex(),
        "sym " + pkg + " " + b"STRING".hex(), "fn 1 3 3", *rows(text, "K-ENTRY-CODE"),
        "fn 2 4 8", *tape,
    ]


def threshold_image():
    """Extract the rows supplied to KX-RUN in the threshold theorem."""
    text = (src / "threshold.statements").read_text()
    program = text.split("(defun KX-PROGRAM (B)", 1)[1]
    code = program.split("(KX-RUN (QUOTE (", 1)[1].split(")))", 1)[0] + ")"
    rows = [" ".join(x.lower().split()) for x in re.findall(r"\(([^()]*)\)", code)]
    return ["kestrel 1 3 0 1", "nil", "t", "int 0", "fn 1 1 3", *rows]


def cases(name):
    if name == "reverse":
        for n in (0, 1, 7, 8, 9, 255, 256, 257, 262144, 530000):
            data = (bytes(range(256)) * ((n + 255) // 256))[:n]
            b = 8 + 8 * ((n + 7) // 8)
            yield data, data[::-1], 7 + 6*n, 88 + 2*b + 32*n
    elif name == "threshold":
        for b in (4194296, 4194304, 4194312, 8388608):
            data = b"q" * (b - 8)
            copies = 3 if 2*b < 8388608 else 2
            yield data, data, 3, 24 + copies*b
    elif name == "shared":
        data = b"s" * 8388584
        yield data, data, 2, 8388640
    else:
        # The first collection occurs at 2B and the next at 4B.
        # At 4B there are three distinct roots. The next limit is 6B.
        b = 4194304
        yield b"q" * (b - 8), bytes(b - 8), 11, 72 + 5*b


for name, image in (("reverse", reverse_image), ("threshold", threshold_image)):
    if image() != (src / (name + ".vm")).read_text().splitlines():
        raise SystemExit(f"{name} proof and module have different code")
if options.modules:
    print("Both modules match the quoted proof data.")
    raise SystemExit(0)
if options.native:
    compiler = Path(".") / "build/compiler/compiler-2"
    program = (src / "reverse.core").read_bytes()
    target = for_host(b"\n(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)\n")
    native = out / "reverse.native"
    native.write_bytes(subprocess.check_output([compiler], input=program + target, timeout=60))
    native.chmod(0o700)
for name in ("reverse", "threshold", "roots", "shared"):
    module = src / (name + ".vm")
    machines = []
    if options.reference:
        machines.append(("reference", ["sh", "vm/reference/run.sh", module]))
    else:
        for target, command in RUNNERS.items():
            if options.target and target != options.target:
                continue
            path = out / (name + "." + target)
            executable(target, module, path)
            machines.append((target, command + [path]))
    for data, result, steps, peak in cases(name):
        if options.native and name == "reverse":
            if subprocess.check_output([native], input=data, timeout=30) != result:
                raise SystemExit(f"Native reversal failed for {len(data)} bytes")
        for machine, command in machines:
            p = subprocess.run(command, input=data, capture_output=True, timeout=60)
            want = f"{machine} instructions {steps} peak-bytes {peak}\n".encode()
            if p.returncode or p.stdout != result or p.stderr != want:
                raise SystemExit(f"{name} {len(data)} {machine} status {p.returncode}, "
                                 f"output matches {p.stdout == result}, got {p.stderr!r}, want {want!r}")
        print(name, len(data), steps, peak)
