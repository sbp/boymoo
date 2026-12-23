"""From the repository root, compare the compiler directory with the two logical functions."""

from pathlib import Path
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES  # noqa: E402


out = Path("build/vm/proof-tests")
out.mkdir(parents=True, exist_ok=True)
model = out / "index-model.lisp"
native = out / "index.native"
module = out / "index.vm"
src = Path("vm/proofs")


def definition(book, name):
    """The three definitions occupy single paragraphs in the proof books."""
    paragraphs = (Path("vm/proofs") / f"{book}.statements").read_text().split("\n\n")
    prefix = f"(defun {name} "
    [part] = [p for p in paragraphs if prefix in p]
    return part[part.index(prefix):]


model.write_text("\n".join(['(in-package "ACL2")', "(program)",
                            definition("expressions", "KS-FIND"),
                            definition("index", "KI-GET"),
                            definition("index", "KI-PUT"), ""]))
books = [Path("vm/compiler/reader.lisp"), model, src / "index-test.lisp"]
sp.run(["sh", "bootstrap/light-to-native.sh", "-e", "ACL2::KI-MAIN",
        "-o", native, *(b for b in books)],
       check=True, timeout=120)
module.write_bytes(sp.check_output(["sh", "vm/compile.sh", "ACL2::KI-MAIN", *books],
                                   timeout=120))


def key(prefix, code):
    # The last ten bytes hash to low + 33 * high. The prefix is
    # outside the hashed suffix. Full keys still include the prefix.
    high, low = divmod(code, 33)
    return bytes([prefix, low, high]) + bytes(8)


data = bytearray()
for i in range(2048):
    data.extend(key(65, i) + key(66, i) + key(67, i + 2048) + key(68, i))
    data.extend((i >> b) & 1 for b in range(11))
if sp.check_output([native], input=data, timeout=60) != b"ok":
    raise SystemExit("Native directory check failed")
results = []
for machine, script in MACHINES:
    p = sp.run(["sh", script, module], input=data, capture_output=True, timeout=60)
    if p.returncode or p.stdout != b"ok" or not p.stderr.startswith(machine.encode() + b" "):
        raise SystemExit(f"{machine} check failed with {p.returncode}, {p.stdout!r}, {p.stderr!r}")
    results.append(p.stderr.split()[1:])
    print(p.stderr.decode().strip())
if any(one != results[0] for one in results):
    raise SystemExit("Directory check counts disagree")
print("2048 paths, 8192 updates and 8192 lookups per directory")
if len(MACHINES) == 1:
    print("One machine ran, so no counts were compared.")
