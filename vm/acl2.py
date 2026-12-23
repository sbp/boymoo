"""Have ACL2 itself accept Kestrel's programs, or statements of its proofs.

Run from the repository root, with acl2 on the PATH:

    python3 -B vm/acl2.py programs
    python3 -B vm/acl2.py FILE.statements...

With `programs`, each program in ACL2 Light or Core is assembled as Boymoo reads
it, its package and books in order, and a fresh ACL2 admits every event.
The programs are Kestrel's own and two of its worked examples. The Light
and Core drivers of its tests, such as vm/transfers/graph.lisp, call
definitions that a test takes from a proof book, and are not among them.
Nor are the programs of vm/test-compiler.py, since some of them call a
function that has no definition.

With statement files, such as those that vm/check.sh leaves in
build/vm/check, a fresh ACL2 admits each file. ACL2 first tries to prove
the theorems itself, for a limited time. Their proofs are for Boymoo's
checker, so ACL2 may then take them without proof, and the report says so.
Every definition, name and formula must be acceptable to it either way.
The work is done by checks/admission.py.
"""

import os
from pathlib import Path
import re
import sys

sys.path.insert(0, "checks")
import admission  # noqa: E402  (checks/admission.py)

PROGRAMS = {
    "compiler": [f"vm/compiler/{name}.lisp" for name in ("reader", "data", "lower", "module", "check")],
    "reference": ["vm/machine/read.lisp"] + [f"vm/reference/{name}.lisp"
                                             for name in ("values", "heap", "load", "execute")],
    "fixed-gate": ["vm/fast/gate.lisp"],
    "reversal": ["vm/resource/reverse.core"],
    "cycle": ["vm/resource/cycle.core"],
}


def assembled(scratch):
    """Each program as one text, in which its books are already included."""
    for name, files in PROGRAMS.items():
        text = "".join(Path(file).read_text(encoding="latin-1") + "\n" for file in files)
        path = scratch / (name + ".lisp")
        path.write_text(re.sub(r'(?m)^\(include-book "[^"]*"\)$', "", text), encoding="latin-1")
        yield admission.Document(path, label=f"the {name} program", timeout=600)


def main():
    if len(sys.argv) < 2:
        raise SystemExit("usage: python3 -B vm/acl2.py programs | FILE.statements...")
    scratch = Path(os.environ.get("BOYMOO_SCRATCH", "build")) / "vm-acl2"
    scratch.mkdir(parents=True, exist_ok=True)
    if sys.argv[1:] == ["programs"]:
        documents = list(assembled(scratch))
    else:
        documents = [admission.Document(Path(name), statements=True, timeout=1500, proof_timeout=90)
                     for name in sys.argv[1:]]
    return admission.run_checks(documents, scratch)


if __name__ == "__main__":
    raise SystemExit(main())
