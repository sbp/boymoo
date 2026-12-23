"""Compare the translated directory with the Core events read by the checker.

Run from the repository root with the Light translator built.
"""

from pathlib import Path
import runpy
import subprocess as sp


def renamed(term):
    if isinstance(term, tuple):
        return tuple(map(renamed, term))
    return aliases.get(term, term)


def definitions(source, proof=False):
    result = {}
    for kind, row in reader["forms"](source.decode("latin1")):
        if kind != "defun":
            continue
        name, params, body = row[1], row[2], row[-1]
        if proof:
            name, params, body = renamed((name, params, body))
        if name in names:
            result[name] = (params, body)
    return result


reader = runpy.run_path("vm/tools/core.py")
reader["read"](Path("spec/ground.txt").read_text(encoding="latin1"))
aliases = {"ACL2::KX-CHAR": "COMMON-LISP::CHAR",
           "ACL2::KP-SELECT": "COMMON-LISP::NTH",
           "ACL2::KX-SHIFT": "COMMON-LISP::ASH",
           "ACL2::KX-ACONS": "COMMON-LISP::ACONS",
           "ACL2::KX-ASSOC": "ACL2::ASSOC-EQUAL"}
names = {"ACL2::KC-INDEX", "ACL2::KC-GET", "ACL2::KC-PUT", "ACL2::KC-ID",
         "ACL2::KC-PATH", "ACL2::KC-HASH", "COMMON-LISP::CHAR", "COMMON-LISP::NTH",
         "COMMON-LISP::ACONS", "ACL2::ASSOC-EQUAL"}
light = b"\n".join(Path(f"vm/compiler/{name}.lisp").read_bytes()
                    for name in ("reader", "data"))
core = sp.check_output(["build/light-to-native/light-to-core.native"], input=light, timeout=30)
actual = definitions(core)
actual.update(definitions(Path("bootstrap/startup-library.lisp").read_bytes()))
book = Path("vm/lowering/index")
proof = definitions((book / "actual.statements").read_bytes(), proof=True)
proof.update(definitions((book / "id.statements").read_bytes(), proof=True))
proof.update(definitions(Path("vm/lowering/predicates.statements").read_bytes(), proof=True))
for name in sorted(names):
    if name not in proof or actual.get(name) != proof[name]:
        raise ValueError(f"{name} does not match the proof book")
    print(name, "matched")
