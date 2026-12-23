"""Check the compiler and startup definitions used by the frame and call proofs."""

from pathlib import Path
import runpy
import subprocess as sp


def renamed(x):
    if isinstance(x, tuple):
        return tuple(map(renamed, x))
    return aliases.get(x, x)


def definitions(text):
    return {renamed(f[1]): renamed((f[2], f[-1])) for kind, f in reader["forms"](text)
            if kind == "defun" and renamed(f[1]) in names}


aliases = {"ACL2::KA-HIGH": "COMMON-LISP::MAX",
           "ACL2::KX-ASSOC": "ACL2::ASSOC-EQUAL",
           "ACL2::KZ-APPEND": "ACL2::BINARY-APPEND"}
names = ("ACL2::KC-TARGET", "ACL2::KC-SHAPE", "ACL2::KC-OP", "ACL2::KC-CALL", "COMMON-LISP::MAX",
         "ACL2::BINARY-APPEND", "ACL2::KC-RETURN", "ACL2::KC-PRIMITIVE")
reader = runpy.run_path("vm/tools/core.py")
reader["read"](Path("spec/ground.txt").read_text(encoding="latin1"))
src = Path("vm/compiler")
books = ("reader", "data", "lower", "module")
light = b"".join((src / (b + ".lisp")).read_bytes() for b in books)
core = sp.check_output(["build/light-to-native/light-to-core.native"], input=light, timeout=30)
actual = definitions(core.decode("latin1"))
actual.update(definitions(Path("bootstrap/startup-library.lisp").read_text(encoding="latin1")))
proof = {}
for book in ("account/sample", "lowering/shape/frame", "lowering/shape/dispatch",
             "lowering/delivery", "transfers/predicate"):
    proof.update(definitions(Path(f"vm/{book}.statements").read_text()))
# KC-TARGET is partial on cyclic links. Compare its translated body
# with the recursive equation proved for every terminating chain.
equations = [f[2][2] for kind, f in reader["forms"](
    Path("vm/lowering/shape/dispatch.statements").read_text())
    if kind == "defthm" and f[1] == "ACL2::KZ-EQUATION"]
[(equality, (target, *params), body)] = equations
if equality != "COMMON-LISP::EQUAL" or target != "ACL2::KC-TARGET":
    raise ValueError("KZ-EQUATION must describe KC-TARGET")
proof[target] = renamed((tuple(params), body))
for name in names:
    if name not in proof or proof[name] != actual.get(name):
        raise ValueError(f"{name} does not match the proof book")
    print(name, "matched")
