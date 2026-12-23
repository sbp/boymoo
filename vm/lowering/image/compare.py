"""Check the scheduler step and initial state against the translated compiler."""

from pathlib import Path
import runpy
import subprocess as sp


def term(source):
    [(_, form)] = forms('(in-package "ACL2") (term ' + source + ')')
    return form[1]


def verify(description, actual, expected):
    if actual != expected:
        raise ValueError(f"{description} does not match")
    print(description, "matched")


def definitions(source):
    return {f[1]: (f[2], f[-1]) for kind, f in forms(source) if kind == "defun"}


def expose(x):
    """Expose the next invocation and the list of processed names."""
    if not isinstance(x, tuple):
        return aliases.get(x, x)
    if not x or x[0] == "COMMON-LISP::QUOTE":
        return x
    head, *args = (expose(child) for child in x)
    if isinstance(head, tuple) and head[0] == "COMMON-LISP::LAMBDA":
        op, params, body = head
        return ((op, (*params, depth, history), body), *args, depth, history)
    if head == "ACL2::KC-TERM":
        return ("ACL2::KSC-RUN", depth, nil, *args)
    if head == "ACL2::KC-FUNCTIONS":
        if args[0] == term("(CDR XS)"):
            next_history = term("(CONS (CAR XS) P)")
        else:
            verify("batch source", args[0], term("(KXS-REVERSE (CAR (CDR (CDR Q))))"))
            next_history = history
        return ("ACL2::KSG-CALL", *args, next_history)
    if head == "ACL2::KC-IMAGE":
        return ("ACL2::KSG-IMAGE", *args, "ACL2::Q", history)
    return (head, *args)


def initial(x):
    if isinstance(x, tuple):
        if x and x[0] == "COMMON-LISP::QUOTE":
            return x
        return tuple(map(initial, x))
    if x == "ACL2::Q":
        return initial(table)
    return "ACL2::J" if x == "ACL2::NAME" else x


reader = runpy.run_path("vm/tools/core.py")
reader["read"](Path("spec/ground.txt").read_text(encoding="latin1"))
forms = reader["forms"]
depth, history, nil = "ACL2::DEPTH", "ACL2::P", term("(QUOTE NIL)")
aliases = {"COMMON-LISP::REVERSE": "ACL2::KXS-REVERSE",
           "COMMON-LISP::REVAPPEND": "ACL2::KXS-REV",
           "COMMON-LISP::/=": "ACL2::KSG-NE", "ACL2::HIDE": "ACL2::KSG-HIDE"}
books = ("reader", "data", "lower", "module")
light = b"\n".join(Path(f"vm/compiler/{n}.lisp").read_bytes() for n in books)
core = sp.check_output(["build/light-to-native/light-to-core.native"], input=light, timeout=30)
actual = definitions(core.decode("latin1"))
startup = definitions(Path("bootstrap/startup-library.lisp").read_text(encoding="latin1"))
proof = definitions(Path("vm/lowering/image/image.statements").read_text())
for name in ("COMMON-LISP::/=", "ACL2::HIDE"):
    verify(name, startup[name], proof[aliases[name]])

params, body = actual["ACL2::KC-FUNCTIONS"]
verify("KC-FUNCTIONS step", proof["ACL2::KSG-STEP"], ((*params, depth, history), expose(body)))
call, table, *_ = actual["ACL2::KC-MAIN"][1][0][2][0][2][0][2]
verify("initial call", call[2][0], "ACL2::KC-FUNCTIONS")
start = ("ACL2::KSG-CALL", *initial(call[2][1:]), nil)
verify("initial arguments", proof["ACL2::KSG-START"], (term("(J W PS)"), start))
