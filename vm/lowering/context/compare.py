"""Check the two bounded branches against the compiler's translated recursion."""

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


def bounded(x, many):
    """Add one depth argument to the closures and recursive calls."""
    if not isinstance(x, tuple):
        if many and x == "ACL2::XS":
            return "ACL2::X"
        return aliases.get(x, x)
    if not x or x[0] == "COMMON-LISP::QUOTE":
        return x
    head, *args = (bounded(part, many) for part in x)
    if head == "ACL2::KC-TERM":
        return (run, less, nil, *args)
    if head == "ACL2::KC-ARGS":
        return (run, less, true, *args[:3], nil, *args[3:])
    if isinstance(head, tuple) and head[0] == "COMMON-LISP::LAMBDA":
        op, params, body = head
        return ((op, (*params, fuel), body), *args, fuel)
    return (head, *args)


reader = runpy.run_path("vm/tools/core.py")
reader["read"](Path("spec/ground.txt").read_text(encoding="latin1"))
forms = reader["forms"]
aliases = {"ACL2::ASSOC-EQUAL": "ACL2::KX-ASSOC", "ACL2::BINARY-APPEND": "ACL2::KZ-APPEND"}
run, fuel = "ACL2::KSC-RUN", "ACL2::FUEL"
nil, true, less = map(term, ("(QUOTE NIL)", "(QUOTE T)", "(CDR FUEL)"))
books = ("reader", "data", "lower", "module")
light = b"\n".join(Path(f"vm/compiler/{n}.lisp").read_bytes() for n in books)
core = sp.check_output(["build/light-to-native/light-to-core.native"], input=light, timeout=30)
[(expr, args)] = [row[1:] for kind, row in forms(core.decode("latin1"))
                  if kind == "mutual-recursion" and row[1][1] == "ACL2::KC-TERM"]
verify("KC-TERM parameters", expr[2], term("(X E H TAIL W C PC)"))
verify("KC-ARGS name and parameters", args[1:3], term("(KC-ARGS (XS E H W C PC))"))

proof = Path("vm/lowering/context/context.statements").read_text()
[model] = [row for kind, row in forms(proof) if kind == "defun" and row[1] == run]
verify("bounded parameters", model[2], term("(FUEL MANY X E H TAIL W C PC)"))
body = model[-1]
verify("depth test", body[:2], term("(IF (CONSP FUEL))"))
verify("branch test", body[2][:2], term("(IF MANY)"))
verify("KC-ARGS body", body[2][2], bounded(args[-1], True))
verify("KC-TERM body", body[2][3], bounded(expr[-1], False))
verify("depth cutoff", body[3], term("""
(IF MANY (CONS (QUOTE NIL) (CONS (QUOTE NIL) (CONS H (CONS C (QUOTE NIL)))))
    (CONS H (CONS (QUOTE NIL) (CONS C (QUOTE NIL)))))"""))
