"""Compare the queue and accumulator expressions with the translated compiler."""

from pathlib import Path
import runpy
import subprocess as sp


def rename(term):
    if isinstance(term, tuple):
        return tuple(map(rename, term))
    return aliases.get(term, term)


def definitions(source):
    return {rename(row[1]): rename((row[2], row[-1])) for kind, row in forms(source)
            if kind == "defun"}


def term(source):
    # Parse a single term under the same package imports as the proof.
    [(_, form)] = forms('(in-package "ACL2") (term ' + source + ')')
    return form[1]


def verify(description, actual, expected):
    if actual != expected:
        raise ValueError(f"{description} does not match")
    print(description, "matched")


def collect(tree, head):
    if isinstance(tree, tuple) and tree and tree[0] != "COMMON-LISP::QUOTE":
        if tree[0] == head:
            yield tree
        for child in tree:
            yield from collect(child, head)


reader = runpy.run_path("vm/tools/core.py")
reader["read"](Path("spec/ground.txt").read_text(encoding="latin1"))
forms = reader["forms"]
aliases = {"ACL2::KXS-REV": "COMMON-LISP::REVAPPEND",
           "ACL2::KXS-REVERSE": "COMMON-LISP::REVERSE"}
names = ("reader", "data", "lower", "module")
books = b"\n".join(Path(f"vm/compiler/{n}.lisp").read_bytes() for n in names)
core = sp.check_output(["build/light-to-native/light-to-core.native"], input=books, timeout=30)
actual = definitions(core.decode("latin1"))
startup = definitions(Path("bootstrap/startup-library.lisp").read_text(encoding="latin1"))
proof = definitions(Path("vm/lowering/schedule/schedule.statements").read_text())
for name in aliases.values():
    verify(name, startup[name], proof[name])

# KC-MAIN installs the entry at zero and starts an empty accumulator.
entry = term("""
((LAMBDA (Q PS W NAME)
   (KC-FUNCTIONS (CONS NAME (QUOTE NIL))
                 (CONS (QUOTE (2 NIL ("t" "nil"))) Q) W PS (QUOTE NIL) (QUOTE NIL)))
 (CONS (QUOTE 1)
       (CONS (KC-PUT NAME (QUOTE 0) (QUOTE NIL)) (CONS (QUOTE NIL) (QUOTE NIL))))
 PS W NAME)""")
invocation = actual["ACL2::KC-MAIN"][1][0][2][0][2][0][2]
verify("initial table and batch", invocation, entry)

params, body = actual["ACL2::KC-FUNCTIONS"]
verify("scheduler arguments", params, term("(XS C W PS NEEDED ACC)"))
verify("queue binding", body[0][1], term("(Q W NEEDED PS C ACC XS)"))
verify("queue source", body[1:], term("((CDR C) W NEEDED PS C ACC XS)"))
branch = body[0][2]
verify("current batch test", branch[:2], term("(IF (CONSP XS))"))
verify("current function", branch[2][1], term("(CAR XS)"))
verify("current name binding", branch[2][0][1][0], term("NAME"))
verify("batch transition and completion", branch[3], term("""
(IF (CAR (CDR (CDR Q)))
    (KC-FUNCTIONS (REVERSE (CAR (CDR (CDR Q))))
                  (CONS (CAR C) (CONS (CAR Q) (CONS (CAR (CDR Q)) (QUOTE NIL))))
                  W PS NEEDED ACC)
  (KC-IMAGE (CAR C) (IF NEEDED PS (QUOTE NIL)) (CAR Q) ACC))"""))
advance = term("""
(KC-FUNCTIONS (CDR XS) C1 W PS USED
  (REVAPPEND CODE
    (CONS (CONS (QUOTE "fn") (CONS N (CONS WIDTH (CONS (LEN CODE) (QUOTE NIL)))))
          ACC)))""")
verify("current batch recursion and accumulator",
       list(collect(branch[2], "ACL2::KC-FUNCTIONS")), [advance])
