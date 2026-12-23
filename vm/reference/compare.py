"""Compare reference implementation books with executable Core after translating Light."""

from pathlib import Path
import runpy
import subprocess as sp


src = Path("vm")
reader = runpy.run_path(str(src / "tools/core.py"))


def load(path):
    reader["read"](path.read_bytes().decode("latin1"))


def startup_names(term):
    """The logical selector KP-SELECT represents the startup definition of NTH."""
    if isinstance(term, tuple):
        return tuple(map(startup_names, term))
    if term == "ACL2::KD-MELD-BODY":
        return "ACL2::KD-MELD"
    return "COMMON-LISP::NTH" if term == "ACL2::KP-SELECT" else term


def substitute(term, values):
    """Substitute the arguments of a single outer lambda in its body."""
    if not isinstance(term, tuple):
        return values.get(term, term)
    if term and term[0] == "COMMON-LISP::QUOTE":
        return term
    if term and term[0] == "COMMON-LISP::LAMBDA":
        raise ValueError("Unexpected nested lambda")
    return tuple(substitute(x, values) for x in term)


def add_width(term, component):
    """Make the selected size call an explicit argument of the proof model."""
    if not isinstance(term, tuple) or not term or term[0] == "COMMON-LISP::QUOTE":
        return term
    if term == ("ACL2::KD-NUMBER-SIZE", component):
        return "ACL2::WIDTH"
    if term[0] == "ACL2::KD-COMPONENT" and component is None:
        return term + ("ACL2::WIDTH",)
    return tuple(add_width(x, component) for x in term)


def with_width(name, component):
    args, body = program[name]
    if isinstance(body[0], tuple):
        (op, formals, expression), *actuals = body
        if op != "COMMON-LISP::LAMBDA" or len(formals) != len(actuals):
            raise ValueError("Unexpected projection binding")
        body = substitute(expression, dict(zip(formals, actuals)))
    return args + ("ACL2::WIDTH",), add_width(body, component)


load(Path("spec/ground.txt"))
load(Path("bootstrap/startup-library.lisp"))
books = [src / "machine/read.lisp"] + [
    src / "reference" / f"{name}.lisp" for name in ("values", "heap", "load", "execute")]
core = sp.check_output(["build/light-to-native/light-to-core.native"],
                       input=b"\n".join(p.read_bytes() for p in books), timeout=30)
reader["read"](core.decode("latin1"))
program = reader["defs"].copy()
reader["defs"].clear()
load(src / "lowering/predicates.statements")
load(src / "reference/registers.statements")
load(src / "reference/jumps.statements")
load(src / "reference/roots.statements")
load(src / "reference/components.statements")
model = reader["defs"]
for name in ("ACL2::KD-READ", "ACL2::KD-WRITE", "ACL2::KD-ARGS", "ACL2::KP-SELECT",
             "ACL2::KD-SUFFIX", "ACL2::KD-TARGET", "ACL2::KD-JUMP",
             "ACL2::KD-MELD-BODY", "ACL2::KD-ADD-ROOT", "ACL2::KD-ROOTS",
             "ACL2::KD-STACK-ROOTS", "ACL2::KD-IMMEDIATE", "ACL2::KD-ID", "ACL2::KD-RAW"):
    if startup_names(model[name]) != program[startup_names(name)]:
        raise SystemExit(f"Definition mismatch for {name}")
for name, component in (("ACL2::KD-NUMBER", "ACL2::N"), ("ACL2::KD-COMPONENT", "ACL2::B"),
                        ("ACL2::KD-FIELD", None), ("ACL2::KD-PART", None)):
    if model[name] != with_width(name, component):
        raise SystemExit(f"Numeric definition mismatch for {name}")
print("Register operations, NTH, jumps, meld, roots and numeric projections match")


def budgeted(term):
    """Add one fuel argument to each recursive call of the comparator."""
    if not isinstance(term, tuple) or not term or term[0] == "COMMON-LISP::QUOTE":
        return term
    if term[0] == "ACL2::KD-EQUAL":
        return ("ACL2::KE-RUN", ("COMMON-LISP::CDR", "ACL2::F")) + tuple(
            budgeted(arg) for arg in term[1:])
    return tuple(budgeted(arg) for arg in term)


def primitive_arm(name):
    """Read the first matching constant test in the compiled Core dispatcher."""
    _, body = program["ACL2::KD-PRIMITIVE"]
    while body[0] == "COMMON-LISP::IF":
        _, test, arm, body = body
        if test[:2] != ("COMMON-LISP::EQL", "ACL2::OP") or test[2][0] != "COMMON-LISP::QUOTE":
            raise SystemExit("Unexpected primitive dispatch test")
        if test[2][1] == "KEYWORD::" + name:
            return arm
    raise SystemExit(f"Missing primitive arm for {name}")


def check_comparator(path):
    reader["defs"].clear()
    load(path)
    terms = reader["defs"]
    for name in ("ACL2::KD-PAIRP", "ACL2::KD-RAW", "ACL2::KD-SYMBOLP",
                 "ACL2::KD-NAME", "ACL2::KD-HOME", "ACL2::KD-FIRST", "ACL2::KD-REST",
                 "ACL2::KD-SYMBOL"):
        if program[name] != terms[name]:
            raise SystemExit(f"Value definition mismatch for {name}")
    args, body = program["ACL2::KD-EQUAL"]
    params, guarded = terms["ACL2::KE-RUN"]
    expected = ("COMMON-LISP::IF", ("COMMON-LISP::CONSP", "ACL2::F"),
                budgeted(body), ("COMMON-LISP::QUOTE", "ACL2::EXHAUSTED"))
    if params != ("ACL2::F",) + args or guarded != expected:
        raise SystemExit("Comparator differs from its guarded model")
    first, rest = ("ACL2::KD-FIRST", "ACL2::X"), ("ACL2::KD-REST", "ACL2::X")
    if primitive_arm("CAR") != first or primitive_arm("CDR") != rest:
        raise SystemExit("Projection dispatch mismatch")
    params, pair = terms["ACL2::KE-CONS"]
    if (params != ("ACL2::N", "ACL2::X", "ACL2::Y")
            or substitute(pair, {"ACL2::N": "ACL2::NEXT"}) != primitive_arm("CONS")):
        raise SystemExit("Pair constructor mismatch")
    nil = ("COMMON-LISP::QUOTE", "COMMON-LISP::NIL")
    d, x, y = "ACL2::D", "ACL2::X", "ACL2::Y"
    op, condition, compare, immediate = primitive_arm("EQUAL")
    guarded_call = ("ACL2::KE-RUN", ("ACL2::KE-PLAN", d, x, y, nil), x, y, nil)
    if (compare != ("ACL2::KD-EQUAL", x, y, nil)
            or terms["ACL2::KE-COMPARE"] != ((d, x, y), (op, condition, guarded_call, immediate))):
        raise SystemExit("Equality dispatch mismatch")
    for kind, raw in (("STRING", "ACL2::S"), ("NUMBER", "ACL2::N")):
        name = "ACL2::KD-" + kind
        formals, definition = program[name]
        identity = ("ACL2::BINARY-+", "ACL2::NEXT", (name + "-SIZE", raw))
        cell = ("COMMON-LISP::CONS", identity, raw)
        expected = cell if kind == "STRING" else (
            "COMMON-LISP::IF", ("ACL2::KD-IMMEDIATE", raw), raw, cell)
        if formals != (raw, "ACL2::NEXT") or definition != expected:
            raise SystemExit(f"Atom wrapper mismatch for {name}")
    print("Seven observers, three constructors, guarded comparison and four primitive arms match")


check_comparator(src / "reference/equality/values.statements")


def check_frontier():
    """Find the numeric frontier passed to the unique recursive KC-ARGS call."""
    files = ("reader", "data", "lower", "module")
    light = b"\n".join((src / "compiler" / f"{n}.lisp").read_bytes() for n in files)
    data = sp.check_output(["build/light-to-native/light-to-core.native"],
                           input=light, timeout=30)
    forms = reader["forms"]
    [args] = [row[2] for kind, row in forms(data.decode("latin1"))
              if kind == "mutual-recursion" and row[1][1] == "ACL2::KC-TERM"]

    def entries(x):
        if not isinstance(x, tuple) or not x or x[0] == "COMMON-LISP::QUOTE":
            return
        if x[0] == "ACL2::KC-ARGS":
            yield x
        for child in x:
            yield from entries(child)

    [call] = entries(args[-1])
    path = src / "reference/absolute/slots.statements"
    [step] = [row for kind, row in forms(path.read_text())
              if kind == "defun" and row[1] == "ACL2::KDG-NEXT"]
    if (args[1] != "ACL2::KC-ARGS" or len(call) != 7 or len(args[2]) != 6
            or args[2][2] != "ACL2::H" or step[2] != ("ACL2::R", "ACL2::H")
            or step[-1] != call[3]):
        raise SystemExit("Recursive argument frontier mismatch")
    print("KDG-NEXT matches the frontier passed by KC-ARGS")


check_frontier()
