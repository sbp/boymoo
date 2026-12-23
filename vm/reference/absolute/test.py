"""Compare emitted programs with the compiled expression semantics.

Run from the repository root.
The model uses the same function definitions checked in the tree book.
"""

from itertools import product
from pathlib import Path
import re
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES, for_host  # noqa: E402


out = Path("build/vm/reference-tree")
src = Path("vm/reference/absolute")
module = out / "terms.vm"
native = out / "terms.native"
model = out / "model.native"
entry = "KDY-MAIN"


def apply(body, p="P", q="Q", x="X", y="Y"):
    return f"((COMMON-LISP::LAMBDA (P Q X Y) {body}) {p} {q} {x} {y})"


def expressions():
    """Place a binding in each argument, test and alternative position."""
    inner = apply("(IF P (EQUAL X Y) Q)", "(IF Q X P)", "P", "Y", "(EQUAL Q Y)")
    both = apply("(IF Y P (EQUAL Q X))", "Y", "(IF P Q Y)", "P", "X")
    cases = ["P", "(IF P X Q)", "(EQUAL Q Y)", inner, both]
    for term in (inner, both, apply(inner, both, "Y", "X", "Q")):
        cases.extend([f"(IF {term} Q X)", f"(IF Q {term} P)", f"(IF X Y {term})",
                      f"(EQUAL {term} (IF P X Y))", f"(EQUAL Q {term})",
                      apply("(IF X Y P)", term, "P", "Y", "X"),
                      apply("(EQUAL Q Y)", "Y", "X", "P", term),
                      apply(term, "(IF X Q P)", "(EQUAL P Y)", "Y", "Q")])
    cases.extend([f"(IF {inner} {both} {inner})", f"(EQUAL {both} {inner})",
                  apply("(IF Q X P)", inner, both, inner, both)])
    return cases


def program(cases):
    book = ['(in-package "ACL2")']
    calls = "(QUOTE NIL)"
    for i, term in enumerate(cases):
        book.append(f"(defun KDY-F{i} (P Q X Y) (IF {term} (QUOTE #\\1) (QUOTE #\\0)))")
    for i in reversed(range(len(cases))):
        calls = f"(CONS (KDY-F{i} P Q X Y) {calls})"
    book.append(f"(defun KDY-ALL (P Q X Y) (COERCE {calls} (QUOTE COMMON-LISP::STRING)))")
    args = " ".join(f"(EQUAL (CHAR S (QUOTE {i})) (QUOTE #\\1))" for i in range(4))
    book.append(f"(defun {entry} (S) (KDY-ALL {args}))")
    book.append(f"(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE {entry}))")
    return ("\n".join(book) + "\n").encode()


def compile_cases(cases):
    data = program(cases)
    (out / "terms.core").write_bytes(data)
    module.write_bytes(sp.check_output(["sh", "vm/compile.sh", "--core"], input=data,
                                       timeout=60))
    target = for_host(b"(table BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)\n")
    native.write_bytes(sp.check_output(["build/compiler/compiler-2"],
                                       input=data + target, timeout=90))
    native.chmod(0o700)



def records(cases):
    """Check wrappers and separate the final branch and two returns."""
    lines = module.read_text(encoding="ascii").splitlines()
    expected = f"kestrel 1 9 0 {len(cases) + 2}"
    if lines[0] != expected or lines[4] != "char 49" or lines[9] != "char 48":
        raise SystemExit("Unexpected header or character pool")
    functions = []
    pos = 10
    while pos < len(lines):
        tag, arity, width, length = lines[pos].split()
        if tag != "fn" or int(arity) != (4 if functions else 1):
            raise SystemExit("Unexpected function declaration")
        pos += 1
        functions.append(lines[pos:pos + int(length)])
        pos += int(length)
    if pos != len(lines) or len(functions) != 2 + len(cases):
        raise SystemExit("Unexpected function count or length")
    wrappers = functions[0] + functions[1]
    if any(row.split()[0] in ("brnil", "jmp") for row in wrappers):
        raise SystemExit("The wrapper must run straight through")
    result = []
    for i, (term, rows) in enumerate(zip(cases, functions[2:])):
        if functions[1][i] != f"call {i + 4} {i + 2} 0 1 2 3":
            raise SystemExit("Unexpected function order")
        tag, operand, target = rows[-3].split()
        if (tag, target, rows[-2:]) != ("brnil", str(len(rows) - 1), ["ret -4", "ret -9"]):
            raise SystemExit(f"Unexpected return sequence for function {i}")
        if not operand.isdecimal() or any(
                not re.fullmatch(r"(?:mov|brnil|jmp|equal)(?: [0-9]+)+", row)
                for row in rows[:-3]):
            raise SystemExit(f"Unexpected instruction for function {i}")
        body = " ".join(f"({row.upper()})" for row in rows[:-3])
        result.append(f"({term} {operand} {body})")
    print(len(result), "expressions,", sum(len(z) - 3 for z in functions[2:]),
          "numeric rows", flush=True)
    return result, len(wrappers) + 2 * len(result)


def compile_model(items):
    """Extract the closure of the checked definitions used by the driver."""
    driver = (src / "test.lisp").read_text()
    events = {}
    for event in re.split(r"\n(?=\(def|\(in-package|;)", (out / "tree.statements").read_text()):
        if event.startswith("(defun "):
            events[event.split()[1]] = event.rstrip()

    def calls(body):
        return set(re.findall(r"\(([A-Z0-9-]+)", body.upper())) & events.keys()

    needed = set()
    todo = calls(driver)
    while todo:
        key = todo.pop()
        needed.add(key)
        todo.update(calls(events[key]) - needed)
    selected = [event for name, event in events.items() if name in needed]
    print(len(selected), "model definitions", flush=True)
    book = out / "model.lisp"
    book.write_text('(in-package "ACL2")\n(program)\n' + "\n".join(selected)
                    + "\n(defconst *kdy-records* '(\n" + "\n".join(items) + "))\n")
    sp.run(["sh", "bootstrap/light-to-native.sh", "-e", "ACL2::KDY-TEST",
            "-o", model, book, src / "test.lisp"],
           check=True, timeout=100)


cases = expressions()
compile_cases(cases)
items, overhead = records(cases)
compile_model(items)


def exercise(data):
    packed = sp.check_output([model], input=data, timeout=30)
    if len(packed) != 2 * len(cases) or set(packed[::2]) - set(b"01"):
        raise SystemExit(f"Model rejected a row or result for {data!r}")
    expected = packed[::2]
    count = overhead + sum(packed[1::2])
    if sp.check_output([native], input=data, timeout=10) != expected:
        raise SystemExit(f"Native result differs at {data!r}")
    reports = []
    for name, script in MACHINES:
        result = sp.run(["sh", script, module], input=data, capture_output=True,
                        timeout=15, check=True)
        if result.stdout != expected:
            raise SystemExit(f"Unexpected {name} result on {data!r}")
        fields = result.stderr.decode("ascii").split()
        if len(fields) != 5 or fields[:4] != [name, "instructions", str(count), "peak-bytes"]:
            raise SystemExit(f"Unexpected {name} count on {data!r}: {fields}")
        reports.append(int(fields[-1]))
    if any(one != reports[0] for one in reports):
        raise SystemExit(f"Peak charges differ at {data!r}")
    print(data.decode(), "instructions", count, "peak-bytes", reports[0], flush=True)


for bits in product(b"01", repeat=4):
    exercise(bytes(bits))
