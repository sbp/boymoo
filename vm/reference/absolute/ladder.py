"""Check an emitted function against its original Core definition.

Run from the repository root.
The flat expression book supplies the general proof. This test generates
a concrete instance, checks the complete certificate, and exercises the
program on the native compiler and both Kestrel implementations.
"""

from pathlib import Path
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES, for_host  # noqa: E402


src = Path("vm/reference/absolute")
out = Path("build/vm/reference-ladder")
library = Path("build/vm/reference-flat")
out.mkdir(parents=True, exist_ok=True)
program = (src / "ladder.core").read_bytes()
module = out / "ladder.vm"

header = """kestrel 1 7 0 2
nil
t
int 0
char 49
int 1
str 78
str 79
fn 1 3 5
char 1 0 -3
equal 1 1 -4
char 2 0 -5
equal 2 2 -4
tail 1 1 2 -6 -7
fn 4 7 17
"""


def compile_rows():
    """Check the pool, wrapper, declared lengths and instruction syntax."""
    module.write_bytes(sp.check_output(["sh", "vm/compile.sh", "--core"],
                                       input=program, timeout=60))
    data = module.read_text(encoding="ascii")
    if not data.startswith(header):
        raise SystemExit("Unexpected pool, wrapper or function header")
    rows = data[len(header):].splitlines()
    if len(rows) != 17:
        raise SystemExit("Expected 17 rows")
    for pc, line in enumerate(rows):
        fields = line.split()
        if not fields:
            raise SystemExit(f"Empty instruction at {pc}")
        op, *args = fields
        if pc < 14:
            kinds = {"mov": "rr", "jmp": "j", "brnil": "rj"}.get(op)
        else:
            kinds = {"brnil": "rj"}.get(op) if pc == 14 else {"ret": "r"}.get(op)
        if kinds is None or len(args) != len(kinds):
            raise SystemExit(f"Unexpected instruction at {pc}")
        for kind, token in zip(kinds, args):
            valid = range(7) if kind == "r" else range(pc + 1, 15 if pc < 14 else 17)
            if token not in map(str, valid):
                raise SystemExit(f"Unexpected operand at {pc}")
    return rows


def sequence(*items):
    return "(" + " ".join(items) + ")"


def slot(number):
    """The first NIL tags a register. The remaining ones give its index."""
    return sequence(*(["nil"] * (number + 1)))


def symbolic(pc, line):
    """Suggest a symbolic instruction for the checked compilation steps."""
    op, *args = line.split()
    last = int(args[-1])
    if op == "mov":
        destination = int(args[0])
        index = sequence(*(["nil"] * destination)) if destination else "nil"
        return sequence(op, index, *(["nil"] * (last + 1)))
    offset = ["nil"] * (last - pc - 1)
    if op == "jmp":
        return sequence(op, *offset)
    return sequence(op, slot(int(args[0])), *offset)


def instance(rows):
    """Write the proposition and hints separately. The checker verifies both."""
    source, found, _ = program.decode("ascii").partition("(defun KDX-MAIN")
    if not found:
        raise SystemExit("Missing entry function")
    terms = [sequence(line.upper()) for line in rows]
    claims = (src / "statements.in").read_text()
    claims = claims.replace("@ROWS@", "\n          ".join(terms[:14]))
    claims = claims.replace("@LAST@", " ".join(terms[14:]))
    (out / "example.statements").write_text(source + claims)

    code = [symbolic(i, line) for i, line in enumerate(rows[:14])]
    names = ["(p nil)", "(q nil nil)", "(x nil nil nil)", "(y nil nil nil nil)"]
    outer = ["(p nil nil nil nil nil)", "(q nil nil)", *names]
    inner = ["(p nil nil nil nil nil nil)", "(q nil nil nil nil nil)", *outer]
    hints = {
        "N": sequence(*names),
        "J": sequence(*outer),
        "K": sequence(*inner),
        "A": sequence(*code[:4]),
        "B": sequence(*code[4:8]),
        "C": sequence(slot(6), *code[8:12]),
        "I": sequence(slot(5), *code[4:13]),
        "R": sequence(slot(4), *code),
    }
    proof = (src / "structured.in").read_text()
    for key, hint in hints.items():
        proof = proof.replace(f"@{key}@", "'" + hint)
    (out / "example.structured").write_text(proof)


def verdict(statements):
    """Check all the prelude, library and example statements together."""
    (out / "check.statements").write_bytes(statements)
    return sp.check_output(
        ["sh", "compiler/check.sh", "structured/examples/empty.statements",
         out / "check.statements", out / "check.proofs"],
        timeout=60)


def check():
    dependency = library / "flat.statements"
    if not dependency.is_file() or not (library / "flat.proofs").is_file():
        raise SystemExit("Run sh vm/reference/check.sh --flat at the repository root")
    with (out / "example.proofs").open("wb") as stream:
        sp.run(["sh", "structured/compile.sh", dependency,
                out / "example.statements", out / "example.structured"], stdout=stream,
               check=True, timeout=70)
    for ext in ["statements", "proofs"]:
        book = (library / f"flat.{ext}").read_bytes() + (out / f"example.{ext}").read_bytes()
        (out / f"ladder.{ext}").write_bytes(book)
        prelude = Path(f"structured/prelude/prelude.{ext}").read_bytes()
        (out / f"check.{ext}").write_bytes(prelude + book)
    statements = (out / "check.statements").read_bytes()
    if verdict(statements) != b"accepted\n":
        raise SystemExit("The complete certificate failed")
    print("KDX-MATCH, KDX-RESULT and KDX-CORRECT accepted")
    # Change the outer move's source to register 3. The operand is legal.
    marker = b"(MOV 4 5)"
    if statements.count(marker) != 1:
        raise SystemExit("Expected one outer scope-exit move")
    altered = statements.replace(marker, b"(MOV 4 3)")
    if not verdict(altered).startswith(b"rejected "):
        raise SystemExit("The checker did not reject the changed move")
    (out / "check.statements").write_bytes(statements)
    print("Changed move rejected")
    for names in [("example.statements", "example.structured"), ("example.proofs",)]:
        sp.run(["python3", "-B", "vm/tools/size.py", *(out / n for n in names)],
               timeout=60, check=True)


def exercise():
    target = for_host(b"(table BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)\n")
    native = out / "ladder.native"
    native.write_bytes(sp.check_output(["build/compiler/compiler-2"],
                                       input=program + target, timeout=60))
    native.chmod(0o700)
    for data, answer, count in [(b"00", b"y", 15), (b"01", b"x", 17),
                                (b"10", b"y", 17), (b"11", b"x", 18)]:
        if sp.check_output([native], input=data, timeout=10) != answer:
            raise SystemExit(f"Native result differs on {data!r}")
        for name, script in MACHINES:
            result = sp.run(["sh", script, module], input=data, capture_output=True,
                            timeout=10, check=True)
            expected = f"{name} instructions {count} peak-bytes 88\n".encode()
            if (result.stdout, result.stderr) != (answer, expected):
                raise SystemExit(f"Unexpected {name} result on {data!r}")
        print(data.decode(), answer.decode(), "instructions", count, "peak-bytes 88")


instance(compile_rows())
check()
exercise()
