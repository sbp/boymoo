"""Check the code of a lambda with shadowing and conditional arguments.

Run from the repository root.
The checked event contains the source function and the emitted rows.
Python inserts these texts and supplies one instruction fetch per address.
"""

from pathlib import Path
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES, for_host  # noqa: E402


src = Path("vm/proofs/choice")
out = Path("build/vm/proof-tests/choice")
out.mkdir(parents=True, exist_ok=True)
program = (src / "choice.core").read_bytes()
module = out / "choice.vm"
module.write_bytes(sp.check_output(["sh", "vm/compile.sh", "--core"],
                                   input=program, timeout=60))


def decode(data):
    """Check the entry point, constant pool and operands of the second function."""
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
fn 4 7 15
"""
    if not data.startswith(header):
        raise SystemExit("Unexpected pool, wrapper or function header")
    rows = data[len(header):].splitlines()
    if len(rows) != 15 or rows[-1].split()[:1] != ["ret"]:
        raise SystemExit("Expected 15 rows ending in a return")
    fields = {"mov": "rr", "ret": "r", "jmp": "j", "brnil": "rj"}
    for pc, row in enumerate(rows):
        tokens = row.split()
        if not tokens or tokens[0] not in fields:
            raise SystemExit(f"Unexpected instruction at {pc}")
        kinds = fields[tokens[0]]
        if len(tokens) != 1 + len(kinds):
            raise SystemExit(f"Wrong number of operands at {pc}")
        for kind, token in zip(kinds, tokens[1:]):
            valid = range(7) if kind == "r" else range(pc + 1, len(rows))
            if token not in map(str, valid):
                raise SystemExit(f"Invalid operand at {pc}")
    return rows


def prefix(book, marker):
    text, found, _ = Path("vm/reference", book).read_text().partition(marker)
    if not found:
        raise SystemExit(f"Missing event {marker} in {book}")
    return text


def check(rows):
    # Use the exact register definitions and numeric instruction lookup.
    statements = (Path("vm/lowering/predicates.statements").read_text()
                  + prefix("registers.statements", "(defun KD-ARGS")
                  + prefix("jumps.statements", "(defun KD-TARGET"))
    structured = (Path("vm/lowering/predicates.structured").read_text()
                  + prefix("registers.structured", "(termination kd-args")
                  + prefix("jumps.structured", "(proof kd-suffix-exact"))
    function, marker, _ = program.decode().partition("(defun KZ-MAIN")
    if not marker:
        raise SystemExit("Missing entry function")
    code = "\n          ".join(f"({row.upper()})" for row in rows)
    claims = function + (src / "statements.in").read_text().replace("@ROWS@", code)
    names = [f"kz-at-{i}" for i in range(len(rows))]
    fetch = "\n".join(f"(lemma {name} (equal (kz-at {i}) '({rows[i]})) :by (:eval))"
                      for i, name in enumerate(names))
    execute = """(:open kz-choose kz-run kz-next kz-alter kd-read kd-write kz-tick kp-select
          :then "consp-cons" car-cons cdr-cons endp atom not kp-zp
          """ + " ".join(names) + " :repeat)"
    proof = (src / "structured.in").read_text().replace("@FETCH@", fetch)
    proof = proof.replace("@EXECUTE@", execute)
    (out / "choice.statements").write_text(claims)
    (out / "choice.structured").write_text(proof)
    (out / "statements").write_text(statements + claims)
    (out / "structured").write_text(structured + proof)
    with (out / "proofs").open("wb") as stream:
        result = sp.run(["sh", "structured/compile.sh", "--check",
                         "structured/examples/empty.statements",
                         out / "statements", out / "structured"],
                        stdout=stream, stderr=sp.PIPE, timeout=60)
    (out / "report").write_bytes(result.stderr)
    if result.returncode or b"check: accepted" not in result.stderr.splitlines():
        raise SystemExit(result.stderr.decode())
    print("KZ-CORRECT accepted")


def exercise():
    target = for_host(b"(table BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)\n")
    native = out / "choice.native"
    native.write_bytes(sp.check_output(["build/compiler/compiler-2"],
                                       input=program + target, timeout=60))
    native.chmod(0o700)
    for data, answer, count in [(b"00", b"x", 13), (b"01", b"x", 14),
                                (b"10", b"y", 15), (b"11", b"x", 16)]:
        if sp.check_output([native], input=data, timeout=10) != answer:
            raise SystemExit(f"Native result differs on {data!r}")
        for name, script in MACHINES:
            result = sp.run(["sh", script, module], input=data, capture_output=True,
                            timeout=10, check=True)
            expected = f"{name} instructions {count} peak-bytes 88\n".encode()
            if (result.stdout, result.stderr) != (answer, expected):
                raise SystemExit(f"Unexpected {name} result on {data!r}: {result}")
        print(data.decode(), answer.decode(), "instructions", count, "peak-bytes 88")


check(decode(module.read_text(encoding="ascii")))
exercise()
