"""Check seven changes to theorem conclusions against a fixed certificate.

Run at the repository root after sh vm/reference/check.sh --slots.
All altered statements stay in memory.
"""

from pathlib import Path
import subprocess as sp


prelude = Path("structured/prelude")
book = Path("build/vm/reference-slots")
ground = Path("spec/ground.txt").read_bytes()
statements = (prelude / "prelude.statements").read_bytes() + (book / "slots.statements").read_bytes()
proofs = (prelude / "prelude.proofs").read_bytes() + (book / "slots.proofs").read_bytes()


def verdict(claims):
    fields = [ground, b"", claims, proofs, b""]
    frame = b"".join(len(field).to_bytes(4, "big") + field for field in fields)
    return sp.check_output(["build/compiler/checker"], input=frame, timeout=100)


def change(name, old, new):
    start = f"(defthm {name}\n".encode()
    left, first, rest = statements.partition(start)
    claim, end, right = rest.partition(b"KEYWORD::RULE-CLASSES")
    if not first or not end or claim.count(old) != 1:
        raise SystemExit(f"Unexpected declaration for {name}")
    altered = left + first + claim.replace(old, new) + end + right
    result = verdict(altered)
    if not result.startswith(b"rejected proofs "):
        raise SystemExit(f"Unexpected checker verdict for {name}: {result!r}")
    print(name, result.decode().strip())


if verdict(statements) != b"accepted\n":
    raise SystemExit("The unmodified statements failed")
print("Unmodified statements accepted")
change("KDG-STEP", b"(LEN H)", b"(LEN (CDR H))")
change("KDG-ARGUMENTS", b"(LEN H)", b"(LEN (CONS (QUOTE NIL) H))")
for theorem in ["KDF-NUMERIC", "KDF-ARGUMENTS", "KDL-WHOLE"]:
    change(theorem, b"(KS-VIEW H B)", b"(KS-VIEW H P)")
change("KDL-COST", b"(LEN (KDL-TRACE R PC B P O))", b"(QUOTE 0)")
change("KDN-TRACE", b"(CONS (QUOTE T)", b"(CONS (QUOTE NIL)")
