"""Verify three verdicts, then change one conclusion in each input.

Run from the repository root after the image, writes and progress checks.
"""

from pathlib import Path
import subprocess as sp


def check(statements, proofs):
    prelude = Path("structured/prelude")
    fields = [Path("spec/ground.txt").read_bytes(), b"",
              (prelude / "prelude.statements").read_bytes() + statements,
              (prelude / "prelude.proofs").read_bytes() + proofs, b""]
    data = b"".join(len(x).to_bytes(4, "big") + x for x in fields)
    return sp.check_output(["build/compiler/checker"], input=data, timeout=30)


def trial(book, name, old, new):
    file = "progress-audit" if book == "progress" else book
    stem = Path("build/vm/lowering") / book / file
    statements = stem.with_suffix(".statements").read_bytes()
    proofs = stem.with_suffix(".proofs").read_bytes()
    if check(statements, proofs) != b"accepted\n":
        raise ValueError(f"{name} did not pass the checker")
    prefix, declaration, rest = statements.partition(b"(defthm " + name.encode())
    theorem = rest.split(b"\n(def", 1)[0]
    if not declaration or theorem.count(old) != 1:
        raise ValueError(f"Cannot locate the conclusion of {name}")
    altered = prefix + declaration + rest.replace(old, new, 1)
    reply = check(altered, proofs)
    if not reply.startswith(b"rejected"):
        raise ValueError(f"Unexpected verdict for the altered {name}: {reply!r}")
    print(name, "accepted, changed statement rejected", flush=True)


trial("writes", "KWR-WRITE-BOUND", b"(< I (CAR (CDR ROW)))", b"(< H (CAR (CDR ROW)))")
trial("progress", "KSP-PROGRESS", b"(KSP-TICKS N (QUOTE (NIL)))",
      b"(KSP-TICKS N (QUOTE (NIL NIL NIL)))")
trial("image", "KSG-COUNT", b"(EQUAL COUNT (LEN P))",
      b"(EQUAL COUNT (BINARY-+ (QUOTE 1) (LEN P)))")
