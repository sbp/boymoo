"""Check the certificate of the collector against changes of its conclusions.

Run at the repository root after sh vm/account/check.sh --distance.
"""
import os
from pathlib import Path
import subprocess as sp


prelude = Path("structured/prelude")
book = Path("build/vm/account")
ground = Path("spec/ground.txt").read_bytes()
claims = (prelude / "prelude.statements").read_bytes() + (book / "distance.statements").read_bytes()
proofs = (prelude / "prelude.proofs").read_bytes() + (book / "distance.proofs").read_bytes()


def verdict(statements):
    fields = [ground, b"", statements, proofs, b""]
    frame = b"".join(len(field).to_bytes(4, "big") + field for field in fields)
    checker = Path(os.environ.get("BOYMOO_ROOT", ".")) / "build/compiler/checker"
    return sp.check_output([checker], input=frame, timeout=100)


def change(name, old, new):
    start = f"(defthm {name}\n".encode()
    left, first, rest = claims.partition(start)
    claim, end, right = rest.partition(b"KEYWORD::RULE-CLASSES")
    if not first or not end or claim.count(old) != 1:
        raise SystemExit(f"Unexpected declaration for {name}.")
    altered = left + first + claim.replace(old, new) + end + right
    result = verdict(altered)
    if not result.startswith(b"rejected proofs "):
        raise SystemExit(f"The checker gave an unexpected verdict for {name}, {result!r}.")
    print(name, result.decode().strip())


if verdict(claims) != b"accepted\n":
    raise SystemExit("The checker rejected the original statements.")
print("The checker accepted the original statements.")
change("KAD-WITHIN", b"(BINARY-+ X W)", b"X")
change("KAH-WHOLE", b"(QUOTE 24)", b"(QUOTE 8)")
change("KAH-BYTE", b"(QUOTE 54)", b"(QUOTE 2)")
change("KAK-MARKS", b"(KH-MARK H R)", b"(QUOTE NIL)")
change("KAN-BOTH", b"(KAN-READS P", b"(KAN-READS (QUOTE 0)")
change("KAY-PRESERVE", b"(KAY-TAG TR SHORT)", b"(QUOTE 0)")
change("KAN-MIXED", b"(CONS U V)", b"(CONS V U)")
change("KAK-REFERENCE", b"(KAD-NATIVE NEW KEY", b"(KAD-NATIVE NEW SRC")
change("KAK-FITS", b"(BINARY-+ (KAK-SIZE NEW (KX-RETAIN Y LIVE)) (QUOTE 65536))",
       b"(KAK-SIZE NEW (KX-RETAIN Y LIVE))")
change("KAK-GAPS", b"(BINARY-+ K", b"(BINARY-+ (QUOTE 0)")
change("KAK-ROUTINE", b"(QUOTE 32)", b"(QUOTE 33)")
change("KAK-ROUTINE", b"(KAK-VALUE (QUOTE 2)", b"(KAK-VALUE (QUOTE 4)")
change("KAK-PREFIX", b"(KH-IN S MS)", b"(QUOTE T)")
