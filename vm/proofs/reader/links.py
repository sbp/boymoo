"""Install the constructive attachment bound before the proofs using KC-TARGET."""

from pathlib import Path
import sys


def insert(book, at, text):
    if book.count(at) != 1:
        raise ValueError(f"Expected exactly one occurrence of {at}")
    return book.replace(at, text + "\n" + at)


def replace(book, start, end, text):
    first = book.index(start)
    last = book.index(end, first)
    return book[:first] + text + "\n" + book[last:]


src = Path("vm/proofs/reader")
base = sys.argv[1]
output = sys.argv[2]
statements = Path(base + ".statements").read_text()
proofs = Path(base + ".structured").read_text()
statements = replace(statements, "(defchoose KZ-PATH ", "(defun KZ-BOTH ", """(defun KC-TARGET (F LINKS)
  (CAR (KZ-WALK LINKS F LINKS)))
""")
proofs = replace(proofs, "(proof kz-result\n", "(proof kz-equation\n", """(proof kz-result
  (assume yes (kz-walk p f links))
  (have spare (kz-walk links f links) :by ((:instance kra-path (p p)) yes))
  (have eq (equal (kz-walk links f links) (kz-walk p f links))
    :by (kz-stable spare yes))
  (show (equal (kc-target f links) (car (kz-walk p f links))) :by (kc-target eq)))
""")
statements = insert(statements, "(defthm KZ-RESULT\n", (src / "path.statements").read_text())
proofs = insert(proofs, "(proof kz-result\n", (src / "path.structured").read_text())
if "KZ-PATH" in statements or "kz-path" in proofs:
    raise ValueError("unresolved occurrence of KZ-PATH")
Path(output + ".statements").write_text(statements)
Path(output + ".structured").write_text(proofs)
