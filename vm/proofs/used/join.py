"""Join the kernel proofs of the accepted book with those of the statements after it.

Usage: join.py ACCEPTED NEW FILL... > PROOFS

NEW is what the compiler of structured proofs wrote for the accepted book's
statements, all without proofs, and for the new ones after them. The former
keep the proofs of ACCEPTED. Each new statement that NEW skips takes the next
entry of the FILL files, with the local facts that stand before it.
"""

from pathlib import Path
import re
import sys

TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\|[^|]*\||#\\(?:.|\n)|;[^\n]*|[()]')


def forms(name):
    text = Path(name).read_text(encoding="latin1")
    start, depth = None, 0
    for token in TOKEN.finditer(text):
        if token[0] == "(":
            if not depth:
                start = token.start()
            depth += 1
        elif token[0] == ")":
            depth -= 1
            if not depth:
                yield text[start:token.end()]


def entry(form):
    return form.startswith(("(by ", "(c ", "(skip)"))


def main():
    accepted, new, fills = sys.argv[1], sys.argv[2], sys.argv[3:]
    count = sum(map(entry, forms(accepted)))
    sys.stdout.reconfigure(encoding="latin1")
    sys.stdout.write(Path(accepted).read_text(encoding="latin1"))
    print('\n(in-package "ACL2")')
    fill = (form for name in fills for form in forms(name) if not form.startswith("(in-package "))
    seen = filled = 0
    for form in forms(new):
        if form.startswith("(in-package "):
            continue
        if entry(form):
            seen += 1
            if seen <= count:
                if form != "(skip)":
                    raise SystemExit("a statement of the accepted book has a second proof")
                continue
            if form == "(skip)":
                for form in fill:
                    print(form)
                    if entry(form):
                        break
                else:
                    raise SystemExit("a new statement has no proof")
                filled += 1
                continue
        print(form)
    if next(fill, None):
        raise SystemExit("a proof is left over")
    print(seen - count, "new entries,", filled, "of them written apart", file=sys.stderr)


main()
