"""Check a subset of a proof book selected by event names.

Run from the repository root with a book stem and one or more events.
The two inputs have suffixes .statements and .structured. The selected
book and its certificate use the same stem followed by -audit.
"""

from pathlib import Path
import runpy
import subprocess as sp
import sys

token = runpy.run_path("vm/tools/core.py")["token"]


def events(path):
    text = path.read_text()
    depth = 0
    for m in token.finditer(text):
        word = m[0]
        if word.startswith(";"):
            continue
        if word == "(":
            if depth == 0:
                start = m.start()
                names = []
            depth += 1
        elif word == ")":
            depth -= 1
            if depth == 0:
                if names[0] != "IN-PACKAGE":
                    yield names[1], text[start:m.end()], set(names[2:])
        elif m[1]:
            names.append((m[2] or word).upper())
    if depth:
        raise ValueError(f"unbalanced input in {path}")


if len(sys.argv) < 3:
    raise SystemExit("Usage: python3 -B vm/lowering/image/audit.py BOOK EVENT [EVENT ...]")
source = sys.argv[1]
output = source + "-audit"
goals = [name.upper() for name in sys.argv[2:]]
books = {}
uses = {}
for suffix in (".statements", ".structured"):
    books[suffix] = list(events(Path(source + suffix)))
    for name, _, names in books[suffix]:
        uses.setdefault(name, set()).update(names)

# Retain a name together with its declaration, its proof or
# termination argument, and all other event names they mention.
for name in goals:
    if name not in uses:
        raise SystemExit(f"Unknown event {name}")
needed = set()
pending = list(goals)
while pending:
    name = pending.pop()
    if name not in needed:
        needed.add(name)
        pending.extend((uses[name] & uses.keys()) - needed)

for suffix, entries in books.items():
    kept = [entry for name, entry, _ in entries if name in needed]
    print(suffix, len(kept), "of", len(entries), "events for", *goals, flush=True)
    Path(output + suffix).write_text('(in-package "ACL2")\n\n' + "\n\n".join(kept) + "\n")

statements = Path(output + ".statements")
structured = Path(output + ".structured")
proofs = Path(output + ".proofs")
with proofs.open("wb") as stream:
    run = sp.run(["sh", "structured/compile.sh", "--check", "structured/examples/empty.statements",
                  statements, structured], stdout=stream, stderr=sp.PIPE, timeout=120)
print(run.stderr.decode("latin1"), end="", flush=True)
if run.returncode or b"check: accepted" not in run.stderr.splitlines():
    raise SystemExit("The selected events did not pass the checker")
size = ["python3", "-B", "vm/tools/size.py"]
sp.run([*size, statements, structured], check=True)
sp.run([*size, proofs], check=True)
