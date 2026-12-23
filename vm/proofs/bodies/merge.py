"""Join the two proof books, checking every shared event for equality."""

from pathlib import Path
import runpy
import sys

token = runpy.run_path("vm/tools/core.py")["token"]


def events(path):
    source = path.read_text()
    depth = 0
    for match in token.finditer(source):
        part = match[0]
        if part.startswith(";"):
            continue
        if part == "(":
            if depth == 0:
                start = match.start()
                names = []
            depth += 1
        elif part == ")":
            depth -= 1
            if depth == 0 and names[0] != "IN-PACKAGE":
                yield tuple(names[:2]), source[start:match.end()]
        elif match[1]:
            names.append((match[2] or part).upper())
    if depth:
        raise ValueError(f"Unbalanced forms in {path}")


def merge(destination, stems):
    for suffix in (".statements", ".structured"):
        complete = {}
        for stem in stems:
            for key, event in events(Path(stem + suffix)):
                if key in complete and complete[key] != event:
                    raise ValueError(f"Different events share the signature {key}")
                complete[key] = event
        output = Path(destination + suffix)
        output.write_text('(in-package "ACL2")\n\n' + "\n\n".join(complete.values()) + "\n")


if __name__ == "__main__":
    merge(sys.argv[1], sys.argv[2:])
