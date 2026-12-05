"""Confirms that the checker calls only what ACL2 Core allows it.

From the repository root, run python3 -B checker/closed.py GROUND LIBRARY STATEMENTS.

GROUND is spec/ground.txt. LIBRARY and STATEMENTS are the startup library
selected for the checker and its projected statements. Each definition in
LIBRARY may call primitives and functions defined by GROUND or LIBRARY.
Definitions in STATEMENTS may also call functions defined by STATEMENTS.
The exit status is 0 if all calls are available. Otherwise the command
prints the names of the unavailable functions and exits with status 1.
"""

import sys

sys.path.insert(0, "checks")
import reader  # noqa: E402

QUOTE = ("sym", b"COMMON-LISP", b"QUOTE")


def called(term, out):
    if not isinstance(term, list) or not term or term[0] == QUOTE:
        return
    if isinstance(term[0], list):          # a lambda application
        called(term[0][2], out)
    else:
        out.add(term[0])
    for a in term[1:]:
        called(a, out)


def read(path):
    with open(path, "rb") as f:
        return f.read()


GROUND = read(sys.argv[1])
PACKAGES = reader.packages_of(GROUND, read(sys.argv[2]), read(sys.argv[3]))


def definitions(path, defined, calls):
    for form in reader.forms(read(path), PACKAGES):
        word, data = reader.semantic(form, PACKAGES)
        if word == b"define":
            for d in data[1:]:
                defined.add(d[0])
                called(d[2], calls)


allowed, library_calls, defined, calls = set(), set(), set(), set()
for word, data in reader.ground_records(reader.forms(GROUND, PACKAGES)):
    if word == b"primitive":
        allowed.add(data[0])
    elif word == b"define":
        allowed.update(definition[0] for definition in data[1:])
definitions(sys.argv[2], allowed, library_calls)
definitions(sys.argv[3], defined, calls)
bad = sorted(reader.write(f).decode("latin-1") for f in (library_calls - allowed) | (calls - allowed - defined))
if bad:
    print("not closed: " + " ".join(bad))
    sys.exit(1)
print("closed: %d functions defined, each calling only primitives, "
      "ground functions, functions of the library and functions defined" % len(defined))
