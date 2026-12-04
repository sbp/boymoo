"""Confirms that the checker calls only what ACL2 Core allows it.

Usage: python3 checker/closed.py GROUND LIBRARY STATEMENTS

GROUND is spec/ground.txt, LIBRARY the checker's library, which
checker/build.sh writes from ACL2's, and STATEMENTS the exported statements
of the checker.  Every function called in a body of a define statement of
LIBRARY, at any depth outside a constant, must be one of the primitives of
GROUND, one of the functions that GROUND defines or one that LIBRARY
defines; and every function called so in STATEMENTS must be one of those or
one that STATEMENTS defines.  It prints one line, "closed: N functions
defined, each calling only primitives, ground functions, functions of the
library and functions defined", or the names of the functions called that
are none of these; the exit status is 0 only in the first case.  It reads
the forms of the files with checks/reader.py, whatever their layout, with
the packages that the three files declare.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "checks"))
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
