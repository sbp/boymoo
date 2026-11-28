"""Splits the forms (value TERM V) and (no-value TERM) of a file in the
format of spec/formats.md into the inputs and expected outputs of the
runner.  Run from the root of the repository:

    python3 runner/test/split.py FILE OUT

It writes OUT.terms and OUT.expected, each term and its value in
canonical text followed by a line feed, for the forms value; OUT.none,
each term so written, for the forms no-value; and OUT.packages, the forms package of FILE, which declare
packages (a form hidden-package there is a fact about a package, not a
declaration).  It reads FILE as a sequence of forms, with the reader of
checks/reader.py and the packages of spec/ground.txt, and writes each
datum in canonical text.  A term of OUT.none, which runner/test.sh reads a
line at a time, must not hold a line feed; it stops if one does.
"""

import sys

sys.dont_write_bytecode = True
sys.path.insert(0, "checks")
import reader  # noqa: E402


def main():
    src, out = sys.argv[1], sys.argv[2]
    with open("spec/ground.txt", "rb") as f:
        packages = reader.packages_of(f.read())
    with open(src, "rb") as f:
        forms = reader.forms(f.read(), packages)
    terms, values, none, decls = [], [], [], []
    for word, args in forms:
        if word == b"value":
            terms.append(reader.write(args[0]))
            values.append(reader.write(args[1]))
        elif word == b"no-value":
            none.append(reader.write(args[0]))
        elif word == b"package":
            decls.append(reader.canonical([(word, args)]))
    if any(b"\n" in t for t in none):
        sys.exit("split.py: a term of no-value holds a line feed")
    for suffix, lines in ((".terms", terms), (".expected", values), (".none", none)):
        with open(out + suffix, "wb") as f:
            f.write(b"".join(x + b"\n" for x in lines))
    with open(out + ".packages", "wb") as f:
        f.write(b"".join(decls))


main()
