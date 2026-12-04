"""Splits the forms (value TERM V) and (no-value TERM) of a file in the
format of spec/formats.md into the inputs and expected outputs of the
runner.  Run from the root of the repository:

    python3 runner/test/split.py FILE OUT [STARTUP]

It writes OUT.terms and OUT.expected, each term and its value in
canonical text followed by a line feed, for the forms value; OUT.none,
each term so written, for the forms no-value; and OUT.packages, the ACL2
declarations for packages introduced by FILE. The package records of the
ground theory and STARTUP describe packages the runner already has.
Hidden-package observations remain facts about packages. The script reads
FILE with checks/reader.py and writes each datum in canonical text. A
term in OUT.none must fit on one line.
"""

import sys

sys.dont_write_bytecode = True
sys.path.insert(0, "checks")
import reader  # noqa: E402


def startup_package_names(path, packages):
    with open(path, "rb") as stream:
        data = stream.read()
    text = reader.Text(data, packages.copy())
    while True:
        text.whitespace()
        if text.i == len(data):
            break
        kind, args = reader.semantic(text.form(), text.packages)
        if kind == b"in-package":
            text.current = reader.in_package(args, text.packages)
        elif kind in (b"package", b"hidden-package"):
            reader.declare(kind, args, text.packages)
        else:
            break
    return set(text.packages)


def main():
    src, out = sys.argv[1], sys.argv[2]
    with open("spec/ground.txt", "rb") as f:
        packages = reader.packages_of(f.read())
    startup = startup_package_names(sys.argv[3], packages) if len(sys.argv) > 3 else set(packages)
    with open(src, "rb") as f:
        forms = reader.forms(f.read(), packages)
    terms, values, none, decls = [], [], [], []
    for form in forms:
        word, args = form
        if word == b"value":
            terms.append(reader.write(args[0]))
            values.append(reader.write(args[1]))
        elif word == b"no-value":
            none.append(reader.write(args[0]))
        else:
            kind, args = reader.semantic(form, packages)
            if kind == b"package" and args[0][1] not in startup:
                if word == b"package":
                    name, imports = args
                    form = b"defpkg", [name, [reader.symbol(reader.CL, b"QUOTE"), imports]]
                decls.append(reader.canonical([form]))
    if any(b"\n" in t for t in none):
        sys.exit("split.py: a term of no-value holds a line feed")
    for suffix, lines in ((".terms", terms), (".expected", values), (".none", none)):
        with open(out + suffix, "wb") as f:
            f.write(b"".join(x + b"\n" for x in lines))
    with open(out + ".packages", "wb") as f:
        f.write(b"".join(decls))


main()
