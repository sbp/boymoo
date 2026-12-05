"""Readings of texts for review/termination/run.sh, whose summary only a
person reads. Each reads whole texts with checks/reader.py, so it is right for
any layout of the format of spec/formats.md. From the root of the repository:

    python3 -B review/termination/forms.py books DIR LIST AIDS DEFINES

reads spec/ground.txt and build/export/library.statements once, and then, for
each book named in LIST, one name to a line, whose report DIR/books/BOOK.txt
review/termination/one.sh wrote, does what the two commands below do for it:
it writes the line "BOOK same" or "BOOK different" to AIDS when
DIR/books/BOOK.measures and the book's statements exist, comparing the aids
build/export/books/BOOK.aids with those measures, and the lines of "defines"
for the report to DEFINES. A book whose texts cannot be read gets the line
"BOOK unreadable" in AIDS, and the reason on standard error.

    python3 -B review/termination/forms.py aids AIDS MEASURES STATEMENTS

prints "same" when the measures and relations that the prover's aids AIDS
give, the forms (measure F M REL HOW), are, as a set, those of the forms
(measure F M REL "default") of MEASURES, and "different" otherwise. The
packages of spec/ground.txt, of build/export/library.statements and of the
book's STATEMENTS are in force in both.

    python3 -B review/termination/forms.py defines REPORT STATEMENTS

prints, for each line "define book N F CLASS ..." of the report REPORT that
review/termination/one.sh writes, the fifth to ninth words of that line, a
tab, and a digest of the canonical text of form N of STATEMENTS: two define
statements have the same digest exactly when they are the same statement.
The packages of spec/ground.txt and of build/export/library.statements are in
force in STATEMENTS.
"""

import hashlib
import os
import sys
import traceback

sys.path.insert(0, "checks")
import reader


def text(path):
    with open(path, "rb") as source:
        return source.read()


def read(path, *earlier):
    return reader.forms(text(path), reader.packages_of(*(text(name) for name in earlier)))


def copy(packages):
    """A table of packages that reader.forms may extend without changing
    PACKAGES: it replaces the entry of a package, or the flag of one."""
    return {name: list(entry) for name, entry in packages.items()}


def measures(forms, kept):
    return {reader.canonical([(word, args[:kept])])
            for word, args in forms if word == b"measure"}


def same(given, world):
    return "same" if measures(given, 3) == measures(world, 3) else "different"


def define_lines(report_path, forms, out):
    forms = [form for form in forms if form[0] not in (b"set-ignore-ok", b"set-irrelevant-formals-ok")]
    lines = []
    with open(report_path) as report:
        for line in report:
            words = line.split()
            if words[:2] == ["define", "book"]:
                number = int(words[2])
                if not 1 <= number <= len(forms):
                    raise ValueError(f"{report_path}: definition form {number} is outside the input")
                form = forms[number - 1]
                if form[0] not in (b"defun", b"mutual-recursion", b"verify-termination"):
                    raise ValueError(f"{report_path}: form {number} is not a definition")
                digest = hashlib.sha256(reader.canonical([form])).hexdigest()
                lines.append(" ".join(words[4:9]) + "\t" + digest + "\n")
    out.writelines(lines)


def aids(aids_path, measures_path, statements_path):
    earlier = ("spec/ground.txt", "build/export/library.statements", statements_path)
    print(same(read(aids_path, *earlier), read(measures_path, *earlier)))


def defines(report_path, statements_path):
    forms = read(statements_path, "spec/ground.txt", "build/export/library.statements")
    define_lines(report_path, forms, sys.stdout)


def books(directory, list_path, aids_path, defines_path):
    with open(list_path) as names:
        names = [line.strip() for line in names if line.strip()]
    library = reader.packages_of(text("spec/ground.txt"), text("build/export/library.statements")) \
        if names else None
    with open(aids_path, "w") as aids_out, open(defines_path, "w") as defines_out:
        for name in names:
            report = f"{directory}/books/{name}.txt"
            if not os.path.isfile(report):
                continue
            statements = f"build/export/books/{name}.statements"
            world = f"{directory}/books/{name}.measures"
            compare = os.path.isfile(statements) and os.path.isfile(world)
            try:
                packages = copy(library)
                forms = reader.forms(text(statements), packages)
                define_lines(report, forms, defines_out)
            except Exception:
                print(f"review/termination/forms.py: {name}", file=sys.stderr)
                traceback.print_exc()
                if compare:
                    aids_out.write(f"{name} unreadable\n")
                continue
            if compare:
                try:
                    verdict = same(reader.forms(text(f"build/export/books/{name}.aids"), copy(packages)),
                                   reader.forms(text(world), copy(packages)))
                except Exception:
                    print(f"review/termination/forms.py: {name}", file=sys.stderr)
                    traceback.print_exc()
                    verdict = "unreadable"
                aids_out.write(f"{name} {verdict}\n")


if __name__ == "__main__":
    if len(sys.argv) == 6 and sys.argv[1] == "books":
        books(*sys.argv[2:])
    elif len(sys.argv) == 5 and sys.argv[1] == "aids":
        aids(sys.argv[2], sys.argv[3], sys.argv[4])
    elif len(sys.argv) == 4 and sys.argv[1] == "defines":
        defines(sys.argv[2], sys.argv[3])
    else:
        sys.exit("usage: python3 -B review/termination/forms.py books DIR LIST AIDS DEFINES"
                 " | aids AIDS MEASURES STATEMENTS | defines REPORT STATEMENTS")
