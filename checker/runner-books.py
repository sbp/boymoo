"""Chooses the books on which the tests run the checker on the reference
runner, from measurements of the exported books.

Usage, from the root of the repository, after sh export/run.sh:

    python3 checker/runner-books.py        the chosen books
    python3 checker/runner-books.py -t     the measurements of every book

It reads build/export/library.statements and, for each book that
build/export/books.list names, build/export/books/BOOK.statements, with
checks/reader.py and the packages of spec/ground.txt, the library and the
book, and measures each book:

    bytes        the size of the canonical text of its statements, in bytes
    statements   the number of its statements
    packages     its package and hidden-package statements
    hidden       its hidden-package statements
    homes        the packages, other than COMMON-LISP and ACL2, of the
                 symbols that its package statements import
    choose       its choose statements
    constrain    its constrain statements
    axiom        its axiom statements
    mbe          its terms (ACL2::RETURN-LAST 'ACL2::MBE1-RAW A B)
    quoted       the most conses and atoms in one quoted constant
    depth        the deepest nesting of lists in one statement
    raw          its strings and characters that hold a line feed or a byte
                 outside 32 to 126
    bars         its symbols whose name or package is written between bars
    digits       the most digits of one integer, in a numerator or a
                 denominator

For each measurement in turn, in the order of CHOICES below, it chooses
that many of the books not yet chosen with the largest value, among those
whose value is not 0, the earlier name first among equals, and writes each
with the measurement for which it was chosen. The output uses the format of
checker/runner-books.txt. This is a measurement for the tests and no part
of the checker.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "checks"))
import reader  # noqa: E402

CHOICES = [("bytes", 4), ("statements", 3), ("packages", 2), ("hidden", 2), ("homes", 2),
           ("choose", 2), ("constrain", 2), ("axiom", 1), ("mbe", 2), ("quoted", 2),
           ("depth", 2), ("raw", 2), ("bars", 1), ("digits", 1)]
COLUMNS = ["bytes", "statements", "packages", "hidden", "homes", "choose", "constrain",
           "axiom", "mbe", "quoted", "depth", "raw", "bars", "digits"]
QUOTE = ("sym", b"COMMON-LISP", b"QUOTE")
RETURN_LAST = ("sym", b"ACL2", b"RETURN-LAST")
MBE1_RAW = [QUOTE, ("sym", b"ACL2", b"MBE1-RAW")]
PLAIN = reader.PLAIN


def read(path):
    with open(path, "rb") as f:
        return f.read()


def size(x):
    """The conses and atoms of the datum X."""
    n, todo = 0, [x]
    while todo:
        y = todo.pop()
        n += 1
        if isinstance(y, list):
            todo.extend(y)
        elif isinstance(y, tuple) and y[0] == "dot":
            todo.append(y[1])
    return n


def plain(part):
    return bool(part) and all(c in PLAIN for c in part)


def digits(n):
    return len(str(abs(n)))


def measure(path, base):
    data = read(path)
    packages = {name: [hidden, imports] for name, (hidden, imports) in base.items()}
    forms = reader.forms(data, packages)
    m = dict((c, 0) for c in COLUMNS)
    m["bytes"] = len(reader.canonical(forms))
    homes = set()
    for form in forms:
        word, args = reader.semantic(form, packages)
        if word in (b"set-ignore-ok", b"set-irrelevant-formals-ok"):
            continue
        m["statements"] += 1
        if word in (b"package", b"hidden-package"):
            m["packages"] += 1
            if word == b"hidden-package":
                m["hidden"] += 1
            if len(args) == 2 and isinstance(args[1], list):
                for s in args[1]:
                    if isinstance(s, tuple) and s[0] == "sym" and s[1] not in (b"COMMON-LISP", b"ACL2"):
                        homes.add(s[1])
        for w in ("choose", "constrain", "axiom"):
            if word == w.encode():
                m[w] += 1
        todo = [(a, 1) for a in args]
        while todo:
            x, d = todo.pop()
            if isinstance(x, list):
                m["depth"] = max(m["depth"], d)
                if x and x[0] == QUOTE and len(x) == 2:
                    m["quoted"] = max(m["quoted"], size(x[1]))
                if x and x[0] == RETURN_LAST and len(x) == 4 and x[1] == MBE1_RAW:
                    m["mbe"] += 1
                todo.extend((y, d + 1) for y in x)
            elif isinstance(x, int):
                m["digits"] = max(m["digits"], digits(x))
            elif x[0] == "dot":
                todo.append((x[1], d))
            elif x[0] == "ratio":
                m["digits"] = max(m["digits"], digits(x[1]), digits(x[2]))
            elif x[0] == "complex":
                for r in x[1:]:
                    todo.append((r, d))
            elif x[0] == "str":
                if any(c == 10 or c < 32 or c > 126 for c in x[1]):
                    m["raw"] += 1
            elif x[0] == "char":
                if x[1] == 10 or x[1] < 32 or x[1] > 126:
                    m["raw"] += 1
            elif x[0] == "sym":
                if not plain(x[1]) or not plain(x[2]):
                    m["bars"] += 1
    m["homes"] = len(homes)
    return m


def main(argv):
    table = argv == ["-t"]
    if argv and not table:
        sys.stderr.write("usage: python3 checker/runner-books.py [-t]\n")
        return 2
    base = reader.packages_of(read("spec/ground.txt"))
    reader.forms(read("build/export/library.statements"), base)
    names = read("build/export/books.list").decode().split()
    books = []
    for name in names:
        books.append((name, measure("build/export/books/%s.statements" % name, base)))
    if table:
        print("\t".join(["book"] + COLUMNS))
        for name, m in books:
            print("\t".join([name] + [str(m[c]) for c in COLUMNS]))
        return 0
    chosen = set()
    for column, count in CHOICES:
        ranked = sorted((b for b in books if b[0] not in chosen and b[1][column] > 0),
                        key=lambda b: (-b[1][column], names.index(b[0])))
        for name, m in ranked[:count]:
            chosen.add(name)
            print("%-48s # %s %d" % (name, column, m[column]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
