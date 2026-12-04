"""Writes the proofs that skip every obligation of a book.

Usage: python3 checker/skips.py LIBRARY STATEMENTS > PROOFS
       python3 checker/skips.py LIBRARY STATEMENTS PROOFS [STATEMENTS PROOFS]...

For each statement of STATEMENTS that has obligations (spec/formats.md,
section 6) it writes the entry (skip NAME): NAME is the theorem's name, or
the name of the first function of a define statement in which some body
calls a function of the statement outside the executable half of an mbe,
or of a constrain statement with at least one formula.  A verify-termination
statement is judged as the define statement of its group in the record of
ACL2::*BOYMOO-INITIAL-UPGRADES*, in spec/ground.txt, whose arguments are the
statement's own.  A statement that
repeats an earlier statement of LIBRARY or of STATEMENTS, with the same
word and equal data (the same canonical text), takes no entry.  It reads
the forms of the files with checks/reader.py, whatever their layout, with
the packages that spec/ground.txt and the two files declare.

With two arguments it writes the proofs to standard output.  With pairs of
STATEMENTS and PROOFS after LIBRARY it writes the proofs of each STATEMENTS,
with LIBRARY as its library, to the file PROOFS that follows it, and reads
spec/ground.txt and LIBRARY once for all of them.  This is a tool for the
tests and no part of the checker.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "checks"))
import reader  # noqa: E402

QUOTE = ("sym", b"COMMON-LISP", b"QUOTE")
NIL = ("sym", b"COMMON-LISP", b"NIL")
RETURN_LAST = ("sym", b"ACL2", b"RETURN-LAST")
MBE1_RAW = [QUOTE, ("sym", b"ACL2", b"MBE1-RAW")]
GROUND = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "spec", "ground.txt")
UPGRADES = ("sym", b"ACL2", b"*BOYMOO-INITIAL-UPGRADES*")


def calls(term, fns):
    """The term calls one of FNS, at any depth outside a constant and
    outside the executable half of an mbe, (return-last 'mbe1-raw a b)."""
    if not isinstance(term, list) or not term or term[0] == QUOTE:
        return False
    if isinstance(term[0], list):          # a lambda application
        return calls(term[0][2], fns) or any(calls(a, fns) for a in term[1:])
    if term[0] == RETURN_LAST and len(term) == 4 and term[1] == MBE1_RAW:
        return calls(term[3], fns)
    return term[0] in fns or any(calls(a, fns) for a in term[1:])


def read(path):
    with open(path, "rb") as f:
        return f.read()


def upgrades_of(ground, packages):
    """The records of ACL2::*BOYMOO-INITIAL-UPGRADES* in the text GROUND:
    each the event arguments, the ruler extenders and the definitions of the
    group, each (NAME FORMALS BODY)."""
    for word, args in reader.forms(ground, packages):
        if word == b"defconst" and len(args) == 2 and args[0] == UPGRADES:
            return reader.unquote(args[1]) or []
    return []


def skips(seen, packages, statements, upgrades=()):
    """The proofs of the text STATEMENTS, read after a library whose
    statements have the canonical texts SEEN, with the table of packages
    PACKAGES in force after that library, and the reclassification records
    UPGRADES; the table is extended."""
    seen, out = set(seen), []
    for form in reader.forms(statements, packages):
        text = reader.canonical([form])
        if text in seen:
            continue
        seen.add(text)
        word, data = reader.semantic(form, packages)
        name = None
        if word == b"theorem":
            name = data[0]
        elif word == b"define":
            defs = data[1:]
            if any(calls(d[2], [e[0] for e in defs]) for d in defs):
                name = defs[0][0]
        elif word == b"constrain":
            if data[1] != NIL:
                name = data[0][0][0]
        elif word == b"verify-termination":
            for record in upgrades:
                if record[0] == data:
                    defs = record[2:]
                    if any(calls(d[2], [e[0] for e in defs]) for d in defs):
                        name = defs[0][0]
                    break
        if name is not None:
            out.append(b"(skip " + reader.write(name) + b")\n")
    return b"".join(out)


def main(args):
    if len(args) < 2 or (len(args) > 2 and len(args) % 2 == 0):
        sys.stderr.write("usage: python3 checker/skips.py LIBRARY STATEMENTS [PROOFS [STATEMENTS PROOFS]...]\n")
        return 2
    ground = read(GROUND)
    packages = reader.packages_of(ground)
    upgrades = upgrades_of(ground, packages)
    seen = set(reader.canonical([form]) for form in reader.forms(read(args[0]), packages))
    if len(args) == 2:
        sys.stdout.buffer.write(skips(seen, packages, read(args[1]), upgrades))
        return 0
    for statements, proofs in zip(args[1::2], args[2::2]):
        # Each text extends its own copy of the table; no package statement
        # changes the imports of a package already in the table.
        table = {name: [hidden, imports] for name, (hidden, imports) in packages.items()}
        text = skips(seen, table, read(statements), upgrades)
        with open(proofs, "wb") as f:
            f.write(text)
    return 0


sys.exit(main(sys.argv[1:]))
