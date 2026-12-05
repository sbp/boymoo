"""Writes the proofs that skip every obligation of a book.

Usage: python3 checker/skips.py LIBRARY STATEMENTS > PROOFS
       python3 checker/skips.py LIBRARY STATEMENTS PROOFS [STATEMENTS PROOFS]...

Write one (skip) for each distinct statement with obligations, in statement
order (spec/formats.md, sections 6 and 7). The obligations are theorems,
recursive definitions and constraints with formulas. A verify-termination
event uses the definition group of its matching record in the ground theory.
Read the files with checks/reader.py using the packages of spec/ground.txt and
the declarations in the inputs. Canonically identical statements of the
library or earlier in the book take no entry.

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


def distinct_statements(seen, packages, statements):
    """Yield the decoded events in STATEMENTS whose canonical text is new."""
    seen = set(seen)
    for form in reader.forms(statements, packages):
        text = reader.canonical([form])
        if text in seen:
            continue
        seen.add(text)
        yield reader.semantic(form, packages)


def has_obligations(word, data, upgrades):
    """Whether the decoded statement consumes a proof entry."""
    if word == b"theorem":
        return True
    if word == b"constrain":
        return data[1] != NIL
    if word == b"define":
        definitions = data[1:]
    elif word == b"verify-termination":
        definitions = next((record[2:] for record in upgrades if record[0] == data), ())
    else:
        return False
    names = {definition[0] for definition in definitions}
    return any(calls(body, names) for _, _, body in definitions)


def skips(seen, packages, statements, upgrades=()):
    """Write the proof entries of STATEMENTS in the given library context."""
    count = sum(has_obligations(word, data, upgrades)
                for word, data in distinct_statements(seen, packages, statements))
    return b"(skip)\n" * count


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


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
