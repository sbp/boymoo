"""Check primitive values against recorded ACL2 results and Python fractions."""

from fractions import Fraction
from pathlib import Path
import os
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, "checks")
import reader


CL = b"COMMON-LISP::"
ACL2 = b"ACL2::"
QUOTE = CL + b"QUOTE"
NIL = CL + b"NIL"
T = CL + b"T"


def form(*parts):
    return b"(" + b" ".join(parts) + b")"


def quote(datum):
    return form(QUOTE, datum)


def number(value):
    real, imag = value
    if imag:
        return b"#C(" + str(real).encode("ascii") + b" " + str(imag).encode("ascii") + b")"
    return str(real).encode("ascii")


PLAIN = set(b"ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-+*/<=>!?$%&_^~.@")


def decode(written):
    """The characters of a part or a string, without delimiters and escapes."""
    if written[:1] not in (b'"', b"|"):
        return written
    out, i = bytearray(), 1
    while i < len(written) - 1:
        i += written[i] == 92
        out.append(written[i])
        i += 1
    return bytes(out)


def part_text(part):
    if part and all(c in PLAIN for c in part):
        return part
    return b"|" + part.replace(b"\\", b"\\\\").replace(b"|", b"\\|") + b"|"


def symbol_name(symbol):
    """The name of a symbol written with its package."""
    k = 0
    if symbol[:1] == b"|":
        k = 1
        while symbol[k] != 124:
            k += 2 if symbol[k] == 92 else 1
    return decode(symbol[symbol.index(b"::", k) + 2:])


def forms(text, packages):
    """Read a text of ACL2 Core into its forms, each a word and its data.

    Whitespace is a run of spaces, line feeds and comments, which run from
    a semicolon to the next line feed.  A list is a Python list and an atom
    is its text, so that write gives back the canonical text of a datum.
    An in-package statement sets the current package and is dropped, and a
    symbol written without its package is written with it.  PACKAGES maps
    each package declared so far to whether it is hidden and to its imports
    by name; the package statements of the text are added to it.  A run of
    plain characters like a number is an error, as it is for a checker.  The
    atoms are otherwise taken as written: the checker reads them.
    """
    result, stack, i, n, current = [], [], 0, len(text), None
    while True:
        while i < n and text[i] in b" \n;":
            i = text.find(b"\n", i) if text[i] == 59 else i + 1
            i = n if i < 0 else i
        if i == n:
            if stack:
                raise ValueError("a form is unfinished at the end of the text")
            return result
        c = text[i]
        if c == 40:
            i += 1
            j = i
            if not stack:
                while i < n and text[i] in b"abcdefghijklmnopqrstuvwxyz-":
                    i += 1
                stack.append([text[j:i]])
            else:
                stack.append([])
        elif c == 41:
            i += 1
            item = stack.pop()
            if stack:
                stack[-1].append(item)
            elif item[0] == b"in-package":
                current = decode(item[1])
                if current not in packages or packages[current][0]:
                    raise ValueError("in-package names a package that does not exist or is hidden")
            else:
                result.append((item[0], item[1:]))
                if item[0] in (b"package", b"hidden-package"):
                    imports = {}
                    for symbol in item[2] if isinstance(item[2], list) else []:
                        imports[symbol_name(symbol)] = symbol
                    packages[decode(item[1])] = (item[0] == b"hidden-package", imports)
        elif not stack:
            raise ValueError("expected a form at byte %d" % i)
        else:
            j, qualified = i, False
            if c in b'"|':
                pass
            elif text.startswith(b"#C(", i):
                i = text.index(b")", i) + 1
            elif c == 35:
                i += 3
                stack[-1].append(text[j:i])
                continue
            while i < n and text[i] not in b" \n();":
                if text[i] in b'"|':
                    close, i = text[i], i + 1
                    while text[i] != close:
                        i += 2 if text[i] == 92 else 1
                elif text.startswith(b"::", i):
                    qualified, i = True, i + 1
                i += 1
            atom = text[j:i]
            if not (qualified or atom[:1] in (b'"', b"#") or
                    (len(stack) > 1 and atom == b".") or is_number(atom)):
                if atom[:1] != b"|" and (atom.strip(b".") == b"" or (
                        any(48 <= d <= 57 for d in atom) and atom[:1] in b"0123456789+-.^_")):
                    raise ValueError("a run of plain characters like a number: %r" % atom)
                if current is None:
                    raise ValueError("a symbol without its package, and no current package: %r" % atom)
                name = decode(atom)
                atom = packages[current][1].get(name, part_text(current) + b"::" + part_text(name))
            stack[-1].append(atom)


def is_number(atom):
    try:
        whole, _, below = atom.partition(b"/")
        value = Fraction(int(whole), int(below) if below else 1)
    except (ValueError, ZeroDivisionError):
        return False
    return str(value).encode("ascii") == atom


def write(datum):
    if isinstance(datum, list):
        return b"(" + b" ".join(write(item) for item in datum) + b")"
    return datum


def acl2_values():
    package_table = reader.initial()
    ground = reader.forms(Path("spec/ground.txt").read_bytes(), package_table)
    declared = {name: (hidden, {key: reader.write(item) for key, item in imports.items()})
                for name, (hidden, imports) in package_table.items()}
    ground = reader.ground_records(ground)
    primitives = {
        reader.write(data[0]) for word, data in ground
        if word == b"primitive"
    }
    values, refusals, found = [], [], set()
    packages = b""
    for word, data in forms(Path("checks/expected/facts.txt").read_bytes(), declared):
        if word == b"package" and data[0] == b'"BM-P4"':
            packages += form(b"defpkg", data[0], quote(write(data[1]))) + b"\n"
        if word in (b"value", b"no-value"):
            call = data[0]
            if isinstance(call, list) and call[0] in primitives:
                found.add(call[0])
                if word == b"value":
                    values.append((write(call), write(data[1])))
                else:
                    refusals.append(write(call))
    if found != primitives or not packages:
        raise RuntimeError("ACL2 data do not cover every primitive and its package prerequisites")
    return values, refusals, packages


def numeric_values():
    rng = random.Random(271828)
    values = []

    def datum(n):
        return str(n).encode("ascii")

    def record(fn, *arguments, result):
        values.append((form(fn, *map(quote, arguments)), result))

    def rational(bits):
        return Fraction(rng.getrandbits(bits) * rng.choice((-1, 1)), rng.getrandbits(bits) + 1)

    for index in range(256):
        bits = (8, 25, 53, 91, 256, 733, 1019, 2048)[index % 8]
        a, b, c, d = [rational(bits) for _ in range(4)]
        if index % 4 == 0:
            a, c = Fraction(a.numerator), Fraction(c.numerator)
        if index % 7 == 0:
            b = Fraction(0)
        if index % 11 == 0:
            c, d = a, -b
        left, right = number((a, b)), number((c, d))
        norm = a * a + b * b
        record(ACL2 + b"BINARY-+", left, right, result=number((a + c, b + d)))
        record(ACL2 + b"BINARY-*", left, right, result=number((a * c - b * d, a * d + b * c)))
        record(ACL2 + b"UNARY--", left, result=number((-a, -b)))
        record(ACL2 + b"UNARY-/", left, result=number((a / norm, -b / norm)) if norm else b"0")
        record(CL + b"<", left, right, result=T if (a, b) < (c, d) else NIL)
        record(CL + b"<", left, number((a, d)), result=T if b < d else NIL)
        record(CL + b"NUMERATOR", datum(a), result=datum(a.numerator))
        record(CL + b"DENOMINATOR", datum(a), result=datum(a.denominator))
        record(CL + b"REALPART", left, result=datum(a))
        record(CL + b"IMAGPART", left, result=datum(b))
        record(CL + b"COMPLEX", datum(c), datum(d), result=right)
        record(CL + b"EQUAL", left, right, result=T if (a, b) == (c, d) else NIL)
        record(CL + b"INTEGERP", datum(a), result=T if a.denominator == 1 else NIL)
        record(ACL2 + b"COMPLEX-RATIONALP", left, result=T if b else NIL)
    return values


def check(engine, directory, packages, values, expected):
    library, statements, proofs = (Path(directory, name) for name in ("library", "statements", "proofs"))
    library.write_bytes(packages)
    with statements.open("wb") as book, proofs.open("wb") as proof:
        for index, (term, value) in enumerate(values):
            name = ACL2 + b"ORACLE-" + str(index).encode("ascii")
            book.write(form(b"defthm", name, form(CL + b"EQUAL", term, quote(value)),
                            b"KEYWORD::RULE-CLASSES", NIL) + b"\n")
            proof.write(form(b"theorem", name) + b"\n" + form(b"compute", term) + b"\n(qed)\n")
    result = subprocess.check_output(["sh", "checker-js/check.sh", library, statements, proofs, engine])
    if result.splitlines()[0] != expected:
        sys.stderr.buffer.write(result)
        raise SystemExit(1)


def main():
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 checker-js/oracle.py [ENGINE]")
    engine = sys.argv[1] if len(sys.argv) == 2 else "node"
    acl2, refusals, packages = acl2_values()
    numeric = numeric_values()
    # Temporary files go under build/, or under BOYMOO_SCRATCH, which the
    # commit suite (suite/README.md) sets.
    base = os.environ.get("BOYMOO_SCRATCH") or "build"
    Path(base).mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="checker-js-oracle-", dir=base) as directory:
        check(engine, directory, packages, acl2, b"accepted")
        for term in refusals:
            check(engine, directory, packages, [(term, NIL)], b"rejected proofs 2")
        check(engine, directory, b"", numeric, b"accepted")
    print("all oracle tests passed (%d ACL2 values, %d ACL2 refusals, %d numeric values)" %
          (len(acl2), len(refusals), len(numeric)))


if __name__ == "__main__":
    main()
