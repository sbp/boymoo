"""Exercise the published Core primitive cases on compiled programs.

Run from the repository root.
The repository's Python reader supplies the data, including byte-valued
characters in the recorded answers. The test never invokes ACL2.
"""

import argparse
from pathlib import Path
import re
import subprocess as sp
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--reference-only", action="store_true",
                    help="compare only the Light interpreter and native code")
options = parser.parse_args()
sys.path.insert(0, "checks")
import reader

sys.path.insert(0, "vm/tools")
from host import MACHINE, for_host  # noqa: E402

out = Path("build/vm/primitive-tests")
out.mkdir(parents=True, exist_ok=True)
packages = reader.packages_of(Path("spec/ground.txt").read_bytes())
facts = reader.forms(Path("checks/expected/facts.txt").read_bytes(), packages)
values, refusals, names = [], [], set()
for category, args in facts:
    if category == b"package" and args[0] == ("str", b"BM-P4"):
        imports = reader.write(args[1])
    if category in (b"value", b"no-value"):
        names.add(reader.write(args[0][0]))
        term = reader.write(args[0])
        if category == b"value":
            values.append((term, reader.write(args[1])))
        else:
            refusals.append(term)

if (len(names), len(values), len(refusals)) != (32, 153, 4):
    raise SystemExit("Unexpected primitive case inventory.")


# The extra operations in the module have logical completions too.
# These cover the distinction between skipping and taking in SUBSEQ,
# which fixes a difference only after exact subtraction.
def apply_to_literals(op, *args):
    return b"(" + op + b"".join(b" (QUOTE " + x + b")" for x in args) + b")"


def additional():
    nil, truth = b"NIL", b"T"
    for index in (b"-1", b"0", b"1/2", b"#C(2 3)", b'"index"'):
        yield apply_to_literals(b"ZP", index), truth
        yield apply_to_literals(b"CHAR", b'"ab"', index), b"#\\a"
        yield apply_to_literals(b"NTH", index, b"(42 . 3)"), b"42"
        yield apply_to_literals(b"MV-NTH", index, b"(42 . 3)"), b"42"
    for index in (b"2", b"5", b"100"):
        yield apply_to_literals(b"ZP", index), nil
        yield apply_to_literals(b"NTH", index, b"(42 5 . 3)"), nil
        yield apply_to_literals(b"MV-NTH", index, b"(42 5 . 3)"), nil
    yield apply_to_literals(b"LENGTH", b"(1 2 . 3)"), b"2"
    yield apply_to_literals(b"LENGTH", b'"x\x00\xff"'), b"3"
    yield apply_to_literals(b"LENGTH", b"#C(1 2)"), b"0"
    yield apply_to_literals(b"CHAR", b'"ab"', b"18446744073709551616"), nil
    yield apply_to_literals(b"CHAR", b"(1 2)", b"1"), nil
    for start, end, result in (
        (b"-1", b"3", b"ab\0\0"),
        (b"0", nil, b"ab"),
        (b"2", b"0", b""),
        (b"1/2", b"5/2", b"ab"),
        (b"#C(1 2)", b"#C(2 2)", b"a"),
        (b"#C(1 2)", b"2", b""),
        (b'"n"', b"3", b"ab\0"),
        (b"18446744073709551616", b"18446744073709551618", b"\0\0"),
    ):
        yield apply_to_literals(b"SUBSEQ", b'"ab"', start, end), b'"' + result + b'"'
    yield apply_to_literals(b"SUBSEQ", b"(8 9 . 5)", b"1", b"4"), b"(9 NIL NIL)"
    yield apply_to_literals(b"SUBSEQ", b"3", b"-2", nil), b"(NIL NIL)"
    yield apply_to_literals(b"ASH", b"-3", b"-1"), b"-2"
    yield apply_to_literals(b"ASH", b"9", b"1/2"), b"9"
    yield apply_to_literals(b"ASH", b"#C(2 1)", b"3"), b"0"
    yield apply_to_literals(b"BINARY-LOGXOR", b"-1", b"9223372036854775808"), b"-9223372036854775809"
    yield apply_to_literals(b"BINARY-LOGXOR", b"1/2", b"3"), b"3"
    texts = (b"", b"\0", b"ab", b"abcdefgh", b"abcdefg\x7f", b"abcdefg\xff")
    odd = (nil, b"(97 98)", b"#\\a", b"A", b"97", b"1/2")
    literals = [(b'"' + s + b'"', s) for s in texts] + [(x, b"") for x in odd]
    for x, s in literals:
        for y, t in literals:
            yield apply_to_literals(b"STRING-APPEND", x, y), b'"' + s + t + b'"'
            place = next(i for i in range(len(t)) if s[i:i+1] != t[i:i+1]) if s < t else None
            yield apply_to_literals(b"STRING<", x, y), nil if place is None else b"%d" % place
        yield apply_to_literals(b"STRING-APPEND-LST", x), b'""'
    for end in (b"", b' . "z"', b" . 5"):
        yield (apply_to_literals(b"STRING-APPEND-LST", b"(" + b" ".join(x for x, _ in literals) + end + b")"),
               b'"' + b"".join(texts) + b'"')


recorded = len(values)
values.extend(additional())


def select(test, yes, no):
    return b"(IF " + test + b" " + yes + b" " + no + b")"


def match(term, answer):
    return b"(EQUAL " + term + b" (QUOTE " + answer + b"))"


# Report the number of the first call with a different value. Reach
# each refused call through its own input. If that call returns any
# value, both branches return strings and the test fails.
body = b'(QUOTE "ok")'
for i, (term, answer) in reversed(list(enumerate(values, 1))):
    number = str(i).encode()
    body = select(match(term, answer), body, b'(QUOTE "' + number + b'")')
requests = [(b"", 0, b"ok")]
for i, term in enumerate(refusals, 1):
    key = str(i).encode()
    body = select(match(b"INPUT", b'"' + key + b'"'),
                  select(term, b'(QUOTE "true")', b'(QUOTE "false")'), body)
    requests.append((key, 1, b""))

source = (b'(defpkg "BM-P4" (COMMON-LISP::QUOTE ' + imports + b'))\n'
          b'(in-package "ACL2")\n'
          b'(defun K-PRIMITIVES (INPUT) ' + body + b')\n'
          b'(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE K-PRIMITIVES))\n')
(out / "program.core").write_bytes(source)
module, native = (out / n for n in ("program.vm", "native"))
module.write_bytes(sp.check_output(["sh", "vm/compile.sh", "--core"],
                                   input=source, timeout=120))
target = for_host(b"(table BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)\n")
native.write_bytes(sp.check_output(["build/compiler/compiler-2"],
                                   input=source + target, timeout=120))
native.chmod(0o700)

commands = [("native", [native]), ("reference", ["sh", "vm/reference/run.sh", module])]
if MACHINE == "x64" and not options.reference_only:
    commands.append(("fast", ["sh", "vm/execute.sh", module]))
for data, status, expected in requests:
    stats = []
    for machine, command in commands:
        p = sp.run(command, input=data, capture_output=True, timeout=20)
        if (p.returncode, p.stdout) != (status, expected):
            raise SystemExit(f"{machine}, input {data!r}: status {p.returncode}, "
                             f"output {p.stdout!r}, diagnostics {p.stderr!r}")
        if machine != "native":
            record = re.fullmatch(machine.encode() + rb" instructions (\d+) peak-bytes (\d+)\n",
                                  p.stderr)
            if not record:
                raise SystemExit(f"Unexpected resource report {p.stderr!r}")
            stats.append(record.groups())
    if len(set(stats)) != 1:
        raise SystemExit(f"Resource mismatch for {data!r}: {stats!r}")
print(len(names), "primitives,", recorded, "values,", len(refusals), "refusals,",
      len(values) - recorded, "additional calls")
