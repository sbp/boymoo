"""Compare the meaning of each primitive in the proofs with executables on small closed calls.

Run from the repository root after vm/proofs/reader/used.sh.
"""

from pathlib import Path
import re
import subprocess as sp
import sys

sys.path.insert(0, "vm/proofs/reader")
from definitions import accepted, build, compiled, frame  # noqa: E402

sys.path.insert(0, "vm/tools")
from host import RUNNERS, executable  # noqa: E402

# The arguments and expected values use Core datum syntax. None denotes
# failure to produce a value. Include calls outside the ACL2 guards.
samples = [
    ("consp", "T", "(1 . 2)"), ("characterp", "T", r"#\A"),
    ("stringp", "T", '""'), ("symbolp", "T", "NIL"),
    ("integerp", "NIL", "-5/7"), ("rationalp", "T", "-5/7"),
    ("numberp", "T", "#C(-5/7 3)"), ("complexp", "T", "#C(0 1)"),
    ("badatom", "NIL", "ACL2::X", "ACL2::X"),
    ("equal", "T", "(1 2 . 3)", "(1 2 . 3)"),
    ("lt", "T", "#C(1 -1)", "1"),
    ("add", "3/2", "T", "3/2"), ("mul", "1", "#C(0 -1)", "#C(0 1)"),
    ("complex", "#C(0 -5/7)", "NIL", "-5/7"),
    ("neg", "4611686018427387904", "-4611686018427387904"),
    ("recip", "0", "0"), ("recip", "7/5", "5/7"),
    ("numerator", "-5", "-5/7"), ("denominator", "1", "#C(0 1)"),
    ("realpart", "2/7", "#C(2/7 3)"), ("imagpart", "3", "#C(2/7 3)"),
    ("cons", "(1 . 2)", "1", "2"), ("car", "NIL", "1"),
    ("cdr", "2", "(1 . 2)"), ("charcode", "0", "T"),
    ("codechar", "#\\\x00", "256"),
    ("coerce", r"(#\a #\b)", '"ab"', "COMMON-LISP::LIST"),
    ("coerce", '"a\x00"', r"(#\a 7 . 4)", "NIL"),
    ("append", '"ab\x00cdefgh"', '"ab\x00"', '"cdefgh"'),
    ("append", '"L"', '"L"', r"(#\a . 7)"),
    ("append", '"R"', "T", '"R"'), ("append", '""', "7", "NIL"),
    ("join", '""', '"atom"'), ("join", '""', "NIL"),
    ("join", '"a\x00bcdefgh"', '("a" 7 "\x00" ("nested") "" "bcdefgh" . "tail")'),
    ("stringlt", "0", "7", '"a"'), ("stringlt", "NIL", '"a"', "NIL"),
    ("stringlt", "NIL", r"(#\A)", "T"), ("stringlt", "NIL", '""', '""'),
    ("stringlt", "2", '"ab"', '"abc"'), ("stringlt", "NIL", '"abc"', '"ab"'),
    ("stringlt", "NIL", '"equal"', '"equal"'),
    ("stringlt", "1", '"\x00\x7f"', '"\x00\x80"'),
    ("stringlt", "NIL", '"a\xff"', '"a\x00"'),
    ("symbolname", '"CAR"', "COMMON-LISP::CAR"),
    ("symbolpackage", '"COMMON-LISP"', "NIL"), ("symbolpackage", '""', "2"),
    ("intern", "COMMON-LISP::CAR", '"CAR"', "KQP-OPEN::X"),
    ("intern", "KQP-OPEN::Y", '"Y"', "KQP-OPEN::X"),
    ("intern", "NIL", "NIL", "ACL2::X"),
    ("imports", "(COMMON-LISP::CAR COMMON-LISP::CDR)", '"KQP-OPEN"'),
    ("imports", "NIL", "3"),
    ("witness", "KQP-OPEN::ACL2-PKG-WITNESS", '"KQP-OPEN"'),
    ("witness", "ACL2::ACL2-PKG-WITNESS", "NIL"),
    ("zp", "T", "5/2"), ("ash", "-3", "-5", "-1"),
    ("ash", "0", '"x"', "2"), ("xor", "-6", "5", "-1"),
    ("xor", "-4", "-4", "T"), ("length", "2", "(1 2 . 3)"),
    ("char", r"#\a", '"ab"', "-4"), ("char", "NIL", '"ab"', "2"),
    ("nth", "9", "2/3", "(9 . 4)"),
    ("subseq", '"b\x00\x00"', '"ab"', "1", "4"),
    ("subseq", "(9 NIL NIL)", "(9 . 4)", "-1", "2"),
    ("subseq", '"b"', '"ab"', "1", "NIL"),
    ("imports", None, '"KQP-HIDDEN"'), ("witness", None, '"KQP-HIDDEN"'),
    ("imports", None, '"KQP-ABSENT"'), ("witness", None, '""'),
]

book = Path("build/vm/reader/used")
out = Path("build/vm/answers/probes")
out.mkdir(parents=True, exist_ok=True)

decl = """
(defpkg "KQP-OPEN" (COMMON-LISP::QUOTE (COMMON-LISP::CAR COMMON-LISP::CDR)))
(defpkg "KQP-HIDDEN" (COMMON-LISP::QUOTE COMMON-LISP::NIL)
        COMMON-LISP::NIL COMMON-LISP::NIL COMMON-LISP::T)
(in-package "ACL2")
"""


def check_equations():
    # Only the named rows queried by these examples are needed here.
    rows = '("KQP-OPEN" 0 (COMMON-LISP::CAR COMMON-LISP::CDR)) ' \
           '("KQP-HIDDEN" 1 NIL) ("COMMON-LISP" 0 NIL)'
    body = "X"
    for i, (op, expected, *args) in reversed(list(enumerate(samples))):
        key = f'("{op}" {" ".join(args)})'
        want = "(QUOTE NIL)" if expected is None else f"(CONS (QUOTE T) (QUOTE {expected}))"
        call = f"(KQA-ANSWER (QUOTE {key}) (QUOTE ({rows})))"
        body = f'(IF (EQUAL {call} {want}) {body} (QUOTE "{op} {i}"))'
    program = build(book, out / "answer", ["KQA-ANSWER"], f"(defun KCT-MAIN (X) {body})", decl)
    result = sp.check_output([program], input=b"ok", timeout=12)
    if result != b"ok":
        raise ValueError(result)
    print("Primitive equations accepted", len(samples), "cases", flush=True)


def interpreter(name, entries, value):
    """A program that gives VALUE, a result on the text and the module that it reads."""
    return build(book, out / name, entries, f"""
(defun KCT-SHOW (A)
  (IF (CONSP A) (IF (CAR A) (CDR A) (QUOTE "refusal")) (QUOTE "insufficient depth")))
(defun KCT-SAME (A B) (IF (EQUAL A B) (KCT-SHOW A) (QUOTE "different results")))
(defun KCT-MAIN (X)
  ((LAMBDA (H S TEXT) {value})
   (KCT-DEPTH X) (KCT-TEXT X) (KCT-MODULE X)))
""", decl)


def check_images():
    table = accepted(book).split("(defun KC-OP ", 1)[1].split("(defun ", 1)[0]
    names = {}
    for symbol, op in re.findall(r'\("([^"]+)" \. "([a-z]+)"\)', table):
        if symbol != "ACL2::MV-NTH":
            names.setdefault(op, symbol)
    needed = set(re.findall(r'\(EQUAL F \(QUOTE "([a-z]+)"\)\)',
                            Path("vm/proofs/answers/operations.statements").read_text()))
    if {op for op, *_ in samples} != needed or len(needed) != 41:
        raise ValueError("Incomplete coverage of the primitive table")
    # The source is evaluated in the full world. In a small one the module
    # is run too, by the interpreter of KC-CORRECT.
    source = interpreter("source", ["KCF-EVAL"], '(KCT-SHOW (KCF-EVAL H S (QUOTE "ok")))')
    replay = interpreter("replay", ["KCF-EVAL", "KCF-REPLAY"],
                         '(KCT-SAME (KCF-EVAL H S (QUOTE "ok")) (KCF-REPLAY H S (QUOTE "ok") TEXT))')
    startup = Path("spec/ground.txt").read_bytes() + Path("bootstrap/startup-library.lisp").read_bytes()
    # The equation interpreter follows every list suffix in the import
    # constants. Replay uses a small explicit document with the six
    # required imports. All standalone builds use the full startup text.
    small = b"""
(defpkg "KEYWORD" (COMMON-LISP::QUOTE COMMON-LISP::NIL))
(defpkg "COMMON-LISP" (COMMON-LISP::QUOTE COMMON-LISP::NIL))
(defpkg "ACL2" (COMMON-LISP::QUOTE (COMMON-LISP::DEFUN COMMON-LISP::EQUAL
                COMMON-LISP::IF COMMON-LISP::NIL COMMON-LISP::QUOTE COMMON-LISP::T)))
"""
    targets = RUNNERS
    success = "X"
    tests = []
    for i, (op, expected, *args) in reversed(list(enumerate(samples))):
        call = "(" + names[op] + " " + " ".join(f"(QUOTE {x})" for x in args) + ")"
        if expected is None:
            tests.append((f"refusal-{i}", f"(IF {call} X X)", True))
        else:
            success = f'(IF (EQUAL {call} (QUOTE {expected})) {success} (QUOTE "{op} {i}"))'
    tests.append(("values", success, False))
    for label, body, refusal in tests:
        core = (decl + f"(defun MAIN (X) {body})\n").encode("latin1")
        data = startup + core
        module = out / (label + ".vm")
        module.write_bytes(compiled(data))
        full = sp.check_output([source], input=frame(data, module.read_bytes()), timeout=20)
        answer = sp.check_output([replay], input=frame(small + core, compiled(small + core)), timeout=20)
        if full != answer or answer != (b"refusal" if refusal else b"ok"):
            raise ValueError((label, full[:120], answer[:120]))
        print(label, "full source, small source and IR replay agree", flush=True)
        counts = set()
        for target, runner in targets.items():
            program = out / (label + "." + target)
            executable(target, module, program)
            run = sp.run([*runner, program], capture_output=True, input=b"ok", timeout=12)
            if (run.returncode, run.stdout) != (int(refusal), b"" if refusal else b"ok"):
                raise ValueError((label, target, run.returncode, run.stdout[:100], run.stderr[:100]))
            report = re.fullmatch(target.encode() + rb" instructions (\d+) peak-bytes (\d+)\n", run.stderr)
            if not report:
                raise ValueError(run.stderr)
            counts.add(tuple(map(int, report.groups())))
        # The input costs 16 bytes and a two-register frame costs 32.
        # The success path uses three instructions per test and one return.
        # Its allocations are numeric values, cons and coercions, symbols
        # and witnesses, the strings and the subsequences. No collection is due.
        numeric = 24 + 48 + 16 + 24
        pairs = 16 + 32 + 16
        symbols = 2 * 24 + 2 * 24
        appends = 24 + 16 + 16 + 8
        joins = 8 + 8 + 24
        subsequences = 16 + 48 + 16
        peak = 48 + numeric + pairs + symbols + appends + joins + subsequences
        expected = (1, 48) if refusal else (199, peak)
        if counts != {expected}:
            raise ValueError((label, counts, expected))
        print(label, "ok on", *targets, *counts.pop(), flush=True)


if __name__ == "__main__":
    check_equations()
    check_images()
