"""Check compiler output and, with --run, compare compiled executions."""

import argparse
import re
import runpy
import subprocess as sp
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINE, RUNNERS, TARGETS, executable, for_host  # noqa: E402
from programs import COUNT  # noqa: E402

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("modules", nargs="*", type=Path)
parser.add_argument("--run", action="store_true", help="run the executables of every target that runs here, and native code")
parser.add_argument("--reference", action="store_true", help="run the reference VM and native code")
parser.add_argument("--c", action="store_true", help="with --run, also run the machines in C and C++")
parser.add_argument("--modules-only", action="store_true", help="check only the supplied compiler outputs")
options = parser.parse_args()
if options.c and not (options.run and MACHINE == "x64"):
    parser.error("--c needs --run and x86-64 Linux")
out = Path("build/vm/compiler-tests")
out.mkdir(parents=True, exist_ok=True)
programs, cases = [], 0
if options.c:
    sp.run(["c++", "-std=c++17", "-O2", "-Ivm", "vm/reference/vm.cpp", "-l:libgmp.so.10",
            "-o", out / "machine"], check=True, timeout=120)
unary = set("""mov numberp neg recip car cdr charcode characterp codechar
               complexp consp denominator imagpart integerp numerator imports
               witness rationalp realpart stringp symbolname symbolpackage
               symbolp length zp join""".split())
binary = set("badatom mul add lt complex coerce cons equal intern ash xor char nth append stringlt".split())

CL, ACL = "COMMON-LISP::", "ACL2::"
# The functions with an instruction, and its name. First those of Common Lisp
# that have the name of the instruction.
ops = {CL + op.upper(): op for op in (
    "car cdr characterp complex coerce cons consp denominator equal imagpart "
    "integerp numerator rationalp realpart stringp symbolp ash length char subseq nth"
).split()}
ops.update({CL + op: "equal" for op in "EQ EQL =".split()})
# KC-PRIMITIVE expands these four.
ops.update({CL + op: "atom" for op in ("ATOM", "ENDP")})
ops.update({CL + op: "not" for op in ("NOT", "NULL")})
for prefix, group in [
    (CL, "CHAR-CODE charcode CODE-CHAR codechar SYMBOL-NAME symbolname < lt STRING< stringlt"),
    (ACL, "ACL2-NUMBERP numberp BAD-ATOM<= badatom BINARY-* mul BINARY-+ add "
          "UNARY-- neg UNARY-/ recip COMPLEX-RATIONALP complexp "
          "INTERN-IN-PACKAGE-OF-SYMBOL intern PKG-IMPORTS imports "
          "PKG-WITNESS witness SYMBOL-PACKAGE-NAME symbolpackage "
          "BINARY-LOGXOR xor ZP zp MV-NTH nth STRING-APPEND append STRING-APPEND-LST join")
]:
    words = iter(group.split())
    for name in words:
        ops[prefix + name] = next(words)


def check_selector():
    """Compare the parsed proof model with the startup function it represents."""
    core = runpy.run_path("vm/tools/core.py")
    for path in (Path("spec/ground.txt"), Path("bootstrap/startup-library.lisp"),
                 Path("vm/lowering/predicates.statements")):
        core["read"](path.read_bytes().decode("latin1"))

    def rename(term):
        if isinstance(term, tuple):
            return tuple(map(rename, term))
        return "COMMON-LISP::NTH" if term == "ACL2::KP-SELECT" else term

    definitions = core["defs"]
    assert rename(definitions["ACL2::KP-SELECT"]) == definitions["COMMON-LISP::NTH"]
    print("selector definition ok")


def check_ops():
    """Check every table entry after the Light translator expands the constant."""
    src = Path("vm/compiler")
    books = ("reader", "data", "lower", "module")
    light = b"".join((src / (book + ".lisp")).read_bytes() for book in books)
    translator = "build/light-to-native/light-to-core.native"
    program = sp.check_output([translator], input=light, timeout=30)
    core = runpy.run_path("vm/tools/core.py")
    core["read"](Path("spec/ground.txt").read_text(encoding="latin1"))
    core["read"](program.decode("latin1"))
    params, (cdr, (lookup, var, (quote, rows))) = core["defs"]["ACL2::KC-OP"]
    assert params == (var,)
    assert (cdr, lookup, quote) == ("COMMON-LISP::CDR", "ACL2::ASSOC-EQUAL", "COMMON-LISP::QUOTE")
    decode = core["unescape"]
    actual = {decode(sym): decode(op) for sym, dot, op in rows if dot == "."}
    assert len(rows) == len(ops) and actual == ops
    print(len(rows), "qualified primitive names and operations matched")


def check(data):
    """Check pool and queue invariants, exact frame widths and definite assignment."""
    lines = iter(row.split() for row in data.decode("ascii").splitlines())
    header = next(lines)
    assert header[:2] == ["kestrel", "1"]
    nc, np, nf = map(int, header[2:])
    assert nc >= 2 and next(lines) == ["nil"] and next(lines) == ["t"]
    tags = ["nil", "t"]
    records = set()
    for i in range(2, nc):
        tag, *args = next(lines)
        row = (tag, *args)
        assert row not in records
        records.add(row)
        if tag in {"cons", "frac", "complex"}:
            assert len(args) == 2 and all(0 <= int(k) < i for k in args)
            if tag == "frac":
                assert all(tags[int(k)] == "int" for k in args)
            if tag == "complex":
                assert all(tags[int(k)] in {"int", "frac"} for k in args)
        elif tag == "char":
            assert len(args) == 1 and 0 <= int(args[0]) < 256
        elif tag == "int":
            assert len(args) == 1 and re.fullmatch("0|-?[1-9][0-9]*", args[0])
        else:
            assert tag in {"str", "sym"} and len(args) == (1 if tag == "str" else 2)
            assert all(v == "-" or (len(v) % 2 == 0 and re.fullmatch("[0-9a-f]+", v)) for v in args)
        tags.append(tag)
    for i in range(np):
        tag, name, hidden, imports = next(lines)
        assert tag == "pkg" and hidden in ("0", "1") and 0 <= int(imports) < nc
    functions = []
    for i in range(nf):
        tag, a, r, n = next(lines)
        assert tag == "fn" and int(n) > 0 and 0 <= int(a) <= int(r)
        functions.append((int(a), int(r), [next(lines) for _ in range(int(n))]))
    assert next(lines, None) is None and functions[0][0] == 1
    next_id = 1
    uses_packages = False
    for a, r, code in functions:
        width = a
        incoming = {0: set(range(a))}
        for pc, (op, *args) in enumerate(code):
            uses_packages |= op in {"intern", "imports", "witness", "symbolpackage"}
            x = list(map(int, args))
            prior = width
            dst = None
            successors = [pc + 1]
            if op == "brnil":
                successors.append(x.pop())
                assert len(x) == 1
            elif op == "jmp":
                successors = [x.pop()]
                assert not x
            elif op in ("ret", "trap"):
                assert len(x) == (op == "ret")
                successors.clear()
            else:
                if op != "tail":
                    dst = x.pop(0)
                    assert 0 <= dst < r
                    width = max(width, dst + 1)
                if op in ("tail", "call"):
                    f = x.pop(0)
                    assert 0 <= f < nf and functions[f][0] == len(x)
                    assert f <= next_id
                    if f == next_id:
                        next_id += 1
                    if op == "tail":
                        successors.clear()
                else:
                    assert op in unary or op in binary or op == "subseq"
                    assert len(x) == (1 if op in unary else 2 if op in binary else 3)
                    if op == "mov":
                        assert dst != x[0]
            # A source must fit the width before this row writes its result.
            assert all(-nc <= s < prior for s in x), (op, x, prior, r)
            for k in successors:
                assert pc < k < len(code)
            if pc in incoming:
                assigned = incoming[pc].copy()
                assert all(s < 0 or s in assigned for s in x)
                if dst is not None:
                    assigned.add(dst)
                for k in successors:
                    incoming.setdefault(k, assigned.copy()).intersection_update(assigned)
        assert r == width
    assert next_id == nf and uses_packages == bool(np)


def compare(name, source, expected, arg=b"", trap=False, extra=(), costs=None):
    """A missing expected string denotes refusal."""
    global cases
    program = source.encode("latin1")
    module = sp.check_output(["sh", "vm/compile.sh", "--core"], input=program, timeout=30)
    check(module)
    # Other tests read these programs and modules (vm/README.md, "Tests").
    path = out / (name + ".vm")
    path.write_bytes(module)
    path.with_suffix(".core").write_bytes(program)
    programs.append(name)
    cases += 1 + len(extra)
    if trap:
        assert b"\ntrap\n" in module
    if options.run or options.reference:
        native = out / (name + ".native")
        target = for_host(b"\n(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)\n")
        native.write_bytes(sp.check_output(["build/compiler/compiler-2"],
                                           input=program + target, timeout=60))
        native.chmod(0o700)
        commands = [(None, [native])]
        if options.reference:
            commands.append((b"reference", ["sh", "vm/reference/run.sh", path]))
        if options.run:
            for target, runner in RUNNERS.items():
                binary = out / (name + "." + target)
                executable(target, path, binary)
                commands.append((target.encode(), [*runner, binary]))
        if options.c:
            # The second script compiles a large module in batches.
            script = "vm/fast.sh" if len(module) < 100000 else "vm/large.sh"
            sp.run(["sh", script, path, out / (name + ".c.native")], timeout=120, check=True)
            commands += [(b"fast", [out / (name + ".c.native")]),
                         (b"reference", [out / "machine", path])]
        for data, answer in ((arg, expected), *extra):
            counts = []
            for machine, cmd in commands:
                result = sp.run(cmd, input=data, capture_output=True, timeout=60)
                assert result.returncode == int(answer is None), (name, cmd, result)
                assert result.stdout == (answer or b""), (name, cmd, result)
                if machine:
                    label, time, steps, space, peak = result.stderr.split()
                    assert (label, time, space) == (machine, b"instructions", b"peak-bytes")
                    assert result.stderr == b" ".join((machine, time, steps, space, peak)) + b"\n"
                    counts.append((int(steps), int(peak)))
            assert counts[:-1] == counts[1:], (name, counts)
            if costs is not None:
                assert counts[0] == costs[data], (name, data, counts, costs[data])
            if extra:
                steps, peak = counts[0]
                case = data if len(data) <= 3 else data[:1]
                print(name, case.decode("ascii"), "instructions", steps, "peak-bytes", peak)
    print(name, "ok")


def main(body, declarations=""):
    return ('(in-package "ACL2")\n' + declarations + '\n(defun K-ENTRY (X) ' + body +
            ')\n(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE K-ENTRY))\n')


def reader_bytes():
    """Require the same sequence of bytes from three different Core spellings."""
    octets = bytes(range(256))
    text = octets.decode("latin1")
    literal = text.replace("\\", "\\\\").replace('"', '\\"')
    barred = text.replace("\\", "\\\\").replace("|", "\\|")
    chars = " \n".join("#\\" + c for c in text)
    plain = "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-+*/<=>!?$%&_^~.@"
    source = main(f"""(IF (EQUAL (SYMBOL-NAME (QUOTE; A comment ends the plain part.
             {plain})) (QUOTE "{plain}"))
    (IF (EQUAL (SYMBOL-NAME (QUOTE ACL2::|{barred}|)) (QUOTE "{literal}"))
        (|numberp| (COERCE (QUOTE ({chars})) (QUOTE STRING)))
      X)
  X)""", "(defun |numberp| (X) X)")
    compare("reader-bytes", source, octets)


def projections():
    """Test every projection with an independent operand kind at each position."""
    definitions = []
    answers = []
    values = "(QUOTE NIL)"
    for i, (a, b, c, pos) in enumerate(product(range(3), repeat=4)):
        # All names have the same suffix, so the hash selects one bucket.
        name = f"K-{i}-SELECT-ARGUMENT"
        args = []
        for var, kind in zip("ABC", (a, b, c)):
            args.append((var, f'(QUOTE "{var.lower()}")',
                         f"(IF (STRINGP {var}) (CAR (CONS {var} X)) (K-UNKNOWN X))")[kind])
        selected = "CAB"[pos]
        body = f"((LAMBDA (C A B) {selected}) " + " ".join(args) + ")"
        definitions.append(f"(defun {name} (A B C X) (CHAR {body} (QUOTE 0)))")
        call = f'({name} (QUOTE "A") (QUOTE "B") (QUOTE "C") X)'
        values = f"(CONS {call} {values})"
        answers.append(("abc" if (a, b, c)[pos] == 1 else "ABC")[pos])
    return (main(f"(COERCE {values} (QUOTE STRING))", "\n".join(definitions)),
            "".join(reversed(answers)).encode())


def mixed_bindings():
    """Exercise all triples of six operand forms under three independent tests."""
    helpers = [
        "(defun K-PICK (P U V) (IF P U V))",
        "(defun K-PAIR (P U V) (IF P (MV V U) (MV U V)))",
        "(defun K-PACK (A B C TAIL) (CONS A (CONS B (CONS C TAIL))))",
    ]
    masks = list(product((False, True), repeat=3))
    answers = dict.fromkeys(masks, "")
    tail = "(QUOTE NIL)"
    for n, kinds in enumerate(product(range(6), repeat=3)):
        args = []
        for u, v, p, q, k in zip("ABC", "BCA", "PQR", "QRP", kinds):
            literal = f"(QUOTE #\\{u.lower()})"
            call = f"(K-PICK {p} {u} {v})"
            args.append((u, literal, call, f"(IF {p} {literal} {call})",
                         f"((LAMBDA ({v} {u} {p}) (IF {p} {u} {v})) {u} (CAR (CONS {v} {u})) {p})",
                         f"(MV-LET ({v} {u}) (K-PAIR {p} {u} {v}) (IF {q} {v} {u}))")[k])
        helpers.append(f"""(defun K-SCOPE-{n} (A B C P Q R TAIL)
  (DECLARE (IGNORABLE A B C P Q R))
  ((LAMBDA (C A B P TAIL)
     (IF P (K-PACK A B C TAIL) (CDR (CONS P (K-PACK B C A TAIL)))))
   {" ".join(args)} P TAIL))""")
        tail = f"(K-SCOPE-{n} (QUOTE #\\A) (QUOTE #\\B) (QUOTE #\\C) P Q R {tail})"
        for bits in masks:
            chars = ""
            for i, (x, y, k) in enumerate(zip("ABC", "BCA", kinds)):
                p, q = bits[i], bits[(i + 1) % 3]
                chars += (x, x.lower(), x if p else y, x.lower() if p else y,
                          y if p else x, y if p == q else x)[k]
            # The lambda binds C, A, B and returns A B C or B C A.
            offset = 1 if bits[0] else 2
            answers[bits] = chars[offset:] + chars[:offset] + answers[bits]
    helpers.append(f"(defun K-ALL (P Q R) (COERCE {tail} (QUOTE STRING)))")
    tests = " ".join(f"(EQUAL (CHAR X (QUOTE {i})) (QUOTE #\\1))" for i in range(3))
    source = main(f"(K-ALL {tests})", "\n".join(helpers))
    cases = [(bytes(48 + b for b in bits), answer.encode()) for bits, answer in answers.items()]
    arg, expected = cases[0]
    # Each form appears 36 times per position. See COMPILER.md for
    # instruction paths and the allocation at the final COERCE.
    costs = {}
    for data, _ in cases:
        p, q, r = (b - 48 for b in data)
        steps = 9 + 216 * (10 - 3 * p) + 36 * (69 + p + q + r)
        peak = 16 + 48 + 16 * (324 + 216 * (4 - p)) + 656
        costs[data] = steps, peak
    compare("bindings", source, expected, arg, extra=cases[1:], costs=costs)


def string_functions():
    """Join and compare every pair of strings and other values, X first."""
    values = [('""', b""), ('"a"', b"a"), ('"ab"', b"ab"), ('"' + literal + '"', octets),
              ('"abcdefgh"', b"abcdefgh"), ('"abcdefg\xff"', b"abcdefg\xff"), ('"\0"', b"\0")]
    values += [(x, b"") for x in ("NIL", "T", "K-ENTRY", "7", "-1/2", "#C(1 2)", str(2**70), "#\\a",
                                  '("a" 5 ("b") "c" . "d")')]
    source = main("(K-ALL (CONS X (QUOTE (" + " ".join(x for x, _ in values) + "))))", """
(defun K-PLACE (I) (IF I (COERCE (CONS (CODE-CHAR I) (QUOTE NIL)) (QUOTE STRING)) (QUOTE "-")))
(defun K-PAIRS (A BS)
  (IF (CONSP BS)
      (CONS (STRING-APPEND A (CAR BS))
            (CONS (K-PLACE (STRING< A (CAR BS))) (K-PAIRS A (CDR BS))))
    (QUOTE NIL)))
(defun K-ROWS (AS BS)
  (IF (CONSP AS)
      (CONS (STRING-APPEND-LST (CAR AS))
            (CONS (STRING-APPEND-LST (K-PAIRS (CAR AS) BS)) (K-ROWS (CDR AS) BS)))
    (QUOTE "an atom ends the list")))
(defun K-ALL (XS) (STRING-APPEND (STRING-APPEND-LST XS) (STRING-APPEND-LST (K-ROWS XS XS))))""")

    def answer(data):
        texts = [data] + [s for _, s in values]
        rows = []
        for i, a in enumerate(texts):
            rows.append(b"ac" if i == len(values) else b"")
            for b in texts:
                place = next((k for k in range(len(b)) if a[k:k+1] != b[k:k+1]), None) if a < b else None
                rows += [a + b, b"-" if place is None else bytes([place])]
        return b"".join(texts + rows)

    compare("strings", source, answer(b"abcdefgh"), b"abcdefgh",
            extra=[(data, answer(data)) for data in (b"", b"ab")])


if options.modules:
    for path in options.modules:
        check(path.read_bytes())
    print(len(options.modules), "supplied modules checked")
if options.modules_only:
    if not options.modules or options.run or options.reference:
        parser.error("--modules-only requires module paths and no other options")
    raise SystemExit

# The list of names is written at the end, when every program has passed.
(out / "names").unlink(missing_ok=True)
check_selector()
compare("missing", "(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::K-UNKNOWN))",
        None, trap=True)
compare("alias", main('((LAMBDA (A B) (CAR (CONS B A))) (QUOTE "a") X)'), b"\0\xff", b"\0\xff")
compare("strict", main('((LAMBDA (A B) A) X (K-UNKNOWN X))'), None, trap=True)
compare("lazy", main('(IF (STRINGP X) (RETURN-LAST (QUOTE MBE1-RAW) (K-UNKNOWN X) X) (K-UNKNOWN X))'),
        b"Q", b"Q")
compare("join", main('(CONS-CHAR X)', '''
(defun CONS-CHAR (X)
  (COERCE (CONS (IF (EQUAL X (QUOTE "")) (QUOTE #\\;) (CHAR X (QUOTE 0)))
                (QUOTE (#\\( #\\) #\\  #\\\n))) (QUOTE STRING)))'''), b";() \n")
compare("dotted", main('(CDR (CAR (QUOTE ((ACL2::|A::B| . "a\\\"b\\\\c") . 3))))'), b'a"b\\c')
compare("tail", main('(K-LOOP (QUOTE 3) X (QUOTE "b"))', '''
(defun K-LOOP (N A B)
  (IF (ZP N) A (K-LOOP (BINARY-+ N (QUOTE -1)) B A)))'''), b"b", b"a")
compare("numbers", main('''(IF (EQUAL (BINARY-* (QUOTE #C(1/2 -1/3)) (QUOTE 6))
                                  (QUOTE #C(3 -2)))
  (IF (EQUAL (BINARY-+ (QUOTE 18446744073709551616) (QUOTE -1))
             (QUOTE 18446744073709551615)) X (QUOTE "small")) (QUOTE "rational"))'''),
        b"number", b"number")
compare("imports", main('''(SYMBOL-PACKAGE-NAME
  (INTERN-IN-PACKAGE-OF-SYMBOL X (QUOTE ACL2::K-ENTRY)))'''), b"COMMON-LISP", b"CAR")
compare("many", main('''(MV-LET (Y Z) (MV X (QUOTE "unused"))
  (COMMON-LISP::DECLARE (COMMON-LISP::IGNORABLE Z)) Y)'''), b"ok", b"ok")
compare("predicates", main('''
  (IF (EQL (EQ (ENDP X) (ATOM X)) (= (CONS X X) (CONS X X)))
      (IF (NULL (NOT X)) X (QUOTE "null")) (QUOTE "unequal"))'''), b"abc", b"abc")
compare("escape", main(r'(SYMBOL-NAME (QUOTE |x;\|::\\|))'), b"x;|::\\")
compare("attachment", main('(K-F X)', '''
(encapsulate (((K-F *) => *))
 (ACL2::LOCAL (COMMON-LISP::DEFUN K-F (X) X)))
(defun K-G (X) (CAR (CONS X X)))
(defattach K-F K-G)'''), b"f", b"f")
compare("stobj", main('(IF (K-BOXP (CREATE-K-BOX)) X (QUOTE "no"))', '(defstobj K-BOX)'),
        b"box", b"box")
compare("mutual", main('(K-A (QUOTE 3) X)', '''
(mutual-recursion
 (COMMON-LISP::DEFUN K-A (N X) (IF (ZP N) X (K-B (BINARY-+ N (QUOTE -1)) X)))
 (ACL2::DEFUND K-B (N X) (IF (ZP N) X (K-A (BINARY-+ N (QUOTE -1)) X))))'''),
        b"pair", b"pair")
hidden = '(defpkg "K-OTHER" (QUOTE (COMMON-LISP::CAR)) NIL NIL T)'
compare("hidden", main('(SYMBOL-NAME (PKG-WITNESS X))', hidden), None, b"K-OTHER")
compare("opened", main('''(IF (EQUAL (PKG-IMPORTS X) (QUOTE (CAR)))
    (SYMBOL-PACKAGE-NAME (PKG-WITNESS X)) (QUOTE "imports"))''',
    hidden + '\n(defpkg "K-OTHER" (QUOTE (COMMON-LISP::CAR)))'), b"K-OTHER", b"K-OTHER")
compare("mv-list", main('''(CAR ((LAMBDA (BOYMOO-MV-LIST-DATA) BOYMOO-MV-LIST-DATA)
    (MV-LIST (QUOTE 2) (MV X X))))'''), b"two", b"two")
compare("non-string", main('(CONS X X)'), None)
octets = bytes(range(256))
literal = octets.decode("latin1").replace("\\", "\\\\").replace('"', '\\"')
compare("all-bytes", main('(CAR (CONS (QUOTE "' + literal + '") X))'), octets)
reader_bytes()
compare("projections", *projections())
mixed_bindings()
string_functions()
compare("special-name", '(in-package "ACL2")\n(defun MAIN (QUOTE) QUOTE)\n'
        '(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE MAIN))', b"Q", b"Q")
compare("entry", '(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY '
        '(COMMON-LISP::QUOTE COMMON-LISP::REVERSE))', b"cba", b"abc")

# Reuse the Core symbol program and its four input modes. All runs
# consume the same compiled module, including the two refusals.
symbols = Path("compiler/test-symbols.txt").read_bytes().decode("latin1")
symbols += '\n(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE BOYMOO-SYMBOL-TEST::MAIN))\n'
names = b"0000000a0000001@" + b"".join(b"%08d" % i for i in range(3998))
compare("symbols", symbols, b"symbols agree", b"I" + names,
        extra=((b"P", b"packages agree"), (b"H", None), (b"W", None)))

check_ops()
assert (len(set(programs)), cases) == (COUNT, 39), (len(programs), cases)
(out / "names").write_text("\n".join(programs) + "\n")
print(len(programs), "programs,", cases, "inputs")
if options.run:
    print("Built and run for", *RUNNERS)
    missing = [target for target in TARGETS if target not in RUNNERS]
    print("No command here runs programs for", *missing)
elif options.reference:
    print("Only the reference machine counted, so no counts were compared.")
