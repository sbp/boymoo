"""Check compiled programs on constructed modules with independently calculated costs."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from subprocess import run
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINE, RUNNERS, executable  # noqa: E402

parser = ArgumentParser(description=__doc__)
parser.add_argument("--arithmetic", action="store_true", help="check further arithmetic cases")
parser.add_argument("--registers", action="store_true", help="check register arithmetic and shifts")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--paired", action="store_true", help="compare logs from the two diagnostic builds")
mode.add_argument("--target", choices=tuple(RUNNERS), default=MACHINE,
                  help="compile and run a standalone executable for this target")
args = parser.parse_args()
out = Path("build/vm/account/paired" if args.paired else "build/vm/fast-tests/"+args.target)
out.mkdir(parents=True, exist_ok=True)


def check(name, data, result, steps, peak, constants, functions, packages=()):
    rows = [f"kestrel 1 {len(constants)+2} {len(packages)} {len(functions)}",
            "nil", "t", *constants, *packages]
    for arity, width, body in functions:
        rows.extend([f"fn {arity} {width} {len(body)}", *body])
    image = out / (name + ".vm")
    image.write_text("\n".join(rows) + "\n")
    if args.paired:
        from account.paired import compare
        if steps <= 30000:
            compare(name, image.read_bytes(), data, result, steps, peak)
        else:
            print("Skipping", name, "above the diagnostic log limit")
        return
    machine = args.target
    program = out / (name + (".wasm" if machine == "wasm" else ""))
    executable(machine, image, program)
    runner = RUNNERS[machine]
    p = run([*runner, program], input=data, capture_output=True, timeout=120)
    counts = f"{machine} instructions {steps} peak-bytes {peak}\n".encode()
    got = (p.returncode, p.stdout, p.stderr)
    want = (int(result is None), result or b"", counts)
    if got != want:
        raise SystemExit(f"{name} {machine} gave {p.returncode}, {len(p.stdout)} bytes, "
                         f"{p.stderr!r}. Expected {want[0]}, {len(want[1])} bytes, {counts!r}.")
    print(name, steps, peak)


def numbers(name, cases, registers=False):
    constants, code = [], []
    budget = 8 + 16 + 3*8

    def parts(x):
        if isinstance(x, tuple):
            return "complex", x[0], x[1]
        if x.denominator != 1:
            return "frac", x.numerator, x.denominator

    def charge(x):
        if parts(x):
            _, a, b = parts(x)
            return 24 + charge(a) + charge(b)
        n = int(x)
        return 0 if -(1 << 62) <= n < 1 << 62 else 8 + 8*((n.bit_length()+63)//64)

    def index(x):
        if parts(x):
            tag, a, b = parts(x)
            row = f"{tag} {index(a)} {index(b)}"
        else:
            row = f"int {int(x)}"
        if row not in constants:
            constants.append(row)
        return constants.index(row) + 2

    def operand(x):
        return str(-1 - (int(x) if isinstance(x, bool) else index(x)))

    def expect(op, want, *args):
        nonlocal budget
        # A mask bit asks for that argument in its own register.
        # The result can overwrite either operand, including a shift count.
        variants = [(0, 1)]
        if registers:
            variants = [(1, 1)] if len(args) == 1 else [(1, 1), (2, 2), (3, 1), (3, 2)]
        for mask, dest in variants:
            sources = list(map(operand, args))
            for i, source in enumerate(sources):
                if mask & (1 << i):
                    code.append(f"mov {i+1} {source}")
                    sources[i] = str(i+1)
            code.extend([f"{op} {dest} " + " ".join(sources),
                         f"equal 2 {dest} " + operand(want), "brnil 2 FAIL"])
            if op in ("add", "mul", "neg", "ash", "xor", "recip", "complex"):
                budget += charge(want)

    cases(expect)
    code.extend(["ret 0", "trap"])
    body = [s.replace("FAIL", str(len(code)-1)) for s in code]
    check(name, b"", b"", len(body)-1, budget, constants, [(1, 3, body)])


def boundaries(expect):
    for x in (-2**128, -2**62-1, -2**62, -1, 0, 1, 2**62-1, 2**62, 2**64, 2**192+3):
        expect("neg", -x, x)
        expect("add", x+1, x, 1)
        expect("mul", x*x, x, x)
        expect("ash", x >> 65, x, -65)
        expect("ash", x << 57, x, 57)
        expect("xor", x ^ -17, x, -17)
        expect("recip", Q(1, x) if x else 0, x)
        expect("lt", x < 0, x, 0)
        expect("zp", x <= 0, x)
    a, b = Q(2**101 + 3, 3), Q(-13, 2**68 + 1)
    z = a, b
    expect("complex", z, a, b)
    expect("complex", a, a, 0)
    expect("neg", (-a, -b), z)
    expect("add", 2*a, z, (a, -b))
    expect("mul", a*a + b*b, z, (a, -b))
    expect("mul", (a*a - b*b, 2*a*b), z, z)
    expect("recip", (a/(a*a+b*b), -b/(a*a+b*b)), z)
    expect("lt", True, z, a)
    expect("realpart", a, z)
    expect("imagpart", b, z)
    expect("numerator", a.numerator, a)
    expect("denominator", b.denominator, b)
    expect("ash", -1, -1, -2**180)
    expect("xor", 0, z, a)
    expect("add", 3, 3, False)
    expect("complex", 0, z, True)


def arithmetic():
    # A fixed seed covers both small signed values and numbers near
    # powers of two. Each group fits below the collection threshold.
    rng = Random(21)

    def integer():
        n = rng.choice([1, 7, 31, 32, 61, 62, 63, 64, 127, 128, 191, 320, 511])
        x = rng.choice([rng.getrandbits(n), (1 << n) + rng.randint(-2, 2)])
        return x * rng.choice([-1, 1])

    def rational():
        return Q(integer() or 1, abs(integer()) or 1)

    def canonical(a, b):
        return (a, b) if b else a

    def cases(expect):
        for _ in range(12):
            x, y = integer(), integer()
            k = rng.choice([-129, -64, -63, -62, -1, 0, 1, 7, 30, 31, 32, 61, 62, 63, 64, 129])
            expect("add", x+y, x, y)
            expect("neg", -x, x)
            expect("lt", x<y, x, y)
            expect("mul", x*y, x, y)
            expect("xor", x^y, x, y)
            expect("ash", x<<k if k >= 0 else x>>-k, x, k)
            a, b, c, d = (rational() for _ in range(4))
            z, w = (a, b), (c, d)
            expect("complex", z, a, b)
            expect("neg", (-a, -b), z)
            expect("add", canonical(a+c, b+d), z, w)
            expect("mul", canonical(a*c-b*d, a*d+b*c), z, w)
            expect("recip", (a/(a*a+b*b), -b/(a*a+b*b)), z)
            expect("lt", z<w, z, w)
            expect("realpart", a, z)
            expect("imagpart", b, z)
            expect("numerator", a.numerator, a)
            expect("denominator", a.denominator, a)
            expect("add", a+c, a, c)
            expect("mul", a*c, a, c)
            expect("recip", 1/a, a)
            expect("lt", a<c, a, c)

    for i in range(10):
        numbers(f"arithmetic-{i}", cases)


def register_arithmetic():
    # The endpoints of the immediate range and both sides of each
    # machine shift limit are represented as data and as constants.
    values = (-2**128, -2**63, -2**62-1, -2**62, -2**62+1, -2, -1,
              0, 1, 2, 2**62-2, 2**62-1, 2**62, 2**64+3)
    counts = (-2**90, -129, -65, -64, -63, -62, -33, -32, -31, -1, 0,
              1, 30, 31, 32, 33, 60, 61, 62, 63, 64, 65, 127, 129)

    def edges(expect):
        for x in values:
            for k in counts:
                expect("ash", x<<k if k >= 0 else x>>-k, x, k)
            for y in values:
                expect("add", x+y, x, y)
                expect("mul", x*y, x, y)
                expect("lt", x<y, x, y)
                expect("xor", x^y, x, y)

    numbers("register-edges", edges, True)
    numbers("register-parts", boundaries, True)


def recursion():
    # The mutually recursive calls alternate two 48-byte frames.
    # A branch reaches the base case after n calls. Each suspended
    # continuation then returns the same string via its old argument slot.
    n = 150001
    def body(target):
        return (2, 4, ["zp 2 0", "brnil 2 3", "ret 1", "add 0 0 -4",
                       f"call 1 {target} 0 1", "ret 1"])
    check("recursion", b"yes", b"yes", 1 + 5*n + 3, 16 + 48*(n+1),
          [f"int {n}", "int -1"], [(1, 2, ["tail 1 -3 0"]), body(2), body(1)])


def transfers():
    # The second tail transfer swaps two sources, duplicates one and
    # clears the first invocation's nonargument register.
    body = ["brnil 3 3", "mov 4 -2", "tail 1 1 0 0 -1",
            "brnil 4 5", "trap", "equal 4 1 -3", "brnil 4 10",
            "equal 4 1 2", "brnil 4 10", "ret 0", "trap"]
    check("permutation", b"B", b"B", 11, 72, ["str 41"],
          [(1, 1, ["tail 1 -3 0 -1 -2"]), (4, 5, body)])

    # A frame of 40 registers holds two new pairs when a tail call gives
    # it up for one of a single register, or a return for its caller's.
    # Generated code makes the pairs, and nothing samples the peak but the transfer.
    wide = ["cons 1 0 0", "cons 2 1 1"]
    check("shrink-tail", b"B", b"B", 5, 16 + 8*40 + 16 + 32, [],
          [(1, 1, ["tail 1 0"]), (1, 40, [*wide, "tail 2 0"]), (1, 1, ["ret 0"])])
    check("shrink-return", b"B", b"B", 5, 24 + 16 + 8*40 + 16 + 32, [],
          [(1, 1, ["call 0 1 0", "ret 0"]), (1, 40, [*wide, "ret 0"])])

    # The suspended call's destination is the sole root for the input.
    # After seven allocations the input and the latest string survive
    # collection. The final allocation makes the peak nine mebibytes
    # plus two 32-byte frames. The return overwrites the saved root.
    m = 1 << 20
    constants = ["str -", "int 0", f"int {m-8}", f"int {7*m-8}"]
    body = (["brnil 1 3", "call 0 1 -1 -1", "ret 0"] +
            ["subseq 0 -3 -4 -5"] * 7 + ["subseq 0 -3 -4 -6", "ret -3"])
    check("suspended", bytes(m-8), b"", 14, 9*m+64, constants,
          [(1, 1, ["tail 1 0 -2"]), (2, 2, body)])


def indexing():
    # Keep the index and shift counts in registers and check both
    # directions of conversion between characters and integers.
    data = b"\0Z\xff"
    constants = ["int 2", "int 3", "int 255", "char 255",
                 "sym " + b"COMMON-LISP".hex() + " 4c495354",
                 "int 1020", "int -2"]
    code = ["mov 2 -3", "mov 4 -9", "coerce 3 0 -7"]
    for row, expected in (("stringp 1 0", -2), ("length 1 0", -4),
                          ("char 1 0 2", -6), ("nth 1 2 3", -6),
                          ("charcode 1 1", -5), ("ash 1 1 2", -8),
                          ("ash 1 1 4", -5), ("codechar 1 1", -6),
                          ("characterp 1 1", -2), ("nth 1 -4 3", -1),
                          ("char 1 0 -4", -1)):
        code += [row, f"equal 5 1 {expected}", "brnil 5 FAIL"]
    code += ["ret 0", "trap"]
    body = [s.replace("FAIL", str(len(code)-1)) for s in code]
    check("indexing", data, data, 37, 128, constants, [(1, 6, body)])


def types():
    # Test every ordered pair of distinct literal entries in registers.
    # The input also gives a second representation of the empty string.
    values = ["nil", "t", "int 0", "int 1", "int 2", f"int {-2**62}",
              f"int {2**62-1}", f"int {2**62}", f"int {-2**62-1}",
              "char 0", "char 255", "str -", "str 00", "frac 3 4",
              "complex 3 4", "cons 1 0", "sym 50 58"]
    code = []

    def expect(row, result):
        code.extend([row, f"equal 4 3 {-1-int(result)}", "brnil 4 FAIL"])

    for i, x in enumerate(values, 1):
        code.append(f"mov 1 {-i}")
        for kind, prefix in [("integerp", "int "), ("stringp", "str "),
                             ("characterp", "char "), ("consp", "cons ")]:
            expect(kind + " 3 1", x.startswith(prefix))
        expect("equal 3 1 0", x == "str -")
        for j in range(1, len(values)+1):
            code.append(f"mov 2 {-j}")
            expect("equal 3 1 2", i == j)
        if x.startswith("int "):
            n = int(x.split()[1])
            expect("lt 3 1 -8", n < 2**62)
            expect("lt 3 1 -9", n < -2**62-1)
    code += ["ret 0", "trap"]
    body = [s.replace("FAIL", str(len(code)-1)) for s in code]
    check("types", b"", b"", len(body)-1, 64, values[2:], [(1, 5, body)])


def wide():
    # The long straight-line block uses registers beyond the range of
    # a one-byte displacement and a frame with many initially empty slots.
    body = ["mov 18 -3"] + ["add 18 18 -4"] * 200
    body += ["equal 19 18 -5", "brnil 19 204", "ret 0", "trap"]
    check("wide", b"", b"", 204, 184, ["int 0", "int 1", "int 200"],
          [(1, 20, body)])


def frame_boundaries():
    # A tail call arriving at a previously filled frame must clear
    # every slot beyond its arguments. The threshold is 64 slots.
    for n in (63, 64, 65, 256):
        parent = ["call 16 1 0", "ret 16"]
        first = [f"mov {i} -2" for i in range(1, n+1)] + ["tail 2 0"]
        second = []
        for i in range(1, n+1):
            second += [f"brnil {i} {2*i}", "trap"]
        second += ["ret 0"]
        check(f"clear-{n}", b"m", b"m", 2*n+4, 192+8*n, [],
              [(1, 17, parent), (1, n+1, first), (1, n+1, second)])

    # Reverse a wide vector of tail arguments. Leave one slot fixed,
    # duplicate two arguments and overwrite both original sources.
    n = 257
    args = list(reversed(range(n)))
    args[1] = args[2]
    args[3] = args[4]
    first = [f"mov {i} {-2-i}" for i in range(1, n)]
    first += ["tail 2 " + " ".join(map(str, args))]
    second = []
    for i, a in enumerate(args[:-1]):
        second += [f"equal 321 {i} {-2-a}", "brnil 321 FAIL"]
    second += ["ret 256", "trap"]
    body = [s.replace("FAIL", str(len(second)-1)) for s in second]
    check("many-args", b"m", b"m", 2+len(first)+len(body)-1, 2632,
          [f"int {i}" for i in range(1, n)],
          [(1, 1, ["call 0 1 0", "ret 0"]), (1, n, first), (n, 322, body)])


def padding():
    # The first collection drops an input filled with nonzero bytes.
    # The second copies one cons back to the start of that space.
    # Each new zero string then has nonzero bytes in unused positions.
    m = 1 << 20
    constants = ["str -", "int 0", f"int {4*m-8}", f"int {4*m-24}"]
    code = ["subseq 0 -3 -4 -5", "subseq 0 -3 -4 -6", "cons 0 -1 -1"]
    for n in range(1, 25):
        offset = len(constants)+3
        constants += [f"int {n}", "str " + "00"*n, "str " + "00"*(n-1) + "80"]
        code += [f"subseq 1 -3 -4 {-offset}", f"equal 2 1 {-offset-1}", "brnil 2 FAIL",
                 f"equal 2 1 {-offset-2}", f"brnil 2 {len(code)+6}", "trap"]
    code += ["ret 1", "trap"]
    body = [s.replace("FAIL", str(len(code)-1)) for s in code]
    check("padding", b"\xff"*(4*m-8), bytes(24), 4+5*24, 8*m+40,
          constants, [(1, 3, body)])


def octets():
    # Exercise all possible byte values as indices, character codes,
    # input, output and members of a dynamic list.
    data = bytes(range(256))
    constants = ["sym " + b"COMMON-LISP".hex() + " 4c495354"]
    constants += [f"int {i}" for i in range(256)]
    code = ["coerce 1 0 -3"]
    for i in range(256):
        code += [f"mov 2 {-4-i}", "codechar 3 2", "char 4 0 2", "equal 5 4 3",
                 "brnil 5 FAIL", "nth 4 2 1", "charcode 4 4", "equal 5 4 2", "brnil 5 FAIL"]
    code += ["coerce 0 1 -1", "ret 0", "trap"]
    body = [s.replace("FAIL", str(len(code)-1)) for s in code]
    check("octets", data, data, len(body)-1, 64+2*264+16*256, constants, [(1, 6, body)])


def refusal():
    # The skipped instructions include a call and a refusal. A jump to
    # instruction zero loops without initializing the argument slots again.
    check("refusal", b"X", None, 13, 16 + 16 + 3*8,
          ["int 2", "int -1"],
          [(1, 3, ["tail 1 -3 0"]),
           (2, 3, ["zp 2 0", "brnil 2 5", "jmp 7", "call 0 1 0 0", "trap",
                   "add 0 0 -4", "jmp 0", "trap"])])

    # Returning any value other than a string refuses after the pop.
    check("return-cons", b"x", None, 2, 56, [],
          [(1, 1, ["cons 0 0 0", "ret 0"])])

    # A growing transfer followed by a refusal must sample the new
    # frame. Neither following instruction contributes to the count.
    check("hidden-home", b"H", None, 3, 616, ["sym 48 59"],
          [(1, 1, ["call 0 1 0", "ret 0"]),
           (1, 70, ["mov 1 -3", "symbolpackage 2 1", "cons 1 0 1", "ret 0"])],
          ["pkg 48 1 0", "pkg " + b"COMMON-LISP".hex() + " 0 0", "pkg 41434c32 0 0"])
    check("hidden-witness", b"H", None, 2, 64, [],
          [(1, 2, ["cons 1 0 0", "witness 0 0", "cons 1 1 1", "ret 0"])],
          ["pkg 48 1 0", "pkg " + b"COMMON-LISP".hex() + " 0 0", "pkg 41434c32 0 0"])


def empty_frames():
    # A call to a zero-register function can be followed by a second
    # zero-argument tail transfer. Both frames have control words.
    check("empty-frames", b"X", b"Y", 4, 56, ["str 59"],
          [(1, 1, ["call 0 1", "ret 0"]), (0, 0, ["tail 2"]), (0, 0, ["ret -3"])])


def sharing():
    # The only reference to the input crosses a shared cons and a
    # dynamic symbol. Each string costs a mebibyte. During the first
    # collection two strings and 128 bytes of graph survive. A list
    # of 16 bytes per character pushes the next peak to 18 mebibytes
    # plus the frame. Equality inspects the moved complex value.
    m = 1 << 20
    data = b"Z" * (m-8)
    constants = ["sym 50 58", f"int {2**64}", f"int {2**65}",
                 "complex 3 4", "str -", "int 0", f"int {len(data)}",
                 "sym " + b"COMMON-LISP".hex() + " " + b"LIST".hex()]
    build = ["intern 1 0 -3", "complex 2 -4 -5", "cons 3 1 2",
             "cons 3 3 3", "tail 1 3"]
    inspect = ["subseq 4 -7 -8 -9"] * 7 + [
        "car 1 0", "car 2 1", "symbolname 3 2", "coerce 4 3 -10",
        "cdr 1 0", "cdr 2 1", "equal 5 2 -6", "brnil 5 16", "ret 3", "trap"]
    check("sharing", data, data, len(build)+len(inspect)-1, 18*m+72, constants,
          [(1, 4, build), (1, 7, inspect)], ["pkg 50 0 0"])


def sequences():
    # A negative start contributes to the requested length. Two
    # fractional bounds can likewise have an integer difference.
    constants = ["int -1", "int 3", "sym " + b"COMMON-LISP".hex() + " 4c495354",
                 "int 1", "int 2", "frac 5 6", "int 11", "frac 8 6"]
    code = ["subseq 1 0 -3 -4", "coerce 2 1 -5", "subseq 2 2 -8 -10",
            "coerce 2 2 -1", "ret 2"]
    check("sequences", b"\0ZY", b"\0ZY\0\0", 5, 232, constants, [(1, 3, code)])


def padded(n):
    return 8 + (n+7)//8*8


def strings():
    # Join and compare every ordered pair of strings and of other values,
    # which count as the empty string. The answers form a list, and the
    # output is that list as one string. A last value that is no list ends
    # a list, even if it is a string. The strings differ inside a word, at
    # its end and past it, and in bytes that are negative as signed ones.
    constants = []

    def record(row):
        if row not in constants:
            constants.append(row)
        return -3 - constants.index(row)

    def text(s):
        return record("str " + (s.hex() or "-"))

    def listed(xs, end=-1):
        for x in reversed(xs):
            end = record(f"cons {-1-x} {-1-end}")
        return end

    def before(s, t):
        """The first place where S and T differ if S comes first, else None."""
        return next(i for i in range(len(t)) if s[i:i+1] != t[i:i+1]) if s < t else None

    data = b"input\0\xff"
    octets = bytes(range(256))
    static = [(text(s), s) for s in (
        b"", b"\0", b"a", b"ab", b"abcdefg", b"abcdefgh", b"abcdefgh\0", b"abcdefgi",
        b"abcdefg\xff", b"\x7f", b"\x80", b"\xff", octets, octets[:-1] + b"\0")]
    a, ab, symbol = text(b"a"), text(b"ab"), record("sym 50 58")
    two, three, large = record("int 2"), record("int 3"), record(f"int {2**80}")
    static += [(x, b"") for x in (
        -1, -2, two, large, record("char 97"), symbol, record(f"frac {-1-two} {-1-three}"),
        record(f"complex {-1-two} {-1-three}"), listed([a, ab]), listed([ab], a))]
    values = [(0, data), *static]
    # A comparison is shown by a string in a list of them.
    shown = listed([text(b"<%d>" % i) for i in range(257)])
    missing = text(b"<>")

    code, answers, steps, budget = ["mov 1 -1"], [], 1, 16 + 8*4 + padded(len(data))

    def keep(answer, register, space):
        nonlocal steps, budget
        code.append(f"cons 1 {register} 1")
        answers.append(answer)
        steps += 2
        budget += 16 + space

    for x, s in values:
        for y, t in values:
            code.append(f"append 2 {x} {y}")
            keep(s + t, 2, padded(len(s + t)))
            i = before(s, t)
            code.extend([f"stringlt 2 {x} {y}", f"mov 3 {missing}",
                         f"brnil 2 {len(code)+4}", f"nth 3 2 {shown}"])
            keep(b"<>" if i is None else b"<%d>" % i, 3, 0)
            steps += 2 + (i is not None)
    everything = b"".join(s for _, s in static)
    for x, answer in ((listed([x for x, _ in static]), everything),
                      (listed([x for x, _ in static], ab), everything),
                      (listed([listed([ab]), a, two], three), b"a"),
                      (-1, b""), (a, b""), (large, b""), (symbol, b""), (0, b"")):
        code.append(f"join 2 {x}")
        keep(answer, 2, padded(len(answer)))
    result = b"".join(reversed(answers))
    code.extend(["join 1 1", "ret 1"])
    check("strings", data, result, steps + 2, budget + padded(len(result)),
          constants, [(1, 4, code)])


def joins():
    # Join a list of a million strings, of which a collection keeps every
    # pair, and then the result and another string. The end of what is
    # joined shows the order.
    n = 10**6
    end = b"\xffend\0"
    size = 3*n + len(end)
    body = ["mov 1 -1", "mov 2 -3", "cons 1 0 1", "add 2 2 -4", "zp 3 2", "brnil 3 2",
            "join 1 1", "append 1 1 -5", "length 2 1", "equal 2 2 -6", "brnil 2 13",
            "subseq 1 1 -7 -6", "ret 1", "trap"]
    check("joins", b"\0ab", b"ab" + end, 2 + 4*n + 7, 48 + padded(3) + 16*n + padded(3*n),
          [f"int {n}", "int -1", "str " + end.hex(), f"int {size}", f"int {size-7}"],
          [(1, 4, body)])


def symbols():
    # A package imports NIL and T. Each intern of the input name
    # yields an equal but separately charged symbol.
    constants = ["sym 50 58", "str 50", "str 4e494c", "str 54",
                 "cons 1 0", "cons 0 6", "str 48"]
    packages = ["pkg 50 0 7", "pkg 48 1 0", "pkg 41434c32 0 0",
                "pkg " + b"COMMON-LISP".hex() + " 0 0"]
    code = ["intern 1 -5 -3", "brnil 1 3", "trap", "intern 1 -6 -3", "brnil 1 18",
            "intern 2 0 -3", "symbolname 3 2", "intern 4 3 -3", "equal 4 4 2", "brnil 4 18",
            "imports 4 -4", "equal 4 4 -8", "brnil 4 18", "witness 1 -4",
            "symbolpackage 2 1", "equal 2 2 -4", "brnil 2 18", "ret 3", "trap"]
    check("symbols", b"A\0B", b"A\0B", 17, 144, constants, [(1, 5, code)], packages)
    check("hidden", b"", None, 2, 80, constants,
          [(1, 2, ["call 1 1 -9", "ret 0"]), (1, 3, ["imports 1 0", "ret 0"])],
          packages)


def repeated():
    # Two records can denote one value, either by repetition or because
    # a symbol record names NIL or T. The operands are never the same
    # record, so an answer from the record numbers alone would be wrong.
    clisp = "sym " + b"COMMON-LISP".hex() + " "
    for name, symbol, other, pair in (("alias-nil", "4e494c", -1, "cons 2 1"),
                                      ("alias-t", "54", -2, "cons 0 2")):
        code = ["equal 1 -4 -5", "brnil 1 5", f"equal 1 -3 {other}", "brnil 1 5", "ret 0", "trap"]
        check(name, b"yes", b"yes", 5, 48, [clisp + symbol, "cons 0 1", pair], [(1, 2, code)])
    same = ["equal 1 -4 -5", "brnil 1 3", "ret 0", "trap"]
    check("repeated", b"yes", b"yes", 3, 48, ["char 70", "cons 2 0", "cons 2 0"], [(1, 2, same)])
    differ = ["equal 1 -4 -5", "brnil 1 3", "trap", "ret 0"]
    check("different", b"yes", b"yes", 3, 48, ["char 70", "cons 2 0", "cons 2 1"], [(1, 2, differ)])


def deep():
    # Build two left-nested values over equal but separately allocated
    # strings. All cells survive a collection one iteration before the
    # loop exits. The second comparison differs only in the outer cdr,
    # after comparing the entire nested car at full pending depth.
    n = 1 << 18
    data = b"\0\x7f\n"
    body = ["subseq 1 0 -3 -1", "mov 2 0", "mov 3 -5",
            "cons 1 1 3", "cons 2 2 3", "add 3 3 -4", "zp 4 3", "brnil 4 3",
            "equal 4 1 2", "brnil 4 14", "cons 1 1 -2", "cons 2 2 -1",
            "equal 4 1 2", "brnil 4 15", "trap", "ret 0"]
    check("deep", data, data, 5*n+10, 32*n+120, ["int 0", "int -1", f"int {n}"],
          [(1, 5, body)])


def capacity():
    # An 8 MiB input allocation sets the threshold to 16 MiB. A 4 MiB
    # replacement leaves the original charged, even after the final
    # assignment because the heap is still below the threshold.
    m = 1 << 20
    data = bytes(8*m-8)
    check("capacity", data, b"", 3, 12*m + 32, ["int 0", f"int {4*m-8}"],
          [(1, 1, ["subseq 0 0 -3 -4", "subseq 0 0 -3 -3", "ret 0"])])


if args.arithmetic:
    arithmetic()
if args.registers:
    register_arithmetic()
if not (args.registers or args.arithmetic):
    numbers("numbers", boundaries)
    recursion()
    transfers()
    indexing()
    types()
    wide()
    frame_boundaries()
    padding()
    octets()
    refusal()
    empty_frames()
    sharing()
    sequences()
    strings()
    joins()
    symbols()
    repeated()
    capacity()
    deep()

    if args.paired:
        from account.paired import examples
        examples()
