"""Test arithmetic on integers of any size, fractions and complex numbers.

Python computes the value of every case, but for those on the longest numbers
and strings, and an executable compares it with the one that it computes. The
output, the exit status and both counts must be right. The counts follow from
the values, or come from the reference machine, which
`sh vm/reference/build.sh` builds. A program that must run out of space only
has to stop with status 3 and to write nothing. That does not tell which
instruction stopped it. A failure leaves the module, its input and what the program wrote
in build/vm/arithmetic-tests/TARGET/failed, then the test looks for the first
case that goes wrong. Run from the repository root."""

from argparse import ArgumentParser
from pathlib import Path
from random import Random
import resource
import subprocess
import sys

sys.path.insert(0, "vm/tools")
from altered import altered  # noqa: E402
from host import MACHINE, RUNNERS, executable  # noqa: E402

from arithmetic import cases as C, modules as M  # noqa: E402
from arithmetic.cases import NIL, Q, T, W, Char, case, ratio  # noqa: E402

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)   # a module has its constants in decimal
PARTS = "edges words random fractions types collections stream stack limits ceiling".split()
parser = ArgumentParser(description=__doc__)
parser.add_argument("--target", choices=tuple(RUNNERS), default=MACHINE)
parser.add_argument("--seed", type=int, default=1, help="another seed gives other random cases")
choice = parser.add_mutually_exclusive_group()
choice.add_argument("--only", choices=PARTS, action="append", help="run this part, and others so named")
choice.add_argument("--skip", choices=PARTS, action="append", default=[],
                    help="run every part but this, and others so named; ceiling takes about 2.4 GiB of memory")
args = parser.parse_args()
out = Path("build/vm/arithmetic-tests") / args.target
failed = out / "failed"
failed.mkdir(parents=True, exist_ok=True)
tested, built = 0, {}
SMALL = 256 << 10                   # bytes of a small stack


def run(command, data, seconds, limit=None):
    """The status, the output and the report of a command, or what there is of them in time."""
    stream = data.open("rb") if isinstance(data, Path) else None
    try:
        p = subprocess.run(command, stdin=stream, input=None if stream else data,
                           capture_output=True, timeout=seconds, preexec_fn=limit)
    except subprocess.TimeoutExpired as late:
        return f"unknown after {seconds} seconds", late.stdout or b"", late.stderr or b""
    finally:
        if stream:
            stream.close()
    return p.returncode, p.stdout, p.stderr


def execute(program, data, small_stack, seconds):
    command, limit = [*RUNNERS[args.target], program], None
    if small_stack and args.target == MACHINE:
        def limit():
            resource.setrlimit(resource.RLIMIT_STACK, (SMALL, SMALL))
    elif small_stack and command[0].startswith("qemu"):
        command[1:1] = ["-s", str(SMALL)]
    return run(command, data, seconds, limit)


def kestrel():
    """The Kestrel that builds the programs of a part. The parts on limits need the smallest heap,
    2,304 MiB, whatever memory this machine has. Otherwise they would fill half of it."""
    if part not in ("limits", "ceiling") or args.target == "wasm":
        return "."
    root = out / "smallest"
    if root not in built:
        built[root] = altered(root, memory=0)
    return root


def build(module, image, program):
    """Write the executable of a module. The text says what is wrong with it, if anything is."""
    text = module.text()
    if built.get(program) == text:
        return ""
    built[program] = None
    image.write_bytes(text)
    try:
        executable(args.target, image, program, kestrel())
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        return "There is no executable."
    code = program.read_bytes()
    for x in module.large:
        if M.box(x) not in code:
            return f"The executable does not have the constant {x:#x} in its one form."
    built[program] = text
    return ""


def difference(got, want):
    """Where two outputs begin to differ, or nothing."""
    if got == want:
        return ""
    at = next((i for i, (x, y) in enumerate(zip(got, want)) if x != y), min(len(got), len(want)))
    x, y = (output[at:at+8].hex() or "the end" for output in (got, want))
    return f"The output, {len(got)} bytes for {len(want)}, has {x} at byte {at}, not {y}."


def compare(module, image, status, output, report):
    """What is wrong with the result of a run, if anything is."""
    if status != module.status:
        return f"It gives status {status}, not {module.status}, {len(output)} bytes of output and {report!r}."
    if status:
        return f"It stops with status {status}, but writes {(output + report)[:200]!r}." if output or report else ""
    if output != module.output:
        return difference(output, module.output) + f" The report is {report!r}."
    if module.counts:
        want = b"instructions %d peak-bytes %d\n" % module.counts
    else:
        status, output, want = run(["sh", "vm/reference/run.sh", image], module.input, 300)
        if status or output != module.output:
            text = difference(output, module.output)
            return f"The reference machine gives status {status}, {want!r}. {text}"
        want = want.removeprefix(b"reference ")
    want = args.target.encode() + b" " + want
    return "" if report == want else f"It reports {report!r}, not {want!r}."


def trouble(name, label, module, small_stack=False, seconds=60):
    """Build and run a module. The text says what is wrong, if anything is. Then the files of
    the LABEL keep the module, its input and what the program wrote."""
    image, program = out / (name + ".vm"), out / (name + (".wasm" if args.target == "wasm" else ""))
    output = report = b""
    text = build(module, image, program)
    if not text:
        status, output, report = execute(program, module.input, small_stack, seconds)
        text = compare(module, image, status, output, report)
    if text:
        files = {"vm": module.text(), "input": module.input, "output": output, "report": report}
        for suffix, data in files.items():
            path = failed / f"{label}.{suffix}"
            if isinstance(data, Path):
                data.replace(path)
            else:
                path.write_bytes(data)
        text += f"\nThe files are {failed / label}.*"
    elif isinstance(module.input, Path):
        module.input.unlink()
    return text


def check(name, make, cases, batch="", **how):
    """Check the module that MAKE gives for the cases. BATCH tells the modules of one name
    apart. If one goes wrong, say so, then repeat it and look for the case that matters."""
    global tested
    label = name + batch
    text = trouble(name, label, make(cases), **how)
    if not text:
        tested += len(cases)
        return
    sys.stderr.write(f"{label} {args.target} --seed {args.seed}, {len(cases)} cases: {text}\n")
    sys.stderr.flush()
    if not trouble("again", label + "-again", make(cases), **how):
        raise SystemExit("Repeated, it goes well, so the failure is not steady.")
    right, wrong = 0, len(cases)
    while wrong - right > 1:
        middle = (right + wrong) // 2
        if trouble("first", label + "-first", make(cases[:middle]), seconds=20, **how):
            wrong = middle
        else:
            right = middle
    text = trouble("first", label + "-first", make(cases[:wrong]), seconds=20, **how)
    if not text:
        raise SystemExit(f"Case {wrong} seemed the first, but then went well, so the failure is not steady.")
    op, operands, value = cases[wrong-1]
    raise SystemExit("\n".join([
        f"Repeated, it goes wrong again. It does with cases 1 to {wrong}"
        + (f", but not with 1 to {right}." if right else "."), text,
        f"Case {wrong}:", op, *(hex(x) if type(x) is int else repr(x) for x in operands),
        "must give " + (hex(value) if type(value) is int else repr(value))]))


def straight(name, cases, batch="", **how):
    """Check the cases as one straight program."""
    check(name, lambda some: M.straight(some, **how), cases, batch)


def split(name, cases, **how):
    for i in range(0, len(cases), 3000):
        straight(f"{name}-{i // 3000}", cases[i:i+3000], **how)


def randomly(*names):
    """A generator of its own for each set of cases."""
    return Random(f"{args.seed} {names}")


def signs(xs):
    return [s * x for x in xs for s in (1, -1)]


def edges():
    """All pairs of values at the edges of a small integer and of whole limbs."""
    values = {0, 1, -1, 1 << 32, -(1 << 62) - 1, (1 << 192) - (1 << 64)}
    values.update(signs((1 << e) + d for e in (62, 63, 64, 128) for d in (-1, 0, 1)))
    distances = sorted(set(signs(e + d for e in (0, 32, 62, 64, 128, 192, 256) for d in (-1, 0, 1))))
    values = sorted(values)
    cases = [case(op, x, y) for op in ("add", "mul", "xor", "lt") for x in values for y in values]
    cases += [case("neg", x) for x in C.EDGES] + [case("ash", x, k) for x in C.EDGES[::3] for k in distances]
    cases += [case("ash", x, 1 << e) for x in (0, NIL, Q(1, 3)) for e in (40, 57, 61, 62, 64, 200)]
    split("edges", cases)


def words():
    """Products and shifts of limbs that make carries, and every operation on numbers of one
    and two limbs, whose results are often at the edge of one, two or three."""
    ones = W - 1
    few = (0, ones, 1 << 32, (1 << 32) - 1, W - (1 << 32))
    hard = (*few, 1, ones - 1, 1 << 63, (1 << 32) + 1, ones - (1 << 32))
    pairs = [(x, a + (b << 64)) for x in hard for a in hard for b in hard]
    pairs += [(a + (b << 64), c + (d << 64)) for a in few for b in few for c in few for d in few]
    pairs += [(s * ((1 << 64 * i) - e), (1 << 64 * j) - f) for i in range(1, 7) for j in range(1, 7)
              for e in (0, 1, 1 << 32, 1 << 63) for f in (0, 1, 1 << 32) for s in (1, -1)]
    split("products", [case("mul", *pair) for pair in pairs])
    shifted = []
    for top in (1 << 64 * n for n in (1, 2, 3, 5)):
        shifted += [top - 1, 1 - top, -top, 1 - 2 * top, -top - 1, (1 << 32) - top, (1 << 63) - top,
                    top // 3 * -2]
    split("shifts", [case("ash", x, k) for x in shifted for b in range(64) for k in (-b, b, -64 - b)])

    low = (0, 1, 2, ones, ones - 1, 1 << 63, (1 << 63) - 1, (1 << 63) + 1, 1 << 62, 1 << 32)
    numbers = [x for x in signs(a + (b << 64) for b in low for a in low) if x]
    distances = signs((1, 2, 31, 32, 33, 62, 63, 64, 65, 127, 128)) + [-126, -129, -191]
    cases = [case("ash", x, k) for x in numbers for k in distances]
    rng = randomly("words")
    for _ in range(5000):
        x, y = rng.choice(numbers), rng.choice(numbers)
        way = rng.randrange(6)
        if way == 0:
            y = -x + rng.choice((0, 1, -1, W, -W, 1 << 62))
        elif way == 1:
            y = rng.choice((1, -1)) * ((1 << rng.choice((64, 127, 128))) - abs(x)) + rng.choice((0, 1, -1))
        elif way == 2:
            y = ~x ^ rng.choice((0, 1, 1 << 63, W, ones))
        op = rng.choice(("add", "add", "xor", "xor", "lt", "mul", "neg"))
        cases.append(case(op, x) if op == "neg" else case(op, x, y))
    split("words", cases)


def random():
    """Operations on integers, the first of up to forty limbs and the second often close to it,
    as constants and as new objects, and constants of up to eighty limbs."""
    for how in {"fresh": True}, {"keep": True}, {}:
        for most, count in (2, 900), (4, 900), (9, 500), (40, 150):
            rng = randomly("integers", *how, most)
            straight("-".join(["integers", *how, str(most)]), list(C.integers(rng, count, most)), **how)
    rng = randomly("constants")
    values = signs((10 ** k + d) * m for k in (18, 19, 20, 38, 39, 57, 77, 200, 1000) for d in (-1, 0, 1)
                   for m in (1, 9))
    values += [C.integer(rng, 80) for _ in range(150)]
    straight("constants", [case("add", x - 1, 1) for x in values])


def fractions():
    """Fractions and complex numbers, and common factors of every kind."""
    for how in {}, {"keep": True}, {"fresh": True}:
        for most, count in (0, 500), (1, 500), (2, 400), (4, 100):
            rng = randomly("numbers", *how, most)
            straight("-".join(["numbers", *how, str(most)]), list(C.numbers(rng, count, most)), **how)
    split("small-fractions", [case("mul", n, ratio(1, d)) for n in range(1, 48) for d in range(1, 48)])
    for most, count in (1, 800), (3, 300), (12, 40), (40, 6):
        straight(f"reductions-{most}", list(C.reductions(randomly("reductions", most), count, most)))
    # The greatest common divisor of these comes through 270, which is also the header of a
    # number of one limb.
    straight("header", [case("mul", 32651097302412918, ratio(1, 75998243711877121))])
    straight("divisors", list(C.divisors(randomly("divisors"), 900)))
    straight("remainders", list(C.remainders(randomly("remainders"), 500)))
    # Every operation on every pair of a set in which most results are whole, or 0, 1 or -1.
    values = [0, 1, -1, 2, -2, 3, Q(1, 2), Q(-1, 2), Q(1, 3), Q(-1, 3), Q(-2, 3), Q(3, 2)]
    values += [ratio(s * n, d) for s in (1, -1) for b in (1 << 62, W)
               for n, d in ((b, 1), (1, b), (b, b - 1), (b - 1, b), (b, 3))]
    few = [0, 1, -1, Q(1, 2), Q(-1, W)]
    values += [("C", (a, b)) for a in few for b in few if b]
    split("closed", [case(op, x) for op in ("neg", "recip") for x in values]
          + [case(op, x, y) for op in ("add", "mul", "lt", "complex") for x in values for y in values])


def types():
    """Operands that are no numbers, among them pairs and addresses whose bytes look like
    the header of a large integer, and equality of numbers and of pairs that hold them."""
    heads = [(limbs << 8) + tag << 15 for limbs in (1, 2) for tag in (14, 22)]
    disguised = [("cons", head, rest) for head in heads for rest in (NIL, 5, W)]
    others = [0, 5, -5, 77, 1 << 62, -W, (1 << 128) + 9, Q(1, 3), NIL, T, Char(14), b"9", *disguised[:4:3]]
    cases = [case(op, *xs) for op in ("add", "mul", "xor", "lt", "ash", "complex") for x in disguised
             for y in others for xs in ((x, y), (y, x)) if not (op == "ash" and C.fix(xs[1]) > 99)]
    cases += [case(op, x) for op in ("neg", "recip") for x in disguised]
    # Two such pairs, which differ at most where an integer has its limbs, or pairs of them.
    alike = [("cons", head, rest) for head in heads for rest in (NIL, 0, 1, 2, 3, 1 << 15, 1 << 20, Char(65))]
    cases += [case("equal", x, y) for x in alike for y in alike]
    cases += [case("equal", ("cons", x, 9), ("cons", y, 9)) for x in alike for y in alike if x[1] == y[1]]
    split("disguised", cases, fresh=True)
    straight("equal", list(C.equalities(randomly("equal"), 1500, 4)), keep=True)
    straight("bounds", C.bounds())

    # T is 8. The word at address 8 is where the input ends. The input
    # starts eight bytes into the heap, so lengths 6 and 14 give this word
    # the low byte of an integer header, 14 or 22. For NIL see ceiling.
    cases = []
    for odd in NIL, T:
        for x in 5, -3, W, -(1 << 100), Q(1, 3), odd:
            cases += [case(op, *xs) for op in ("add", "mul", "xor", "lt") for xs in ((odd, x), (x, odd))]
            cases.append(case("ash", x, odd))
        cases += [case("neg", odd), case("recip", odd), case("ash", odd, 3), case("complex", odd, W)]
        for x in NIL, T, b"", b"12345678", 1 << 62, -(1 << 90), Q(1, 3):
            cases += [case("equal", odd, x), case("equal", x, odd),
                      case("equal", ("cons", odd, 1), ("cons", x, 1))]
    for length in 6, 14:
        straight("nil", cases * 3, f"-{length}", fresh=True, input=bytes(length))


def collections():
    """Results built where a collection has left ones behind, and collections at many points."""
    # The space is filled with ones, then left for the other one, then taken again.
    rows = [("mov", 0, [NIL])]
    for size in (3 << 19, 13 << 19, 1 << 18):
        rows += [("subseq", 1, [b""], [0], [size]), ("mov", 1, [NIL])]
    for most, count in (3, 800), (12, 400):
        straight(f"dirty-{most}", list(C.integers(randomly("dirty", most), count, most)),
                 input=b"\xff" * (7 << 20), before=rows)
    rng = randomly("sweep")
    cases = list(C.integers(rng, 100, 3)) + list(C.numbers(rng, 30, 2))
    room = M.straight(cases, keep=True, fresh=True).counts[1]
    for j in range(1, 21):
        straight("sweep", cases, f"-{j}", keep=True, fresh=True,
                 input=bytes(M.COLLECT - 16 - room * j // 20 - 8 * j))


def stream():
    """Cases that one program reads from its input, with operands of about three hundred limbs
    at most. It writes the bytes of the integers."""
    for kind, most, count in ((C.integers, 2, 4000), (C.integers, 12, 2000), (C.integers, 40, 1000),
                              (C.integers, 130, 200), (C.integers, 300, 60),
                              (C.numbers, 1, 1500), (C.numbers, 3, 500), (C.numbers, 8, 60)):
        batch = f"-{kind.__name__}-{most}"
        check("stream", M.interpreter, list(kind(randomly("stream", batch), count, most)), batch)


def stack():
    """Many turns of operations that take different ways through the runtime. One that did not
    put the stack back would use up a small one, even if it left no more than 16 bytes."""
    if args.target == "wasm":
        print("stack: WebAssembly has a stack that cannot be left in disorder, so its size is as usual")
    one, two, long = (1 << 62) + 5, (1 << 127) + 3, (1 << 300) + 7
    pairs = ((one, 9), (-one, two), (two, two), (two, -two), (long, one), (-long, long), (NIL, 5), (5, NIL),
             (T, two), (NIL, long), (Q(1, 2), 1))
    cases = [case(op, *pair) for pair in pairs for op in ("add", "mul", "xor", "lt", "equal", "complex")]
    cases += [case(op, x) for x in (one, -one, two, long, NIL, 3, Q(1, 2)) for op in ("neg", "recip")]
    cases += [case("ash", x, k) for x in (one, -one, two, -two, long, -long, NIL)
              for k in (1, 64, 70, -1, -64, -130, -500, 5000)]
    cases += [case("equal", x, x + 0) for x in (one, -one, two, long)]
    cases += [case("add", (1 << 62) - 1, 1), case("mul", 1 << 61, 6), case("neg", -(1 << 62)),
              case("ash", 1 << 61, 3)]
    turns = SMALL // 16 + 1000
    check("stack", lambda some: M.straight(
        some, fresh=True, before=[("mov", 0, [turns]), "again"],
        after=[("add", 0, 0, [-1]), ("zp", 4, 0), ("brnil", 4, "again")]), cases, small_stack=True)


def probe(name, text, k, rows, storage, status=0):
    """Check one program of rows. Its numbers of K bits or its string are too long for constants.
    STORAGE is what they take in the heap. No collection frees any of them. The reference
    machine would be slow at this."""
    module = M.straight([], before=rows, status=status)
    module.counts = len(rows) + 1, M.string_bytes(0) + M.FRAME + storage
    check(name, lambda _: module, [(text, (k,), f"status {status}")])


def limits():
    """Long strings, numbers near the longest that fit, and longer strings and numbers, which must
    stop the program with status 3."""
    for e in 30, 31, 33, 40, 56, 57, 58, 61, 62, 64, 200:
        for x, y in (1, 1 << e), (-W, (1 << e) - 1):
            straight("shift", [("ash", (x, y), b"status 3")], status=3)
    for start in 0, Q(1 << 80, 3):
        for length in 1 << 32, 1 << 63, W - 1, W:
            bounds = b"abc", start, C.value("add", start, length)
            straight("distance", [("subseq", bounds, b"status 3")], status=3)
    # Repeating one MiB 4,096 times gives a length of 2^32. The list
    # fits. JOIN must stop with status 3 before copying.
    rows = [("subseq", 1, [b""], [0], [1 << 20]), ("mov", 2, [4096]),
            "again", ("cons", 3, 1, 3), ("add", 2, 2, [-1]), ("zp", 4, 2),
            ("brnil", 4, "again"), ("join", 1, 3)]
    check("join", lambda _: M.straight([], before=rows, status=3),
          [("joined length", (1 << 32,), "status 3")])
    for length in 1 << 24, 1 << 27:
        probe("long", "the length and the last character of a string of 8 * k bits, k =", length,
              [("subseq", 1, [b""], [-W], [length - W]), ("length", 2, 1), ("equal", 4, 2, [length]),
               ("brnil", 4, "wrong"), ("char", 2, 1, [length - 1]), ("equal", 4, 2, [Char(0)]),
               ("brnil", 4, "wrong")], M.string_bytes(length))

    def storage(k):
        """The bytes of 2^k and of numbers as long."""
        return 8 + 8 * (k // 64 + 1)

    k = 1 << 28
    probe("large", "-x, x + x, x - 1, 3 - 3 * x, 3 - 2 * x and their order and shifts, x = 2^k, k =", k,
          [("ash", 1, [1], [k]), ("neg", 2, 1),
           ("add", 3, 1, 1), ("ash", 3, 3, [-k - 1]), ("equal", 4, 3, [1]), ("brnil", 4, "wrong"),
           ("xor", 2, 2, [-1]), ("lt", 4, 2, 1), ("brnil", 4, "wrong"),
           ("mul", 2, 2, [-3]), ("add", 2, 2, 1),
           ("ash", 2, 2, [-k]), ("equal", 4, 2, [-2]), ("brnil", 4, "wrong")], 6 * storage(k) - 8)
    # The 128 MiB of scratch must hold 40 bytes and what may be the result. That has a limb more
    # than both operands of a sum or an exclusive or together, or than the result of a shift.
    # These are the longest powers of 2^64 that fit.
    k = (1 << 29) - 256
    probe("scratch", "x xor x and x + x, x = 2^k, k =", k,
          [("ash", 1, [1], [k]), ("xor", 2, 1, 1), ("equal", 4, 2, [0]), ("brnil", 4, "wrong"),
           ("add", 2, 1, 1), ("ash", 2, 2, [-k - 1]), ("equal", 4, 2, [1]), ("brnil", 4, "wrong")],
          2 * storage(k))
    k = (1 << 30) - 448
    probe("scratch", "2^k and back, k =", k,
          [("ash", 1, [1], [k]), ("ash", 1, 1, [-k]), ("equal", 4, 1, [1]), ("brnil", 4, "wrong")],
          storage(k))
    for op in "add", "xor":
        probe("beyond", op + " of x and x, x = 2^k, k =", 1 << 29,
              [("ash", 1, [1], [1 << 29]), (op, 2, 1, 1)], 0, status=3)


def ceiling():
    """Fill the heap, frames and scratch to the limit and just beyond it."""
    # The emitter builds a packed pair itself. The runtime builds a wide
    # one. Give each exactly enough space, then leave it one word short.
    for width, field in ((8, NIL), (24, -1)):
        for short in (0, 8):
            rows, charge = M.fill(M.HEAP - width + short)
            rows.append(("cons", 1, [field], [NIL]))
            status = 3 if short else 0
            m = M.straight([], before=rows, status=status)
            m.counts = len(rows) + 1, M.FRAME + charge + 16
            check("pair", lambda _: m, [("bytes needed and left", (width, width-short), status)])

    # NIL is 0. The word at address 0 holds the last read request. Give
    # it the header of a one-limb integer (270) or an empty string (6).
    # With one byte left to request the input fills the heap exactly.
    # With none left the reader must stop with status 3.
    for left in 270, 6, 1, 0:
        check("input", lambda _: M.long_input(out / "input.data", left),
              [("bytes left to request", (left,), 0 if left else 3)])

    for extra in (0, 1):
        status = 3 if extra else 0
        # Five frames with their two control words apiece fill 640 MiB.
        m = M.Module(status=status)
        width = (1 << 24) - 2
        for i in range(1, 5):
            m.function(1, width, [("call", 0, i, 0), ("ret", 0)])
        m.function(1, width+extra, [("ret", 0)])
        m.counts = 9, (640 << 20) + M.string_bytes(0)
        check("frames", lambda _: m, [("extra registers", (extra,), status)])

        # The input and result each need a header. Keep both live.
        n = M.HEAP - 16 + extra
        probe("string", "string bytes", n,
              [("subseq", 1, [b""], [0], [n]), ("length", 2, 1),
               ("equal", 4, 2, [n]), ("brnil", 4, "wrong")], M.string_bytes(n), status)

    # The largest left shift of a one-limb integer that fits the numeric
    # scratch space. The top bit of the operand makes the carry limb live.
    k = (1 << 30) - 385
    probe("carry", "shift and reverse, k =", k,
          [("ash", 1, [1 << 63], [k]), ("ash", 1, 1, [-k]),
           ("equal", 4, 1, [1 << 63]), ("brnil", 4, "wrong")], (1 << 27) - 32 + 16)
    probe("carry", "one bit beyond, k =", k+1, [("ash", 1, [1 << 63], [k+1])], 0, status=3)
    for i, final in enumerate((case("ash", 5, 62), case("neg", -(1 << 62)), case("add", Q(1, W), Q(1, 3)))):
        rng = randomly("ceiling", i)
        cases = list(C.integers(rng, 60, 12))
        for _ in range(40):
            # A small result where a large one might have come.
            x = rng.choice((1, -1)) * ((1 << 64 * rng.randint(20, 120)) + rng.getrandbits(100))
            y = rng.choice((1, -1)) * rng.getrandbits(rng.choice((62, 63, 64, 65, 128, 130)))
            cases.append(rng.choice((case("add", x, y - x), case("add", y - x, x), case("xor", x, x ^ abs(y)),
                                     case("ash", x, rng.randint(60, 130) - x.bit_length()))))
        rng.shuffle(cases)
        cases.append(final)
        # Then cases that need no room.
        more = [*C.integers(rng, 1500, 3), *C.numbers(rng, 1000, 2)]
        cases += [x for x in more if M.charge(x[2]) == 0]
        check("ceiling", lambda some: M.filled(some, 0), cases, f"-{i}-exact")
        check("ceiling", lambda some: M.filled(some, -8), cases[:101], f"-{i}-short")


for part in args.only or [part for part in PARTS if part not in args.skip]:
    before = tested
    globals()[part]()
    print(f"{part}: {tested - before:,} cases", flush=True)
