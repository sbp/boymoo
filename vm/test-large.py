"""Test a native program above 4 GiB, with heaps of a few MiB.

There a reference no longer fits half of a word, and a pair of one word holds
distances (vm/runtime/README.md, "Near pairs"). A Kestrel whose heap starts
512 bytes below 4 GiB puts nearly every object of a small program there
(vm/tools/altered.py, --heap). The test has these parts.

  size       The start-up code asks the system for the size of the memory and
             chooses the heap by it. Try each size, one unit less, and this
             machine as it is.
  cases      Programs that compare what they make: pairs with equal halves and
             different fields, the same value in pairs of different forms, lists
             that start, end or go across at 4 GiB, and pairs of which a
             collection moves only a part below 4 GiB.
  programs   Random programs on pairs, lists, strings and numbers write out what
             they hold. The ordinary Kestrel gives the expected output and counts.
  end        Programs whose heap ends 24 MiB above the line. What does not fit
             must stop them with status 3 and without output.
  distance   The longest distance that half a word can hold, and one more.

`python3 -B vm/test-heap.py --heap fffffe00` runs other random programs there
and compares them with a model. Run from the root of the repository."""

from argparse import ArgumentParser
from pathlib import Path
from random import Random
import os
import subprocess
import sys
import time

sys.path.insert(0, "vm/tools")
from altered import SEED, altered, believing  # noqa: E402
import distance  # noqa: E402
from host import KIT, MACHINE, RUNNERS, large_heaps  # noqa: E402

START, FOUR = 0xfffffe00, 389       # the units of 16 MiB that a heap of 4 GiB takes with all else
PARTS = "size cases programs end distance".split()
parser = ArgumentParser(description=__doc__.split("\n")[0])
parser.add_argument("--target", choices=[t for t in RUNNERS if t != "wasm"], default=MACHINE)
parser.add_argument("--seed", type=int, default=1, help="another seed gives other random programs")
parser.add_argument("--programs", type=int, default=20, help="how many random programs")
parser.add_argument("--only", choices=PARTS, action="append", help="run this part, and others so named")
args = parser.parse_args()
target, runner = args.target, RUNNERS[args.target]
out = (Path("build/vm/large-tests") / target).resolve()
out.mkdir(parents=True, exist_ok=True)
strict = not large_heaps()
began = time.time()


def say(text):
    print(f"{target}: {text}, {time.time()-began:.0f} s", flush=True)


def run(root, module, data=b""):
    """The status, the output and the report of a module, built by the Kestrel at ROOT."""
    image, program = out / "program.vm", out / "program"
    image.write_bytes(module)
    (out / "program.input").write_bytes(data)
    subprocess.run(["sh", "vm/build.sh", target, image, program], cwd=root, timeout=300, check=True)
    try:
        p = subprocess.run([*runner, program], input=data, capture_output=True, timeout=120)
    except subprocess.TimeoutExpired:
        return "none after 120 seconds", b"", b""
    return p.returncode, p.stdout, p.stderr


# The start-up code.
PROBE = """global extent
proc main unused
    limit = extent + 0xd0000000
    store limit - 8, 17
    # The last mark of a full heap, where there is one behind the frames.
    last = limit + 0x40000000 + ((extent + 0x90000000) >> 6) - 8
    if extent == 0
        last = limit
    end
    store last, 19
    if (word(limit - 8) != 17) | (word(last) != 19)
        stop 1
    end
    stop (extent + 0x90000000) >> 30
end
"""
SIZES = 64, 32, 16, 8, 4


def chosen(units):
    """The GiB of the heap of a program that can ask for so many units of 16 MiB. The least is 2.25."""
    return next((h for h in SIZES if 65 * h + 129 <= units), 2)


def probe(edits):
    """The GiB of the heap that a start-up code gets."""
    text = Path(SEED).read_text()
    for _, old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{SEED} has the text {old!r} {text.count(old)} times.")
        text = text.replace(old, new)
    def alpha(*parts):
        return subprocess.run([KIT / "alpha"], input=b"".join(parts), stdout=subprocess.PIPE, check=True, timeout=60).stdout
    gamma = alpha(Path("bootstrap/beta-to-alpha.alpha").read_bytes(), b"\0", text.encode())
    program = out / "probe"
    # macOS remembers the signature of a file, so each program is a new one.
    program.unlink(missing_ok=True)
    program.write_bytes(alpha(gamma, b"\0%s+\n" % target.encode(), PROBE.encode()))
    program.chmod(0o755)
    return subprocess.run([*runner, program], stdin=subprocess.DEVNULL, timeout=60).returncode


def size():
    for h in SIZES:
        for units, want in (65 * h + 129, h), (65 * h + 128, h // 2):
            got = probe(believing(units))
            if got != want and not (got == 2 and strict):
                raise SystemExit(f"{target}: a program that can ask for {units} units of 16 MiB should have a heap of {want} GiB. "
                                 f"It has {got}. If that is 2, the system refused {want}, or does not let a program ask for the size "
                                 f"of the memory. The start-up code is in {SEED}.")
    total = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
    want, got = chosen(total >> 25), probe(())
    if got != want and not (got == 2 and strict):
        raise SystemExit(f"{target}: this machine has {total} bytes of memory, for which the heap is one of {want} GiB. The program "
                         f"has {got}. If that is 2, it did not learn the size of the memory or was refused the heap.")
    if strict:
        say(f"every program has a heap of 2,304 MiB. NOT TESTED: heaps of {', '.join(map(str, SIZES[:-1]))} and {SIZES[-1]} GiB, "
            "which this system refuses")
    else:
        say(f"the heap has the right size for ten sizes of the memory, and here {got} GiB" + " and a quarter" * (got == 2))


# Programs in which the prefix of registers makes objects and EQ compares.
CONSTANTS = """nil
t
int 0
str 6f6b
int 1
int 2
int -1
char 255
str ff00ff
sym 434f4d4d4f4e2d4c495350 4c495354
cons 4 0
cons 5 0
int 8388608
int 9437184
int GAP16
int GAP24
int 3
int 2147483647
int 2147483648
int 65
str ff00ffff00ff
int 524264
int 524272
int 524280""".replace("GAP16", str((1 << 32) - START - 16)).replace("GAP24", str((1 << 32) - START - 24)).split("\n")


def eq(x, y, same=True):
    return [f"equal 15 {x} {y}"] + ([] if same else ["equal 15 15 -1"]) + ["brnil 15 FAIL"]


def cases():
    # SUBSEQ of the empty input pads with NIL characters or, from a list,
    # makes a string of the length that brings the cursor to the line.
    line = ["subseq 1 0 -3 -15"]
    below = ["subseq 1 0 -3 -16", "cons 2 -5 -1"]
    yield "a list starts at the line", below + ["subseq 3 -12 -3 -5"] + eq(2, -11) + eq(3, -12)
    yield "a list ends at the line", below[:1] + ["subseq 2 -11 -3 -5", "cons 3 2 2", "car 3 3"] + eq(3, -11)
    yield "a list goes across the line", below[:1] + ["subseq 2 -12 -3 -17", "length 3 2", "nth 4 -3 2"] + eq(3, -17) + eq(4, -6)
    pairs = ["cons 2 -5 -1", "cons 3 2 2", "cons 4 -6 -1", "cons 5 4 4"]
    yield "equal halves of unequal pairs", line + pairs + eq(3, 5, False) + ["cons 6 2 2"] + eq(3, 6)
    yield "equal halves for unequal strings", line + ["append 2 -4 0", "cons 3 -1 2", "append 4 -9 0", "cons 5 -1 4"] + eq(
        3, 5, False) + ["cons 6 -1 2"] + eq(3, 6)
    both = below + ["cons 3 -5 -1", "cons 4 2 3", "cons 5 3 2", "cons 6 3 3"]
    yield "one value below and above the line", both + eq(2, 3) + eq(3, -11) + eq(4, 5) + eq(4, 6) + ["consp 7 3"] + eq(7, -2)
    yield "wide pairs above the line", both + ["cons 7 -7 2", "cons 8 -7 3", "cons 9 -7 -12"] + eq(7, 8) + eq(7, 9, False)
    yield "characters of a string", line + ["coerce 2 -9 -10", "subseq 3 2 -3 -17", "nth 4 -6 3", "coerce 5 3 -1", "length 6 3"] + eq(
        2, 3) + eq(4, -8) + eq(5, -9) + eq(6, -17)
    yield "characters across the line", below[:1] + ["coerce 2 -9 -10", "nth 3 -6 2", "coerce 2 2 -1"] + eq(3, -8) + eq(2, -9)
    yield "a join of strings", line + ["append 2 -9 0", "cons 3 2 -1", "cons 3 2 3", "join 3 3"] + eq(3, -21)
    # The string in register 10 dies, so the first collection moves the child
    # of register 3 below the line and leaves the parent above it.
    yield "only the child comes below the line", ["subseq 1 0 -3 -16", "append 10 0 0", "cons 2 -5 -1", "cons 3 2 2", "mov 10 -1",
                                                  "subseq 10 0 -3 -14", "car 4 3", "cdr 5 3"] + eq(4, -11) + eq(5, -11) + eq(2, 4)
    for name, make in ("near pair", ["cons 2 -5 -1"]), ("string", ["append 2 -9 0"]):
        body = line + make + ["subseq 3 0 -3 -13", "mov 3 -1", "cons 4 2 2", "cons 5 4 2"]
        check = ["car 6 5", "cdr 7 5", "car 8 6", "cdr 9 6"] + eq(6, 4) + eq(7, 2) + eq(8, 2) + eq(9, 2)
        yield f"a collection brings a {name} nearer", body + ["subseq 3 0 -3 -14"] + check
        yield f"a collection brings a {name} below the line", body + ["mov 1 -1", "subseq 3 0 -3 -14"] + check
    yield "a string lies between two pairs", line + ["append 10 0 0", "mov 10 -1", "cons 2 -5 -1", "subseq 3 0 -3 -24", "cons 4 2 3",
                                                     "cons 5 4 2", "subseq 10 0 -3 -14", "car 6 5", "car 7 6", "cdr 8 6",
                                                     "length 9 8"] + eq(6, 4) + eq(7, -11) + eq(8, 3) + eq(9, -24)


def directed(root):
    n = 0
    for name, body in cases():
        code = [*body, "ret -4", "trap"]
        code = [x.replace("FAIL", str(len(code) - 1)) for x in code]
        module = "\n".join([f"kestrel 1 {len(CONSTANTS)} 0 1", *CONSTANTS, f"fn 1 16 {len(code)}", *code, ""]).encode()
        want, got = run(Path(), module), run(root, module)
        if want[:2] != (0, b"ok") or got != want:
            raise SystemExit(f"{target}: {name}: {got}, but {want} with the ordinary heap. The files are {out / 'program'}.*")
        n += 1
    say(f"{n} cases at the line are as with the ordinary heap")


# Random programs. Function 1 writes a value down to a depth, function 2 the
# bytes of an integer.
VALUES = """nil
t
int 0
int 1
int 2
int 3
int 5
int 8
int 17
int -1
int -8
int -300
int 1000
int 2147483647
int 2147483648
int 1073741823
int 4611686018427387904
int -4611686018427387905
int 9223372036854775807
char 0
char 65
char 255
str -
str 6f6b
str 616263646566676869
str 00ff00
sym 41434c32 58
cons 3 0
cons 24 27
cons 20 0
cons 19 29
cons 14 16
frac 5 6
complex 3 10
cons 32 33
sym 41434c32 59
sym 434f4d4d4f4e2d4c495350 4c495354""".split("\n")
SHOW = """fn 2 10 47
consp 2 0
brnil 2 13
zp 2 1
brnil 2 6
mov 0 -25
ret 0
add 1 1 -10
cdr 3 0
car 0 0
call 0 1 0 1
call 3 1 3 1
append 0 0 3
ret 0
stringp 2 0
brnil 2 18
append 0 -24 0
append 0 0 -24
ret 0
characterp 2 0
brnil 2 23
cons 0 0 -1
coerce 0 0 -1
ret 0
integerp 2 0
brnil 2 29
call 0 2 0 -9 -1
coerce 0 0 -1
append 0 0 -26
ret 0
rationalp 2 0
brnil 2 36
numerator 2 0
denominator 0 0
cons 0 2 0
call 0 1 0 1
ret 0
numberp 2 0
brnil 2 43
realpart 2 0
imagpart 0 0
cons 0 2 0
call 0 1 0 1
ret 0
brnil 0 45
symbolname 0 0
append 0 0 -25
ret 0
fn 3 6 11
zp 3 1
brnil 3 3
ret 2
ash 3 0 -11
ash 4 3 -8
xor 4 4 0
codechar 4 4
cons 2 4 2
add 1 1 -10
mov 0 3
tail 2 0 1 2
"""
REGISTERS = 40


def constant(*names):
    return [-1 - VALUES.index(name) for name in names]


INTEGERS = [-1 - i for i, x in enumerate(VALUES) if x.startswith("int")]
LIST = -len(VALUES)
SMALL = constant(*(f"int {i}" for i in (0, 1, 2, 3, 5, 8, 17, 1000)))


def program(rng):
    """Some hundred instructions on forty registers, and then all that these hold."""
    code, pairs = [], set()             # the registers that surely hold a pair
    pick = rng.choice
    for _ in range(pick((60, 150, 300, 500))):
        d, chance = rng.randrange(1, REGISTERS), rng.random()
        a, b = (rng.randrange(REGISTERS) if rng.random() < .75 else -1 - rng.randrange(len(VALUES)) for _ in "ab")
        if pairs and rng.random() < .6:
            b = pick(sorted(pairs))
        if pairs and rng.random() < .5:
            a = pick(sorted(pairs))
        if chance < .4:
            code.append(f"cons {d} {a if chance < .36 else pick(INTEGERS)} {b}")
            pairs.add(d)
            continue
        pairs.discard(d)
        i, j = pick([a, pick(INTEGERS)]), pick([b, pick(INTEGERS)])
        for limit, text in [
                (.47, f"car {d} {a}"), (.56, f"cdr {d} {a}"), (.58, f"consp {d} {a}"), (.65, f"nth {d} {pick(SMALL)} {a}"),
                (.69, f"equal {d} {a} {b}"), (.72, f"subseq {d} {a} {pick(SMALL[:4])} {pick([-1, *SMALL])}"),
                (.74, f"coerce {d} {a} -1"), (.77, f"coerce {d} {pick([0, a, *constant('str 00ff00')])} {LIST}"),
                (.79, f"append {d} {a} {b}"), (.80, f"join {d} {a}"), (.82, f"length {d} {a}"),
                (.88, f"{pick(('add', 'add', 'xor', 'lt'))} {d} {i} {j}"),
                (.91, f"ash {d} {i} {pick(SMALL[:7] + constant('int -1', 'int -8'))}"), (.93, f"neg {d} {pick(INTEGERS)}"),
                (.95, f"mov {d} -1"), (1, f"mov {d} {a}")]:
            if chance < limit:
                code.append(text)
                break
    end = REGISTERS
    code.append(f"mov {end} -23")
    parts = [(f"mov {end + 1} {i}", -8) for i in range(REGISTERS)]
    parts += [(f"nth {end + 1} {pick(SMALL)} {rng.randrange(REGISTERS)}", -6) for _ in range(30)]
    parts += [(f"equal {end + 1} {rng.randrange(REGISTERS)} {rng.randrange(REGISTERS)}", -5) for _ in range(80)]
    for text, depth in parts:
        code += [text, f"call {end + 1} 1 {end + 1} {depth}", f"append {end} {end} {end + 1}"]
    code.append(f"ret {end}")
    return ("\n".join([f"kestrel 1 {len(VALUES)} 0 3", *VALUES, f"fn 1 {end + 2} {len(code)}", *code, ""]) + SHOW).encode()


def programs(root):
    steps = 0
    for i in range(args.programs):
        rng = Random(f"{args.seed} {i}")
        module, data = program(rng), bytes(rng.randrange(256) for _ in range(rng.choice((0, 1, 7, 40, 300))))
        want, got = run(Path(), module, data), run(root, module, data)
        if want[0] != 0 or got != want:
            raise SystemExit(f"{target}: program {i} of --seed {args.seed} gives {str(got)[:300]}, but {str(want)[:300]} "
                             f"with the ordinary heap. The files are {out / 'program'}.*")
        steps += int(want[2].split()[2])
    say(f"{args.programs} random programs with {steps} instructions are as with the ordinary heap")


def end():
    top, main = 0x101800000, "vm/runtime/main.gamma"
    root = altered(out / "end", [(main, "    ceiling = stack + extent\n", f"    ceiling = {top:#x}\n")], heap=START, memory=FOUR)
    room = top - START - 8

    def module(registers, *code):
        return "\n".join(["kestrel 1 6 0 1", "nil", "t", "str 6f6b", "int -5", "int 9223372036854775807",
                          "sym 434f4d4d4f4e2d4c495350 4c495354", f"fn 1 {registers} {len(code)}", *code, ""]).encode()
    got = run(root, module(1, "ret -3"), bytes(room))
    if got[:2] != (0, b"ok"):
        raise SystemExit(f"{target}: an input that just fills the heap gives {got}.")
    for name, code, data in [
            ("an input of one byte too many", module(1, "ret -3"), room + 1),
            ("a list without end", module(1, "cons 0 -5 0", "jmp 0"), 0),
            ("pairs of two references without end", module(1, "cons 0 0 0", "jmp 0"), 0),
            ("wide pairs without end", module(1, "cons 0 -4 0", "jmp 0"), 0),
            ("a string that doubles", module(1, "append 0 0 0", "jmp 0"), 9),
            ("a list of characters", module(2, "coerce 1 0 -6", "ret 0"), room - 4096),
            ("integers that grow", module(2, "mov 1 -4", "mul 1 1 -5", "cons 0 1 0", "jmp 1"), 0)]:
        got = run(root, code, bytes(data))
        if got != (3, b"", b""):
            raise SystemExit(f"{target}: {name} should stop with status 3 and write nothing. It gives {str(got)[:300]}.")
    say("the heap can be filled to its end above the line, and seven programs that need more stop with status 3")


wanted = args.only or PARTS
if "size" in wanted:
    size()
if strict and set(wanted) - {"size"}:
    # Every program has the smallest heap here, which ends below 4 GiB.
    print(f"{target}: NOT TESTED: {', '.join(x for x in wanted if x != 'size')}. This system refuses the addresses for a heap "
          "above 4 GiB (ulimit -v, or strict accounting of memory).")
    sys.exit()
if {"cases", "programs"} & set(wanted):
    low = altered(out / "low", heap=START, memory=FOUR)
    if "cases" in wanted:
        directed(low)
    if "programs" in wanted:
        programs(low)
if "end" in wanted:
    end()
if "distance" in wanted:
    distance.check(out, target)
