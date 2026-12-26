"""Test the heap of executables on random programs, beside a model of the machine.

A program is a chain of functions that call one another. Each makes objects of
every kind in its registers, takes parts of them, drops them, and compares
what it holds with constants. The model below follows vm/SPEC.md: it knows each
object by its identity, finds what the frames reach, and charges and collects
by the rules there. While it writes a program it knows how far the next
collection is, so it drops integers of the very size that reaches the
threshold, stays 8 bytes below it, or goes beyond it. The output, the status
and both counts must be those of the model. A collection that lost, moved
wrongly or kept an object would show in a comparison or in the peak. Run from
the root of the repository."""

from argparse import ArgumentParser
from pathlib import Path
from random import Random
import subprocess
import sys
import time

sys.path.insert(0, "vm/tools")
from altered import altered  # noqa: E402
from host import MACHINE, RUNNERS, large_heaps  # noqa: E402

from arithmetic import cases as C, modules as M  # noqa: E402
from arithmetic.cases import NIL, Q, T, W, Char, Sym  # noqa: E402

sys.setrecursionlimit(30000)        # a constant list has a constant for each of its tails
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


class Symbol(str):
    """A symbol of the package P."""


class Thing:
    """A value in a register or an object: what it is, the bytes that the account charges for its
    own object, which are none for an immediate or a constant, the things that the object refers
    to, and about how many words the whole value has."""

    __slots__ = "plain", "size", "parts", "weight"

    def __init__(self, plain, size=0, parts=(), weight=None):
        self.plain, self.size, self.parts = plain, size, parts
        self.weight = weigh(plain) if weight is None else weight


def weigh(x):
    if isinstance(x, tuple):
        total = 1
        while x[:1] == ("cons",):
            total += 1 + weigh(x[1])
            x = x[2]
            if not isinstance(x, tuple):
                return total + 1
        return total
    return 1 + (len(x) if isinstance(x, bytes) else M.charge(x) if type(x) is int else 0) // 8


def is_pair(x):
    return isinstance(x.plain, tuple) and x.plain[:1] == ("cons",)


def is_string(x):
    return isinstance(x.plain, bytes)


def part(x, i):
    """The first or the second field of a pair, a fraction or a complex number."""
    if x.parts:
        return x.parts[i]
    p = x.plain
    if isinstance(p, Q):
        return Thing((p.numerator, p.denominator)[i])
    return Thing(p[1][i] if p[0] == "C" else p[1 + i])


def small(x):
    return x.weight < 1500


def elements(x):
    while x.parts and is_pair(x):
        yield x.parts[0]
        x = x.parts[1]
    x = x.plain
    while isinstance(x, tuple) and x[:1] == ("cons",):
        yield Thing(x[1])
        x = x[2]


class Frame(list):
    """The registers of a call. One of them, SPARE, is for the results of comparisons."""

    def __init__(self, xs, width, rng):
        super().__init__(xs + [Thing(NIL)] * (width - len(xs)))
        self.spare = rng.randrange(len(xs), width)
        self.places = [i for i in range(width) if i != self.spare]


def text(x):
    """The bytes of a string. Anything else counts as the empty string."""
    return x.plain if is_string(x) else b""


# Fields that fit half a word, that do not, and that look like marks and headers.
FIELDS = [NIL, T, 0, 1, 27, 54, (1 << 31) - 1, 1 << 31, -1, -2, -(1 << 31), 1 << 32, (1 << 62) - 1, -(1 << 62),
          1 << 62, -(1 << 62) - 1, Char(0), Char(255), b"", b"key", Q(1, 3), Sym("LIST"), Symbol("A")]
# Integers and strings whose words look like references, pairs and headers.
LIKE = [0x40000002, 0x40000010, 0x4000000240000002, 0x3600000036, 0x36, 0x106, 0x10E, 0x22E]
DATA = [*(x + (W * y) + W * W for x in LIKE for y in LIKE[:3]), *(-(x << 64) - 5 for x in LIKE),
        *(b"".join(x.to_bytes(8, "little") for x in (a, b)) for a in LIKE for b in LIKE[:2]),
        b"\xff"]
KEYS = [b"", b"ke", b"key", b"keys", b"key\0", b"key\xff"]


def chain(values, end=NIL):
    for x in reversed(values):
        end = ("cons", x, end)
    return end


MIXED = chain([FIELDS[i * i % len(FIELDS)] if i % 3 else -i for i in range(2500)])
LISTS = [chain(FIELDS), chain([b"a", 5, b"longer than a word", NIL], 7), chain([Char(x) for x in b"text"], T),
         chain([chain([-1, 2], 1 << 40)] * 3), chain([b"x"], b"y")]
MAKERS = ("cons cons cons cons cons subseq coerce append join add neg mul ash xor complex recip intern"
          " symbolname numerator denominator realpart imagpart car cdr car cdr nth nth length stringlt stringlt mov"
          " drop drop drop again compare compare compare").split()


class Program(M.Module):
    """A random module, and what the model says of it. RULE gives the threshold for a number of live bytes."""

    def __init__(self, seed, rule, functions, turns, heavy):
        self.rng = Random(seed)
        # An input can make the first collection due by itself.
        lengths = 0, 5, 64, 1000, min(rule(0), 1000) - 8
        super().__init__(self.rng.randbytes(self.rng.choice(lengths)))
        self.rule, self.turns, self.heavy = rule, turns, heavy
        self.frames, self.heap = [], []
        self.charged, self.limit, self.peak, self.steps, self.collections = 0, rule(0), 0, 0, 0
        data = self.new(self.input, M.string_bytes(len(self.input)))
        result = self.body(self.place(), [data], functions)
        self.output, self.counts = text(result), (self.steps, self.peak)

    def constant(self, x):
        if isinstance(x, Symbol):
            return self.record(f"sym {b'P'.hex()} {x.encode('latin1').hex() or '-'}")
        return super().constant(x)

    def text(self):
        lines = [f"kestrel 1 {len(self.rows)} 1 {len(self.functions)}", *self.rows, f"pkg {b'P'.hex()} 0 0"]
        return "\n".join(sum(self.functions, lines)).encode() + b"\n"

    # The machine.

    def new(self, plain, size, parts=(), weight=None):
        x = Thing(plain, size, parts, weight)
        if size:
            self.heap.append(x)
            self.charged += size
        return x

    def pair(self, a, b):
        return self.new(("cons", a.plain, b.plain), 16, (a, b), 1 + a.weight + b.weight)

    def number(self, x):
        """The number X with all its parts made afresh."""
        if isinstance(x, tuple):
            return self.new(x, 24, tuple(map(self.number, x[1])))
        if isinstance(x, Q) and x.denominator != 1:
            return self.new(x, 24, (self.number(x.numerator), self.number(x.denominator)))
        return self.new(x, M.charge(x))

    def string(self, s):
        return self.new(s, M.string_bytes(len(s)))

    def account(self):
        """What follows each instruction that leaves a running state."""
        self.peak = max(self.peak, self.charged + sum(16 + 8 * len(f) for f in self.frames))
        if self.charged >= self.limit:
            seen, todo = {}, [x for f in self.frames for x in f]
            while todo:
                x = todo.pop()
                if x.size and id(x) not in seen:
                    seen[id(x)] = x
                    todo.extend(x.parts)
            self.heap = list(seen.values())
            self.charged = sum(x.size for x in self.heap)
            self.limit = self.rule(self.charged)
            self.collections += 1

    def result(self, op, *xs):
        """What a primitive gives, with a charge for each object that it makes."""
        x, y, z = (*xs, None, None)[:3]
        if op == "cons":
            return self.pair(x, y)
        if op in ("car", "cdr"):
            return part(x, op == "cdr") if is_pair(x) else Thing(NIL)
        if op == "nth":
            return next((e for i, e in enumerate(elements(y)) if i == max(0, C.fix(x.plain))), Thing(NIL))
        if op == "coerce" and y.plain == "LIST":
            return self.spine([Thing(Char(c)) for c in text(x)])
        if op == "coerce":
            return self.string(bytes(e.plain if isinstance(e.plain, Char) else 0 for e in elements(x)))
        if op == "subseq" and not is_string(x):
            xs = list(elements(x))
            start, end = max(0, y.plain), len(xs) if z.plain is NIL else z.plain
            most = max(0, end - y.plain)
            return self.spine((xs[start:start+most] + [Thing(NIL)] * most)[:most])
        if op == "subseq":
            return self.string(C.value(op, x.plain, y.plain, z.plain))
        if op == "append":
            return self.string(text(x) + text(y))
        if op == "join":
            return self.string(b"".join(map(text, elements(x))))
        if op == "stringlt":
            a, b = text(x), text(y)
            same = next((i for i, (c, d) in enumerate(zip(a, b)) if c != d), min(len(a), len(b)))
            return Thing(same if a < b else NIL)
        if op == "intern":
            return self.new(Symbol(x.plain.decode("latin1")), 24, (x,))
        if op == "symbolname":
            if x.parts:
                return x.parts[0]
            name = {NIL: b"NIL", T: b"T"}.get(x.plain) if x.plain is T or x.plain == NIL else None
            return Thing(name or (x.plain.encode("latin1") if isinstance(x.plain, str) else b""))
        if op == "length":
            return Thing(len(x.plain) if is_string(x) else sum(1 for _ in elements(x)))
        if op in ("numerator", "denominator", "realpart", "imagpart"):
            # A part is no new object. A number without parts is its own first one.
            split = Q if op in ("numerator", "denominator") else tuple
            whole = C.number(x.plain) and not isinstance(x.plain, (tuple, Q))
            first = op in ("numerator", "realpart")
            if C.number(x.plain) and isinstance(x.plain, split):
                return part(x, not first)
            if first and (whole or op == "realpart" and isinstance(x.plain, Q)):
                return x
            return Thing(int(op == "denominator"))
        if op == "mov":
            return x
        return self.number(C.value(op, *(a.plain for a in xs)))

    def spine(self, xs):
        out = Thing(NIL)
        for x in reversed(xs):
            out = self.pair(x, out)
        return out

    # The program.

    def place(self):
        self.functions.append(None)
        return len(self.functions) - 1

    def body(self, index, args, more):
        """Write the function INDEX and run it on ARGS. MORE functions follow. The result is what it
        returns."""
        rng, arity = self.rng, len(args)
        frame = Frame(args, rng.choice((7, 9, 16, 40)), rng)
        self.frames.append(frame)
        self.account()
        rows, end = [], None
        self.some(rows, frame)
        while more and end is None:
            # A pair made just before a call, which can give up a wide frame.
            self.do(rows, frame, "cons", rng.choice(frame.places), self.source(frame, small), self.source(frame, small))
            sources = [self.source(frame) for _ in range(rng.randint(1, 6))]
            callee, values = self.place(), [x for _, x in sources]
            self.steps += 1
            if rng.random() < .3:
                rows.append(("tail", callee, *(field for field, _ in sources)))
                self.frames.pop()
                end = self.body(callee, values, more - 1)
            else:
                d = rng.choice(frame.places)
                rows.append(("call", d, callee, *(field for field, _ in sources)))
                frame[d] = self.body(callee, values, more - 1)
                self.account()
                self.some(rows, frame)
            more = 0
        if end is None:
            for i in frame.places:
                self.check(rows, frame, i)
            strings = [i for i, x in enumerate(frame) if is_string(x)]
            i = rng.choice(strings or [0])
            rows.append(("ret", i))
            self.steps += 1
            end = frame[i]
            if len(self.frames) == 1 and not is_string(end):
                rows[-1], end = ("ret", self.operand(b"")), Thing(b"")
            self.frames.pop()
        self.functions[index] = None
        self.function(arity, len(frame), [*rows, "wrong", ("trap",)])
        self.functions[index] = self.functions.pop()
        return end

    def source(self, frame, fit=lambda x: True, pool=FIELDS):
        """A register whose value is fit, or else a constant."""
        rng = self.rng
        if rng.random() < .85:
            found = [i for i in frame.places if frame[i].plain is not NIL and fit(frame[i])]
            if found:
                i = rng.choice(found)
                return i, frame[i]
        x = rng.choice(pool)
        return self.operand(x), Thing(x)

    def some(self, rows, frame):
        for _ in range(self.turns):
            self.turn(rows, frame)

    def do(self, rows, frame, op, d, *sources):
        rows.append((op, d, *(field for field, _ in sources)))
        self.steps += 1
        frame[d] = self.result(op, *(x for _, x in sources))
        self.account()

    def fixed(self, x):
        return self.operand(x), Thing(x)

    def turn(self, rows, frame):
        rng, op = self.rng, self.rng.choice(MAKERS)
        d = rng.choice(frame.places)
        number = lambda x: C.number(x.plain) and M.charge(x.plain) < 400        # noqa: E731
        some_list = lambda x: is_pair(x) and small(x)                           # noqa: E731
        if op == "drop":
            # An integer of any size that is a multiple of 8, in one instruction.
            room = self.limit - self.charged
            size = max(16, room + rng.choice((-8, -8, 0, 0, 8, 16 * rng.randrange(1, 9000), -8 * rng.randrange(1, 90))))
            if self.heavy and rng.random() < .5:
                for _ in range(rng.randint(1, 30)):
                    self.do(rows, frame, "subseq", d, self.fixed(MIXED), self.fixed(rng.randrange(9)), self.fixed(2500))
                    e = rng.choice(frame.places)
                    self.do(rows, frame, "cons", e, (d, frame[d]), (e, frame[e]))
                return
            if size < 40 << 20:
                self.do(rows, frame, "ash", d, self.fixed(rng.choice((1, -1))), self.fixed(8 * size - 65))
                if rng.random() < .8:
                    self.do(rows, frame, "mov", d, self.source(frame, lambda x: x is not frame[d], [NIL]))
            return
        if op == "again":
            self.again(rows, frame)
            return
        if op == "compare":
            self.check(rows, frame, d)
            return
        if op == "cons":
            sources = [self.source(frame, small), self.source(frame, small)]
        elif op in ("car", "cdr", "nth", "join", "length"):
            sources = [self.source(frame, some_list, LISTS)]
            if op == "nth":
                index = self.fixed(rng.randrange(-1, 24))
                if rng.random() < .5:               # generated code has other ways for a register
                    self.do(rows, frame, "mov", frame.spare, index)
                    index = frame.spare, index[1]
                sources = [index, *sources]
        elif op == "subseq":
            sources = [self.source(frame, lambda x: some_list(x) or is_string(x), LISTS),
                       self.fixed(rng.randrange(-1, 5)), self.fixed(rng.choice((NIL, 0, 2, 7, 30)))]
        elif op == "coerce":
            sources = [self.source(frame, lambda x: some_list(x) or is_string(x) and x.weight < 9000, LISTS + DATA),
                       self.fixed(Sym(rng.choice(("LIST", "STRING"))))]
        elif op in ("append", "stringlt"):
            strings = lambda x: is_string(x) and x.weight < 5000                # noqa: E731
            pool = (lambda _: False, KEYS) if rng.random() < .3 else (strings, FIELDS + DATA)
            sources = [self.source(frame, *pool) for _ in "ab"]
        elif op == "intern":
            sources = [self.source(frame, lambda x: is_string(x) and x.weight < 50, [b"A", b"NAME"])]
            if not is_string(sources[0][1]):
                return
            sources.append(self.fixed(Symbol("X")))
        elif op == "symbolname":
            sources = [self.source(frame, lambda x: isinstance(x.plain, str))]
        elif op == "mov":
            sources = [self.source(frame, pool=FIELDS + DATA + LISTS)]
            if sources[0][0] == d:
                return
        elif op == "ash":
            sources = [self.source(frame, number, FIELDS + DATA), self.fixed(rng.choice((-70, -1, 1, 31, 64)))]
        else:
            count = 1 if op in ("neg", "recip", "numerator", "denominator", "realpart", "imagpart") else 2
            sources = [self.source(frame, number, FIELDS + DATA) for _ in range(count)]
        self.do(rows, frame, op, d, *sources)

    def verdict(self, rows, frame, sources, same):
        """Compare two values, of which the model knows whether they are the same."""
        d = frame.spare
        self.do(rows, frame, "mov", d, self.fixed(NIL))
        rows.append(("equal", d, *sources))
        frame[d] = Thing(T if same else NIL)
        self.steps += 2
        self.account()
        if same:
            rows.append(("brnil", d, "wrong"))
        else:
            label = f"other {len(rows)}"
            rows += [("brnil", d, label), ("jmp", "wrong"), label]

    def check(self, rows, frame, i):
        """Compare register I with a constant, and sometimes with another register."""
        x = frame[i]
        if x.weight < 4000 and not (type(x.plain) is int and M.charge(x.plain) > 4000):
            self.verdict(rows, frame, (i, self.operand(x.plain)), True)
        j = self.rng.choice(frame.places)
        if x.weight < 900 and frame[j].weight < 900 and self.rng.random() < .3:
            self.verdict(rows, frame, (i, j), C.equal(x.plain, frame[j].plain))

    def again(self, rows, frame):
        """Take a string of any length apart and put it together again."""
        found = [i for i in frame.places if is_string(frame[i])]
        if len(frame) > 7 and found:
            i = self.rng.choice(found)
            j, k = self.rng.sample([j for j in frame.places if j != i], 2)
            self.do(rows, frame, "coerce", j, (i, frame[i]), self.fixed(Sym("LIST")))
            self.do(rows, frame, "coerce", k, (j, frame[j]), self.fixed(Sym("STRING")))
            self.verdict(rows, frame, (i, k), True)


# Slips that a hand could make in the runtime. For each, some program must give another result.
BASE, PRIMITIVES, EXECUTE = (f"vm/runtime/{name}.gamma" for name in ("base", "primitives", "execute"))
# Compact early at every 64 bytes, or whenever a string or list is to be made and anything was made
# since the last time that one had no room.
EARLY = [(EXECUTE, "    least = (ceiling - heap) >> 6\n", "    least = 0\n"),
         (EXECUTE, "        if ceiling - free < least\n", "        if 1\n"),
         (EXECUTE, "    left = ceiling - free\n", "    left = 128\n")]
AGAIN = [(EXECUTE, "global due\n", ""), (PRIMITIVES, "const full = 6\n", "const full = 6\nglobal due\nglobal kept\n"),
         (PRIMITIVES, "    if (q > ceiling) | (q < p)\n", "    if p > kept\n"),
         (PRIMITIVES, "    if n > (ceiling - free) >> 3\n", "    if free > kept\n"),
         (EXECUTE, "    if squeeze(endframe) < (ceiling - heap) >> 7\n", "    done = squeeze(endframe)\n    kept = free\n    if 0\n")]
FAULTS = [
    ("a list is charged its space", (PRIMITIVES, "    threshold = threshold + span - 16 * n\n", "")),
    ("a live wide pair is charged its space", (BASE, "                if h == widepair\n                    used = used + 16\n",
                                              "                if h == widepair\n                    used = used + n\n")),
    ("marks of an earlier collection stay", (BASE, "        store markword(p), 0\n", "        store markword(p), 0\n        p = p + 512\n")),
    ("the last register is no root", (BASE, "    while p < endframe\n        done", "    while p < endframe - 8\n        done")),
    ("the last register keeps its value", (BASE, "    while p < endframe\n        store", "    while p < endframe - 8\n        store")),
    ("bytes of integers are taken for references", (BASE, "fields = (h & 255) >= 30", "fields = (h & 255) >= 14")),
    ("a list loses the upper half of a wide field", (PRIMITIVES, "putpair(p, v,", "putpair(p, v & mask,")),
    ("a join ends before the last string", (PRIMITIVES, "    while (x & 3) == 2\n        s = stringof(head(x))\n",
                                            "    while (tail(x) & 3) == 2\n        s = stringof(head(x))\n")),
    ("an early compaction leaves the charge as it was", *EARLY, (EXECUTE, "            done = squeeze(endframe)\n", "            used = compact(endframe)\n")),
    ("an instruction repeated leaves the charge as it was", *AGAIN, (EXECUTE, "    quota = quota - threshold + p\n", "    quota = quota - threshold + p - 8\n")),
]


def trouble(root, target, p, out):
    """Build the program P with the Kestrel at ROOT and run it. The text says what is wrong, if anything is."""
    image, program = out / "program.vm", out / ("program.wasm" if target == "wasm" else "program")
    image.write_bytes(p.text())
    (out / "program.input").write_bytes(p.input)
    subprocess.run(["sh", "vm/build.sh", target, image, program], cwd=root, timeout=300, check=True)
    try:
        got = subprocess.run([*RUNNERS[target], program], input=p.input, capture_output=True, timeout=120)
    except subprocess.TimeoutExpired:
        return "It does not end."
    report = b"%s instructions %d peak-bytes %d\n" % (target.encode(), *p.counts)
    if (got.returncode, got.stdout, got.stderr) == (0, p.output, report):
        return ""
    return (f"It gives status {got.returncode}, {'the right' if got.stdout == p.output else 'another'} output and "
            f"{got.stderr[:200]!r}, not {report!r}.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--target", choices=tuple(RUNNERS), default=MACHINE)
    parser.add_argument("--seed", type=int, default=1, help="another seed gives other programs")
    parser.add_argument("--programs", type=int, default=30, help="how many for each rule")
    parser.add_argument("--faults", action="store_true", help="see that the programs find faults put into the runtime")
    parser.add_argument("--heap", type=lambda x: int(x, 16), metavar="START",
                        help="let the heap start at this address in hexadecimal, such as fffffe00, just below 4 GiB")
    args = parser.parse_args()
    if args.heap and args.target == "wasm":
        parser.error("A program for WebAssembly has no address above 4 GiB.")
    if args.heap and not large_heaps():
        print(f"{args.target}: NOT TESTED: a heap that starts at {args.heap:x}. This system refuses the addresses for it.")
        return
    out = (Path("build/vm/heap-tests") / (args.target + (f"-{args.heap:x}" if args.heap else ""))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    began = time.time()

    def program(i, room=None):
        """Program I has up to six functions. In every third one they are short, so that the peak can be
        anywhere, and now and then one has much live data. ROOM is another rule of collection: one is due
        when so many bytes more are in use than survived the last."""
        rule = (lambda live: max(room, live + room)) if room else (lambda live: max(M.COLLECT, 2 * live))
        return Program(f"{args.seed} {i}", rule, i % 6, 25 if i % 3 else 2, room is None and i % 8 == 7)

    if args.faults:
        # The faults are in the Gamma text, so it takes the place of the machine code, first without a fault.
        for name, *edits in (("",), *FAULTS):
            root = altered(out / "fault", edits, gamma=True)
            found = next((i for i in range(args.programs) if trouble(root, args.target, program(i), out)), None)
            if not name:
                if found is not None:
                    raise SystemExit(f"Program {found} of --seed {args.seed} on {args.target} goes wrong without a fault.")
                continue
            if found is None:
                raise SystemExit(f"No program finds this fault: {name}.")
            print(f"{args.target}: program {found} finds that {name}, {time.time()-began:.0f} s", flush=True)
        return
    # Neither packed nor wide pairs should send a cons to the evaluator.
    # An odd row still reaches slow for collection after the pair is made.
    guard = [(PRIMITIVES, "return pair(x, y)", "stop 4")]
    rules = {"by the rule of SPEC.md": (None, None), "one due every 8 bytes": (guard, 8), "one due every 600 bytes": (guard, 600),
             "with others every 64 bytes": (EARLY, None), "with others before strings and lists": (AGAIN, None)}
    for k, (rule, (edits, room)) in enumerate(rules.items()):
        # A heap that starts elsewhere needs the 4 GiB that 389 units of 16 MiB hold.
        place = {"heap": args.heap, "memory": 389} if args.heap else {}
        root = altered(out / f"rule-{k}", edits or guard, floor=room, room=room, **place) if edits or place else Path()
        collections = 0
        for i in range(args.programs):
            p = program(i, room)
            text = trouble(root, args.target, p, out)
            if text:
                raise SystemExit(f"Program {i} of --seed {args.seed}, {rule}, on {args.target}: {text} "
                                 f"The files are {out / 'program'}.*")
            collections += p.collections
        print(f"{args.target}: {args.programs} programs and {collections} collections as in the model, {rule}, "
              f"{time.time()-began:.0f} s", flush=True)


main()
