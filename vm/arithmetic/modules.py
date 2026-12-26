"""Kestrel modules that check their own arithmetic.

A program of `straight` compares each value that it computes with a constant.
It stops with status 1 at the first that is wrong, and with an empty output if
all are right. That of `interpreter` reads its cases from the input and also
writes the bytes of its results."""

from random import Random

from . import cases as C
from .cases import NIL, Q, T, Char, Sym, number

HEAP = 0xd0000000 - 0x40000000      # bytes from the heap base to the stack
FRAME = 16 + 5 * 8                  # bytes of a frame with five registers
COLLECT = 1 << 23                   # bytes in use that make the first collection due


def is_large(n):
    return not -(1 << 62) <= n < 1 << 62


def limbs(n):
    return (abs(n).bit_length() + 63) // 64


def string_bytes(length):
    return 8 + (length + 7 & -8)


def charge(x):
    """The bytes of heap that a new value takes."""
    if isinstance(x, bytes):
        return string_bytes(len(x))
    if isinstance(x, Q) and x.denominator != 1:
        return 24 + charge(x.numerator) + charge(x.denominator)
    if isinstance(x, tuple) and x and x[0] == "C":
        return 24 + charge(x[1][0]) + charge(x[1][1])
    return 8 + 8 * limbs(int(x)) if is_large(x) else 0


def box(n):
    """The one form that an integer outside the immediate range has in memory."""
    header = (limbs(n) << 8) + (22 if n < 0 else 14)
    return header.to_bytes(8, "little") + abs(n).to_bytes(8 * limbs(n), "little")


class Module:
    """The text of a module, its input, and what its program must do. With a status of 0 it
    writes the output and reports the counts, of instructions and of bytes, or those of the
    reference machine if they are None. With another one it writes nothing at all."""

    def __init__(self, input=b"", output=b"", status=0):
        self.input, self.output, self.status, self.counts = input, output, status, None
        self.rows, self.index, self.functions = ["nil", "t"], {"nil": 0, "t": 1}, []
        self.large = set()          # the constants that are integers in a box

    def record(self, row):
        if row not in self.index:
            self.index[row] = len(self.rows)
            self.rows.append(row)
        return self.index[row]

    def constant(self, x):
        """The number of the constant X."""
        if x is NIL or x is False:
            return 0
        if x is T:
            return 1
        if isinstance(x, Char):
            return self.record(f"char {int(x)}")
        if isinstance(x, Sym):
            return self.record(f"sym {b'COMMON-LISP'.hex()} {x.encode().hex()}")
        if isinstance(x, bytes):
            return self.record("str " + (x.hex() or "-"))
        if isinstance(x, Q) and x.denominator != 1:
            return self.record(f"frac {self.constant(x.numerator)} {self.constant(x.denominator)}")
        if isinstance(x, tuple) and x[0] == "C":
            return self.record(f"complex {self.constant(x[1][0])} {self.constant(x[1][1])}")
        if isinstance(x, tuple):                        # ("cons", car, cdr)
            return self.record(f"cons {self.constant(x[1])} {self.constant(x[2])}")
        if is_large(x):
            self.large.add(int(x))
        return self.record(f"int {int(x)}")

    def operand(self, x):
        """The source of an instruction that denotes the constant X."""
        return -1 - self.constant(x)

    def function(self, arity, registers, rows):
        """Add a function. A row is a tuple or a label, which another row can name as a string."""
        places, code = {}, []
        for row in rows:
            if isinstance(row, str):
                places[row] = len(code)
            else:
                code.append(row)
        code = [" ".join([row[0], *(str(places.get(field, field)) for field in row[1:])]) for row in code]
        self.functions.append([f"fn {arity} {registers} {len(code)}", *code])

    def text(self):
        lines = [f"kestrel 1 {len(self.rows)} 0 {len(self.functions)}", *self.rows]
        return "\n".join(sum(self.functions, lines)).encode() + b"\n"


ALLOCATE = "add", "mul", "neg", "recip", "complex", "ash", "xor", "subseq"


def straight(cases, keep=False, fresh=False, before=(), after=(), input=b"", status=0):
    """Each case is one instruction, whose operands are constants or registers, and which
    can write over a register that it reads. KEEP compares the operands with constants
    afterwards too. FRESH makes an integer or a pair in a register there, so that it is no
    constant. Further rows come BEFORE and AFTER the cases, with a constant in a list of its
    own. They can use registers 0 to 4 and the label "wrong"."""
    m = Module(input, status=status)

    def source(field):
        return m.operand(*field) if isinstance(field, list) else field

    def constants(rows):
        return [row if isinstance(row, str) else tuple(map(source, row)) for row in rows]

    # What is chosen for a case does not depend on those behind it.
    rng, code, total = Random(repr(cases[:1])), constants(before), 0
    for op, operands, value in cases:
        one = len(operands) == 2 and operands[0] is operands[1]
        places = [i + 1 if rng.random() < .6 else None for i in range(len(operands))]
        if one and rng.random() < .8:                   # one object in one register
            places = [1, 1]
        for place, x in {p: x for p, x in zip(places, operands) if p}.items():
            if fresh and type(x) is int:
                code.append(("neg", place, m.operand(-x)))
                total += charge(x)
            elif fresh and type(x) is tuple and x and x[0] == "cons":
                code.append(("cons", place, m.operand(x[1]), m.operand(x[2])))
                total += 16
            else:
                code.append(("mov", place, m.operand(x)))
        result = rng.choice((1, 2, 3))
        code += [(op, result, *(p or m.operand(x) for p, x in zip(places, operands))),
                 ("equal", 4, result, m.operand(value)), ("brnil", 4, "wrong")]
        if keep:
            for place, x in zip(places, operands):
                if place and place != result:
                    code += [("equal", 4, place, m.operand(x)), ("brnil", 4, "wrong")]
        if op in ALLOCATE:
            total += charge(value)
    code += [*constants(after), ("ret", m.operand(b""))]
    m.function(1, 5, [*code, "wrong", ("trap",)])
    peak = string_bytes(len(input)) + FRAME + total
    if not before and not after and peak < COLLECT:
        m.counts = len(code), peak
    return m


def long_input(path, left):
    """Leave LEFT bytes up to the reader's limit, one byte beyond the
    heap. Only the last input byte is nonzero. Leave a hole in a file
    so the test need not hold a second copy of the input in memory."""
    n = HEAP - 8 + 1 - left
    rows = [("length", 1, 0), ("equal", 4, 1, [n]), ("brnil", 4, "wrong"),
            ("char", 1, 0, [n-1]), ("equal", 4, 1, [Char(255)]), ("brnil", 4, "wrong")]
    # Test NIL in either position with results that need no heap space.
    cases = [C.case(op, *xs) for op in ("add", "mul", "xor", "lt") for xs in ((NIL, 5), (5, NIL))]
    cases += [C.case("neg", NIL), C.case("recip", NIL), C.case("ash", 5, NIL), C.case("ash", NIL, 3),
              C.case("equal", NIL, b""), C.case("equal", b"", NIL)]
    m = straight(cases * 3, before=rows, status=0 if left else 3)
    # Every row but the function header and the final trap is executed.
    m.counts = len(m.functions[0]) - 2, FRAME + string_bytes(n)
    with path.open("wb") as stream:
        stream.seek(n-1)
        stream.write(b"\xff")
    m.input = path
    return m


def fill(left):
    """Make LEFT physical bytes of garbage and give the rows and their charge.
    The first collection frees the input. Each integer and its list cell take
    two words beyond the limbs, one for the header and one for the packed
    pair. The charge includes one more."""
    charge = left
    rows = [("mov", 0, [NIL])]                          # drop the input
    while left:
        size = 5 << 20 if left >= 10 << 20 else left    # of an integer and the pair that holds it
        rows += [("ash", 1, [1], [8 * (size - 16) - 1]), ("cons", 0, 1, 0)]
        charge += 8
        left -= size
    # Even unreachable objects count until the next collection is due.
    rows += [("mov", 0, [NIL]), ("mov", 1, [NIL])]
    return rows, charge


def filled(cases, spare):
    """Leave room in the heap for the results and SPARE bytes, which can be negative."""
    steps, peak = straight(cases).counts
    storage = peak - FRAME - string_bytes(0)
    rows, charge = fill(HEAP - storage - spare)
    m = straight(cases, before=rows, status=0 if spare >= 0 else 3)
    m.counts = steps + len(rows), charge + storage + FRAME
    return m


OPERATIONS = "add", "mul", "neg", "recip", "complex", "ash", "xor", "lt", "equal"


def interpreter(cases):
    """One program for any cases, which it reads from the input. It makes every natural
    number from its bytes by halves, with shifts, exclusive ors and sums."""
    texts = [encoded(case) for case in cases]
    # The program puts each byte of its output before the last.
    m = Module(b"".join(text for text, _ in texts), b"".join(output for _, output in texts)[::-1])
    k = m.operand
    LOOP, NATURAL, VALUE, DUMP, OPERATE = range(1, 6)   # function 0 starts the loop
    m.function(1, 1, [("tail", LOOP, 0, k(0), k(NIL))])

    # loop(input, position, output)
    s, p, out, op, flags, x, y, want, r, t = range(10)
    m.function(3, 10, [
        "next",
        ("length", t, s), ("lt", t, p, t), ("brnil", t, "end"),
        ("char", op, s, p), ("charcode", op, op), ("add", p, p, k(1)),
        ("char", flags, s, p), ("charcode", flags, flags), ("add", p, p, k(1)),
        ("call", t, VALUE, s, p), ("car", x, t), ("cdr", p, t),
        ("ash", t, flags, k(-1)), ("equal", t, t, k(1)), ("brnil", t, "other"),
        ("mov", y, x), ("jmp", "ready"),
        "other", ("call", t, VALUE, s, p), ("car", y, t), ("cdr", p, t),
        "ready", ("call", t, VALUE, s, p), ("car", want, t), ("cdr", p, t),
        ("call", r, OPERATE, op, x, y),
        ("equal", t, r, want), ("brnil", t, "wrong"),
        ("cons", out, k(Char(1)), out), ("jmp", "dump"),
        "wrong", ("cons", out, k(Char(0)), out),
        "dump", ("ash", t, flags, k(-1)), ("ash", t, t, k(1)), ("equal", t, t, flags), ("brnil", t, "show"),
        ("jmp", "next"),
        "show", ("lt", t, r, k(0)), ("brnil", t, "positive"),
        ("cons", out, k(Char(1)), out), ("neg", r, r), ("jmp", "size"),
        "positive", ("cons", out, k(Char(0)), out),
        "size", ("call", t, NATURAL, s, p, k(3)), ("add", p, p, k(3)),
        ("call", out, DUMP, r, t, out),
        ("jmp", "next"),
        "end", ("coerce", t, out, k(Sym("STRING"))), ("ret", t)])

    # natural(input, position, count): the number with these bytes, the highest first
    s, p, n, half, a, b, t = range(7)
    m.function(3, 7, [
        ("lt", t, n, k(8)), ("brnil", t, "halve"), ("mov", a, k(0)),
        "byte", ("zp", t, n), ("brnil", t, "more"), ("ret", a),
        "more", ("char", b, s, p), ("charcode", b, b), ("ash", a, a, k(8)), ("add", a, a, b),
        ("add", p, p, k(1)), ("add", n, n, k(-1)), ("jmp", "byte"),
        "halve", ("ash", half, n, k(-1)), ("neg", t, half), ("add", n, n, t),
        ("call", a, NATURAL, s, p, n), ("add", p, p, n), ("call", b, NATURAL, s, p, half),
        ("ash", t, half, k(3)), ("ash", a, a, t),
        ("ash", t, n, k(-1)), ("ash", t, t, k(1)), ("equal", t, t, n), ("brnil", t, "sum"),
        ("xor", a, a, b), ("ret", a), "sum", ("add", a, b, a), ("ret", a)])

    # value(input, position): the pair of the value there and the position after it. The
    # first byte is 0 for a natural number, 1 for its opposite, 2 for a fraction, 3 for a
    # complex number, and 4 and on for a value that is no number.
    s, p, kind, a, b, t = range(6)
    m.function(2, 6, [
        ("char", kind, s, p), ("charcode", kind, kind), ("add", p, p, k(1)),
        ("lt", t, kind, k(2)), ("brnil", t, "compound"),
        ("call", b, NATURAL, s, p, k(3)), ("add", p, p, k(3)),
        ("call", a, NATURAL, s, p, b), ("add", p, p, b),
        ("equal", t, kind, k(1)), ("brnil", t, "give"), ("neg", a, a),
        "give", ("cons", a, a, p), ("ret", a),
        "compound", ("lt", t, kind, k(4)), ("brnil", t, "odd"),
        ("call", b, VALUE, s, p), ("car", a, b), ("cdr", p, b),
        ("call", b, VALUE, s, p), ("cdr", p, b), ("car", b, b),
        ("equal", t, kind, k(2)), ("brnil", t, "complex"),
        ("recip", b, b), ("mul", a, a, b), ("jmp", "give"),
        "complex", ("complex", a, a, b), ("jmp", "give"),
        "odd", ("add", kind, kind, k(-4)), ("nth", a, kind, k(chain(C.ODD))), ("jmp", "give")])

    # dump(number, count, output): its bytes, the highest first, on the list
    n, count, out, half, a, t = range(6)
    m.function(3, 6, [
        ("lt", t, count, k(8)), ("brnil", t, "halve"), ("jmp", "test"),
        "byte", ("ash", a, count, k(3)), ("neg", a, a), ("ash", a, n, a), ("ash", t, a, k(-8)),
        ("ash", t, t, k(8)), ("xor", a, a, t), ("codechar", a, a), ("cons", out, a, out),
        "test", ("zp", t, count), ("add", count, count, k(-1)), ("brnil", t, "byte"), ("ret", out),
        "halve", ("ash", half, count, k(-1)), ("ash", t, half, k(3)), ("neg", a, t),
        ("ash", a, n, a), ("ash", t, a, t), ("xor", n, n, t),
        ("neg", t, half), ("add", count, count, t),
        ("call", out, DUMP, a, count, out), ("tail", DUMP, n, half, out)])

    # operate(operation, x, y)
    op, x, y, t = range(4)
    rows = []
    for i, name in enumerate(OPERATIONS):
        sources = (x,) if name in ("neg", "recip") else (x, y)
        rows += [("equal", t, op, k(i)), ("brnil", t, f"not {i}"), (name, x, *sources), ("ret", x),
                 f"not {i}"]
    m.function(3, 4, [*rows, ("trap",)])
    return m


def chain(values):
    """The list of the values."""
    return ("cons", values[0], chain(values[1:])) if values else NIL


def encode(x):
    """The bytes that the function `value` of the interpreter reads."""
    if x is False:
        x = NIL
    if not number(x):
        return bytes([4 + next(i for i, odd in enumerate(C.ODD) if type(odd) is type(x) and odd == x)])
    if isinstance(x, tuple):
        return b"\3" + encode(x[1][0]) + encode(x[1][1])
    if isinstance(x, Q) and x.denominator != 1:
        return b"\2" + encode(x.numerator) + encode(x.denominator)
    size = (abs(x).bit_length() + 7) // 8
    return bytes([x < 0]) + size.to_bytes(3, "big") + abs(int(x)).to_bytes(size, "big")


def encoded(case):
    """The input for one case, and the output: 1, then the sign and the bytes of an integer."""
    op, operands, value = case
    one = len(operands) == 2 and operands[0] is operands[1]
    show = type(value) is int
    text = bytes([OPERATIONS.index(op), show + 2 * one]) + encode(operands[0])
    if not one:
        text += encode(operands[1] if len(operands) == 2 else 0)
    text += encode(value)
    if not show:
        return text, b"\1"
    size = (abs(value).bit_length() + 7) // 8 + 2
    return text + size.to_bytes(3, "big"), bytes([1, value < 0]) + abs(value).to_bytes(size, "big")
