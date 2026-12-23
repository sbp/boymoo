"""Operands chosen to be hard, and what ACL2 makes of them.

A value is an int, a Fraction that is not whole, a complex number
("C", (real, imaginary)) whose imaginary part is not zero, or no number: NIL,
T, bytes, a Char, a Sym or a pair ("cons", car, cdr). A case is an operation,
its operands and its value, which Python's integers and fractions give. A
limb is 64 bits of an integer."""

from fractions import Fraction as Q


class Sym(str):
    """A symbol of the package COMMON-LISP."""


class Char(int):
    """The character with this code."""


NIL, T = (), True


def number(x):
    if isinstance(x, tuple):
        return x[:1] == ("C",)
    return isinstance(x, (int, Q)) and not isinstance(x, (bool, Char))


W = 1 << 64                         # the least number of two limbs
# Values that are no numbers, limbs that make carries, and integers beside powers of two.
ODD = [NIL, T, b"", b"9", Char(57), Sym("LIST"), ("cons", 1, 2)]
SPECIAL = [0, 1, 2, 3, W - 1, W - 2, 1 << 63, (1 << 63) - 1, (1 << 63) + 1, 1 << 32, (1 << 32) - 1,
           (1 << 32) + 1, W - (1 << 32), W - (1 << 32) - 1, 1 << 31, (1 << 31) - 1, (1 << 62) - 1,
           1 << 62, (1 << 62) + 1, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA]
EDGES = sorted({s * ((1 << e) + d) for e in (0, 1, 30, 31, 32, 33, 61, 62, 63, 64, 65, 94, 95, 96, 97,
                                             126, 127, 128, 129, 160, 191, 192, 193, 256)
                for d in (-2, -1, 0, 1, 2) for s in (1, -1)})


def natural(rng, most):
    """A natural number of 0 to MOST limbs."""
    n = rng.randint(0, most) if rng.random() < .7 else rng.randint(0, min(most, 3))
    style = rng.randrange(8)
    if style == 0:
        limbs = [rng.getrandbits(64) for _ in range(n)]
    elif style == 1:
        limbs = [W - 1] * n
    elif style == 2:
        limbs = [0] * n
    elif style == 3:
        limbs = [rng.choice((0, W - 1)) for _ in range(n)]
    elif style == 4:
        cut = rng.randint(0, n)
        limbs = [0] * cut + [W - 1] * (n - cut)
    elif style == 5:
        cut = rng.randint(0, n)
        limbs = [W - 1] * cut + [0] * (n - cut)
    else:
        limbs = [rng.choice(SPECIAL) if rng.random() < .6 else rng.getrandbits(64) for _ in range(n)]
    if n and rng.random() < .7:
        limbs[-1] = rng.choice((1, W - 1, 1 << 63, rng.choice(SPECIAL),
                                rng.getrandbits(rng.randint(1, 64)) | 1))
    if n and rng.random() < .3:
        limbs[0] = rng.choice(SPECIAL)
    x = sum(d << (64 * i) for i, d in enumerate(limbs))
    return max(0, x + rng.choice((0, 0, 0, 0, 1, -1, 2, -2)))


def integer(rng, most):
    """An integer of up to MOST limbs, or one beside a power of two that matters."""
    if rng.random() < .15:
        return rng.choice(EDGES)
    if rng.random() < .1:
        return rng.randint(-20, 20)
    return natural(rng, most) * rng.choice((1, -1))


def partner(rng, x, most):
    """A second operand, often one whose sum, difference or exclusive or with X is a hard case."""
    way = rng.randrange(14)
    small = rng.choice((0, 0, 1, -1, 2, (1 << 62) - 1, 1 << 62, (1 << 62) + 1, -(1 << 62), W - 1, W, W + 1))
    if way == 0:
        return -x + small
    if way == 1:
        return x + small
    if way == 2:
        return ~x ^ small
    if way == 3:
        return x ^ small
    if way == 4:
        return (1 << (64 * rng.randint(0, most + 1))) * rng.choice((1, -1)) - x + rng.choice((0, 1, -1))
    if way == 5:
        k = rng.randrange(max(1, x.bit_length() + 65))
        return x ^ (1 << k)
    if way == 6:
        return -x ^ (1 << rng.randrange(max(1, x.bit_length() + 65)))
    if way == 7:
        n = x.bit_length()
        return rng.choice((x, -1, 1, (1 << n) - 1, -(1 << n), 1 << max(0, n - 1)))
    if way == 8:
        return rng.choice(EDGES)
    if way == 9:                    # the same upper limbs, other lower ones
        k = 64 * rng.randint(0, most)
        return rng.choice((1, -1)) * ((abs(x) >> k << k) + (rng.getrandbits(k) if k else 0))
    return integer(rng, most)


def rational(rng, most):
    """An integer or a fraction with parts of up to MOST limbs, or twice as many."""
    way = rng.randrange(8)
    if way == 0:
        return integer(rng, most)
    if way == 1:
        return Q(rng.randint(-9, 9), rng.randint(1, 9))
    d = natural(rng, most) or 1
    if way == 2:
        return Q(rng.choice((1, -1)), d)
    if way == 3:                    # a common factor
        g = natural(rng, most) or 1
        return Q(integer(rng, most) * g, d * g)
    return Q(integer(rng, most), d)


def whole(x):
    """The one form of a rational number."""
    return int(x) if x.denominator == 1 else x


def ratio(n, d):
    return whole(Q(n, d))


def canonical(a, b):
    """The one form of the complex number with these parts."""
    return ("C", (whole(a), whole(b))) if b else whole(a)


def anynumber(rng, most):
    if rng.random() < .5:
        return whole(rational(rng, most))
    return canonical(rational(rng, most), rational(rng, most))


def parts(x):
    """The real and the imaginary part. A value that is no number counts as zero."""
    if not number(x):
        return 0, 0
    if isinstance(x, tuple):
        return x[1]
    return x, 0


def fix(x):
    """The integer X, or zero for any other value."""
    return x if isinstance(x, int) and number(x) else 0


def equal(x, y):
    """Whether the values are the same. In Python 1 is equal to True and to the character 1."""
    if isinstance(x, tuple) and isinstance(y, tuple):
        return len(x) == len(y) and all(map(equal, x, y))
    return type(x) is type(y) and x == y


def value(op, x, y=NIL, end=NIL):
    """What the instruction of Kestrel gives. SUBSEQ takes a string and two bounds, of which
    the second is by default the length of the string. Their difference is the length of the
    result if it is a natural number, and zeros fill it up."""
    if op == "subseq":
        end = len(x) if end is NIL else end
        length, start = max(0, fix(value("add", end, value("neg", y)))), max(0, fix(y))
        return x[start:start+length].ljust(length, b"\0")
    a, b = parts(x)
    c, d = parts(y)
    if op == "add":
        return canonical(a + c, b + d)
    if op == "neg":
        return canonical(-a, -b)
    if op == "mul":
        return canonical(a * c - b * d, a * d + b * c)
    if op == "recip":
        n = Q(a) * a + Q(b) * b
        return canonical(a / n, -b / n) if n else 0
    if op == "complex":
        return canonical(0 if b else a, 0 if d else c)
    if op == "ash":
        i, k = fix(x), fix(y)
        return i << k if k >= 0 else i >> -k
    if op == "xor":
        return fix(x) ^ fix(y)
    if op == "lt":
        return (a, b) < (c, d)
    if op == "equal":
        return equal(x, y)
    raise ValueError(op)


def case(op, *operands):
    return op, operands, value(op, *operands)


def distance(rng, x):
    """How far to shift X: to the edge of a limb or of the result, or beyond all bits."""
    n = abs(x).bit_length()
    way = rng.randrange(10)
    if way == 9 and rng.random() < .2:
        return rng.choice((4031, 4032, 4033, 4094, 4095, 4096, 4097, 8191, 8192, 12345, -4095, -4096))
    if way == 0:
        return 64 * rng.randint(-12, 12) + rng.randint(-1, 1)
    if way == 1:
        return -n + rng.randint(-2, 2)
    if way == 2:
        return -(n // 2) + rng.randint(-1, 1)
    if way == 3:
        return 32 * rng.randint(-20, 20) + rng.randint(-1, 1)
    if way == 4:
        return rng.randint(-70, 70)
    if way == 5:                    # to the edge of a word, or of an immediate
        return rng.choice((61, 62, 63, 64, 126, 127, 128)) - n
    if way == 6:
        low = (abs(x) & -abs(x)).bit_length() - 1 if x else 0
        return -low + rng.randint(-1, 1)
    if way == 7:
        return rng.choice((-(1 << 29) + 1, -(1 << 29), -(1 << 29) - 1, -(1 << 40), -(1 << 61), -(1 << 62),
                           -(1 << 62) - 1, -(1 << 63), -(1 << 64), -(1 << 200), -(1 << 32), -(1 << 31)))
    return rng.randint(-n - 65, 700)


def integers(rng, count, most):
    """COUNT cases (operation, operands, value) on integers."""
    for _ in range(count):
        op = rng.choice("add add add mul mul xor xor ash ash lt lt neg".split())
        x = integer(rng, most)
        if op == "neg":
            yield case(op, x)
            continue
        if op == "ash":
            y = distance(rng, x)
        elif op == "mul":
            y = rng.choice((integer(rng, most), integer(rng, most), partner(rng, x, most)))
            if rng.random() < .15:
                y = x
        else:
            y = partner(rng, x, most)
        if rng.random() < .3 and op != "ash":
            x, y = y, x
        yield case(op, x, y)


def numbers(rng, count, most):
    """COUNT cases on fractions, complex numbers and values that are no numbers."""
    def anything():
        return rng.choice(ODD) if rng.random() < .12 else anynumber(rng, most)

    for _ in range(count):
        op = rng.choice("add add mul mul lt lt recip recip neg complex xor ash".split())
        x = anything()
        if op in ("neg", "recip"):
            yield case(op, x)
            continue
        if op == "ash":
            y = rng.choice((anything(), rng.randint(-300, 300)))
            x = rng.choice((x, x, integer(rng, most)))
            if fix(y) > 4096 and fix(x):
                y = -fix(y)
        else:
            way = rng.randrange(6)
            if way == 0:
                y = value("neg", x)
            elif way == 1:
                y = x
            elif way == 2 and number(x):            # one part the same, or only its opposite
                a, b = parts(x)
                y = canonical(rng.choice((a, -a)), rng.choice((b, -b, rational(rng, most))))
            elif way == 3:
                y = value("recip", x)
            else:
                y = anything()
        if rng.random() < .3 and op != "ash":
            x, y = y, x
        yield case(op, x, y)


def equalities(rng, count, most):
    """COUNT cases of EQUAL on values that are equal, or differ in one place."""
    def near(x):
        if type(x) is int:
            return rng.choice((x, x, -x, x ^ (1 << rng.randrange(abs(x).bit_length() + 65)), x + 1, x >> 1,
                               partner(rng, x, most)))
        if isinstance(x, Q):
            return ratio(near(x.numerator), abs(near(x.denominator)) or 1)
        if x is not NIL and isinstance(x, tuple):
            if number(x):
                return canonical(near(x[1][0]), near(x[1][1]))
            return ("cons", near(x[1]), near(x[2]))
        return rng.choice((x, rng.choice(ODD), 0))

    for _ in range(count):
        x = rng.choice((integer(rng, most), integer(rng, most), anynumber(rng, most),
                        ("cons", anynumber(rng, most), ("cons", integer(rng, most), rng.choice(ODD)))))
        yield case("equal", x, near(x))


def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a, b


def reductions(rng, count, most):
    """COUNT cases whose value is a fraction reduced by a common factor of any kind."""
    def factor():
        n = rng.randint(1, 64 * most)
        return rng.choice((1, 1, 3, 1 << rng.randint(0, 200), 1 << 64 * rng.randint(0, 3), (1 << n) - 1,
                           (1 << n) + 1, rng.getrandbits(n) | 1, natural(rng, most) or 1,
                           (rng.getrandbits(n) | 1) << rng.randint(0, 130)))

    for _ in range(count):
        g = factor()
        way = rng.randrange(7)
        if way == 0:
            a, b = fibonacci(rng.randint(1, 90 * most))
        elif way == 1:
            a, b = natural(rng, most), factor()
        elif way == 2:
            a = factor()
            b = a + rng.choice((1, 2, -1, 1 << 62, 1 << 64, 1 << 128, -1 << 64))
        elif way == 3:
            a, b = factor(), rng.choice((1, 2, 3, W - 1, 1 << 63, 1 << 64, W + 1))
        elif way == 4:
            b, a = factor(), rng.choice((1, 2, 3, W - 1, 1 << 63, 1 << 64, W + 1))
        else:
            a, b = factor(), factor()
        n, d = a * g * rng.choice((1, -1)), abs(b) * g or 1
        op = rng.randrange(4)
        if op < 2:
            yield case("mul", n, ratio(1, d))
        elif op == 2:                   # the parts of a sum of fractions
            yield case("add", ratio(n, d), ratio(factor() * rng.choice((1, -1)), abs(b) * factor() or 1))
        else:
            yield case("mul", ratio(n, factor()), ratio(factor(), d))


def divisors(rng, count):
    """COUNT cases aimed at the greatest common divisor in two's complement and at exact
    division: hard top limbs, very different lengths, common factors with whole limbs of
    zeros, quotients with limbs of zeros and ones inside."""
    def pattern(n):
        limbs = [rng.choice((0, 0, W - 1, W - 1, 1, 1 << 63, rng.getrandbits(64))) for _ in range(n)]
        limbs[-1] = rng.choice((1, W - 1, W - 2, 1 << 63, (1 << 63) - 1, (1 << 63) + 1,
                                rng.getrandbits(64) | 1))
        return sum(d << (64 * i) for i, d in enumerate(limbs)) | rng.choice((0, 1, 1))

    def sign():
        return rng.choice((1, -1))

    powers = 0, 1, 62, 63, 64, 65, 127, 128, 129, 192, 256, 700
    common = [(1 << e) + d for e in (62, 63, 64, 127, 128) for d in (-1, 0, 1)]
    common += [1, 3, 3 << 64, (W - 1) << 64, (W - 1) << 63, 1 << 192, 5 << 191]
    lengths = (1, 1), (1, 2), (2, 1), (2, 2), (3, 3), (5, 5), (1, 9), (9, 1), (2, 7), (7, 2), (4, 5)
    for _ in range(count):
        g = rng.choice((1, rng.choice(common), pattern(rng.randint(1, 4)),
                        pattern(rng.randint(1, 3)) << rng.randrange(200)))
        a, b = map(pattern, rng.choice(lengths))
        way = rng.randrange(12)
        if way == 0:
            b = a + rng.choice((0, 1, 2, -1, W, W - 1, 1 << 63))
        elif way == 1:
            a = 1 << rng.choice(powers)
        elif way == 2:
            b = 1 << rng.choice(powers)
        elif way == 3:
            a, b = ((1 << rng.randint(1, 400)) + sign() for _ in range(2))
        elif way == 4:
            b = a * pattern(rng.randint(1, 3))
        elif way == 5:                  # nearly a multiple of the shorter one
            b = a * pattern(rng.randint(1, 8)) + rng.choice((1, -1, 2, -2, a - 1, 1 << 64, -1 << 63))
        elif way == 6:                  # a short one against whole limbs of zeros or ones
            a, b = pattern(1), (1 << 64 * rng.randint(2, 12)) + rng.choice((0, 1, -1, -2, 1 << 64, -1 << 64))
        if rng.random() < .5:
            a, b = b, a
        a, b = abs(a) or 1, abs(b) or 1
        n, d = a * g * sign(), b * g
        x, op = ratio(n, b), rng.randrange(10)
        if op == 0:
            yield case("neg", rng.choice((x, ratio(-(1 << 62), b), ratio(1 << 62, b), ratio(1, d))))
        elif op == 1:
            yield case("mul", ratio(1, d), n)
        elif op < 4:
            yield case("mul", n, ratio(1, d))
        elif op == 4:                   # equal and unequal denominators
            yield case("add", x, ratio(sign() * pattern(rng.randint(1, 3)), rng.choice((b, d, a))))
        elif op == 5:                   # a sum that is whole
            yield case("add", x, ratio(pattern(2) * b - n, b))
        elif op == 6:
            yield case("recip", x)
        elif op == 7:                   # complex numbers, also with a part that is zero
            yield case("recip", canonical(rng.choice((x, x, 0)), ratio(sign() * a, rng.choice((1, d)))))
        else:
            yield case(rng.choice(("mul", "lt")), x, ratio(b, a * sign()))


def remainders(rng, count):
    """COUNT fractions whose parts A, which is odd and has K limbs, and B leave a chosen
    remainder R when M limbs of B are cleared from below by a multiple of A. So B is
    q * A + R * 2^(64 * M), and M is one more than what B has in limbs above A."""
    def limbs(n):
        style = rng.randrange(5)
        if style > 2:
            xs = [rng.choice((0, W - 1, 1, 1 << 63, rng.getrandbits(64))) for _ in range(n)]
        else:
            xs = [(0, W - 1, rng.getrandbits(64))[style] for _ in range(n)]
        xs[-1] = rng.choice((W - 1, 1 << 63, (1 << 63) + 1, 1, rng.getrandbits(64) | 1))
        return sum(d << (64 * i) for i, d in enumerate(xs))

    while count:
        k, m = rng.randint(1, 4), rng.randint(1, 7)
        a, q = limbs(k) | 1, limbs(m)
        r = rng.choice((0, 1, -1, -(limbs(k) % a or 1), limbs(k - 1) if k > 1 else 0,
                        -(a - rng.choice((1, 2, 3, 1 << 32)))))         # the last is as long as A
        b = q * a + (r << 64 * m)
        if b > 0 and (b.bit_length() + 63) // 64 == m + k - 1:
            g = rng.choice((1, 1, 3, W - 1, 1 << 63, limbs(2) | 1))
            x, y = (part * g << rng.choice((0, 0, 1, 63, 64, 130)) for part in rng.sample((a, b), 2))
            yield case("mul", x * rng.choice((1, -1)), ratio(1, y))
            count -= 1


def bounds():
    """Cases of SUBSEQ with bounds of any kind. Their exact difference decides the length."""
    pairs = [(-2, 3), (0, 2), (1, 3), (9, 12), (b"x", 4), (-2, Char(5)), (Q(-7, 2), Q(1, 2)), (T, 3), (3, T)]
    pairs += [(start, NIL) for start in (0, 1, 9, 10, 11, -300, NIL, T, Q(1, 2), Q(-1, 2), W)]
    for b in 1 << 62, W - 1, W, (1 << 128) + 5, 1 << 1000:
        for start in b, -b, ratio(2 * b + 1, 2), ("C", (b, 5)), ("C", (ratio(b, 3), ratio(1, b))):
            pairs += [(start, value("add", start, n)) for n in (0, 1, 7, 300, -1, Q(1, 2), ("C", (9, 1)))]
        pairs += [(b, -b), (b, ratio(2 * b + 1, 2)), (ratio(-b, 7), ratio(-b, 7) - 2)]
    for b, n in ((Q(1, 3), 2), (Q(-(1 << 70) - 1, 6), 9), (Q(5, W), 3), (Q(-5, (1 << 128) - 1), 300),
                 (Q(1 << 100, 7), 1)):
        pairs += [(b, b + n), (b, b + n + Q(1, W)), (b + n, b), (b, b), (-b, n - b),
                  (("C", (b, -b)), ("C", (b + n, -b))), (("C", (b, -b)), ("C", (b + n, b)))]
    text = bytes(range(65, 75))
    return [case("subseq", text, *pair) for pair in pairs]
