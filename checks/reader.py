"""A reader of the text of spec/formats.md, for tests, and its canonical text.

Usage, from the root of the repository:

    python3 checks/reader.py [-c] [-p FILE]... FILE...

It reads each FILE as a text of ACL2 Core and writes the canonical text of
each, one after another, to standard output. The package and hidden-package
statements of spec/ground.txt, of each file named by -p, in order, and of
each FILE are in force in the files after them; a file named by -p is read
and checked, and its canonical text is not written. If a file breaks the
rules of the format, it writes the file, the number of the form that fails
and the reason to standard error, and exits with status 1.

With -c it writes no canonical text but one line for each FILE, "ok FILE: N
forms" or "FAIL FILE: form N: REASON", and goes on to the next file after a
failure; the exit status is 0 only if every file is read.

It is written from spec/formats.md, apart from the canonicaliser of
canonicaliser/, so that checks/run.sh can compare the two.

As a module it offers:

    forms(data, packages=None)   the forms of the text DATA, a bytes object:
                                 a list of (WORD, DATA), WORD a bytes object.
                                 PACKAGES is the table of packages in force
                                 (from packages_of), which the package
                                 statements of DATA extend; None for the
                                 table that holds only COMMON-LISP, as before
                                 the ground theory. Raises
                                 ReadError(FORM, MESSAGE).
    packages_of(*datas)          the table of packages of the texts DATAS.
    write(datum)                 the canonical text of a datum.
    canonical(forms)             the canonical text of a list of forms.

A datum is represented as: an int for an integer; ("ratio", N, D) for a
fraction; ("complex", RE, IM); ("char", CODE); ("str", BYTES);
("sym", PACKAGE, NAME), two bytes objects, with every bare symbol resolved
and every symbol written with its package checked to exist (its package is
declared and imports no symbol of its name, spec/language.md, section 2);
and a Python list for a cons, whose last element is ("dot", TAIL) when the
list does not end in COMMON-LISP::NIL.
"""

import re
import sys

# The reader recurses once for each level of nesting, and the terms that
# ACL2 writes can nest more than a thousand levels deep.
sys.setrecursionlimit(100000)

PLAIN = frozenset(b"ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-+*/<=>!?$%&_^~.@")
WORD = frozenset(b"abcdefghijklmnopqrstuvwxyz-")
WHITE = frozenset(b" \n;")                 # what begins whitespace
INTEGER = re.compile(rb"0|-?[1-9][0-9]*")
FRACTION = re.compile(rb"(-?[1-9][0-9]*)/([1-9][0-9]*)")
NIL = ("sym", b"COMMON-LISP", b"NIL")
SPACES = re.compile(rb"(?:[ \n]|;[ -~]*)*")  # whitespace, but for a bad byte
RUN = re.compile(rb"[A-Z0-9\-+*/<=>!?$%&_^~.@]*")
INSIDE = {34: re.compile(rb'[^"\\]*'), 124: re.compile(rb"[^|\\]*")}


class ReadError(Exception):
    def __init__(self, form, message):
        Exception.__init__(self, "form %d: %s" % (form, message))
        self.form, self.message = form, message


class Bad(Exception):
    """An error inside the form being read, numbered by forms()."""


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def number(t):
    """The number whose text is T, or None if T is not the text of one."""
    if INTEGER.fullmatch(t):
        return int(t)
    m = FRACTION.fullmatch(t)
    if m:
        n, d = int(m.group(1)), int(m.group(2))
        if d > 1 and gcd(abs(n), d) == 1:
            return ("ratio", n, d)
    return None


def number_like(t):
    """A run that is not the text of a number and is still no bare symbol: it
    holds a digit and begins with a digit, +, -, ., ^ or _, or it is only
    dots (spec/formats.md, section 2)."""
    if all(c == 46 for c in t):
        return True
    return any(48 <= c <= 57 for c in t) and (48 <= t[0] <= 57 or t[0] in b"+-.^_")


class Text:
    def __init__(self, data, packages):
        self.s, self.i, self.packages, self.current = data, 0, packages, None

    def peek(self, k=0):
        j = self.i + k
        return self.s[j] if j < len(self.s) else -1

    def bad(self, message):
        c = self.peek()
        if c == -1:
            raise Bad("the text ends inside a form")
        if c != 10 and not 32 <= c <= 126:
            raise Bad("a byte that is not a line feed or from 32 to 126")
        raise Bad(message)

    def whitespace(self):
        self.i = SPACES.match(self.s, self.i).end()
        if self.peek() not in (40, 41, -1) and not 32 < self.peek() <= 126:
            raise Bad("a byte that is not a line feed or from 32 to 126")

    def separator(self):                 # whitespace that must be there
        if self.peek() not in WHITE:
            self.bad("a datum followed by a byte that is neither whitespace nor )")
        self.whitespace()
        if self.peek() == 41:
            raise Bad("whitespace before a closing parenthesis")
        if self.peek() == -1:
            raise Bad("the text ends inside a form")

    def inside(self, close):             # the inside of "..." or |...|
        out = bytearray()
        while True:
            j = INSIDE[close].match(self.s, self.i).end()
            out += self.s[self.i:j]
            self.i = j
            c = self.peek()
            if c == -1:
                raise Bad("the text ends inside a form")
            self.i += 1
            if c == close:
                return bytes(out)
            c = self.peek()
            if c not in (close, 92):
                raise Bad("a backslash followed by a character that is written as itself")
            self.i += 1
            out.append(c)

    def run(self):
        j = self.i
        self.i = RUN.match(self.s, j).end()
        return self.s[j:self.i]

    def part(self):                      # one part of a symbol: (name, barred)
        if self.peek() == 124:
            self.i += 1
            p = self.inside(124)
            if p and all(c in PLAIN for c in p):
                raise Bad("a symbol part between bars that is written without them")
            return p, True
        return self.run(), False

    def bare(self, name):
        if self.current is None:
            raise Bad("a symbol without its package, before any in-package statement")
        imports = self.packages[self.current][1]
        return imports.get(name, ("sym", self.current, name))

    def datum(self):
        c = self.peek()
        if c == 40:
            self.i += 1
            if self.peek() == 41:
                raise Bad("the empty list written as ()")
            if self.peek() in WHITE:
                raise Bad("whitespace after an opening parenthesis")
            items = [self.datum()]
            while self.peek() != 41:
                self.separator()
                if self.peek() == 46 and self.peek(1) in WHITE:
                    self.i += 1
                    self.separator()
                    tail = self.datum()
                    if isinstance(tail, list) or tail == NIL:
                        raise Bad("a dotted list whose last cdr is a list")
                    if self.peek() != 41:
                        self.bad("a dotted list with more than one datum after its dot")
                    items.append(("dot", tail))
                    break
                items.append(self.datum())
            self.i += 1
            return items
        if c == 34:
            self.i += 1
            return ("str", self.inside(34))
        if c == 35:
            if self.peek(1) == 92:
                if self.peek(2) == -1:
                    raise Bad("the text ends inside a form")
                self.i += 3
                return ("char", self.s[self.i - 1])
            if self.peek(1) != 67 or self.peek(2) != 40:
                raise Bad("a # that begins neither a character nor a complex rational")
            self.i += 3
            re_, im = number(self.run()), None
            if re_ is not None and self.peek() == 32:
                self.i += 1
                im = number(self.run())
            if re_ is None or im is None or im == 0 or self.peek() != 41:
                raise Bad("a complex rational that is not in the format")
            self.i += 1
            return ("complex", re_, im)
        if c != 124 and c not in PLAIN:
            self.bad("a byte that cannot begin a datum")
        p, barred = self.part()
        if self.peek() == 58 and self.peek(1) == 58:
            self.i += 2
            if self.peek() != 124 and self.peek() not in PLAIN:
                self.bad("a symbol whose name does not follow its ::")
            name = self.part()[0]
            if p not in self.packages:
                raise Bad("a symbol whose package is not declared")
            if name in self.packages[p][1]:
                raise Bad("a symbol written with a package that imports a symbol of its name")
            return ("sym", p, name)
        if not barred:
            n = number(p)
            if n is not None:
                return n
            if number_like(p):
                raise Bad("a run of characters like a number that is not the text of one")
        return self.bare(p)

    def form(self):                      # (word datum ...), from its (
        self.i += 1
        j = self.i
        while self.peek() in WORD:
            self.i += 1
        word, args = self.s[j:self.i], []
        if not word:
            if self.peek() in WHITE:
                raise Bad("whitespace after an opening parenthesis")
            self.bad("a form that does not begin with a word of lower-case letters and hyphens")
        while self.peek() != 41:
            if self.peek() not in WHITE:
                self.bad("a word or datum followed by a byte that is neither whitespace nor )")
            self.separator()
            args.append(self.datum())
        self.i += 1
        return word, args


def declare(word, args, packages):
    """Takes in a package or hidden-package statement."""
    if word not in (b"package", b"hidden-package") or len(args) != 2:
        return
    name, imports = args
    if imports == NIL:
        imports = []
    if not (isinstance(name, tuple) and name[0] == "str" and isinstance(imports, list)
            and all(isinstance(x, tuple) and x[0] == "sym" for x in imports)):
        return
    if name[1] in packages:
        if word == b"package":
            packages[name[1]][0] = False
    else:
        packages[name[1]] = [word == b"hidden-package", {x[2]: x for x in imports}]


def duplicate_imports(word, args):
    """Rejects a package statement two of whose imports have one name."""
    if word not in (b"package", b"hidden-package") or len(args) != 2:
        return
    name, imports = args
    if not (isinstance(name, tuple) and name[0] == "str" and isinstance(imports, list)
            and all(isinstance(x, tuple) and x[0] == "sym" for x in imports)):
        return
    names = [x[2] for x in imports]
    if len(set(names)) != len(names):
        raise Bad("a package statement two of whose imports have the same name")


def in_package(args, packages):
    if len(args) != 1 or not isinstance(args[0], tuple) or args[0][0] != "str":
        raise Bad("an in-package statement whose data are not one string")
    name = args[0][1]
    if name not in packages:
        raise Bad("an in-package statement whose package is not declared")
    if packages[name][0]:
        raise Bad("an in-package statement whose package is hidden")
    return name


def initial():
    """The table of packages before the ground theory: COMMON-LISP, with no
    imports, as a checker holds it, since the ground theory's first
    statement declares that package with a symbol of it."""
    return {b"COMMON-LISP": [False, {}]}


def forms(data, packages=None):
    if packages is None:
        packages = initial()
    t, out, n = Text(data, packages), [], 1
    while True:
        try:
            t.whitespace()
            if t.i == len(data):
                return out
            if t.peek() != 40:
                t.bad("text that is not a form, where a form must begin")
            word, args = t.form()
            duplicate_imports(word, args)
            if word == b"in-package":
                t.current = in_package(args, packages)
                following = n
            else:
                following = n + 1
        except Bad as e:
            raise ReadError(n, str(e))
        if word != b"in-package":
            declare(word, args, packages)
            out.append((word, args))
        if t.peek() not in WHITE and t.peek() != -1:
            try:
                t.bad("a form that follows another with no whitespace between them")
            except Bad as e:
                raise ReadError(following, str(e))
        n = following


def packages_of(*datas):
    packages = initial()
    for data in datas:
        forms(data, packages)
    return packages


def escape(b, close):
    return b"".join(b"\\" + bytes([c]) if c in (close, 92) else bytes([c]) for c in b)


def part(p):
    return p if p and all(c in PLAIN for c in p) else b"|" + escape(p, 124) + b"|"


def rational(x):
    return b"%d" % x if isinstance(x, int) else b"%d/%d" % x[1:]


def atom(x):
    if isinstance(x, int) or x[0] == "ratio":
        return rational(x)
    if x[0] == "str":
        return b'"' + escape(x[1], 34) + b'"'
    if x[0] == "char":
        return b"#\\" + bytes([x[1]])
    if x[0] == "complex":
        return b"#C(" + rational(x[1]) + b" " + rational(x[2]) + b")"
    return part(x[1]) + b"::" + part(x[2])


def write(x):
    """The canonical text of the datum X. It keeps its own stack, so that a
    datum nested any number of levels deep is written."""
    out, todo = [], [x]
    while todo:
        y = todo.pop()
        if isinstance(y, bytes):
            out.append(y)
        elif isinstance(y, list):
            items, tail = y, []
            if isinstance(y[-1], tuple) and y[-1][0] == "dot":
                items, tail = y[:-1], [b" . ", y[-1][1]]
            seq = [b"("]
            for k, item in enumerate(items):
                seq += [b" ", item] if k else [item]
            todo.extend(reversed(seq + tail + [b")"]))
        else:
            out.append(atom(y))
    return b"".join(out)


def canonical(fs):
    return b"".join(b"(" + b" ".join([word] + [write(a) for a in args]) + b")\n"
                    for word, args in fs)


def main(argv):
    packages, names, texts, check, i = initial(), ["spec/ground.txt"], [], False, 0
    while i < len(argv):
        if argv[i] == "-p" and i + 1 < len(argv):
            names.append(argv[i + 1])
            i += 2
        elif argv[i] == "-c" and not names[1:] and not texts:
            check = True
            i += 1
        else:
            texts.append(argv[i])
            i += 1
    if not texts:
        sys.stderr.write("usage: python3 checks/reader.py [-c] [-p FILE]... FILE...\n")
        return 2
    out, status = [], 0
    for k, name in enumerate(names + texts):
        try:
            fs = forms(open(name, "rb").read(), packages)
        except ReadError as e:
            if check and k >= len(names):
                print("FAIL %s: %s" % (name, e))
                status = 1
                continue
            sys.stderr.write("checks/reader.py: %s: %s\n" % (name, e))
            return 1
        if check and k >= len(names):
            print("ok %s: %d forms" % (name, len(fs)))
        elif k >= len(names):
            out.append(canonical(fs))
    sys.stdout.buffer.write(b"".join(out))
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
